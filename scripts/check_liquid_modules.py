#!/usr/bin/env python3
"""Incrementally verify selected modules and their local dependency closure.

Successful checks live in dist-newstyle/alignment-liquid. Dependency source
fingerprints, rather than GHC export hashes, invalidate downstream checks when
only LiquidHaskell refinements change. This focused check does not replace the
final complete-library verification.
"""
import argparse
from contextlib import contextmanager, nullcontext
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
HASKELL = ROOT / "datra-haskell"
CACHE = HASKELL / "dist-newstyle/alignment-liquid"
# Bump when the verification protocol changes. Resource limits and reporting
# do not change a successful proof's inputs.
VERIFICATION_FORMAT = 1
GHC_OPTIONS = ["-v0", "-c", "-O1", "-fforce-recomp", "-fexpose-all-unfoldings",
               "-DDATRA_LIQUID", "-hide-all-packages"]


def digest(value):
    return hashlib.sha256(value).hexdigest()


def read_stamp(path):
    """Planning may run while a checker replaces or invalidates a certificate."""
    try:
        value = json.loads(path.read_text())
        return value if isinstance(value, dict) else {}
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


@contextmanager
def compiler_lock():
    """Keep GHC diagnostics and proof checks from competing for memory/CPU."""
    CACHE.mkdir(parents=True, exist_ok=True)
    with (CACHE / ".lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Another focused compiler check is using this cache")
        yield


def source_modules():
    modules = {}
    for path in sorted((HASKELL / "src").rglob("*.hs")):
        source = path.read_text()
        declaration = re.search(r"^module\s+([\w.]+)", source, re.M)
        if declaration:
            name = declaration[1]
            if name in modules:
                raise SystemExit(f"Duplicate module {name}: {path}")
            imports = re.findall(r"^import\s+(?:qualified\s+)?([\w.]+)", source, re.M)
            modules[name] = (path, source, imports)
    return modules


def dependency_order(modules, targets):
    ordered, visited, visiting = [], set(), set()

    def visit(name):
        if name in visited or name not in modules:
            return
        if name in visiting:
            raise SystemExit(f"Cyclic module dependency involving {name}")
        visiting.add(name)
        for dependency in modules[name][2]:
            visit(dependency)
        visiting.remove(name)
        visited.add(name)
        ordered.append(name)

    for target in targets:
        if target not in modules:
            raise SystemExit(f"Unknown source module: {target}")
        visit(target)
    return ordered


def check(targets, dry_run=False, heap_limit=None, binders=None, typecheck=False, ghc_timings=False):
    modules = source_modules()
    ordered = dependency_order(modules, targets)
    if typecheck and binders:
        raise SystemExit("GHC typechecking checks the selected modules; --binder is a LiquidHaskell diagnostic")
    if binders:
        if len(targets) != 1:
            raise SystemExit("Binder diagnostics require exactly one module")
        source = modules[targets[0]][1]
        for binder in binders:
            if (not re.fullmatch(r"[a-z][\w']*", binder)
                    or not re.search(r"^" + re.escape(binder) + r"\s*::", source, re.M)):
                raise SystemExit(f"Diagnostic binder needs an explicit top-level signature: {binder}")
    project = os.environ.get("CABAL_PROJECT", "cabal.project")
    cabal = ["cabal", f"--project-file={project}"]
    environment = os.environ.copy()
    pinned_solver = ROOT / ".tools/z3-4.15.4/bin/z3"
    if pinned_solver.exists():
        environment["PATH"] = str(pinned_solver.parent) + os.pathsep + environment.get("PATH", "")
    solver = "" if typecheck else subprocess.run(["z3", "-version"], env=environment, text=True,
                                                 capture_output=True, check=True).stdout.strip()
    # Configure packages without compiling the entire local library.
    if not dry_run:
        if not typecheck:
            subprocess.run([sys.executable, str(ROOT / "scripts/check_solver.py")],
                           env=environment, check=True)
        subprocess.run(cabal + ["build", "lib:datra-haskell", "-fliquid", "-j1",
                                "--offline", "--only-configure"], cwd=HASKELL,
                       env=environment, check=True)
    plan = json.loads((HASKELL / "dist-newstyle/cache/plan.json").read_text())
    library = next(unit for unit in plan["install-plan"]
                   if unit.get("pkg-name") == "datra-haskell"
                   and unit.get("component-name") == "lib")
    if not any(dep.startswith("liquidhaskell-") for dep in library["depends"]):
        raise SystemExit("Configure the library with -fliquid before planning focused checks")
    header = HASKELL / "src/DatraCore/LiquidPlugin.h"
    configuration = digest(json.dumps({
        "compiler": plan["compiler-id"], "unit": library["id"],
        "solver": [shutil.which("z3", path=environment.get("PATH")), solver],
        "dependencies": library["depends"], "project": (HASKELL / project).read_text(),
        "header": header.read_text(), "verification_format": VERIFICATION_FORMAT,
        "ghc_options": GHC_OPTIONS,
    }, sort_keys=True).encode())
    runtime_options = ["-M" + (heap_limit or "24G")]
    if ghc_timings:
        runtime_options.append("-s")
    command = cabal + ["exec", "-fliquid", "--", "ghc", "+RTS", *runtime_options, "-RTS"]
    command += GHC_OPTIONS + ["-this-unit-id", library["id"],
                       "-i", "-i" + str(CACHE)]
    for dependency in library["depends"]:
        command.extend(["-package-id", dependency])
    if ghc_timings:
        # Reporting does not change proof inputs or invalidate certificates.
        command.append("-ddump-timings")
    if typecheck:
        if dry_run:
            print(f"Would GHC-typecheck {len(ordered)} modules for {', '.join(targets)}; no proof certificates")
            return
        # Compile the current source closure, never stale local interfaces.
        # This catches GADT/import/type errors before paying for proof checks.
        # The plugin is disabled, and all outputs are temporary and uncertified.
        with compiler_lock(), tempfile.TemporaryDirectory(prefix="datra-typecheck-") as directory:
            temporary = Path(directory)
            for name in ordered:
                target = temporary / (name.replace(".", "/") + ".hs")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(re.sub(r'#include "[^"]*LiquidPlugin.h"', f'#include "{header}"', modules[name][1]))
            command = [option for option in command
                       if option not in {"-c", "-O1", "-DDATRA_LIQUID", "-i" + str(CACHE)}]
            command += ["--make", "-fno-code", "-O0", "-D__GHCIDE__", "-i" + str(temporary),
                        "-odir", str(temporary), "-hidir", str(temporary)]
            command += [str(temporary / (name.replace(".", "/") + ".hs")) for name in targets]
            start = time.monotonic()
            subprocess.run(command, cwd=HASKELL, env=environment, check=True)
            print(f"GHC typecheck passed in {time.monotonic() - start:.1f}s; no LiquidHaskell proof certified", flush=True)
        return
    with nullcontext() if dry_run else compiler_lock():
        fingerprints = {}
        checked = 0
        diagnosed = 0
        estimated_seconds = 0
        unknown_timings = 0
        for name in ordered:
            path, source, imports = modules[name]
            fingerprint = digest(json.dumps({
                "configuration": configuration, "source": source,
                "dependencies": {dep: fingerprints[dep] for dep in imports if dep in modules},
            }, sort_keys=True).encode())
            fingerprints[name] = fingerprint
            target = CACHE / (name.replace(".", "/") + ".hs")
            # A remembered successful cap is a resource hint, never proof
            # evidence. Keep it separate so failed rechecks discard their
            # certificate without forgetting a known export requirement.
            resources = target.with_suffix(".resources.json")
            remembered = read_stamp(resources).get("heap_limit")
            selected_heap = heap_limit or (remembered if remembered in ("24G", "32G", "40G") else "24G")
            module_command = command.copy()
            module_command[module_command.index("+RTS") + 1] = "-M" + selected_heap
            prepared = re.sub(r'#include "[^"]*LiquidPlugin.h"', f'#include "{header}"', source)
            if binders and name == targets[0]:
                diagnosed += 1
                print(f"{'Would diagnose' if dry_run else 'Diagnosing'} {name}: {', '.join(binders)}", flush=True)
                if not dry_run:
                    # Selected binders are a debugging aid, never a verified
                    # module interface. Do not alter its cache or success stamp.
                    with tempfile.TemporaryDirectory(prefix="datra-liquid-binders-") as directory:
                        diagnostic = Path(directory) / target.name
                        pragmas = "\n".join('{-@ LIQUID "--check-var=' + binder + '" @-}' for binder in binders)
                        diagnostic.write_text(pragmas + "\n" + prepared)
                        start = time.monotonic()
                        # LiquidHaskell runs as a typecheck plugin. A binder
                        # diagnostic has no interface consumers or executable.
                        subprocess.run(module_command + ["-fno-code", str(diagnostic)],
                                       cwd=HASKELL, env=environment, check=True)
                        print(f"Diagnosed {name} in {time.monotonic() - start:.1f}s (not a full-module certificate)", flush=True)
                continue
            stamp = target.with_suffix(".checked.json")
            previous = read_stamp(stamp)
            artifacts = [target.with_suffix(suffix) for suffix in (".hi", ".o")]
            cached = (stamp.exists() and all(artifact.exists() for artifact in artifacts)
                      and previous.get("fingerprint") == fingerprint)
            if cached:
                continue
            checked += 1
            if dry_run:
                seconds = previous.get("seconds")
                estimated_seconds += seconds or 0
                unknown_timings += seconds is None
                duration = f" (previous full check: {seconds:.1f}s)" if seconds is not None else " (no previous timing)"
                print(f"Would check {name}{duration}; heap cap {selected_heap}", flush=True)
                continue
            # A failed/interrupted check must never retain a successful stamp.
            stamp.unlink(missing_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(prepared)
            print(f"Checking {name} ({path.relative_to(ROOT)}); heap cap {selected_heap}", flush=True)
            start = time.monotonic()
            subprocess.run(module_command + [str(target)], cwd=HASKELL, env=environment, check=True)
            seconds = round(time.monotonic() - start, 2)
            pending_stamp = stamp.with_suffix(".tmp")
            pending_stamp.write_text(json.dumps({"fingerprint": fingerprint, "seconds": seconds}) + "\n")
            pending_stamp.replace(stamp)
            pending_resources = resources.with_suffix(".tmp")
            pending_resources.write_text(json.dumps({"heap_limit": selected_heap}) + "\n")
            pending_resources.replace(resources)
            print(f"Checked {name} in {seconds:.1f}s", flush=True)
        print(f"{'Planned' if dry_run else 'Checked'} {checked} modules; "
              f"reused {len(ordered) - checked - diagnosed} of {len(ordered)} dependencies/targets.", flush=True)
        if dry_run and checked:
            print(f"Previous timings for planned checks: {estimated_seconds:.1f}s total; "
                  f"{unknown_timings} without a timing. Estimates exclude configuration and binder diagnostics.", flush=True)
        if diagnosed:
            print("Binder diagnostic only; run the full module check before public-client checks.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="Module names, including the public interfaces to refresh")
    parser.add_argument("--dry-run", action="store_true", help="List invalidated checks without compiling")
    parser.add_argument("--heap-limit", help="Override the per-module heap cap (default: 24G, or a remembered successful 32G cap)")
    parser.add_argument("--binder", action="append", help="Diagnose one top-level definition with a type signature (repeatable); never certify the target module")
    parser.add_argument("--typecheck", action="store_true", help="Quick GHC-only source-closure check in a temporary directory; never certify proofs")
    parser.add_argument("--ghc-timings", action="store_true", help="Report compiler phases and garbage-collection costs to locate proof/export bottlenecks")
    arguments = parser.parse_args()
    check(arguments.modules, arguments.dry_run, arguments.heap_limit, arguments.binder, arguments.typecheck, arguments.ghc_timings)
