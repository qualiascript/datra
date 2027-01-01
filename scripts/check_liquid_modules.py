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
from typing import NamedTuple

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


class CompilerTiming(NamedTuple):
    wall: float
    cpu: float

    def __str__(self):
        return f"{self.wall:.1f}s wall, {self.cpu:.1f}s CPU"


def run_compiler(command, **kwargs):
    """Count the compiler and its children, including solver processes."""
    start = time.monotonic()
    before = os.times()
    result = subprocess.run(command, cwd=HASKELL, **kwargs)
    elapsed = time.monotonic() - start
    after = os.times()
    cpu = (after.children_user - before.children_user
           + after.children_system - before.children_system)
    return result, CompilerTiming(elapsed, cpu)


def dependency_artifacts(plan, library):
    """Local package IDs stay fixed when their plugin or proof interfaces change."""
    units = {unit["id"]: unit for unit in plan["install-plan"]}
    pending, visited, artifacts = list(library["depends"]), set(), {}
    while pending:
        identifier = pending.pop()
        if identifier in visited:
            continue
        visited.add(identifier)
        unit = units.get(identifier, {})
        pending.extend(unit.get("depends", []))
        if unit.get("style") == "local" and unit.get("dist-dir"):
            directory = Path(unit["dist-dir"]) / "build"
            artifacts[identifier] = {
                str(path.relative_to(directory)): digest(path.read_bytes())
                for path in sorted(directory.rglob("*"))
                if path.is_file() and path.suffix in {".hi", ".dyn_hi", ".a", ".so"}
            }
    return artifacts


def read_stamp(path):
    """Planning may run while a checker replaces or invalidates a certificate."""
    try:
        value = json.loads(path.read_text())
        return value if isinstance(value, dict) else {}
    except (FileNotFoundError, UnicodeDecodeError, json.JSONDecodeError):
        return {}


def write_stamp(path, **fields):
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(fields) + "\n")
    pending.replace(path)


def verification_configuration(plan, library, project, environment, solver):
    header = HASKELL / "src/DatraCore/LiquidPlugin.h"
    return digest(json.dumps({
        "compiler": plan["compiler-id"], "unit": library["id"],
        "solver": [shutil.which("z3", path=environment.get("PATH")), solver],
        "dependencies": library["depends"], "project": (HASKELL / project).read_text(),
        "header": header.read_text(), "verification_format": VERIFICATION_FORMAT,
        "ghc_options": GHC_OPTIONS,
        **({"local_dependencies": artifacts} if (artifacts := dependency_artifacts(plan, library)) else {}),
    }, sort_keys=True).encode())


def module_fingerprint(configuration, source, imports, modules, fingerprints):
    return digest(json.dumps({
        "configuration": configuration, "source": source,
        "dependencies": {dep: fingerprints[dep] for dep in imports if dep in modules},
    }, sort_keys=True).encode())


MODULE_DECLARATION = re.compile(r"^module\s+([\w.]+)", re.M)


def source_imports(source):
    return re.findall(r"^import\s+(?:qualified\s+)?([\w.]+)", source, re.M)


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
        declaration = MODULE_DECLARATION.search(source)
        if declaration:
            name = declaration[1]
            if name in modules:
                raise SystemExit(f"Duplicate module {name}: {path}")
            modules[name] = (path, source, source_imports(source))
    return modules


def library_plan(build):
    """Read Cabal's chosen unit IDs under the same lock as the proof run."""
    plan = json.loads((build / "cache/plan.json").read_text())
    library = next(unit for unit in plan["install-plan"]
                   if unit.get("pkg-name") == "datra-haskell"
                   and unit.get("component-name") == "lib")
    return plan, library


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


def checked_interfaces(cache, configuration, modules, imports):
    """Identify a client's current proof closure, or decline reuse on any gap."""
    targets = [name for name in imports if name in modules]
    if not targets:
        return None
    fingerprints, interfaces = {}, {}
    for name in dependency_order(modules, targets):
        _, source, dependencies = modules[name]
        fingerprint = module_fingerprint(configuration, source, dependencies, modules, fingerprints)
        target = cache / name.replace(".", "/")
        if (read_stamp(target.with_suffix(".checked.json")).get("fingerprint") != fingerprint
                or not target.with_suffix(".o").is_file()):
            return None
        try:
            info = target.with_suffix(".hi").stat()
        except FileNotFoundError:
            return None
        fingerprints[name] = fingerprint
        # A freshly exported or replaced interface also invalidates client
        # results. Avoid rereading gigabytes of interfaces on each plan.
        interfaces[name] = (fingerprint, info.st_ino, info.st_size, info.st_ctime_ns)
    return digest(json.dumps(interfaces, sort_keys=True).encode())


def check(targets, dry_run=False, heap_limit=None, binders=None, typecheck=False, ghc_timings=False,
          build_dir=None, compact=None, max_checks=None, stack_limit=None, heap_growth=None,
          cached_interfaces=False, diagnose_module=False, typecheck_clients=()):
    # Temporary clients can only be GHC inputs, never sources of proof interfaces.
    typecheck = typecheck or bool(typecheck_clients)
    diagnostic = diagnose_module or bool(binders)
    if cached_interfaces and not diagnostic:
        raise SystemExit("--cached-interfaces requires --binder or --diagnose-module")
    if max_checks is not None:
        if max_checks < 1:
            raise SystemExit("--max-checks must be positive")
        if diagnostic or typecheck:
            raise SystemExit("--max-checks applies only to full-module proof checks and plans")
    modules = source_modules()
    if typecheck_clients:
        targets = list(targets)
        for index, source in enumerate(typecheck_clients):
            # The baseline and each batch declare the same public module.
            declaration = MODULE_DECLARATION.search(source)
            assert declaration is not None
            name = f"{declaration[1]}Check{index}"
            if name in modules:
                raise SystemExit(f"Duplicate module {name}: {modules[name][0]}")
            text = source[:declaration.start(1)] + name + source[declaration.end(1):]
            modules[name] = (None, text, source_imports(text))
            targets.append(name)
    ordered = dependency_order(modules, targets)
    if typecheck and diagnostic:
        raise SystemExit("GHC typechecking checks the selected modules; --binder is a LiquidHaskell diagnostic")
    if diagnostic:
        if len(targets) != 1:
            raise SystemExit("Binder diagnostics require exactly one module")
        source = modules[targets[0]][1]
        for binder in binders or ():
            if (not re.fullmatch(r"[a-z][\w']*", binder)
                    or not re.search(r"^" + re.escape(binder) + r"\s*::", source, re.M)):
                raise SystemExit(f"Diagnostic binder needs an explicit top-level signature: {binder}")
    project = os.environ.get("CABAL_PROJECT", "cabal.project")
    cabal = ["cabal", f"--project-file={project}"]
    build = (HASKELL / (build_dir or "dist-newstyle")).resolve()
    cache = build / "alignment-liquid" if build_dir else CACHE
    if build_dir:
        cabal.append("--builddir=" + str(build))
    environment = os.environ.copy()
    pinned_solver = ROOT / ".tools/z3-4.15.4/bin/z3"
    if pinned_solver.exists():
        environment["PATH"] = str(pinned_solver.parent) + os.pathsep + environment.get("PATH", "")
    solver = "" if typecheck else subprocess.run(["z3", "-version"], env=environment, text=True,
                                                 capture_output=True, check=True).stdout.strip()
    # Cabal setup can relink the proof plugin. Serialize it with the GHC
    # runs that consume its interfaces and record their fingerprints.
    with nullcontext() if dry_run else compiler_lock():
        if not dry_run:
            if not typecheck:
                subprocess.run([sys.executable, str(ROOT / "scripts/check_solver.py")],
                               env=environment, check=True)
            # Cached diagnostics deliberately use the existing Cabal plan and
            # interfaces. They must not rebuild dependencies or publish results.
            if not cached_interfaces:
                subprocess.run(cabal + ["build", "lib:datra-haskell", "-fliquid", "-j1",
                                        "--offline", "--only-configure"], cwd=HASKELL,
                               env=environment, check=True)
        plan, library = library_plan(build)
        if not any(dep.startswith("liquidhaskell-") for dep in library["depends"]):
            raise SystemExit("Configure the library with -fliquid before planning focused checks")
        header = HASKELL / "src/DatraCore/LiquidPlugin.h"
        if not (cached_interfaces or typecheck):
            configuration = verification_configuration(plan, library, project, environment, solver)
        runtime_options = ["-M" + (heap_limit or "24G")]
        if stack_limit:
            runtime_options.append("-K" + stack_limit)
        if heap_growth:
            runtime_options.append("-F" + heap_growth)
        if compact:
            runtime_options.append("-c")
        if ghc_timings:
            runtime_options.append("-s")
        command = cabal + ["exec", "-fliquid", "--", "ghc", "+RTS", *runtime_options, "-RTS"]
        command += GHC_OPTIONS + ["-this-unit-id", library["id"], "-i", "-i" + str(cache)]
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
            with tempfile.TemporaryDirectory(prefix="datra-typecheck-") as directory:
                temporary = Path(directory)
                for name in ordered:
                    target = temporary / (name.replace(".", "/") + ".hs")
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_text(re.sub(r'#include "[^"]*LiquidPlugin.h"', f'#include "{header}"', modules[name][1]))
                rts_end = command.index("-RTS") + 1
                command = command[:rts_end] + [option for option in command[rts_end:]
                           if option not in {"-c", "-O1", "-DDATRA_LIQUID", "-i" + str(cache)}]
                command += ["--make", "-fno-code", "-O0", "-D__GHCIDE__", "-i" + str(temporary),
                            "-odir", str(temporary), "-hidir", str(temporary)]
                command += [str(temporary / (name.replace(".", "/") + ".hs")) for name in targets]
                _, timing = run_compiler(command, env=environment, check=True)
                print(f"GHC typecheck passed in {timing} (no proof certificate)", flush=True)
            return
        if cached_interfaces:
            missing = [name for name in ordered[:-1]
                       if not (cache / (name.replace(".", "/") + ".hi")).is_file()]
            if missing:
                raise SystemExit("Missing diagnostic interfaces: " + ", ".join(missing))
            print("LiquidHaskell diagnostic using existing interfaces, which may be stale. "
                  "No dependency refresh or proof certificates.", flush=True)
            ordered = targets
        fingerprints = {}
        checked = 0
        diagnosed = 0
        estimated_seconds = 0
        unknown_timings = 0
        for name in ordered:
            path, source, imports = modules[name]
            if not cached_interfaces:
                fingerprint = module_fingerprint(configuration, source, imports, modules, fingerprints)
                fingerprints[name] = fingerprint
            target = cache / (name.replace(".", "/") + ".hs")
            # A remembered successful cap is a resource hint, never proof
            # evidence. Keep it separate so failed rechecks discard their
            # certificate without forgetting a known export requirement.
            resources = target.with_suffix(".resources.json")
            resource_hint = read_stamp(resources)
            remembered = resource_hint.get("heap_limit")
            selected_heap = heap_limit or (remembered if remembered in ("24G", "32G", "40G", "48G", "64G") else "24G")
            selected_compact = (resource_hint.get("compact") is True if compact is None else compact)
            remembered_stack = resource_hint.get("stack_limit")
            selected_stack = stack_limit or (remembered_stack if remembered_stack in ("512M", "1G", "2G") else None)
            remembered_growth = resource_hint.get("heap_growth")
            selected_growth = heap_growth or (remembered_growth if remembered_growth in ("1.1", "1.2", "1.5", "2") else None)
            module_command = command.copy()
            module_command[module_command.index("+RTS") + 1] = "-M" + selected_heap
            if selected_stack and not stack_limit:
                module_command.insert(module_command.index("-RTS"), "-K" + selected_stack)
            if selected_growth and not heap_growth:
                module_command.insert(module_command.index("-RTS"), "-F" + selected_growth)
            if selected_compact and "-c" not in module_command[module_command.index("+RTS"):module_command.index("-RTS")]:
                module_command.insert(module_command.index("-RTS"), "-c")
            resource_description = f"heap cap {selected_heap}" + ("; compacting GC" if selected_compact else "")
            if selected_stack:
                resource_description += f"; stack cap {selected_stack}"
            if selected_growth:
                resource_description += f"; heap growth {selected_growth}"
            prepared = re.sub(r'#include "[^"]*LiquidPlugin.h"', f'#include "{header}"', source)
            if diagnostic and name == targets[0]:
                diagnosed += 1
                selection = ", ".join(binders) if binders else "all definitions"
                print(f"{'Would diagnose' if dry_run else 'Diagnosing'} {name}: {selection}", flush=True)
                if not dry_run:
                    # Leave the target interface, resources and proof stamp intact.
                    with tempfile.TemporaryDirectory(prefix="datra-liquid-diagnostic-") as directory:
                        temporary_source = Path(directory) / target.name
                        pragmas = "\n".join('{-@ LIQUID "--check-var=' + binder + '" @-}' for binder in binders or ())
                        temporary_source.write_text((pragmas + "\n" if pragmas else "") + prepared)
                        # Skip code generation and annotation reports that
                        # would be deleted along with the temporary source.
                        _, timing = run_compiler(
                            module_command + ["-fno-code", "-fplugin-opt=LiquidHaskell:--no-annotations",
                                              str(temporary_source)], env=environment, check=True)
                        print(f"Diagnosed {name} in {timing} (not a full-module certificate)", flush=True)
                continue
            stamp = target.with_suffix(".checked.json")
            previous = read_stamp(stamp)
            artifacts = [target.with_suffix(suffix) for suffix in (".hi", ".o")]
            cached = (stamp.exists() and all(artifact.exists() for artifact in artifacts)
                      and previous.get("fingerprint") == fingerprint)
            if cached:
                continue
            if max_checks is not None and checked >= max_checks:
                print(f"Check batch incomplete: {'planned' if dry_run else 'completed'} {checked} "
                      f"full-module checks; next uncached module is {name}. "
                      "Rerun the same selection to continue; existing certificates remain reusable.", flush=True)
                return False
            checked += 1
            if dry_run:
                seconds = previous.get("seconds")
                estimated_seconds += seconds or 0
                unknown_timings += seconds is None
                duration = " (no previous timing)"
                if seconds is not None:
                    cpu = previous.get("cpu_seconds")
                    timing = CompilerTiming(seconds, cpu) if cpu is not None else f"{seconds:.1f}s"
                    duration = f" (previous full check: {timing})"
                print(f"Would check {name}{duration}; {resource_description}", flush=True)
                continue
            # A failed/interrupted check must never retain a successful stamp.
            stamp.unlink(missing_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(prepared)
            print(f"Checking {name} ({path.relative_to(ROOT)}); {resource_description}", flush=True)
            _, timing = run_compiler(module_command + [str(target)], env=environment, check=True)
            write_stamp(stamp, fingerprint=fingerprint, seconds=round(timing.wall, 2),
                        cpu_seconds=round(timing.cpu, 2))
            pending_resources = resources.with_suffix(".tmp")
            pending_resources.write_text(json.dumps({"heap_limit": selected_heap, "compact": selected_compact,
                                                     **({"stack_limit": selected_stack} if selected_stack else {}),
                                                     **({"heap_growth": selected_growth} if selected_growth else {})}) + "\n")
            pending_resources.replace(resources)
            print(f"Checked {name} in {timing}", flush=True)
        print(f"{'Planned' if dry_run else 'Checked'} {checked} modules; "
              f"reused {len(ordered) - checked - diagnosed} of {len(ordered)} dependencies/targets.", flush=True)
        if dry_run and checked:
            print(f"Previous timings for planned checks: {estimated_seconds:.1f}s total; "
                  f"{unknown_timings} without a timing. Estimates exclude configuration and binder diagnostics.", flush=True)
        if diagnosed:
            print("Diagnostic only; run the full module check before public-client checks.", flush=True)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="Module names, including the public interfaces to refresh")
    parser.add_argument("--dry-run", action="store_true", help="List invalidated checks without compiling")
    parser.add_argument("--heap-limit", help="Override the per-module heap cap (default: 24G, or a remembered successful 32G/40G/48G/64G cap)")
    parser.add_argument("--stack-limit", help="Override the compiler stack cap; remember successful 512M/1G/2G export limits per module")
    parser.add_argument("--heap-growth", help="Set GHC's heap growth factor; remember successful 1.1/1.2/1.5/2 factors without raising the heap cap")
    parser.add_argument("--compact", action=argparse.BooleanOptionalAction,
                        help="Override the remembered in-place GC setting for new checks")
    diagnostics = parser.add_mutually_exclusive_group()
    diagnostics.add_argument("--diagnose-module", action="store_true",
                             help="Check all definitions in one temporary source without exporting or certifying the target")
    diagnostics.add_argument("--binder", action="append", help="Diagnose one top-level definition with a type signature (repeatable); never certify the target module")
    parser.add_argument("--cached-interfaces", action="store_true",
                        help="With --binder or --diagnose-module, skip Cabal setup and use existing, possibly stale interfaces")
    parser.add_argument("--typecheck", action="store_true", help="Quick GHC-only source-closure check in a temporary directory; never certify proofs")
    parser.add_argument("--ghc-timings", action="store_true", help="Report compiler phases and garbage-collection costs to locate proof/export bottlenecks")
    parser.add_argument("--build-dir", help="Use a separate Cabal build and proof cache for this toolchain")
    parser.add_argument("--max-checks", type=int,
                        help="Finish at most this many uncached modules, then release the compiler; exit 2 if the selection remains incomplete")
    arguments = parser.parse_args()
    complete = check(arguments.modules, arguments.dry_run, arguments.heap_limit, arguments.binder, arguments.typecheck,
                     arguments.ghc_timings, arguments.build_dir, arguments.compact, arguments.max_checks,
                     arguments.stack_limit, arguments.heap_growth, arguments.cached_interfaces, arguments.diagnose_module)
    if complete is False:
        raise SystemExit(2)
