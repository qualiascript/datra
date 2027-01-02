#!/usr/bin/env python3
"""Prepare the pinned proof-checker patches and an isolated proof build.

Use cached Hackage archives when available. Downloads are verified before
extraction; the checked-in Cabal revision and patch are part of the recipe.
Generated sources stay in .tools, separate from the runtime Cabal project.
"""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
RECIPE = ROOT / "scripts/liquid-toolchain"
TARGET = ROOT / ".tools/liquid-toolchain"


def compiler_paths():
    compiler = ROOT / ".tools/.ghcup/ghc/9.14.1/bin/ghc"
    if not compiler.is_file():
        compiler = Path(shutil.which("ghc") or "ghc")
    version = subprocess.check_output([str(compiler), "--numeric-version"], text=True).strip()
    assert version == "9.14.1"
    return compiler, compiler.with_name("ghc-pkg")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prepared_sources_match(stamp, recipe):
    """Verify generated sources before reusing or upgrading the recipe."""
    if not stamp.exists():
        return False
    previous = json.loads(stamp.read_text())
    for relative, expected in previous["files"].items():
        assert digest((stamp.parent / relative).read_bytes()) == expected
    return previous["recipe"] == recipe


def prepare():
    compiler, package_manager = compiler_paths()
    pins = json.loads((RECIPE / "pins.json").read_text())
    recipe = digest(b"".join(path.name.encode() + path.read_bytes()
                             for path in sorted(RECIPE.iterdir()) if path.is_file()))
    TARGET.mkdir(parents=True, exist_ok=True)
    stamp = TARGET / "prepared.json"
    if not prepared_sources_match(stamp, recipe):
        # The old sources were verified above. An interrupted extraction must
        # not leave their old integrity stamp attached to a partially upgraded
        # tree; the next invocation can repeat the pinned extraction safely.
        stamp.unlink(missing_ok=True)
        cabal = json.loads(subprocess.check_output(
            ["cabal", "path", "--output-format=json"], text=True))
        cache = Path(cabal["remote-repo-cache"]) / "hackage.haskell.org"
        files = []
        for name, pin in pins["packages"].items():
            package = name + "-" + pin["pkg-version"]
            archive = cache / name / pin["pkg-version"] / (package + ".tar.gz")
            if not archive.exists():
                downloads = TARGET / "downloads"
                downloads.mkdir(exist_ok=True)
                archive = downloads / (package + ".tar.gz")
                urllib.request.urlretrieve(
                    "https://hackage.haskell.org/package/" + package + "/" + archive.name,
                    archive)
            assert digest(archive.read_bytes()) == pin["pkg-src-sha256"]
            with tarfile.open(archive) as source:
                files.extend(member.name for member in source.getmembers() if member.isfile())
                source.extractall(TARGET, filter="data")
            metadata = RECIPE / (name + ".cabal")
            if metadata.exists():
                revision = metadata.read_bytes()
                assert digest(revision) == pin["pkg-cabal-sha256"]
                # Verify the revision byte-for-byte, then normalize CRLF for patch(1).
                (TARGET / package / metadata.name).write_bytes(revision.replace(b"\r\n", b"\n"))
            else:
                assert digest((TARGET / package / (name + ".cabal")).read_bytes()) == pin["pkg-cabal-sha256"]
        boot = TARGET / ("liquidhaskell-boot-" + pins["packages"]["liquidhaskell-boot"]["pkg-version"])
        for patch in sorted(RECIPE.glob("*.patch")):
            subprocess.run(["patch", "--batch", "-p1", "-i", str(patch)],
                           cwd=boot, check=True)
        stamp.write_text(json.dumps({"recipe": recipe, "files": {
            relative: digest((TARGET / relative).read_bytes()) for relative in sorted(files)
        }}, indent=2) + "\n")

    packages = [str(ROOT / "datra-haskell")]
    packages.extend(name + "-" + pin["pkg-version"] for name, pin in pins["packages"].items())
    constraints = ",\n  ".join(name + " == " + version for name, version in pins["constraints"].items())
    project = "packages: " + " ".join(packages) + "\n"
    project += "with-compiler: " + str(compiler) + "\n"
    project += "with-hc-pkg: " + str(package_manager) + "\n"
    project += "jobs: 1\noptimization: 1\ntests: False\nbenchmarks: False\nconstraints:\n  " + constraints + "\n"
    for name in pins["packages"]:
        project += "\npackage " + name + "\n  ghc-options: +RTS -M12G -RTS\n"
    path = TARGET / "cabal.project"
    if not path.exists() or path.read_text() != project:
        path.write_text(project)
    print("Prepared LiquidHaskell toolchain:", path)


if __name__ == "__main__":
    prepare()
