#!/usr/bin/env python3
"""Check the correspondence manifest and reject unchecked core declarations."""
import argparse
import json
import re
from pathlib import Path

from lean_sources import lean_code, project_sources

ROOT = Path(__file__).resolve().parents[1]
CORE = ROOT / "datra-haskell/src/DatraCore"
MANIFEST = ROOT / "datra-lean/lean-correspondence.json"


def record_identifier(identifier, seen, errors):
    if identifier in seen:
        errors.append(f"Duplicate theorem identifier: {identifier}")
    seen.add(identifier)


def source_markers(text, seen, errors):
    """Count each side independently before discarding repeated markers."""
    identifiers = re.findall(r"ALIGN: ([\w-]+)\.", text)
    for identifier in identifiers:
        record_identifier(identifier, seen, errors)
    return set(identifiers)


def trust_directives(source):
    """Include trusted methods nested inside refined class/instance blocks."""
    return [(match[1], match[2])
            for annotation in re.finditer(r"\{-@(.*?)@-\}", source, re.S)
            for match in re.finditer(r"\b(assume|ignore)\s+([^\s:]+)", annotation[1])]


def private_liquid_imports(text):
    """Allow only an interface's own implementation to import its proof module."""
    declaration = re.search(r"^\s*module\s+([\w.]+)", text, re.M)
    module = declaration[1] if declaration else "Main"
    imports = re.findall(
        r'^\s*import\s+(?:\{-#\s*SOURCE\s*#-\}\s*)?(?:safe\s+)?'
        r'(?:qualified\s+)?(?:"[^"\n]+"\s+)?([A-Z][\w.]*)', text, re.M)
    return [imported for imported in imports
            if imported.endswith(".LiquidInternal")
            and module not in {imported.removesuffix(".LiquidInternal"),
                               imported.removesuffix(".LiquidInternal") + ".Internal"}]


def private_component_imports(text):
    """Private implementation modules stay within their owning component."""
    declaration = re.search(r"^\s*module\s+([\w.]+)", text, re.M)
    component = declaration[1].split(".")[0] if declaration else "Main"
    imports = re.findall(
        r'^\s*import\s+(?:\{-#\s*SOURCE\s*#-\}\s*)?(?:safe\s+)?'
        r'(?:qualified\s+)?(?:"[^"\n]+"\s+)?([A-Z][\w.]*)', text, re.M)
    return [imported for imported in imports
            if imported.endswith(".Internal") and imported.split(".")[0] != component]


def lean_declarations(source):
    """Index the names accepted by the correspondence check's word boundary.

    A qualified declaration also matches its prefixes at word boundaries,
    just as the original per-name regex did. Comments are handled separately
    by the trust audit; this index preserves declaration lookup semantics.
    """
    names = set()
    for declaration in re.finditer(r"\b(?:theorem|def)\s+(\S+)", source):
        token = declaration[1]
        names.update(token[:boundary.start()] for boundary in re.finditer(r"\b", token)
                     if boundary.start())
    return names


def declarations(text):
    """Extract the same declaration inventory for auditing and verification."""
    reflected = re.findall(r"\{-@\s*(?:reflect|inline)\s+([\w.]+)", text)
    opaque_reflected = re.findall(r"\{-@\s*opaque-reflect\s+([\w.]+)", text)
    types = re.findall(r"^(?:data|newtype|class)\s+(\w+)", text, re.M)
    aliases = re.findall(r"^type\s+(?!role\b|family\b|instance\b)(\w+)", text, re.M)
    measures = re.findall(r"\{-@\s*measure\s+([\w.]+)", text)
    predicates = re.findall(r"\{-@\s*predicate\s+(\w+)", text)
    refinement_aliases = re.findall(r"\{-@\s*type\s+(\w+)", text)
    embeddings = re.findall(r"\{-@\s*embed\s+([^\n]*?)\s*@-\}", text)
    variances = [" ".join(value.split()) for value in
                 re.findall(r"\{-@\s*data\s+variance\s+(.+?)\s*@-\}", text, re.S)]
    # Infix declarations use parenthesized names, including in Liquid signatures.
    refinements = re.findall(
        r"\{-@\s*(?:assume\s+)?([a-z]\w*|\([!#$%&*+./:<=>?@\\^|~-]+\))\s*::", text)
    refined_instances = [" ".join(value.split()) for value in
                         re.findall(r"\{-@\s*instance\s+(.*?)\s+where\b", text, re.S)]
    return {
        "reflected": reflected,
        "opaque_reflected": opaque_reflected,
        "types": types,
        "aliases": aliases,
        "measures": measures,
        "predicates": predicates,
        "refinement_aliases": refinement_aliases,
        "embeddings": embeddings,
        "variances": variances,
        "refined_instances": refined_instances,
        "refinements": refinements,
    }


def check(require_complete=False):
    errors = []
    manifest = json.loads(MANIFEST.read_text())
    sources = project_sources()
    lean = "\n".join(path.read_text() for path in sources)
    lean_names = lean_declarations(lean)
    lean_markers = source_markers(lean, set(), errors)
    source_texts = {}

    def source_text(path):
        if path not in source_texts:
            source_texts[path] = path.read_text()
        return source_texts[path]

    private_imports = []
    haskell_sources = (source for directory in ("src", "test", "app")
                       for source in (ROOT / "datra-haskell" / directory).rglob("*.hs"))
    for source in haskell_sources:
        text = source_text(source)
        for imported in private_liquid_imports(text):
            owner = imported.removesuffix(".LiquidInternal")
            errors.append(f"{source.relative_to(ROOT)}: import {owner}'s exposed interface "
                          f"instead of {imported}")
        for imported in private_component_imports(text):
            private_imports.append(f"{source.relative_to(ROOT)}: import an exposed interface "
                                   f"instead of {imported}")
    errors.extend(private_imports)
    unreachable = set((ROOT / "datra-lean").rglob("*.lean")) - set(sources)
    if unreachable:
        errors.append("Lean modules missing from datra.lean imports: " + ", ".join(
            str(path.relative_to(ROOT)) for path in sorted(unreachable)))
    if re.search(r"\b(?:sorry|admit|axiom)\b", lean_code(lean)):
        errors.append("Lean contains an unchecked proof or axiom")
    seen = set()
    for theorem in manifest["theorems"]:
        identifier = theorem["id"]
        record_identifier(identifier, seen, errors)
        if not theorem.get("lean_namespace"):
            errors.append(f"Missing Lean namespace for {identifier}")
        marker = f"ALIGN: {identifier}."
        source = ROOT / theorem["haskell_file"]
        text = source_text(source)
        if marker not in text:
            errors.append(f"Missing {marker} in {source.relative_to(ROOT)}")
        if not re.search(r"^" + re.escape(theorem["haskell_declaration"]) + r"\s*::",
                         text, re.M):
            errors.append(f"Missing Haskell declaration: {theorem['haskell_declaration']}")
        if identifier not in lean_markers:
            errors.append(f"Missing {marker} in project Lean sources")
        if theorem["lean_declaration"] not in lean_names:
            errors.append(f"Missing Lean declaration: {theorem['lean_declaration']}")
    unregistered = lean_markers - seen
    if unregistered:
        errors.append("Unregistered Lean correspondences: " + ", ".join(sorted(unregistered)))
    if require_complete:
        unfinished = [entry["module"] for entry in manifest["modules"]
                      if entry["coverage"] != "aligned"]
        if unfinished:
            errors.append("Unfinished representation bridges: " + ", ".join(unfinished))
    expected_modules = {entry["haskell_file"]: entry for entry in manifest["modules"]}
    haskell_markers = set()
    escapes = []
    for source in sorted(CORE.rglob("*.hs")):
        text = source_text(source)
        unregistered = source_markers(text, haskell_markers, errors) - seen
        if unregistered:
            errors.append(f"{source.relative_to(ROOT)}: unregistered correspondences: "
                          + ", ".join(sorted(unregistered)))
        actual = declarations(text)
        path = str(source.relative_to(ROOT))
        # Function-only modules can still have inventoried assembly obligations.
        if path in expected_modules or any(actual.values()):
            expected = expected_modules.pop(path, None)
            if expected is None or any(expected.get(name, []) != entries
                                       for name, entries in actual.items()):
                errors.append(f"Correspondence inventory drift: {path}")
        for directive, declaration in trust_directives(text):
            escapes.append({"file": path, "directive": directive, "declaration": declaration})
        if re.search(r"\bunsafeCoerce\b", text):
            errors.append(f"{path}: unsafeCoerce is forbidden")
        if re.search(r"\{-@\s*fail\s", text):
            errors.append(f"{path}: expected-failure checks belong outside the library")
    if expected_modules:
        errors.append(f"Missing inventoried modules: {list(expected_modules)}")
    expected_escapes = []
    if manifest["trust_boundary"]:
        errors.append("The trust boundary must remain empty")
    key = lambda entry: (entry["file"], entry["directive"], entry["declaration"])
    if sorted(escapes, key=key) != sorted(expected_escapes, key=key):
        errors.append("Trust boundary differs from the required inventory: " + json.dumps(escapes))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Alignment: {len(seen)} correspondences; {len(escapes)} inventoried trust directives")
    if private_imports:
        print(f"Remaining private implementation imports: {len(private_imports)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-complete", action="store_true")
    check(parser.parse_args().require_complete)
