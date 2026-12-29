#!/usr/bin/env python3
"""Trace Haskell declaration references, their proof contracts and affected modules.

This is a source audit. Names may be overloaded or shadowed. The focused proof
driver remains the authority for dependency fingerprints and proof status.
"""

import argparse
from collections import defaultdict
import json
import re

from check_alignment import MANIFEST, ROOT, declarations
from check_liquid_modules import HASKELL, source_modules


def exposed_modules():
    cabal = (HASKELL / "datra-haskell.cabal").read_text()
    library = cabal.split("\nlibrary\n", 1)[1].split("\nlibrary ", 1)[0]
    exposed = library.split("exposed-modules:", 1)[1].split("other-modules:", 1)[0]
    return set(re.findall(r"^\s+([A-Z][\w.]*)\s*$", exposed, re.M))


def dependents(modules, roots):
    reverse = defaultdict(set)
    for module, (_, _, imports) in modules.items():
        for dependency in imports:
            reverse[dependency].add(module)
    affected = set(roots)
    work = list(roots)
    while work:
        for client in reverse[work.pop()] - affected:
            affected.add(client)
            work.append(client)
    return affected - set(roots)


def references(source, names):
    """Report source lines including qualified uses, excluding ordinary comments."""
    token = re.compile(r"(?<![\w'])(" + "|".join(map(re.escape, names)) + r")(?![\w'])")
    section = "header"
    for number, line in enumerate(source.splitlines(), 1):
        code = line.partition("--")[0].strip()
        if code.startswith("module "):
            section = "exports"
        elif code.startswith("import "):
            section = "imports"
        elif code and not code.startswith(("(", ",", ")", "{-")):
            if section == "imports" and not line[0].isspace():
                section = "body"
        if token.search(code):
            yield number, section, code


def refresh_inventory(manifest, selected):
    """Update only declaration lists. Coverage and theorem claims need review."""
    entries = {entry["module"]: entry for entry in manifest["modules"]}
    for name in selected:
        if name not in entries:
            raise SystemExit(f"Unknown inventoried module: {name}")
        entry = entries[name]
        actual = declarations((ROOT / entry["haskell_file"]).read_text())
        changes = {field: values for field, values in actual.items()
                   if entry.get(field, []) != values}
        if changes and entry["coverage"] == "aligned":
            raise SystemExit(f"Review aligned module {name} before changing its inventory")
        if changes:
            print(f"{name}: {', '.join(changes)}")
            entry.update(changes)
    MANIFEST.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="Haskell identifiers, including constructors")
    parser.add_argument("--refresh-inventory", nargs="+", metavar="MODULE",
                        help="refresh declaration lists for the named unfinished modules")
    parser.add_argument("--contracts", action="store_true", help="print full LiquidHaskell contracts")
    parser.add_argument("--affected", action="store_true", help="list downstream inventoried modules")
    parser.add_argument("--module", action="append", help="restrict references to this module or prefix")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    if args.refresh_inventory:
        if args.names or args.module or args.contracts or args.affected:
            parser.error("use --refresh-inventory separately from reference searches")
        refresh_inventory(manifest, args.refresh_inventory)
        return
    if not args.names:
        parser.error("supply identifiers or --refresh-inventory")
    modules = source_modules()
    exposed = exposed_modules()
    inventory = {entry["module"]: entry["coverage"] for entry in manifest["modules"]}
    definitions = set()
    for module, (path, source, _) in modules.items():
        if args.module and not any(module == name or module.startswith(name + ".") for name in args.module):
            continue
        hits = list(references(source, args.names))
        if not hits:
            continue
        visibility = "exposed" if module in exposed else "private"
        print(f"{module} ({visibility}, {inventory.get(module, 'outside inventory')})")
        for line, section, code in hits:
            print(f"  {path.relative_to(ROOT)}:{line}  {section}  {code}")
        for name in args.names:
            if re.search(r"^(?:(?:data|newtype|type|class)\s+)?" + re.escape(name)
                         + r"(?:\s*::|\s+[^\n]*=|\s+[^\n]*where)", source, re.M):
                definitions.add(module)
            if args.contracts:
                for spec in re.finditer(r"\{-@\s*" + re.escape(name) + r"\s*::.*?@-\}", source, re.S):
                    print(spec[0])
    for theorem in manifest["theorems"]:
        if theorem["haskell_declaration"] in args.names:
            print(f"{theorem['id']}  {theorem['lean_namespace']}.{theorem['lean_declaration']}")
    affected = dependents(modules, definitions) & inventory.keys()
    print(f"{len(affected)} downstream inventoried modules from {', '.join(sorted(definitions)) or 'no definitions'}")
    if args.affected:
        for module in sorted(affected):
            print(f"  {module} ({inventory[module]})")


if __name__ == "__main__":
    main()
