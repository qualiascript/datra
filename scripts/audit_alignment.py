#!/usr/bin/env python3
"""Trace Haskell declaration references, their proof contracts and affected modules.

This is a source audit. Names may be overloaded or shadowed. The focused proof
driver remains the authority for dependency fingerprints and proof status.
"""

import argparse
from collections import Counter, defaultdict, deque
import json
import re

from check_alignment import CORE, MANIFEST, ROOT, declarations
from check_liquid_modules import HASKELL, source_modules

PLAN = HASKELL / "temp-docs/LEAN_LIQUIDHASKELL_ALIGNMENT_PLAN.md"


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


def contracts(source, names):
    """Follow local refinement aliases so a law bundle exposes its equations."""
    specs = list(re.finditer(
        r"\{-@\s*(?:(?:type|predicate)\s+([\w']+)|([\w']+)\s*::).*?@-\}", source, re.S))
    aliases = {spec[1]: spec[0] for spec in specs if spec[1]}
    pending = deque(spec[0] for spec in specs if (spec[1] or spec[2]) in names)
    emitted = set()
    while pending:
        spec = pending.popleft()
        if spec in emitted:
            continue
        emitted.add(spec)
        yield spec
        for token in re.findall(r"[\w']+", spec):
            if token in aliases and aliases[token] not in emitted:
                pending.append(aliases[token])


def remaining_rows(entries, plan):
    """Compare the audit table with unfinished declarations without running a compiler."""
    unfinished = {entry["module"]: ROOT / entry["haskell_file"] for entry in entries
                  if entry["coverage"] != "aligned"}
    section = plan.partition("\n## Remaining module audit\n")[2].split("\n## ", 1)[0]
    rows = re.findall(r"^\| \[([\w.]+)\]\(([^)]+)\) \| ([PCR](?: \+ M)?) \|", section, re.M)
    actual = Counter(name for name, _, _ in rows)
    problems = []
    for name in sorted(unfinished.keys() - actual.keys()):
        problems.append(f"missing row: {name}")
    for name, count in actual.items():
        if name not in unfinished:
            problems.append(f"unexpected row: {name}")
        if count > 1:
            problems.append(f"duplicate row: {name}")
    for name, link, _ in rows:
        if name in unfinished and (PLAN.parent / link).resolve() != unfinished[name].resolve():
            problems.append(f"source link differs: {name}")
    return unfinished.keys(), Counter(kind for _, _, kind in rows), problems


def coverage_by_area(entries):
    """Count each module once in the source directory that owns its implementation."""
    areas = defaultdict(Counter)
    for entry in entries:
        parts = (ROOT / entry["haskell_file"]).relative_to(CORE).parts
        if parts[:2] == ("Atlases", "Derived"):
            area = parts[2]
        elif parts[0] == "Atlases":
            area = "/".join(parts[:2])
        else:
            area = parts[0]
        areas[area][entry["coverage"]] += 1
    return areas


def remaining_for_module(modules, unfinished, root):
    """Separate open work inside a module family from clients of that family."""
    selected = {name for name in modules if name == root or name.startswith(root + ".")}
    if not selected:
        return None
    return sorted(selected & unfinished), dependents(modules, selected) & unfinished


def report_remaining(entries, roots):
    unfinished, categories, problems = remaining_rows(entries, PLAN.read_text())
    coverage = Counter(entry["coverage"] for entry in entries)
    print(f"{len(entries)} modules, {len(unfinished)} unfinished, " +
          ", ".join(f"{count} {kind}" for kind, count in sorted(coverage.items())))
    print("Plan rows: " + ", ".join(f"{count} {kind}" for kind, count in sorted(categories.items())))
    if not roots:
        for area, counts in sorted(coverage_by_area(entries).items()):
            total = sum(counts.values())
            aligned = counts["aligned"]
            print(f"  {area}: {aligned}/{total} aligned ({aligned / total:.1%}), "
                  f"{total - aligned} open ({counts['partial']} partial, {counts['pending']} pending)")
    else:
        modules = source_modules()
        for root in roots:
            result = remaining_for_module(modules, unfinished, root)
            if result is None:
                problems.append(f"unknown module: {root}")
                continue
            remaining, affected = result
            print(f"{root}: {len(affected)} other unfinished dependents")
            print(f"  Open in {root}: {len(remaining)}" +
                  (" (" + ", ".join(remaining) + ")" if remaining else ""))
    for problem in problems:
        print(problem)
    return int(bool(problems))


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
    parser.add_argument("--remaining", action="store_true",
                        help="compare plan rows and source links with unfinished modules, "
                             "grouped by area or listed within each --module with downstream counts")
    parser.add_argument("--refresh-inventory", nargs="+", metavar="MODULE",
                        help="refresh declaration lists for the named unfinished modules")
    parser.add_argument("--contracts", action="store_true",
                        help="print LiquidHaskell contracts and referenced local aliases and predicates")
    parser.add_argument("--affected", action="store_true", help="list downstream inventoried modules")
    parser.add_argument("--module", action="append", help="restrict references to this module or prefix")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    if args.remaining:
        if args.names or args.refresh_inventory or args.contracts or args.affected:
            parser.error("use --remaining alone or with --module")
        raise SystemExit(report_remaining(manifest["modules"], args.module))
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
            for spec in contracts(source, args.names):
                print(spec)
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
