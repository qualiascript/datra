#!/usr/bin/env python3
"""Trace Haskell declaration references, their proof contracts and affected modules.

This is a source audit. Names may be overloaded or shadowed. The focused proof
driver remains the authority for dependency fingerprints and proof status.
"""

import argparse
from collections import Counter, defaultdict, deque
from enum import IntEnum
import json
import re
from typing import NamedTuple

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


class Effort(IntEnum):
    SMALL = 1
    MEDIUM = 2
    LARGE = 3


class Requirement(NamedTuple):
    kind: str
    effort: Effort
    description: str

    @property
    def label(self):
        work = {"P": "Proof or observation", "C": "Construction or contract", "R": "Representation"}
        kind, _, model = self.kind.partition(" + ")
        return work[kind] + (" and model" if model else "")


def remaining_rows(entries, plan):
    """Compare the audit table with unfinished declarations without running a compiler."""
    unfinished = {entry["module"]: ROOT / entry["haskell_file"] for entry in entries
                  if entry["coverage"] != "aligned"}
    section = plan.partition("\n## Remaining module audit\n")[2].split("\n## ", 1)[0]
    rows = re.findall(r"^\| \[([\w.]+)\]\(([^)]+)\) \| ([PCR](?: \+ M)?) \| (\w+) \| (\S.*?) \|[ \t]*$",
                      section, re.M)
    actual = Counter(name for name, *_ in rows)
    problems = []
    for name in sorted(unfinished.keys() - actual.keys()):
        problems.append(f"missing row: {name}")
    for name, count in actual.items():
        if name not in unfinished:
            problems.append(f"unexpected row: {name}")
        if count > 1:
            problems.append(f"duplicate row: {name}")
    requirements = {}
    pending = {entry["module"] for entry in entries if entry["coverage"] == "pending"}
    previous = Effort.SMALL
    for name, link, kind, estimate, description in rows:
        try:
            effort = Effort[estimate.upper()]
        except KeyError:
            problems.append(f"unknown effort for {name}: {estimate}")
            continue
        if effort < previous:
            problems.append(f"effort out of order: {name}")
        previous = effort
        if name in unfinished and (PLAN.parent / link).resolve() != unfinished[name].resolve():
            problems.append(f"source link differs: {name}")
        if name in unfinished and kind.endswith(" + M") != (name in pending):
            problems.append(f"model requirement differs: {name}")
        requirements[name] = Requirement(kind, effort, description)
    return unfinished.keys(), requirements, problems


def source_area(entry):
    parts = (ROOT / entry["haskell_file"]).relative_to(CORE).parts
    if parts[:2] == ("Atlases", "Derived"):
        return parts[2]
    if parts[0] == "Atlases":
        return "/".join(parts[:2])
    return parts[0]


def coverage_groups(entries, key):
    groups = defaultdict(Counter)
    for entry in entries:
        groups[key(entry)][entry["coverage"]] += 1
    return groups


def coverage_by_area(entries):
    """Coverage is a lookup by area. Priority comes from the plan's module rows."""
    return dict(sorted(coverage_groups(entries, source_area).items()))


def coverage_table(label, groups):
    yield f"| {label} | Aligned | Partial | Pending |"
    yield "| --- | ---: | ---: | ---: |"
    for name, counts in groups.items():
        yield f"| {name} | {counts['aligned']}/{counts.total()} | {counts['partial']} | {counts['pending']} |"


def remaining_markdown(entries, requirements):
    """Link each open module to its source and show the plan's closure condition."""
    open_modules = {entry["module"]: entry for entry in entries if entry["coverage"] != "aligned"}
    count = len(open_modules)
    yield "# Lean and LiquidHaskell alignment by module"
    yield ""
    yield (f"**{len(entries) - count} of {len(entries)} modules aligned.** "
           f"**{count} open.** Individual proof obligations vary in size.")
    yield ""
    yield ("Partial modules have a model with outstanding proof, contract or representation work. "
           "Pending modules also need an executable model.")
    yield ""
    yield f"[Alignment plan]({PLAN}) · [Module inventory]({MANIFEST})"
    yield ""
    if open_modules:
        yield "## Open modules in implementation order"
        yield ""
        yield "Effort includes missing prerequisites. Ties follow the alignment plan."
        yield ""
        yield "| Module | Area | Effort | Status | Work | Remaining requirement |"
        yield "| --- | --- | --- | --- | --- | --- |"
        for name, work in requirements.items():
            if name not in open_modules:
                continue
            entry = open_modules[name]
            yield (f"| [{name}]({ROOT / entry['haskell_file']}) | {source_area(entry)} "
                   f"| {work.effort.name.title()} | {entry['coverage'].capitalize()} "
                   f"| {work.label} | {work.description} |")
        yield ""
    yield "## Coverage by area"
    yield ""
    yield from coverage_table("Area", coverage_by_area(entries))
    families = coverage_groups(entries, lambda entry: entry["module"].partition(".")[0])
    open_families = {name: counts for name, counts in sorted(families.items())
                     if counts.total() > 1 and counts["aligned"] < counts.total()}
    if open_families:
        yield ""
        yield "## Open families with multiple modules"
        yield ""
        yield "These counts group the same modules by the first part of their Haskell name."
        yield ""
        yield from coverage_table("Family", open_families)


def module_family(modules, root):
    return {name for name in modules if name == root or name.startswith(root + ".")}


def select_families(entries, roots):
    names = {entry["module"] for entry in entries}
    selected = set()
    for root in roots:
        family = module_family(names, root)
        if not family:
            raise SystemExit(f"unknown module: {root}")
        selected.update(family)
    return [entry for entry in entries if entry["module"] in selected]


SHARED_AXIOM_CHECK = """import Lean

open Lean Elab Command in
elab "#audit_axioms " ids:ident+ : command => do
  let names ← ids.mapM fun id => liftCoreM <| realizeGlobalConstWithInfos id
  let roots := names.flatMap List.toArray
  let (_, result) := ((roots.forM CollectAxioms.collect).run (← getEnv)).run {}
  logInfo m!"Axioms used across {roots.size} declarations {result.axioms.qsort Name.lt |>.toList}"
"""


def lean_checks(manifest, roots, *, shared=False):
    """Resolve each name once. A focused selection replaces the plan's audit list."""
    audit = set()
    if roots is None:
        selection = manifest["axiom_audit"]
        roots = selection["modules"]
        audit.update(selection["declarations"])
    chosen = {entry["haskell_file"] for entry in select_families(manifest["modules"], roots)}
    names = set()
    for theorem in manifest["theorems"]:
        name = theorem["lean_namespace"] + "." + theorem["lean_declaration"]
        names.add(name)
        if theorem["haskell_file"] in chosen:
            audit.add(name)
    yield "import datra"
    if shared and audit:
        yield SHARED_AXIOM_CHECK
        yield "#audit_axioms"
        yield from ("  " + name for name in sorted(audit))
        yield from ("#check " + name for name in sorted(names - audit))
    else:
        for name in sorted(names | audit):
            yield ("#print axioms " if name in audit else "#check ") + name


def remaining_for_module(modules, unfinished, root):
    """Separate open work inside a module family from clients of that family."""
    selected = module_family(modules, root)
    if not selected:
        return None
    return [name for name in unfinished if name in selected], dependents(modules, selected) & set(unfinished)


def report_remaining(entries, roots, markdown=False):
    unfinished, requirements, problems = remaining_rows(entries, PLAN.read_text())
    if problems:
        print(*problems, sep="\n")
        return 1
    if markdown:
        if roots:
            entries = select_families(entries, roots)
        print("\n".join(remaining_markdown(entries, requirements)))
        return 0
    categories = Counter(work.kind for work in requirements.values())
    coverage = Counter(entry["coverage"] for entry in entries)
    print(f"{len(entries)} modules, {len(unfinished)} unfinished, " +
          ", ".join(f"{count} {kind}" for kind, count in sorted(coverage.items())))
    print("Plan rows: " + ", ".join(f"{count} {kind}" for kind, count in sorted(categories.items())))
    if not roots:
        if requirements:
            estimates = Counter(row.effort for row in requirements.values())
            print("Estimated effort: " + ", ".join(f"{estimates[e]} {e.name.lower()}" for e in Effort))
            print("Next by effort: " + ", ".join(
                f"{name} ({row.effort.name.lower()})" for name, row in list(requirements.items())[:3]))
        for area, counts in coverage_by_area(entries).items():
            total = sum(counts.values())
            aligned = counts["aligned"]
            print(f"  {area}: {aligned}/{total} aligned ({aligned / total:.1%}), "
                  f"{total - aligned} open ({counts['partial']} partial, {counts['pending']} pending)")
    else:
        modules = source_modules()
        for root in roots:
            result = remaining_for_module(modules, requirements, root)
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
    report = parser.add_mutually_exclusive_group()
    report.add_argument("--remaining", nargs="?", const="summary", choices=("summary", "markdown"),
                        help="compare plan rows and source links with unfinished modules, "
                             "or use markdown for the effort-ordered module list and coverage totals")
    report.add_argument("--lean", nargs="?", const="selected", choices=("selected", "shared", "individual"),
                        help="resolve all names and audit the selected --module families. "
                             "Shared and individual modes use the plan's audit when no --module is given")
    parser.add_argument("--refresh-inventory", nargs="+", metavar="MODULE",
                        help="refresh declaration lists for the named unfinished modules")
    parser.add_argument("--contracts", action="store_true",
                        help="print LiquidHaskell contracts and referenced local aliases and predicates")
    parser.add_argument("--affected", action="store_true", help="list downstream inventoried modules")
    parser.add_argument("--module", action="append", help="restrict references to this module or prefix")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    if args.remaining or args.lean:
        if args.names or args.refresh_inventory or args.contracts or args.affected:
            parser.error("use --remaining or --lean alone or with --module")
        if args.lean:
            roots = (args.module or []) if args.lean == "selected" else args.module
            print("\n".join(lean_checks(manifest, roots, shared=args.lean == "shared")))
            return
        raise SystemExit(report_remaining(manifest["modules"], args.module, args.remaining == "markdown"))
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
