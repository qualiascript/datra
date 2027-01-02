"""Record individual Tasty counts from Cabal's serial, direct test output."""
import json
import os
from pathlib import Path
import re
import sys


def summarize(log, cabal):
    expected = set(re.findall(r'^test-suite[ \t]+(\S+)', cabal, re.MULTILINE))
    suites = {}
    active = None
    for line in log.splitlines():
        start = re.fullmatch(r'Test suite (\S+): RUNNING\.\.\.', line)
        if start:
            active = start[1]
            counts = None
            continue
        if active not in expected:
            continue
        summary = re.fullmatch(r'(?:All (\d+) tests? passed|(\d+) out of (\d+) tests? failed)(?: \(.*\))?', line)
        if summary:
            total = int(summary[1] or summary[3])
            failed = int(summary[2] or 0)
            counts = (total - failed, total) if failed <= total else None
        if line in (f'Test suite {active}: PASS', f'Test suite {active}: FAIL'):
            if counts:
                suites[active] = dict(passed=counts[0], total=counts[1])
            active = None

    passed = sum(s['passed'] for s in suites.values())
    total = sum(s['total'] for s in suites.values())
    missing = sorted(expected - suites.keys())
    return dict(passed=passed, total=total, percentage=round(100 * passed / total, 4) if total else None,
                complete=bool(total and not missing), suites=suites, missing=missing)


def main():
    log = Path(sys.argv[1])
    result = summarize(log.read_text(errors='replace') if log.exists() else '',
                       Path('datra-haskell.cabal').read_text())
    result.update(commit=os.environ['GITHUB_SHA'], run_id=int(os.environ['GITHUB_RUN_ID']),
                  attempt=int(os.environ['GITHUB_RUN_ATTEMPT']), event=os.environ['GITHUB_EVENT_NAME'])
    log.with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    passed, total, pct = result['passed'], result['total'], result['percentage']
    status = 'complete' if result['complete'] else 'partial' if total else 'unavailable'
    label = f'{pct:.2f}% ({passed} of {total})' if total else 'No completed test suites'
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as summary:
        print(f'### Haskell tests passing · {status}\n\n{label}', file=summary)
        if result['missing']:
            print('\nMissing suite results: ' + ', '.join(result['missing']), file=summary)
    with open(os.environ['GITHUB_OUTPUT'], 'a') as output:
        print(f'counts={passed},{total},{pct if total else ""},{status}', file=output)


if __name__ == '__main__':
    main()
