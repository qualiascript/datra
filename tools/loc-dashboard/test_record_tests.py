"""Exercise the CI recorder without a GitHub runner or Haskell toolchain."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from record_tests import summarize


CABAL = 'test-suite first\ntest-suite second\n'
LOG = """Test suite first: RUNNING...
  property: OK
All 2 tests passed (0.01s)
Test suite first: PASS
1 of 1 test suites (1 of 1 test cases) passed.
Test suite second: RUNNING...
  property: FAIL
3 out of 8 tests failed (1.37s)
Test suite second: FAIL
0 of 1 test suites (0 of 1 test cases) passed.
"""


class RecorderTests(unittest.TestCase):
    def test_counts_individual_tests_including_failed_suites(self):
        result = summarize(LOG, CABAL)
        self.assertTrue(result['complete'])
        self.assertEqual(result['suites']['second'], {'passed': 5, 'total': 8})
        self.assertEqual(result['percentage'], 70)

    def test_interrupted_suite_is_partial_even_if_it_printed_a_summary(self):
        result = summarize(LOG.split('Test suite second: FAIL')[0], CABAL)
        self.assertFalse(result['complete'])
        self.assertEqual(result['missing'], ['second'])
        self.assertEqual((result['passed'], result['total']), (2, 2))

    def test_zero_passes_and_missing_results_are_distinct(self):
        self.assertIsNone(summarize('Build failed', CABAL)['percentage'])
        log = 'Test suite first: RUNNING...\n1 out of 1 test failed\nTest suite first: FAIL\n'
        self.assertEqual(summarize(log, 'test-suite first')['percentage'], 0)

    def test_job_outputs_and_json_include_the_run_attempt(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'datra-haskell.cabal').write_text(CABAL)
            env = dict(os.environ, GITHUB_SHA='a' * 40, GITHUB_RUN_ID='123', GITHUB_RUN_ATTEMPT='2',
                       GITHUB_EVENT_NAME='push', GITHUB_STEP_SUMMARY=str(root / 'summary'),
                       GITHUB_OUTPUT=str(root / 'output'))
            command = [sys.executable, str(Path(__file__).resolve().with_name('record_tests.py')), 'tests.log']
            subprocess.run(command, cwd=root, env=env, check=True)
            self.assertEqual((root / 'output').read_text(), 'counts=0,0,,unavailable\n')
            (root / 'tests.log').write_text(LOG)
            subprocess.run(command, cwd=root, env=env, check=True)
            result = json.loads((root / 'tests.json').read_text())
            self.assertEqual((result['commit'], result['run_id'], result['attempt']), ('a' * 40, 123, 2))
            self.assertIn('70.00% (7 of 10)', (root / 'summary').read_text())
            self.assertIn('counts=7,10,70.0,complete', (root / 'output').read_text())
