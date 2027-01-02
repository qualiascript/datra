"""Exercise the dashboard against temporary Git repositories, without network access."""
import datetime as dt
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

from serve import Dashboard, History, ZoneInfo, report_counts, run


class HistoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='datra-loc-test-')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / 'repo'
        self.repo.mkdir()
        self.git('init', '-b', 'main')
        self.git('config', 'user.name', 'LOC test')
        self.git('config', 'user.email', 'loc-test@example.invalid')
        self.today = dt.datetime.now(ZoneInfo('America/New_York')).date()
        for directory in ['docs', 'src/DatraCore', 'test', 'app']:
            (self.repo / 'datra-haskell' / directory).mkdir(parents=True)
        self.code = self.repo / 'datra-haskell/app/Main.hs'
        self.code.write_text('a\nb\nc\n')
        for name in ['docs/a.txt', 'src/DatraCore/Core.hs', 'test/Test.hs']:
            (self.repo / 'datra-haskell' / name).write_text('excluded\n' * 100)
        (self.repo / 'datra-haskell/app/blob.bin').write_bytes(b'\x00binary\n')
        self.commit('Initialize implementation', days_ago=7)
        self.history = History(self.repo, self.root / 'cache', 'America/New_York', offline=True)

    def git(self, *args, env=None):
        return subprocess.check_output(['git', '-C', str(self.repo), *args],
                                       stderr=subprocess.DEVNULL, env=env).decode().strip()

    def commit(self, subject, days_ago=0):
        date = (self.today - dt.timedelta(days=days_ago)).isoformat()
        stamp = date + 'T12:00:00-05:00'
        env = dict(os.environ, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp)
        self.git('add', '.')
        self.git('commit', '-m', subject, env=env)
        return self.git('rev-parse', 'HEAD')

    def build(self):
        return self.history.build(*self.history.snapshot())

    def test_complete_reports_use_individual_test_counts_and_leave_gaps(self):
        root = self.repo / 'datra-haskell'
        (root / 'datra-haskell.cabal').write_text('test-suite small\ntest-suite large\n')
        report = root / 'docs/TEST_TRIAGE_REPORT.md'
        report.write_text('| `small` | 1 | **1** | 0 |\n| `large` | 9 | 0 | 9 |\n')
        self.commit('First report', days_ago=3)
        report.write_text('| `small` | 1 | **1** | 0 |\n| `large` | 9 | 2 | 7 | 2/2 focused |\n'
                          '| **Total** | **10** | **3** | **7** |\n')
        latest = self.commit('Updated report', days_ago=3)
        (root / 'docs').rename(root / 'temp-docs')
        self.commit('Move report', days_ago=2)
        report = root / 'temp-docs/TEST_TRIAGE_REPORT.md'
        report.write_text('| `small` | 1 | 0 | 1 |\n| `large` | 9 | — | — |\n')
        self.commit('Partial result', days_ago=1)
        report.write_text('| `small` | 1 | 0 | 1 |\n| `large` | 9 | 0 | 9 |\n')
        self.commit('All failed')
        rows = self.build()['rows'][-4:]
        self.assertEqual([r['test_pass_pct'] for r in rows], [30, None, None, 0])
        self.assertEqual(rows[0]['test_source'], 'Report ' + latest[:8])
        self.assertEqual((rows[0]['tests_passed'], rows[0]['tests_total']), (3, 10))
        self.assertTrue(all(r['churn'] == 0 for r in rows[1:]))
        self.assertIsNone(rows[2]['tests_total'])

    def test_rejects_partial_or_invalid_suite_counts(self):
        for report in ('| `suite` (subset) | 1 | 1 | 0 |', '| `suite` | 3 | 2 | 2 |',
                       '| `suite` | 0 | 0 | 0 |', '| `suite` | 1 | 1 | 0 |\n' * 2):
            with self.subTest(report=report):
                self.assertIsNone(report_counts(report, 'test-suite suite'))

    def test_ci_archive_matches_exact_branch_revisions(self):
        self.git('checkout', '-b', 'tested')
        self.code.write_text('different\n')
        tested = self.commit('Tested change')
        archive = self.repo / 'tools/loc-dashboard/ci-results.csv'
        archive.parent.mkdir(parents=True)
        archive.write_text('commit,passed,total,run_id\n' + tested + ',2,3,123\n')
        self.assertIsNone(self.build()['rows'][-1]['test_pass_pct'])
        self.commit('Archive test result')
        row = self.build()['rows'][-1]
        self.assertAlmostEqual(row['test_pass_pct'], 200 / 3)
        self.assertEqual(row['test_source'], 'CI run 123')
        self.git('checkout', 'main')
        self.git('checkout', 'tested', '--', 'tools/loc-dashboard/ci-results.csv')
        self.commit('Same archive on a different branch')
        self.assertTrue(all(r['test_pass_pct'] is None for r in self.build()['rows']))

    def test_published_results_refresh_without_a_new_commit_and_work_offline(self):
        head = self.git('rev-parse', 'HEAD')
        self.git('checkout', '-b', 'ci-test-results')
        (self.repo / 'results.csv').write_text(
            'commit,passed,total,percentage,status,run_id,attempt\n'
            f'{head},1,4,25,complete,123,1\n'
            f'{head},3,4,75,complete,123,2\n'
            f'{head},1,1,100,partial,124,1\n'
            f'{head},0,0,,unavailable,125,1\n')
        self.commit('Publish CI attempts')
        self.git('checkout', 'main')
        dashboard = Dashboard(self.history)
        initial = self.rebuild(dashboard)
        self.assertIsNone(initial['rows'][0]['test_pass_pct'])
        self.history.ci_remote = str(self.repo)
        self.history.next_ci_sync = 0
        updated = self.rebuild(dashboard)
        self.assertEqual(updated['head'], head)
        self.assertEqual(updated['rows'][0]['test_pass_pct'], 75)
        self.assertEqual(updated['rows'][0]['test_source'], 'CI run 123 attempt 2')
        self.assertEqual(updated['total'], initial['total'])
        offline = History(self.repo, self.root / 'cache', 'America/New_York', offline=True)
        self.assertEqual(offline.build(*offline.snapshot())['rows'], updated['rows'])

    def squash_feature(self):
        self.git('checkout', '-b', 'feature')
        self.code.write_text('a\nb\nc\nd\n')
        self.commit('First addition', days_ago=2)
        self.code.write_text('a\nb\nc\nd\ne\n')
        head = self.commit('Second addition', days_ago=1)
        self.git('checkout', 'main')
        self.git('merge', '--squash', 'feature')
        self.commit('Feature (#1)')
        run(self.history.g + ['fetch', '--quiet', str(self.repo), head + ':refs/pr/1'])

    def test_exclusions_and_partial_last_line(self):
        self.code.write_text('a\nb\nc')
        (self.repo / 'datra-haskell/app/link.hs').symlink_to('Main.hs')
        self.commit('Partial last line and symlink')
        result = self.build()
        self.assertEqual(result['total'], 3)
        self.assertEqual(result['rows'][-1]['net_loc'], 0)
        self.assertEqual(result['observed_through'], self.today.isoformat())
        self.assertEqual(len(result['rows']), 8)
        self.assertIsNone(result['rows'][5]['rate'])
        self.assertEqual(result['rows'][-1]['rate'], 0)
        self.assertEqual(result['rows'][-1]['churn'], 2)
        self.assertEqual(result['rows'][0]['churn'], 3)

    def test_renaming_docs_and_editing_temp_docs_do_not_affect_metrics(self):
        root = self.repo / 'datra-haskell'
        (root / 'docs').rename(root / 'temp-docs')
        self.commit('Move documentation to temp-docs', days_ago=1)
        (root / 'temp-docs/a.txt').write_text('updated plan\n')
        self.commit('Edit the moved documentation')

        result = self.build()
        self.assertEqual(result['total'], 3)
        self.assertEqual(result['net_7d'], 0)
        for row in result['rows'][-2:]:
            self.assertEqual(row['total_loc'], 3)
            self.assertEqual(row['net_loc'], 0)
            self.assertEqual(row['churn'], 0)

    def test_churn_counts_replacements_additions_and_removals_on_the_same_day(self):
        self.code.write_text('a\nreplacement\nc\n')
        self.commit('Replace one line')
        self.code.write_text('a\nreplacement\nc\nnew\n')
        self.commit('Add one line')
        self.code.write_text('replacement\nc\nnew\n')
        self.commit('Remove one line')
        result = self.build()
        self.assertEqual(result['rows'][-1]['net_loc'], 0)
        self.assertEqual(result['rows'][-1]['churn'], 4)
        self.assertEqual([row['churn'] for row in result['rows'][1:-1]], [0] * 6)
        self.assertEqual(self.build()['rows'], result['rows'])

    def test_churn_excludes_docs_tests_binary_symlinks_and_outside_files(self):
        for name in ['docs/a.txt', 'src/DatraCore/Core.hs', 'test/Test.hs']:
            (self.repo / 'datra-haskell' / name).write_text('changed\n')
        (self.repo / 'outside.txt').write_text('outside\n')
        (self.repo / 'datra-haskell/app/blob.bin').write_bytes(b'\0changed\n')
        (self.repo / 'datra-haskell/app/link.hs').symlink_to('Main.hs')
        self.commit('Excluded changes')
        self.assertEqual(self.build()['rows'][-1]['churn'], 0)

    def test_churn_counts_only_regular_side_of_symlink_transition(self):
        self.code.unlink()
        self.code.symlink_to('Other.hs')
        self.commit('Replace code with symlink', days_ago=1)
        self.code.unlink()
        self.code.write_text('restored\n')
        self.commit('Replace symlink with code')
        self.assertEqual([r['churn'] for r in self.build()['rows'][-2:]], [3, 1])

    def test_merge_does_not_recount_branch_churn(self):
        self.git('checkout', '-b', 'feature')
        self.code.write_text('a\nreplacement\nc\n')
        self.commit('Replace one line', days_ago=2)
        self.git('checkout', 'main')
        stamp = self.today.isoformat() + 'T12:00:00-05:00'
        self.git('merge', '--no-ff', 'feature', '-m', 'Merge feature',
                 env=dict(os.environ, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp))
        self.assertEqual([r['churn'] for r in self.build()['rows'][-3:]], [2, 0, 0])

    def test_churn_uses_configured_calendar_timezone_and_committer_date(self):
        self.code.write_text('a\nreplacement\nc\n')
        self.git('add', '.')
        self.git('commit', '-m', 'Late UTC edit', env=dict(
            os.environ, GIT_AUTHOR_DATE='2026-01-01T12:00:00Z',
            GIT_COMMITTER_DATE=self.today.isoformat() + 'T01:00:00Z'))
        self.assertEqual([r['churn'] for r in self.build()['rows'][-2:]], [2, 0])

    def test_squash_changes_are_spread_over_original_days(self):
        self.squash_feature()
        result = self.build()
        self.assertEqual(result['total'], 5)
        self.assertEqual(result['expanded_prs'], 1)
        self.assertEqual(result['original_commits'], 2)
        self.assertEqual([r['net_loc'] for r in result['rows'][-3:]], [1, 1, 0])
        self.assertEqual([r['churn'] for r in result['rows'][-3:]], [1, 1, 0])
        self.assertAlmostEqual(result['rate'], 2 / 7)
        self.assertEqual(result['missing_prs'], [])
        self.assertEqual(result['reconciliations'], [])

    def test_squash_churn_includes_reverted_work_without_net_growth(self):
        self.git('checkout', '-b', 'feature')
        self.code.write_text('a\nreplacement\nc\n')
        self.commit('Replace one line', days_ago=2)
        self.code.write_text('a\nb\nc\n')
        head = self.commit('Revert replacement', days_ago=1)
        self.git('checkout', 'main')
        self.git('merge', '--squash', 'feature')
        stamp = self.today.isoformat() + 'T12:00:00-05:00'
        self.git('commit', '--allow-empty', '-m', 'Feature (#1)',
                 env=dict(os.environ, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp))
        run(self.history.g + ['fetch', '--quiet', str(self.repo), head + ':refs/pr/1'])
        result = self.build()
        self.assertEqual([r['net_loc'] for r in result['rows'][-3:]], [0, 0, 0])
        self.assertEqual([r['churn'] for r in result['rows'][-3:]], [2, 2, 0])

    def test_missing_pr_preserves_endpoint_and_reports_merge_day_fallback(self):
        self.code.write_text('a\nb\nc\nd\n')
        self.commit('Addition (#999)')
        result = self.build()
        self.assertEqual(result['total'], 4)
        self.assertEqual(result['rows'][-1]['net_loc'], 1)
        self.assertEqual(result['rows'][-1]['churn'], 1)
        self.assertEqual(result['missing_prs'], [999])
        self.assertTrue(any('#999' in warning for warning in result['warnings']))

    def rebuild(self, dashboard):
        dashboard.check()
        deadline = time.monotonic() + 10
        while dashboard.status()['busy'] and time.monotonic() < deadline:
            time.sleep(.01)
        status = dashboard.status()
        self.assertFalse(status['busy'], 'History calculation did not finish')
        self.assertIsNone(status['error'])
        return status['data']

    def test_watcher_follows_branches_and_commits_but_ignores_uncommitted_edits(self):
        dashboard = Dashboard(self.history)
        initial = self.rebuild(dashboard)
        self.assertEqual(initial['branch'], 'main')
        self.git('checkout', '-b', 'shrink')
        renamed = self.rebuild(dashboard)
        self.assertEqual(renamed['branch'], 'shrink')
        self.assertEqual(renamed['head'], initial['head'])
        self.code.write_text('a\n')
        new_head = self.commit('Remove implementation lines')
        result = self.rebuild(dashboard)
        self.assertEqual(result['head'], new_head)
        self.assertEqual(result['total'], 1)
        self.code.write_text('uncommitted\n' * 500)
        unchanged = self.rebuild(dashboard)
        self.assertEqual(unchanged['head'], new_head)
        self.assertEqual(unchanged['total'], 1)


if __name__ == '__main__':
    unittest.main()
