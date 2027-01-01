"""Check focused verification's invalidation and failed-build behavior."""
import contextlib
import fcntl
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check_liquid_modules as driver


class FocusedChecks(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="datra-check-cache-test-")
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.haskell = root / "datra-haskell"
        self.cache = self.haskell / "dist-newstyle/alignment-liquid"
        source = self.haskell / "src"
        (source / "DatraCore").mkdir(parents=True)
        (source / "DatraCore/LiquidPlugin.h").write_text("")
        self.leaf = source / "Leaf.hs"
        self.leaf.write_text("module Leaf where\nvalue = ()\n")
        (source / "Facade.hs").write_text("module Facade where\nimport Leaf\nobserved :: ()\nobserved = value\n")
        (source / "Unrelated.hs").write_text("module Unrelated where\n")
        (self.haskell / "cabal.project").write_text("packages: .\n")
        plan = self.haskell / "dist-newstyle/cache/plan.json"
        plan.parent.mkdir(parents=True)
        plan.write_text(json.dumps({"compiler-id": "test-compiler", "install-plan": [{
            "pkg-name": "datra-haskell", "component-name": "lib", "id": "test-library",
            "depends": ["liquidhaskell-test"],
        }]}))
        self.compiled = []
        self.configurations = []
        self.compiler_sources = []
        self.compiler_commands = []
        self.source_snapshots = []
        self.fail = None
        self.solver = "test solver"
        replacement = patch.multiple(driver, ROOT=root, HASKELL=self.haskell, CACHE=self.cache)
        replacement.start()
        self.addCleanup(replacement.stop)
        process = patch.object(driver.subprocess, "run", side_effect=self.run_compiler)
        process.start()
        self.addCleanup(process.stop)

    def run_compiler(self, command, **_):
        if "--only-configure" in command:
            self.configurations.append(command)
        if "ghc" not in command:
            return SimpleNamespace(stdout=self.solver)
        target = Path(command[-1])
        self.compiler_commands.append(command)
        if "--make" in command:
            root = next(Path(command[index + 1]) for index, value in enumerate(command) if value == "-hidir")
            self.source_snapshots.append({str(path.relative_to(root)): path.read_text() for path in root.rglob("*.hs")})
        self.compiled.append(target.stem)
        self.compiler_sources.append((target, target.read_text()))
        if target.stem == self.fail:
            raise subprocess.CalledProcessError(1, command)
        for suffix in (".hi", ".o"):
            target.with_suffix(suffix).write_bytes(b"checked test artifact")

    def check(self, dry_run=False, heap_limit=None, binders=None, typecheck=False, ghc_timings=False,
              compact=None, max_checks=None, stack_limit=None):
        with contextlib.redirect_stdout(io.StringIO()):
            return driver.check(["Facade"], dry_run=dry_run, heap_limit=heap_limit, binders=binders,
                                typecheck=typecheck, ghc_timings=ghc_timings, compact=compact,
                                max_checks=max_checks, stack_limit=stack_limit)

    def test_bounded_checks_finish_exports_release_lock_and_resume(self):
        self.assertFalse(self.check(max_checks=1))
        self.assertEqual(self.compiled, ["Leaf"])
        stamp = (self.cache / "Leaf.checked.json").read_bytes()
        self.assertTrue((self.cache / "Leaf.hi").exists())
        self.assertTrue((self.cache / "Leaf.o").exists())
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        with driver.compiler_lock():
            pass
        self.compiled.clear()
        self.assertTrue(self.check(max_checks=1))
        self.assertEqual(self.compiled, ["Facade"])
        self.assertEqual((self.cache / "Leaf.checked.json").read_bytes(), stamp)
        self.compiled.clear()
        self.assertTrue(self.check(max_checks=1))
        self.assertEqual(self.compiled, [])

    def test_bounded_checks_do_not_reuse_a_changed_dependency(self):
        self.assertFalse(self.check(max_checks=1))
        self.leaf.write_text(self.leaf.read_text() + "-- changed refinement\n")
        self.compiled.clear()
        self.assertFalse(self.check(max_checks=1))
        self.assertEqual(self.compiled, ["Leaf"])
        self.assertFalse((self.cache / "Facade.checked.json").exists())

    def test_bounded_plan_never_writes_certificates_and_names_next_module(self):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            complete = driver.check(["Facade"], dry_run=True, max_checks=1)
        self.assertFalse(complete)
        self.assertEqual(self.compiled, [])
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])
        self.assertIn("next uncached module is Facade", output.getvalue())
        self.assertNotIn("reused", output.getvalue())

    def test_invalid_or_diagnostic_batch_limits_are_rejected_before_compilation(self):
        for limit in (0, -1):
            with self.subTest(limit=limit), self.assertRaisesRegex(SystemExit, "positive"):
                self.check(max_checks=limit)
        for mode in ({"typecheck": True}, {"binders": ["observed"]}):
            with self.subTest(mode=mode), self.assertRaisesRegex(SystemExit, "full-module"):
                self.check(max_checks=1, **mode)
        self.assertEqual(self.compiled, [])

    def test_timing_reports_preserve_cache_and_reach_compiler(self):
        self.check(ghc_timings=True)
        self.assertTrue(all('-ddump-timings' in command for command in self.compiler_commands))
        self.assertTrue(all('-s' in command[command.index('+RTS'):command.index('-RTS')]
                            for command in self.compiler_commands))
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, [])

    def test_local_plugin_and_interface_changes_invalidate_fixed_package_ids(self):
        plan_path = self.haskell / "dist-newstyle/cache/plan.json"
        plan = json.loads(plan_path.read_text())
        local = self.haskell / "plugin"
        artifacts = local / "build"
        artifacts.mkdir(parents=True)
        interface, binary = artifacts / "Plugin.hi", artifacts / "libHSplugin.so"
        interface.write_bytes(b"original refinements")
        binary.write_bytes(b"original plugin")
        plan["install-plan"].append({"id": "liquidhaskell-test", "style": "local",
                                     "dist-dir": str(local), "depends": []})
        plan_path.write_text(json.dumps(plan))
        self.check()
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, [])
        for path in (interface, binary):
            path.write_bytes(path.read_bytes() + b" changed")
            self.check()
            self.assertEqual(self.compiled, ["Leaf", "Facade"])
            self.compiled.clear()

    def test_isolated_build_preserves_default_proof_cache(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        build = self.haskell / "experimental"
        (build / "cache").mkdir(parents=True)
        (build / "cache/plan.json").write_bytes((self.haskell / "dist-newstyle/cache/plan.json").read_bytes())
        self.compiled.clear()
        with contextlib.redirect_stdout(io.StringIO()):
            driver.check(["Facade"], build_dir=build)
        self.assertEqual(self.compiled, ["Leaf", "Facade"])
        self.assertTrue((build / "alignment-liquid/Facade.checked.json").exists())
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.assertIn("--builddir=" + str(build), self.compiler_commands[-1])
        self.assertIn("-i" + str(build / "alignment-liquid"), self.compiler_commands[-1])

    def test_refinement_change_invalidates_dependent_facade_only(self):
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, [])
        self.leaf.write_text(self.leaf.read_text() + "{-@ value :: {v:() | True} @-}\n")
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_failed_recheck_cannot_reuse_previous_success(self):
        self.check()
        self.leaf.write_text(self.leaf.read_text() + "-- changed refinement\n")
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check()
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.compiled.clear()
        self.fail = None
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_missing_interface_forces_recheck(self):
        self.check()
        (self.cache / "Facade.hi").unlink()
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_solver_change_invalidates_previous_checks(self):
        self.check()
        self.compiled.clear()
        self.solver = "different solver"
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_resource_limit_change_reuses_successful_checks(self):
        self.check(heap_limit="16G")
        self.compiled.clear()
        self.check(heap_limit="24G", compact=True, stack_limit="1G")
        self.assertEqual(self.compiled, [])

    def test_stack_hint_requires_a_successful_export_and_is_module_local(self):
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(stack_limit="1G")
        self.assertEqual(json.loads((self.cache / "Leaf.resources.json").read_text())["stack_limit"], "1G")
        self.assertFalse((self.cache / "Facade.resources.json").exists())
        self.fail = None
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.check()
        self.assertIn("-K1G", self.compiler_commands[-2])
        self.assertNotIn("-K1G", self.compiler_commands[-1])

    def test_stack_hint_is_not_a_certificate_and_rejects_unknown_limits(self):
        for hint in ("1G", "999G", [], None):
            with self.subTest(hint=hint):
                self.cache.mkdir(parents=True, exist_ok=True)
                (self.cache / "Leaf.resources.json").write_text(json.dumps({"stack_limit": hint}))
                self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
                self.check()
                self.assertEqual("-K1G" in self.compiler_commands[-2], hint == "1G")
                self.assertNotIn("-K999G", self.compiler_commands[-2])

    def test_explicitly_clearing_compaction_requires_a_successful_new_export(self):
        self.check(compact=True)
        hints = self.cache / "Leaf.resources.json"
        self.compiled.clear()
        self.check(compact=False)
        self.assertEqual(self.compiled, [])
        self.assertTrue(json.loads(hints.read_text())["compact"])

        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.fail = "Leaf"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(compact=False)
        self.assertTrue(json.loads(hints.read_text())["compact"])
        self.fail = None
        self.compiler_commands.clear()
        self.check(compact=False)
        self.assertFalse(json.loads(hints.read_text())["compact"])
        for cmd in self.compiler_commands:
            self.assertNotIn("-c", cmd[cmd.index("+RTS"):cmd.index("-RTS")])
            self.assertIn("-c", cmd[cmd.index("-RTS") + 1:])

    def test_plans_show_cpu_and_wall_time_without_requiring_new_certificates(self):
        samples = [SimpleNamespace(children_user=u, children_system=s)
                   for u, s in ((2, 1), (4, 2), (4, 2), (6, 4))]
        with patch.object(driver.time, "monotonic", side_effect=[0, 10, 10, 17]), \
                patch.object(driver.os, "times", side_effect=samples):
            self.check()
        stamp = self.cache / "Facade.checked.json"
        old = json.loads(stamp.read_text())
        self.assertEqual(old.pop("cpu_seconds"), 4.0)
        stamp.write_text(json.dumps(old))
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, [])
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        with contextlib.redirect_stdout(io.StringIO()) as report:
            driver.check(["Facade"], dry_run=True)
        self.assertIn("10.0s wall, 3.0s CPU", report.getvalue())
        self.assertIn("previous full check: 7.0s", report.getvalue())
        self.assertIn("17.0s total", report.getvalue())

    def test_compaction_is_remembered_only_for_successful_exports(self):
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(compact=True)
        self.assertTrue(json.loads((self.cache / "Leaf.resources.json").read_text())["compact"])
        self.assertFalse((self.cache / "Facade.resources.json").exists())
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.compiler_commands.clear()
        self.fail = None
        self.check()
        for command, expected in zip(self.compiler_commands, (True, False), strict=True):
            rts = command[command.index("+RTS"):command.index("-RTS")]
            self.assertEqual("-c" in rts, expected)

    def test_compaction_hint_is_not_a_certificate_and_requires_boolean_true(self):
        for hint, expected in ((True, True), ("true", False), (1, False), ([], False)):
            with self.subTest(hint=hint):
                self.cache.mkdir(parents=True, exist_ok=True)
                (self.cache / "Leaf.resources.json").write_text(json.dumps({"compact": hint}))
                self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
                self.compiled.clear()
                self.check()
                self.assertEqual(self.compiled, ["Leaf", "Facade"])
                command = self.compiler_commands[-2]
                self.assertEqual("-c" in command[command.index("+RTS"):command.index("-RTS")], expected)

    def test_typecheck_keeps_gc_option_without_recording_export_resources(self):
        self.check(typecheck=True, compact=True, stack_limit="1G")
        command = self.compiler_commands[-1]
        self.assertIn("-K1G", command[command.index("+RTS"):command.index("-RTS")])
        self.assertIn("-c", command[command.index("+RTS"):command.index("-RTS")])
        self.assertNotIn("-c", command[command.index("-RTS") + 1:])
        self.assertEqual(list(self.cache.rglob("*.resources.json")), [])

    def test_successful_heap_cap_survives_source_changes_and_failed_rechecks(self):
        self.check(heap_limit="32G")
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check()
        self.assertTrue(all("-M32G" in command for command in self.compiler_commands))
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.fail = None
        self.check()
        self.assertIn("-M32G", self.compiler_commands[-1])

    def test_explicit_heap_cap_overrides_remembered_success(self):
        self.check(heap_limit="32G")
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.compiler_commands.clear()
        self.check(heap_limit="16G")
        self.assertTrue(all("-M16G" in command for command in self.compiler_commands))

    def test_larger_export_cap_remains_local_to_the_required_module(self):
        self.check()
        facade = self.leaf.with_name("Facade.hs")
        for cap in ("40G", "48G", "64G"):
            with self.subTest(cap=cap):
                facade.write_text(facade.read_text() + "-- changed\n")
                self.check(heap_limit=cap)
                self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
                self.compiler_commands.clear()
                self.check()
                self.assertIn("-M24G", self.compiler_commands[0])
                self.assertIn("-M" + cap, self.compiler_commands[1])

    def test_resource_hint_alone_cannot_certify_a_module(self):
        self.cache.mkdir(parents=True)
        (self.cache / "Leaf.resources.json").write_text('{"heap_limit": "32G"}')
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])
        self.assertIn("-M32G", self.compiler_commands[0])
        self.assertIn("-M24G", self.compiler_commands[1])

    def test_invalid_resource_hints_use_the_normal_cap(self):
        for hint in ('{"heap_limit": "999G"}', '{"heap_limit":', '[]', '{"heap_limit": []}'):
            with self.subTest(hint=hint):
                self.cache.mkdir(parents=True, exist_ok=True)
                (self.cache / "Leaf.resources.json").write_text(hint)
                self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
                self.check()
                self.assertIn("-M24G", self.compiler_commands[-2])

    def test_diagnostics_do_not_record_a_full_export_heap_cap(self):
        self.check()
        hint = self.cache / "Facade.resources.json"
        original = hint.read_bytes()
        self.check(heap_limit="32G", binders=["observed"], compact=True, stack_limit="1G")
        self.assertIn("-M32G", self.compiler_commands[-1])
        command = self.compiler_commands[-1]
        self.assertIn("-c", command[command.index("+RTS"):command.index("-RTS")])
        self.assertIn("-K1G", command[command.index("+RTS"):command.index("-RTS")])
        self.assertEqual(hint.read_bytes(), original)

    def test_compiler_option_change_invalidates_previous_checks(self):
        self.check()
        self.compiled.clear()
        with patch.object(driver, "GHC_OPTIONS", driver.GHC_OPTIONS + ["-fno-specialise"]):
            self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_dry_run_does_not_compile_or_certify_modules(self):
        self.check(dry_run=True)
        self.assertEqual(self.compiled, [])
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])
        self.assertEqual(list(self.cache.rglob("*.resources.json")), [])

    def test_planning_does_not_wait_for_active_checker(self):
        self.cache.mkdir(parents=True)
        with (self.cache / ".lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.check(dry_run=True)
            with self.assertRaisesRegex(SystemExit, "Another focused"):
                self.check()
            with self.assertRaisesRegex(SystemExit, "Another focused"):
                self.check(typecheck=True)
        self.assertEqual(self.configurations, [])
        self.assertEqual(self.compiled, [])

    def test_partial_stamp_cannot_certify_a_module(self):
        self.check()
        (self.cache / "Facade.checked.json").write_text('{"fingerprint":')
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_binder_diagnostic_never_certifies_target_and_cleans_sources(self):
        self.check(binders=["observed"])
        self.assertTrue((self.cache / "Leaf.checked.json").exists())
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.assertFalse((self.cache / "Facade.hi").exists())
        target, source = self.compiler_sources[-1]
        self.assertIn('--check-var=observed', source)
        self.assertIn('-fplugin-opt=LiquidHaskell:--no-annotations', self.compiler_commands[-1])
        self.assertIn('-fno-code', self.compiler_commands[-1])
        self.assertIn('-DDATRA_LIQUID', self.compiler_commands[-1])
        self.assertFalse(target.parent.exists())
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_cached_diagnostic_preserves_stamps_and_leaves_refresh_pending(self):
        self.check()
        self.leaf.write_text(self.leaf.read_text() + "-- changed refinement\n")
        stamps = {path: path.read_bytes() for path in self.cache.glob("*.checked.json")}
        self.compiled.clear()
        driver.check(["Facade"], binders=["observed"], cached_interfaces=True)
        self.assertEqual(self.compiled, ["Facade"])
        self.assertEqual(len(self.configurations), 1)
        self.assertEqual(stamps, {path: path.read_bytes() for path in self.cache.glob("*.checked.json")})
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_cached_module_diagnostic_skips_setup_and_preserves_all_evidence(self):
        self.check()
        self.leaf.write_text(self.leaf.read_text() + "-- changed refinement\n")
        def evidence():
            return {p.name: p.read_bytes() for p in self.cache.iterdir() if p.is_file()}

        original = evidence()
        self.compiled.clear()
        self.configurations.clear()
        with patch.object(driver, "verification_configuration") as fingerprint:
            driver.check(["Facade"], diagnose_module=True, cached_interfaces=True)
            fingerprint.assert_not_called()
        self.assertEqual(self.configurations, [])
        self.assertEqual(self.compiled, ["Facade"])
        target, source = self.compiler_sources[-1]
        self.assertEqual(source, (self.haskell / "src/Facade.hs").read_text())
        self.assertIn("-fplugin-opt=LiquidHaskell:--no-annotations", self.compiler_commands[-1])
        self.assertIn("-fno-code", self.compiler_commands[-1])
        self.assertIn("-DDATRA_LIQUID", self.compiler_commands[-1])
        self.assertFalse(target.parent.exists())
        self.assertEqual(evidence(), original)
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_full_diagnostic_refreshes_only_dependencies_and_never_certifies_target(self):
        driver.check(["Facade"], diagnose_module=True)
        self.assertEqual(self.compiled, ["Leaf", "Facade"])
        self.assertEqual(len(self.configurations), 1)
        self.assertTrue((self.cache / "Leaf.checked.json").exists())
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.assertFalse((self.cache / "Facade.hi").exists())
        self.assertFalse((self.cache / "Facade.resources.json").exists())
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_cached_interfaces_are_diagnostic_only(self):
        with self.assertRaisesRegex(SystemExit, "requires --binder"):
            driver.check(["Facade"], cached_interfaces=True)
        with self.assertRaisesRegex(SystemExit, "Missing diagnostic interfaces: Leaf"):
            driver.check(["Facade"], binders=["observed"], cached_interfaces=True)
        self.assertEqual(self.compiled, [])

    def test_failed_diagnostic_preserves_existing_full_check_and_cleans_sources(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        interface = (self.cache / "Facade.hi").read_bytes()
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(binders=["observed"])
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.assertEqual((self.cache / "Facade.hi").read_bytes(), interface)
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())

    def test_successful_diagnostic_cannot_certify_changed_source(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        source = self.haskell / "src/Facade.hs"
        source.write_text(source.read_text() + "{-@ observed :: {v:() | True} @-}\n")
        self.check(binders=["observed"])
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_unknown_binder_is_rejected_before_compilation(self):
        with self.assertRaisesRegex(SystemExit, "explicit top-level signature"):
            self.check(binders=["typo"])
        self.assertEqual(self.compiled, [])

    def test_binder_dry_run_does_not_compile_or_certify(self):
        self.check(dry_run=True, binders=["observed"])
        self.assertEqual(self.compiled, [])
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])

    def test_typecheck_uses_current_source_closure_and_never_certifies(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        interface = (self.cache / "Facade.hi").read_bytes()
        self.leaf.write_text(self.leaf.read_text() + "newDefinition = ()\n")
        self.check(typecheck=True)
        command = self.compiler_commands[-1]
        self.assertIn("-fno-code", command)
        self.assertIn("-D__GHCIDE__", command)
        self.assertNotIn("-DDATRA_LIQUID", command)
        self.assertNotIn("-i" + str(self.cache), command)
        self.assertEqual(set(self.source_snapshots[-1]), {"Leaf.hs", "Facade.hs"})
        self.assertIn("newDefinition", self.source_snapshots[-1]["Leaf.hs"])
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.assertEqual((self.cache / "Facade.hi").read_bytes(), interface)
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())

    def test_typecheck_clients_share_the_current_closure_without_certifying_it(self):
        self.check()
        self.compiler_commands.clear()
        old = {p: p.read_bytes() for p in self.cache.rglob("*") if p.is_file()}
        self.leaf.write_text(self.leaf.read_text() + "newDefinition = ()\n")
        client = "module ExamplePublicGuard where\nimport Facade\n"
        with contextlib.redirect_stdout(io.StringIO()):
            driver.check([], typecheck_clients=[client, client + "guardCase = observed\n"])
        self.assertEqual(len(self.compiler_commands), 1)
        command = self.compiler_commands[0]
        self.assertIn("--make", command)
        self.assertIn("-fno-code", command)
        self.assertNotIn("-DDATRA_LIQUID", command)
        self.assertNotIn("-i" + str(self.cache), command)
        sources = self.source_snapshots[-1]
        self.assertEqual(set(sources), {"Leaf.hs", "Facade.hs", "ExamplePublicGuardCheck0.hs",
                                        "ExamplePublicGuardCheck1.hs"})
        self.assertIn("newDefinition", sources["Leaf.hs"])
        self.assertNotIn("guardCase", sources["ExamplePublicGuardCheck0.hs"])
        self.assertIn("module ExamplePublicGuardCheck1 where", sources["ExamplePublicGuardCheck1.hs"])
        self.assertIn("guardCase = observed", sources["ExamplePublicGuardCheck1.hs"])
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())
        self.assertEqual(old, {p: p.read_bytes() for p in self.cache.rglob("*") if p.is_file()})

    def test_typecheck_client_cannot_shadow_a_library_module(self):
        (self.haskell / "src/ExamplePublicGuardCheck0.hs").write_text("module ExamplePublicGuardCheck0 where\n")
        with self.assertRaisesRegex(SystemExit, "Duplicate module"):
            driver.check([], typecheck_clients=["module ExamplePublicGuard where\n"])
        self.assertFalse(self.compiler_commands)

    def test_failed_typecheck_cleans_temporary_sources(self):
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(typecheck=True)
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])


class DependencyBoundaries(unittest.TestCase):
    def test_accepted_image_evaluation_excludes_native_and_proof_layers(self):
        modules = driver.source_modules()
        evaluation = driver.dependency_order(modules, ["AtlasTransversal.Image.Evaluation"])
        self.assertIn("Atlas.Morphism.Data", evaluation)
        self.assertIn("AtlasTransversal.Image.Payload", evaluation)
        for heavy in ("AtlasTransversal.Image", "AtlasTransversal.Image.Action",
                      "AtlasTransversal.Image.Normalization", "AtlasTransversal.Image.Application",
                      "AtlasTransposal.Internal", "OrderedAtlasTransposal.Internal",
                      "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(heavy, evaluation)
        native = driver.dependency_order(modules, ["AtlasTransversal.Image"])
        self.assertIn("AtlasTransversal.Image.Evaluation", native)
        for proof in ("AtlasTransversal.Image.Action", "AtlasTransversal.Image.Normalization"):
            self.assertNotIn(proof, native)

    def test_transversal_payload_laws_exclude_native_evaluation(self):
        modules = driver.source_modules()
        for module in ("AtlasTransversal.Image.Action", "AtlasTransversal.Image.Normalization",
                       "AtlasTransversal.Image.Materialized", "AtlasTransversal.Image.Symbolic",
                       "AtlasTransversal.CoveredAction", "AtlasTransversal.CoveredAction.Consumer"):
            action = driver.dependency_order(modules, [module])
            self.assertIn("Atlas.Morphism", action)
            self.assertIn("AtlasTransversal.Image.Payload", action)
            self.assertIn("AtlasTransversal.Image.Evaluation", action)
            for heavy in ("AtlasTransversal.Image", "AtlasTransversal.Image.Application",
                          "AtlasTransposal.Internal", "OrderedAtlasTransposal.Internal",
                          "AtlasTransversal.Internal", "Charter.Internal"):
                self.assertNotIn(heavy, action)
        for caller in ("Charter.Unit.Image", "Charter.Counit"):
            closure = driver.dependency_order(modules, [caller])
            self.assertIn("AtlasTransversal.Image.Action", closure)
            self.assertNotIn("AtlasTransversal.Image.Application", closure)
        unit = driver.dependency_order(modules, ["Charter.Unit.Image"])
        self.assertIn("AtlasTransversal.Image.Normalization", unit)
        self.assertNotIn("AtlasTransversal.Image", unit)
        self.assertNotIn("AtlasTransposal.Internal", unit)

    def test_dominion_object_inverse_stays_outside_arrow_assembly(self):
        modules = driver.source_modules()
        inverse = driver.dependency_order(modules, ["DomanialInclusion.Preimage"])
        self.assertIn("AtlasTransposal.Element", inverse)
        for outer in ("DomanialInclusion.Action", "DomanialInclusion.Morphism",
                      "DomanialInclusion.Internal", "Charter.Internal",
                      "AtlasTransposal.Internal", "AtlasTransversal.Internal",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(outer, inverse)
        self.assertIn("DomanialInclusion.Preimage", modules["DomanialInclusion.LiquidInternal"][2])

    def test_domanial_hom_uses_stable_packets_without_the_generic_functor(self):
        modules = driver.source_modules()
        hom = driver.dependency_order(modules, ["DomanialInclusion.Hom"])
        self.assertIn("StableAtlasTransversal.Coalition", hom)
        self.assertIn("StableAtlasTransversal.Internal", hom)
        self.assertIn("DomanialInclusion.Internal", hom)
        self.assertNotIn("Coalition.Internal", hom)
        self.assertNotIn("Coalition", hom)
        constructor = driver.dependency_order(modules, ["DomanialInclusion.Internal"])
        self.assertNotIn("StableAtlasTransversal.Normalization", constructor)

    def test_transversal_payload_stays_outside_native_evaluation(self):
        modules = driver.source_modules()
        payload = driver.dependency_order(modules, ["AtlasTransversal.Image.Payload"])
        self.assertIn("AtlasCoveredPageElement", payload)
        for heavy in ("AtlasTransversal.Image", "AtlasTransposal.Internal",
                      "OrderedAtlasTransposal.Internal", "AtlasTransversal.Internal",
                      "Charter.Internal"):
            self.assertNotIn(heavy, payload)
        image = driver.dependency_order(modules, ["AtlasTransversal.Image"])
        self.assertIn("AtlasTransversal.Image.Payload", image)
        validity = driver.dependency_order(modules, ["AtlasTransversal.Image.Validity"])
        self.assertIn("AtlasTransversal.Image.Materialized", validity)
        self.assertIn("AtlasTransversal.Image.Native", modules["AtlasTransversal.Image.Validity"][2])
        self.assertIn("AtlasTransversal.Image", validity)
        for assembly in ("AtlasTransversal.Internal", "Charter.Internal", "Charter.Map.Ordered"):
            self.assertNotIn(assembly, validity)
        coverage = driver.dependency_order(modules, ["Charter.Coverage.Ordered"])
        self.assertIn("AtlasTransversal.Image.Validity", coverage)
        self.assertIn("Charter.Coverage.Image", coverage)
        for assembly in ("Charter.Map.Ordered", "Charter.Map.Hom", "Charter.Internal"):
            self.assertNotIn(assembly, coverage)

    def test_complete_action_image_stays_outside_public_evaluation(self):
        modules = driver.source_modules()
        symbolic = driver.dependency_order(modules, ["Atlas.Materialization.Composition"])
        for unrelated in ("Atlas", "Atlas.Materialization", "Atlas.Morphism.Data",
                          "Atlas.Morphism.Complete", "AtlasCoveredPageElement.Internal",
                          "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(unrelated, symbolic)
        action = driver.dependency_order(modules, ["Atlas.Morphism.ActionData"])
        self.assertNotIn("Atlas.Morphism.Data", action)
        self.assertNotIn("Atlas.Morphism.Complete", action)
        complete = driver.dependency_order(modules, ["Atlas.Morphism.Complete"])
        self.assertIn("Atlas.Morphism.ActionData", complete)
        self.assertNotIn("Atlas.Morphism.Data", complete)
        for heavy in ("Atlas", "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(heavy, complete)

    def test_charted_mapping_value_excludes_adjunction_assembly(self):
        modules = driver.source_modules()
        value = driver.dependency_order(modules, ["Charter.Map.Value"])
        for boundary in ("Charter.Data", "AtlasTransversal", "Atlas.Morphism.Data"):
            self.assertIn(boundary, value)
        for assembly in ("Charter.Map.Action", "Charter.Internal", "Charter.Lower",
                         "Charter.Unit.Transversal", "Charter.Counit.Transversal",
                         "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, value)

    def test_charted_morphism_assembly_keeps_adjunction_branches_separate(self):
        modules = driver.source_modules()
        morphism = driver.dependency_order(modules, ["Charter.Map.Morphism"])
        for boundary in ("Charter.Owner", "Charter.Map.Action", "Charter.Map.Value",
                         "Atlas.Morphism.Data", "AtlasTransversal"):
            self.assertIn(boundary, morphism)
        for assembly in ("Charter.Internal", "Charter.Lower", "Charter.Unit.Transversal",
                         "Charter.Counit.Transversal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, morphism)
        owners = driver.dependency_order(modules, ["Charter.Owner"])
        for assembly in ("Charter.Map.Morphism", "Charter.Map.Action", "Charter.Map.Value",
                         "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, owners)

    def test_charted_image_observations_exclude_transversal_construction(self):
        modules = driver.source_modules()
        image = driver.dependency_order(modules, ["Charter.Map.Image"])
        for boundary in ("Charter.Map.Action", "Charter.Map.Component", "Charter.Insertion",
                         "Atlas.Morphism.Data"):
            self.assertIn(boundary, image)
        for assembly in ("Charter.Map.Morphism", "Charter.Map.Value", "Charter.Internal",
                         "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, image)

    def test_charted_hom_wraps_morphism_without_adjunction_dependencies(self):
        modules = driver.source_modules()
        hom = driver.dependency_order(modules, ["Charter.Map.Hom"])
        for boundary in ("Charter.Map.Morphism", "Charter.Map.Image", "Atlas.Materialization",
                         "Atlas.Morphism.Data"):
            self.assertIn(boundary, hom)
        for assembly in ("Charter.Internal", "Charter.Lower", "Charter.Unit.Transversal",
                         "Charter.Counit.Transversal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, hom)

    def test_indexed_materialization_excludes_derived_constructions(self):
        modules = driver.source_modules()
        indexed = driver.dependency_order(modules, ["Atlas.Materialization.Index"])
        self.assertIn("Atlas.Morphism.Internal", indexed)
        for assembly in ("Atlas.Morphism.Data", "AtlasTransversal.Internal",
                         "AtlasTransversal.CoveredAction.Consumer", "Charter.Map.Morphism",
                         "Charter.Internal"):
            self.assertNotIn(assembly, indexed)

    def test_charted_object_inverse_excludes_native_and_morphism_assembly(self):
        modules = driver.source_modules()
        preimage = driver.dependency_order(modules, ["Charter.Map.Preimage"])
        for boundary in ("AtlasTransposal", "AtlasTransposal.Element.Reindex", "Charter.Allocation"):
            self.assertIn(boundary, preimage)
        for assembly in ("AtlasTransversal.Internal", "Charter.Map.Hom", "Charter.Map.Morphism",
                         "Charter.Map.Value", "Charter.Internal", "Charter.Unit.Transversal",
                         "Charter.Counit.Transversal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, preimage)

    def test_object_index_transport_stays_below_transversal_assembly(self):
        modules = driver.source_modules()
        elements = driver.dependency_order(modules, ["AtlasTransposal.Element.Index"])
        objects = driver.dependency_order(modules, ["AtlasTransposal.Objects.Index"])
        inverse = driver.dependency_order(modules, ["AtlasTransposal.Objects.Preimage"])
        order = driver.dependency_order(modules, ["AtlasTransposal.Objects.Order"])
        construction = driver.dependency_order(modules, ["AtlasTransposal.Objects.Construction"])
        ordered_construction = driver.dependency_order(modules, ["OrderedAtlasTransposal.Index"])
        self.assertNotIn("AtlasTransposal.Syntax.Internal", elements)
        self.assertIn("AtlasTransposal.Element.Index", objects)
        self.assertIn("AtlasTransposal", objects)
        self.assertIn("AtlasTransposal.Objects.Index", inverse)
        self.assertIn("OrderedAtlasTransposal", order)
        self.assertIn("AtlasTransposal.Objects.Construction", ordered_construction)
        self.assertNotIn("AtlasTransposal.Objects.Preimage", construction)
        self.assertNotIn("AtlasTransposal.Objects.Preimage", ordered_construction)
        mapped_order = driver.dependency_order(modules, ["Charter.Map.Order"])
        ownership = driver.dependency_order(modules, ["Charter.Map.Ownership"])
        for boundary in ("AtlasTransversal", "Atlas.Materialization.Index"):
            self.assertIn(boundary, ownership)
        for excluded in ("Charter.Map.Morphism", "Charter.Map.Component", "Charter.Data",
                         "Charter.Allocation", "Charter.Map.Ordered", "Charter.Internal"):
            self.assertNotIn(excluded, ownership)
        charted_construction = driver.dependency_order(modules, ["Charter.Map.Ordered"])
        for boundary in ("Charter.Map.Preimage", "Charter.Map.Order", "OrderedAtlasTransposal.Index"):
            self.assertIn(boundary, charted_construction)
        self.assertIn("Charter.Map.Order", modules["Charter.Map.Ordered"][2])
        for repeated in ("Charter.Map.Objects", "Charter.Allocation", "Charter.Data",
                         "AtlasTransposal.Objects.Construction", "AtlasTransposal.Objects"):
            self.assertNotIn(repeated, modules["Charter.Map.Ordered"][2])
        for outer in ("Charter.Internal", "Charter.Unit.Transversal", "Charter.Counit.Transversal",
                      "Charter.Lower", "Charter.Lift", "StableAtlasTransversal.Internal"):
            self.assertNotIn(outer, charted_construction)
        for wrapper in ("AtlasTransversalMap", "AtlasTransversalMap.Internal"):
            self.assertNotIn(wrapper, charted_construction)
        self.assertNotIn("AtlasTransposal", modules["Charter.Map.Construction"][2])
        map_observation = driver.dependency_order(modules, ["Charter.Map.Observation"])
        for component in ("Charter.Map.Construction", "Charter.Map.Hom", "Charter.Map.Morphism"):
            self.assertIn(component, map_observation)
        for outer in ("Charter.Map.Witness", "Charter.Map.WitnessConstruction", "Charter.Lift",
                      "Charter.Unit.Transversal", "Charter.Lower", "Charter.Counit.Transversal",
                      "Charter.Internal"):
            self.assertNotIn(outer, map_observation)
        functor_object = driver.dependency_order(modules, ["Charter.Functor.Object"])
        self.assertIn("Charter.Coverage", functor_object)
        for outer in ("AtlasTransversal.Internal", "Charter.Map.Construction", "Charter.Lift",
                      "Charter.Unit.Transversal", "Charter.Lower", "Charter.Counit.Transversal",
                      "Charter.Internal"):
            self.assertNotIn(outer, functor_object)
        self.assertNotIn("AtlasTransposal", modules["Charter.Map.Witness"][2])
        lift = driver.dependency_order(modules, ["Charter.Lift"])
        for component in ("Charter.Map.Construction", "Charter.Unit.Construction", "Charter.Lift.Inverse"):
            self.assertIn(component, lift)
        lift_inverse = driver.dependency_order(modules, ["Charter.Lift.Inverse"])
        self.assertIn("Charter.Unit.Component", lift_inverse)
        for assembly in ("AtlasTransversal.Internal", "Charter.Map.Construction", "Charter.Lift",
                         "Charter.Unit.Transversal", "Charter.Lower", "Charter.Counit.Transversal",
                         "Charter.Internal"):
            self.assertNotIn(assembly, lift_inverse)
        for outer in ("Charter.Internal", "Charter.Lower", "Charter.Counit.Transversal",
                      "Charter.Unit.Transversal", "Charter.Unit.WitnessConstruction",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(outer, lift)
        witness_lift = driver.dependency_order(modules, ["Charter.Lift.Witness"])
        for boundary in ("Charter.Lift", "Charter.Map.Ownership", "Charter.Owner.Witness",
                         "Atlas.Witness.Projection", "Charter.Lift.WitnessConstruction", "AtlasMap.Index"):
            self.assertIn(boundary, witness_lift)
        lift_construction = driver.dependency_order(modules, ["Charter.Lift.WitnessConstruction"])
        self.assertNotIn("Charter.Lift.Witness", lift_construction)
        self.assertNotIn("Charter.Map.Witness", lift_construction)
        self.assertNotIn("Charter.Map.WitnessConstruction", lift_construction)
        unit_observation = driver.dependency_order(modules, ["Charter.Unit.Observation"])
        for boundary in ("Charter.Unit.Construction", "Charter.Unit.Ordered"):
            self.assertIn(boundary, unit_observation)
        for outer in ("Charter.Map.Construction", "Charter.Map.Observation", "Charter.Lift",
                      "Charter.Unit.Transversal", "Charter.Unit.WitnessConstruction",
                      "Charter.Lower", "Charter.Counit.Transversal", "Charter.Internal"):
            self.assertNotIn(outer, unit_observation)
        lift_observation = driver.dependency_order(modules, ["Charter.Lift.Observation"])
        for boundary in ("Charter.Lift", "Charter.Map.Observation", "Charter.Unit.Observation"):
            self.assertIn(boundary, lift_observation)
        for outer in ("Charter.Lift.Witness", "Charter.Lift.WitnessConstruction", "Charter.Lower",
                      "Charter.Unit.Transversal", "Charter.Unit.WitnessConstruction",
                      "Charter.Counit.Transversal", "Charter.Internal"):
            self.assertNotIn(outer, lift_observation)
        unit_construction = driver.dependency_order(modules, ["Charter.Unit.Construction"])
        for boundary in ("Charter.Unit.Ordered", "Charter.Unit.Coverage", "AtlasTransposal.Element.Ownership"):
            self.assertIn(boundary, unit_construction)
        # The owned transposal projects its stored page domain. Only the
        # indexed Charter wrapper should project an object witness directly.
        self.assertIn("Atlas.Witness.Projection", modules["AtlasTransposal.Element.Ownership"][2])
        for name in unit_construction:
            if name.startswith("Charter.Unit."):
                self.assertNotIn("Atlas.Witness.Projection", modules[name][2])
        for outer in ("Charter.Unit.WitnessConstruction", "Charter.Unit.Transversal",
                      "AtlasMap.Index", "AtlasTransversal.Index",
                      "Charter.Map.Construction", "Charter.Lift", "Charter.Internal"):
            self.assertNotIn(outer, unit_construction)
        unit_witness = driver.dependency_order(modules, ["Charter.Unit.Transversal"])
        for boundary in ("Charter.Unit.Construction", "Charter.Unit.WitnessConstruction",
                         "AtlasMap.Index", "AtlasTransversal.Index", "Atlas.Witness.Projection"):
            self.assertIn(boundary, unit_witness)
        for outer in ("Charter.Map.Construction", "Charter.Map.WitnessConstruction",
                      "Charter.Lift", "Charter.Internal"):
            self.assertNotIn(outer, unit_witness)
        cache_image = driver.dependency_order(modules, ["Charter.Image"])
        action_forget = driver.dependency_order(modules, ["Charter.Map.Image.Forget"])
        image_equality = driver.dependency_order(modules, ["Charter.Image.Equality"])
        self.assertIn("Charter.Data", cache_image)
        self.assertIn("AtlasTransversal.Image.Payload", cache_image)
        self.assertIn("Charter.Image", action_forget)
        self.assertIn("Charter.Map.Image", action_forget)
        self.assertIn("Charter.Image", image_equality)
        for lower in (cache_image, action_forget, image_equality):
            for outer in ("AtlasTransversal.Internal", "Charter.Map.Morphism", "Charter.Map.Construction",
                          "Charter.Unit.Transversal", "Charter.Lift", "Charter.Internal"):
                self.assertNotIn(outer, lower)
        map_forget = driver.dependency_order(modules, ["Charter.Map.Forget"])
        identity_image = driver.dependency_order(modules, ["Charter.Functor.Identity"])
        composition_image = driver.dependency_order(modules, ["Charter.Functor.Composition"])
        for law in (identity_image, composition_image):
            self.assertIn("Charter.Map.Forget", law)
            self.assertIn("Charter.Image.Equality", law)
        self.assertIn("AtlasTransversal.Image.Symbolic", composition_image)
        self.assertNotIn("Charter.Functor.Identity", composition_image)
        native_composition = driver.dependency_order(modules, ["Charter.Image.Composition"])
        self.assertIn("Charter.Image.Composition", composition_image)
        for boundary in ("AtlasTransversal.Image.Symbolic", "Charter.Map.Ownership"):
            self.assertIn(boundary, native_composition)
        for outer in ("Charter.Allocation", "Charter.Map.Construction", "Charter.Map.Forget",
                      "Charter.Functor.Composition", "Charter.Lift", "Charter.Internal"):
            self.assertNotIn(outer, native_composition)
        lift_output = driver.dependency_order(modules, ["Charter.Lift.Output"])
        for boundary in ("Charter.Image.Composition", "Charter.Unit.Output", "Charter.Map.Forget"):
            self.assertIn(boundary, lift_output)
        for outer in ("Charter.Functor.Composition", "Charter.Functor.WitnessComposition",
                      "Charter.Lower", "Charter.Counit.Transversal", "Charter.Internal"):
            self.assertNotIn(outer, lift_output)
        lower_output = driver.dependency_order(modules, ["Charter.Lower.Output"])
        for boundary in ("Charter.Image.Composition", "Charter.Counit.Observation", "Charter.Lower"):
            self.assertIn(boundary, lower_output)
        for outer in ("Charter.Map.Construction", "Charter.Unit.Output", "Charter.Lift",
                      "Charter.Functor.Composition", "Charter.Internal"):
            self.assertNotIn(outer, lower_output)
        left_inverse = driver.dependency_order(modules, ["Charter.Hom.LeftInverse"])
        for boundary in ("Charter.Lift.Output", "Charter.Lower.Output"):
            self.assertIn(boundary, left_inverse)
        for outer in ("Charter.Lift.Witness", "Charter.Functor.Composition", "Charter.Internal"):
            self.assertNotIn(outer, left_inverse)
        right_inverse = driver.dependency_order(modules, ["Charter.Hom.RightInverse"])
        for boundary in ("Charter.Lift.Output", "Charter.Lower.Output", "Charter.Image.Equality"):
            self.assertIn(boundary, right_inverse)
        for outer in ("Charter.Hom.LeftInverse", "Charter.Lift.Witness",
                      "Charter.Functor.Composition", "Charter.Internal"):
            self.assertNotIn(outer, right_inverse)
        naturality_left = driver.dependency_order(modules, ["Charter.Hom.NaturalityLeft"])
        for boundary in ("Charter.Lift.Output", "Charter.Image.Composition", "Charter.Image.Equality"):
            self.assertIn(boundary, naturality_left)
        for outer in ("Charter.Lower", "Charter.Hom.LeftInverse", "Charter.Hom.RightInverse",
                      "Charter.Functor.Composition", "Charter.Internal"):
            self.assertNotIn(outer, naturality_left)
        naturality_right = driver.dependency_order(modules, ["Charter.Hom.NaturalityRight"])
        for boundary in ("Charter.Lift.Output", "Charter.Map.Forget", "Charter.Image.Composition"):
            self.assertIn(boundary, naturality_right)
        for outer in ("Charter.Lower", "Charter.Hom.LeftInverse", "Charter.Hom.RightInverse",
                      "Charter.Hom.NaturalityLeft", "Charter.Functor.Composition", "Charter.Internal"):
            self.assertNotIn(outer, naturality_right)
        for boundary in ("Charter.Map.Observation", "Charter.Map.Morphism", "Charter.Map.Image.Forget"):
            self.assertIn(boundary, map_forget)
        for outer in ("Charter.Lift", "Charter.Lift.Witness", "Charter.Unit.Transversal",
                      "Charter.Lower", "Charter.Counit.Transversal", "Charter.Internal"):
            self.assertNotIn(outer, map_forget)
            self.assertNotIn(outer, identity_image)
            self.assertNotIn(outer, composition_image)
        for boundary in ("Charter.Lift", "AtlasMap.Index", "AtlasTransversal.Index",
                         "Atlas.Witness.Projection"):
            self.assertIn(boundary, lift_construction)
        for outer in ("Charter.Internal", "Charter.Lower", "Charter.Counit.Transversal",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(outer, witness_lift)
        witness_map = driver.dependency_order(modules, ["Charter.Map.Witness"])
        witness_construction = driver.dependency_order(modules, ["Charter.Map.WitnessConstruction"])
        witness_observation = driver.dependency_order(modules, ["Charter.Map.WitnessObservation"])
        self.assertIn("Charter.Map.Witness", witness_observation)
        self.assertIn("Charter.Map.WitnessConstruction", witness_observation)
        witness_identity = driver.dependency_order(modules, ["Charter.Functor.WitnessIdentity"])
        lift_witness_observation = driver.dependency_order(modules, ["Charter.Lift.WitnessObservation"])
        for boundary in ("Charter.Lift.Witness", "Charter.Lift.WitnessConstruction",
                         "AtlasMap.Index", "AtlasTransversal.Index"):
            self.assertIn(boundary, lift_witness_observation)
        for outer in ("Charter.Lower", "Charter.Counit.Transversal", "Charter.Internal",
                      "Charter.Functor.WitnessIdentity", "Charter.Functor.WitnessComposition"):
            self.assertNotIn(outer, lift_witness_observation)
        counit_observation = driver.dependency_order(modules, ["Charter.Counit.Observation"])
        materialized_data = driver.dependency_order(modules, ["AtlasTransversal.Image.Observation"])
        unit_output = driver.dependency_order(modules, ["Charter.Unit.Output"])
        self.assertIn("AtlasTransversal.Image.Observation", counit_observation)
        self.assertIn("AtlasTransversal.Image.Observation", unit_output)
        for boundary in ("Charter.Unit.Observation", "Charter.Unit.Image", "Charter.Unit.Construction"):
            self.assertIn(boundary, unit_output)
        for outer in ("Charter.Unit.Construction", "Charter.Counit", "Charter.Map.Construction",
                      "Charter.Lift", "Charter.Lower", "Charter.Internal"):
            self.assertNotIn(outer, materialized_data)
        for outer in ("Charter.Map.Construction", "Charter.Counit", "Charter.Lift",
                      "Charter.Lower", "Charter.Internal"):
            self.assertNotIn(outer, unit_output)
        for boundary in ("Charter.Counit", "Charter.Counit.Transversal", "AtlasTransversal"):
            self.assertIn(boundary, counit_observation)
        for outer in ("Charter.Map.Construction", "Charter.Map.Witness", "Charter.Lift",
                      "Charter.Lower", "Charter.Internal", "Charter.Functor.WitnessComposition"):
            self.assertNotIn(outer, counit_observation)
        self.assertIn("Charter.Functor.Identity", witness_identity)
        self.assertIn("Charter.Map.WitnessObservation", witness_identity)
        self.assertIn("AtlasTransversal.Index.Laws", witness_identity)
        for outer in ("Charter.Functor.Composition", "Charter.Internal", "Charter.Lower",
                      "Charter.Lift", "Charter.Unit.Transversal"):
            self.assertNotIn(outer, witness_identity)
        witness_composition = driver.dependency_order(modules, ["Charter.Functor.WitnessComposition"])
        for boundary in ("Charter.Functor.Composition", "Charter.Map.WitnessObservation",
                         "AtlasTransversal.Index.Laws"):
            self.assertIn(boundary, witness_composition)
        for outer in ("Charter.Functor.Identity", "Charter.Functor.WitnessIdentity",
                      "Charter.Internal", "Charter.Lower", "Charter.Lift", "Charter.Unit.Transversal"):
            self.assertNotIn(outer, witness_composition)
        for outer in ("Charter.Functor.Identity", "Charter.Functor.Composition", "Charter.Internal",
                      "Charter.Lower", "Charter.Lift", "Charter.Unit.Transversal"):
            self.assertNotIn(outer, witness_observation)
        for boundary in ("Charter.Map.Construction", "AtlasTransversal.Index", "Atlas.Witness.Projection",
                         "Charter.Map.WitnessDomain", "Charter.Owner.Witness"):
            self.assertIn(boundary, witness_construction)
        for outer in ("AtlasTransversalMap", "Charter.Map.Witness", "Charter.Internal", "Charter.Lift",
                      "Charter.Lift.Witness", "Charter.Lower", "Charter.Counit.Transversal",
                      "Charter.Unit.Transversal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(outer, witness_construction)
        for boundary in ("Charter.Map.Construction", "Charter.Map.WitnessDomain",
                         "Charter.Object", "Charter.Owner.Witness", "Charter.Map.WitnessConstruction"):
            self.assertIn(boundary, witness_map)
        for outer in ("Charter.Internal", "Charter.Lower", "Charter.Counit.Transversal",
                      "Charter.Unit.Transversal", "Charter.Lift", "Charter.Lift.Witness"):
            self.assertNotIn(outer, witness_map)
        witness_domain = driver.dependency_order(modules, ["Charter.Map.WitnessDomain"])
        for heavy in ("Charter.Map.Component", "Charter.Map.Morphism", "Charter.Map.Construction",
                      "Charter.Coverage", "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(heavy, witness_domain)
        for inverse_module in ("AtlasTransposal.Objects.Preimage", "Charter.Map.Preimage"):
            self.assertNotIn(inverse_module, mapped_order)
        for closure in (elements, objects, inverse, order, construction, ordered_construction):
            for assembly in ("AtlasTransversal.Internal", "Charter.Map.Hom", "Charter.Map.Morphism",
                             "Charter.Internal", "StableAtlasTransversal.Internal"):
                self.assertNotIn(assembly, closure)

    def test_charted_mapping_insertion_stays_outside_data_and_unit_closures(self):
        modules = driver.source_modules()
        insertion = driver.dependency_order(modules, ["Charter.Map.Insertion"])
        self.assertIn("Charter.Data", insertion)
        for heavy in ("Charter.Allocation", "Charter.Coverage", "Charter.Internal",
                      "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, insertion)
        for target in ("Charter.Data", "Charter.Unit.Transversal", "Charter.Counit.Transversal"):
            self.assertNotIn("Charter.Map.Insertion", driver.dependency_order(modules, [target]))
        component = driver.dependency_order(modules, ["Charter.Map.Component"])
        self.assertIn("Charter.Map.Insertion", component)
        self.assertIn("Atlas.Morphism", component)
        for heavy in ("Charter.Allocation", "Charter.Coverage", "Charter.Internal",
                      "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, component)
        allocated = driver.dependency_order(modules, ["Charter.Insertion"])
        self.assertIn("Charter.Allocation", allocated)
        for unrelated in ("Charter.Map.Component", "Charter.Map.Insertion", "Charter.Coverage",
                          "Charter.Internal", "AtlasTransversal.Internal",
                          "StableAtlasTransversal.Internal"):
            self.assertNotIn(unrelated, allocated)
        action = driver.dependency_order(modules, ["Charter.Map.Action"])
        self.assertIn("Charter.Map.Component", action)
        self.assertIn("Charter.Insertion", action)
        for heavy in ("Charter.Coverage", "Charter.Internal", "AtlasTransversal.Internal",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, action)

    def test_target_index_restoration_keeps_composition_and_charter_out(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["AtlasTransversal.Index.Target"])
        self.assertIn("AtlasTransversal.Index", closure)
        for unrelated in ("AtlasTransversal.Index.Laws", "Charter.Lower", "Charter.Lift",
                          "Charter.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_public_lower_observation_does_not_pull_in_lift_or_hom_laws(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Lower.WitnessObservation"])
        for required in ("AtlasTransversal.Index.Target", "Charter.Lower", "Charter.Image.Composition"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Lift", "Charter.Hom.LeftInverse", "Charter.Hom.RightInverse",
                          "Charter.Hom.NaturalityLeft", "Charter.Hom.NaturalityRight", "Charter.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_public_hom_right_inverse_reuses_only_its_raw_law_and_witness_bridges(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Hom.WitnessRightInverse"])
        for required in ("Charter.Hom.RightInverse", "Charter.Lift.WitnessObservation",
                         "Charter.Lower.WitnessObservation", "AtlasTransversal.Index.Target"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Hom.LeftInverse", "Charter.Hom.WitnessLeftInverse",
                          "Charter.Hom.NaturalityLeft", "Charter.Hom.NaturalityRight",
                          "Charter.Lift.WitnessOutput", "Charter.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_public_source_naturality_keeps_inverse_and_target_laws_out(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Hom.WitnessNaturalityLeft"])
        for required in ("Charter.Hom.NaturalityLeft", "Charter.Lift.WitnessObservation",
                         "AtlasTransversal.Index.Laws", "Charter.Image.Composition"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Lower", "Charter.Hom.LeftInverse", "Charter.Hom.RightInverse",
                          "Charter.Hom.WitnessRightInverse", "Charter.Hom.NaturalityRight",
                          "Charter.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_public_target_naturality_keeps_source_and_inverse_laws_out(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Hom.WitnessNaturalityRight"])
        for required in ("Charter.Hom.NaturalityRight", "Charter.Lift.WitnessObservation",
                         "Charter.Map.WitnessObservation", "Charter.Map.WitnessDomain",
                         "AtlasTransversal.Index.Laws"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Lower", "Charter.Hom.LeftInverse", "Charter.Hom.RightInverse",
                          "Charter.Hom.NaturalityLeft", "Charter.Hom.WitnessNaturalityLeft",
                          "Charter.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_charter_adjunction_assembles_public_laws_without_the_outer_facade(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Adjunction"])
        for required in ("Charter.Hom.WitnessLeftInverse", "Charter.Hom.WitnessRightInverse",
                         "Charter.Hom.WitnessNaturalityLeft", "Charter.Hom.WitnessNaturalityRight"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Internal", "StableAtlasTransversal.Internal", "DominionInclusion.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_public_hom_left_inverse_reuses_only_its_raw_law_and_witness_bridge(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Hom.WitnessLeftInverse"])
        for required in ("Charter.Hom.LeftInverse", "Charter.Lift.WitnessObservation", "Charter.Lower"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Hom.RightInverse", "Charter.Hom.NaturalityLeft",
                          "Charter.Hom.NaturalityRight", "Charter.Lift.WitnessOutput", "Charter.Internal"):
            self.assertNotIn(unrelated, closure)

    def test_witnessed_lift_output_reuses_raw_proof_without_outer_hom_laws(self):
        modules = driver.source_modules()
        closure = driver.dependency_order(modules, ["Charter.Lift.WitnessOutput"])
        for required in ("Charter.Lift.Output", "Charter.Lift.WitnessObservation", "AtlasTransversal.Index"):
            self.assertIn(required, closure)
        for unrelated in ("Charter.Lower", "Charter.Hom.LeftInverse", "Charter.Hom.RightInverse",
                          "Charter.Hom.NaturalityLeft", "Charter.Hom.NaturalityRight",
                          "Charter.Internal", "Charter.Functor.Composition"):
            self.assertNotIn(unrelated, closure)

    def test_unit_checks_keep_coverage_and_assembly_separate(self):
        modules = driver.source_modules()
        unit = driver.dependency_order(modules, ["Charter.Unit.Ordered"])
        self.assertIn("Charter.Unit.Action", unit)
        self.assertIn("Charter.Unit.Component", unit)
        self.assertIn("AtlasTransposal.Element.Reindex", unit)
        for heavy in ("Charter.Internal", "Charter.Coverage", "AtlasTransversal.Internal",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, unit)
        relabel = driver.dependency_order(modules, ["AtlasTransposal.Element.Reindex"])
        self.assertNotIn("AtlasTransposal.Internal", relabel)
        self.assertNotIn("OrderedAtlasTransposal.Internal", relabel)
        coverage = driver.dependency_order(modules, ["Charter.Unit.Coverage"])
        self.assertIn("Charter.Coverage", coverage)
        self.assertNotIn("Charter.Internal", coverage)
        self.assertNotIn("AtlasTransversal.Internal", coverage)
        assembly = driver.dependency_order(modules, ["Charter.Unit.Transversal"])
        self.assertIn("AtlasTransversal.Internal", assembly)
        self.assertNotIn("Charter.Internal", assembly)

    def test_application_proofs_do_not_invalidate_runtime_transversals(self):
        modules = driver.source_modules()
        runtime = driver.dependency_order(modules, ["AtlasTransversal.Internal"])
        self.assertNotIn("AtlasTransversal.Image.Application", runtime)
        coverage = driver.dependency_order(modules, ["Charter.Counit.Coverage"])
        self.assertIn("AtlasTransversal.Image.Application", coverage)
        self.assertNotIn("AtlasTransversal.Internal", coverage)
        assembly = driver.dependency_order(modules, ["Charter.Counit.Transversal"])
        self.assertIn("AtlasTransversal.Internal", assembly)
        self.assertIn("Charter.Counit.Coverage", assembly)


if __name__ == "__main__":
    unittest.main()
