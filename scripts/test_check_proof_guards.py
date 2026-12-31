"""Check that batching cannot turn partial or unrelated failures into a pass."""
import unittest
import ast
from collections import Counter
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch

import check_proof_guards as guards
import check_liquid_modules as liquid
from check_proof_guards import missing_rejections, guard_batch, guard_batches, independent_guard, public_observation_guard


GUARD = """
{-@ proofGuard :: () -> {v:() | False} @-}
proofGuard :: () -> ()
proofGuard value = value
"""


class BatchedGuardTests(unittest.TestCase):
    def test_presheaf_client_requires_both_concrete_middle_actions(self):
        source = guards.PRESHEAF_HOM_PUBLIC_SOURCE
        cases = guards.PRESHEAF_HOM_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("presheafSource g == Just q", baseline.source)
        self.assertIn("presheafTarget f == Just p", baseline.source)
        self.assertIn("not (presheafCompatible h)", baseline.source)
        for side, omitted, kept in (("first", "presheafTarget f", "presheafSource g"),
                                    ("second", "presheafSource g", "presheafTarget f")):
            direct = cases[f"presheaf hom requires {side} concrete middle"]
            self.assertNotIn(omitted + " == Just m", direct)
            self.assertIn(kept + " == Just m", direct)
            self.assertIn("proofGuard _ _ _ = composeDataTransformationHoms", direct)
        for side, arrow in (("left", "f"), ("right", "g")):
            self.assertIn(f"h /= {arrow}", cases[f"presheaf hom retains {side} unit path"])

    def test_confederation_arrows_share_a_baseline_and_keep_individual_rejections(self):
        source = guards.CONFEDERATION_ARROW_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_COMPONENT_GUARDS | guards.CONFEDERATION_HOM_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 35))
        self.assertEqual(baseline.source, source)
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertEqual(len(batch.spans), 35)
        self.assertEqual(source.count('module '), 1)

    def test_confederation_hom_checks_the_two_selections_independently(self):
        cases = guards.CONFEDERATION_HOM_GUARDS
        source = guards.CONFEDERATION_ARROW_PUBLIC_SOURCE
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 18))
        self.assertIn("observedFamily = atlasConfederationHom", baseline.source)
        self.assertIn("observedPath = mapAtlasConfederationComponent", baseline.source)
        self.assertEqual(len(batch.spans), 17)
        for name, weakened, retained in (("callback source", "s tag", "t (tags tag)"),
                                          ("mapped callback target", "t (tags tag)", "s tag")):
            body = cases["confederation hom checks " + name]
            self.assertNotIn("atlasConfederationComponent " + weakened, body)
            self.assertIn("atlasConfederationComponent " + retained, body)
            self.assertIn("proofGuard = atlasConfederationHom", body)
        middle = cases["confederation hom requires common middle family"]
        self.assertIn("confederationCompatible f && confederationCompatible g", middle)
        self.assertNotIn("confederationTarget f == confederationSource g", middle)

    def test_component_guards_reject_wrong_joins_before_identity_removal(self):
        source = guards.CONFEDERATION_ARROW_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_COMPONENT_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 18))
        self.assertIn("observedComposition = composeAtlasConfederationComponentHoms", baseline.source)
        self.assertIn("observedFold = foldAtlasConfederationComponentHom", baseline.source)
        self.assertEqual(len(batch.spans), 18)
        for side in ("left", "right"):
            body = cases[f"confederation component requires the middle before removing a {side} identity"]
            self.assertIn("middle:{AtlasConfederationComponent | True}", body)
            self.assertIn("composeAtlasConfederationComponentHoms", body)
            self.assertIn("identityAtlasConfederationComponentHom middle", body)
        for kind in ("identity", "primitive", "composition"):
            for field in ("source", "target", "count"):
                body = cases[f"confederation component retains {kind} {field}"]
                self.assertEqual(body.count("/="), 1)

    def test_type_guards_skip_only_plugin_activation(self):
        source = '#include "../LiquidPlugin.h"\n#ifdef DATRA_LIQUID\n#include "Other.h"\n#endif\nimport Atlas\n'
        self.assertEqual(guards.type_guard_source(source, "proofGuard = coerce"),
                         '\n#ifdef DATRA_LIQUID\n#include "Other.h"\n#endif\nimport Data.Coerce (coerce)\nimport Atlas\n')
        self.assertNotIn("LiquidPlugin.h", guards.type_guard_source(guards.CONFEDERATION_PRESENTATION_PUBLIC_SOURCE, ""))

    def test_confederation_guard_checks_each_inverse_and_branch(self):
        source = guards.CONFEDERATION_PRESENTATION_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_PRESENTATION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertIn('#include "LiquidPlugin.h"', baseline.source)
        self.assertIn("observedBuild = atlasConfederation", baseline.source)
        self.assertEqual(len(batch.spans), 16)
        duplicate = cases["confederation tree cannot duplicate a leaf under two tags"]
        omitted = cases["confederation tree cannot omit a leaf during reindexing"]
        self.assertNotIn("toIndex (toPath i) == i", duplicate)
        self.assertIn("toPath (toIndex p) == p", duplicate)
        self.assertIn("toIndex (toPath i) == i", omitted)
        self.assertNotIn("toPath (toIndex p) == p", omitted)
        for side in ("left", "right"):
            body = cases[f"confederation tree retains the {side} member"]
            self.assertIn(f"result /= atlasMergePresentationComponent {side} tag", body)
            self.assertIn(f"({side.title()} tag)", body)

    def test_merge_allocation_guards_vary_one_observation_at_a_time(self):
        source = guards.MERGE_ACTION_PUBLIC_SOURCE
        cases = list(guards.MERGE_ACTION_GUARDS.items())
        baseline, batch = guards.guard_checks(source, guard_batches(source, cases, 16))
        self.assertIn("observedMerge = atlasMerge", baseline.source)
        observations = [body for _, body in cases if "proofGuard = atlasMerge" in body]
        self.assertEqual(len(set(observations)), 5)
        for body in observations:
            self.assertEqual(body.count(" /= "), 1)
            self.assertEqual(body.count(" == "), 4)
            self.assertIn(body.replace(" /= ", " == ").replace("proofGuard", "observedMerge").strip(), source)
        self.assertEqual(len(batch.spans), len(cases))

    def test_charted_owning_lookup_checks_each_owner_and_raw_result(self):
        source = guards.CHARTER_OBJECT_PREIMAGE_PUBLIC_SOURCE
        cases = list(guards.CHARTER_OBJECT_PREIMAGE_PUBLIC_GUARDS.items())
        baseline, batch = guards.guard_checks(source, guard_batches(source, cases, 16))
        self.assertIn("observedOwning = chartOwnedObjectPreimage", baseline.source)
        self.assertIn("ownedTransposalElementOwner candidate /= atlasOwner (chartAtlas source)", batch.source)
        self.assertIn("ownedTransposalPreimageRaw result /= chartObjectPreimage", batch.source)
        weakened = guards.CHARTER_OBJECT_PREIMAGE_PUBLIC_GUARDS[
            "charted object preimage owning lookup requires the charted target owner"]
        self.assertNotIn("ownedTransposalElementOwner element", weakened)
        self.assertIn("ownedTransposalElementOwner candidate == atlasOwner (chartAtlas source)", weakened)
        self.assertIn("ownedTransposalPreimageRaw result == chartObjectPreimage", weakened)

    def test_covered_consumer_checks_each_matching_condition_separately(self):
        source = guards.COVERED_CONSUMER_PUBLIC_SOURCE
        cases = guards.COVERED_CONSUMER_PUBLIC_GUARDS
        conditions = {
            "the source owner": "atlasOwner (coveredActionSource action)",
            "the target owner": "atlasOwner (coveredActionOwner action)",
            "the actual morphism": "materializedMorphismIdentity (coveredConsumerMorphism consumer)",
        }
        for removed in conditions:
            case = cases["covered consumer mapped elimination requires " + removed]
            for key, condition in conditions.items():
                self.assertEqual(condition in case, key != removed)
            self.assertIn("useMappedCoveredAction consumer action", case)
            self.assertIn("-> result<p>", case)
        for branch in ("identity", "mapped elimination"):
            case = cases[f"covered consumer {branch} retains the result refinement"]
            self.assertNotIn("(result<p>)", case)
            self.assertIn("-> result<p>", case)
        self.assertIn("nativeCoveredConsumer source target consumer", source)

    def test_covered_clients_use_one_baseline_and_one_batch_per_module(self):
        for source, cases in (
            (guards.COVERED_CONSUMER_PUBLIC_SOURCE, guards.COVERED_CONSUMER_PUBLIC_GUARDS),
            (guards.TRANSVERSAL_COVERAGE_COMPOSITION_SOURCE, guards.TRANSVERSAL_COVERAGE_COMPOSITION_GUARDS),
            (guards.TRANSVERSAL_PUBLIC_SOURCE, guards.TRANSVERSAL_PUBLIC_GUARDS),
        ):
            batches = guard_batches(source, list(cases.items()), guards.DEFAULT_BATCH_SIZE)
            baseline, mutations = guards.guard_checks(source, batches)
            self.assertEqual(baseline.source, source)
            self.assertTrue(mutations.public_batch)
            self.assertEqual([name for name, _, _ in mutations.spans], list(cases))

    def test_transversal_owner_case_drops_only_the_owner_agreement(self):
        source = guards.TRANSVERSAL_PUBLIC_SOURCE
        case = guards.TRANSVERSAL_PUBLIC_GUARDS[
            "owned transversal elimination cannot replace the certified target"]
        agreement = "atlasOwner other == atlasTransversalCoveredTargetOwner owner arrow"
        self.assertIn(agreement, source)
        self.assertNotIn(agreement, case)
        self.assertIn("coveredPageElementValid owner source", case)
        self.assertIn("withAtlasTransversalCoveredImage owner arrow source (checkCoveredOwner other)", case)
        self.assertIn("coveredPageElementValid other image", source)

    def test_indexed_image_guard_checks_the_original_witness_and_insertion(self):
        source = guards.TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE
        cases = list(guards.TRANSVERSAL_IMAGE_INDEX_PUBLIC_GUARDS.items())
        baseline, batch = guards.guard_checks(source, guard_batches(source, cases, 20))
        self.assertIn("atlasOwner owner == atlasWitnessOwner actual", baseline.source)
        self.assertIn("mapOrderedAtlasTransposalData actual arrow source", baseline.source)
        self.assertIn("transversalDatumImage actual owner arrow otherSource datum witness", batch.source)
        self.assertIn("transversalDatumImage actual owner arrow source otherDatum witness", batch.source)
        self.assertIn("result /= acceptedTransversalImage", batch.source)
        self.assertIn("result /= transversalImageWitnessCovers", batch.source)
        self.assertEqual([name for name, _, _ in batch.spans], [name for name, _ in cases])

    def test_image_action_and_normalization_share_the_same_public_client(self):
        source = guards.ACTION_IMAGE_PUBLIC_SOURCE
        cases = list(guards.ACTION_IMAGE_PUBLIC_GUARDS.items())
        baseline, batch = guards.guard_checks(source, guard_batches(source, cases, 27))
        self.assertEqual(Counter(name.split()[0] for name, _ in cases),
                         {"composite": 7, "normalized": 8, "evaluated": 11})
        self.assertIn("observedCompositePayload = compositeTransversalPayload", baseline.source)
        self.assertIn("observedNormalizedCompositePayload = normalizedCompositePayload", baseline.source)
        self.assertIn("observedCompositeImage = compositeActionTransversalImage", baseline.source)
        self.assertEqual([name for name, _, _ in batch.spans], [name for name, _ in cases])

    def test_coalition_observers_batch_at_the_public_boundary(self):
        clients = (
            (guards.COALITION_PUBLIC_SOURCE, guards.COALITION_PUBLIC_GUARDS),
            (guards.COALITION_ELEMENT_PUBLIC_SOURCE, guards.COALITION_ELEMENT_PUBLIC_GUARDS),
            (guards.COALITION_TRANSPORT_PUBLIC_SOURCE, guards.COALITION_TRANSPORT_PUBLIC_GUARDS),
            (guards.COALITION_COMPLETE_IMAGE_PUBLIC_SOURCE, guards.COALITION_COMPLETE_IMAGE_PUBLIC_GUARDS),
        )
        for source, laws in clients:
            with self.subTest(module=source.split("module ")[1].split()[0]):
                cases = list(laws.items())
                self.assertIn("import Coalition.Element\n", source)
                self.assertNotIn("import Coalition.Element.", source)
                self.assertNotIn("Internal.", source)
                self.assertTrue(all("Internal." not in body for _, body in cases))
                baseline, batch = guards.guard_checks(source, guard_batches(source, cases, 24))
                self.assertEqual(baseline.spans, [])
                self.assertEqual([name for name, _, _ in batch.spans], list(laws))
                self.assertTrue(batch.public_batch)

    def test_private_coalition_reconstruction_stays_isolated(self):
        source = guards.COALITION_ELEMENT_SOURCE.read_text()
        cases = list(guards.COALITION_ELEMENT_GUARDS.items())
        self.assertTrue(any("Internal.coalitionElement" in body for _, body in cases))
        checks = list(guards.guard_checks(source, guard_batches(source, cases, 24)))
        self.assertEqual(len(checks), len(cases))
        self.assertTrue(all(not check.public_batch for check in checks))

    def test_public_fixtures_cannot_shadow_existing_coverage(self):
        tree = ast.parse(Path(guards.__file__).read_text())
        names = [target.id for node in tree.body if isinstance(node, ast.Assign)
                 for target in node.targets if isinstance(target, ast.Name)
                 and target.id.endswith(("_PUBLIC_SOURCE", "_PUBLIC_GUARDS"))
                 and not any(isinstance(value, ast.Name) and value.id == target.id
                             for value in ast.walk(node.value))]
        duplicates = [name for name, count in Counter(names).items() if count > 1]
        self.assertEqual(duplicates, [])

    def setUp(self):
        self.source = "module ExamplePublicGuard where\n"
        self.text, self.spans = guard_batch(
            self.source, [("first", GUARD), ("second", GUARD)])
        self.target = "/tmp/Example.hs"

    def error(self, line, message="Liquid Type Mismatch"):
        return f"{self.target}:{line}:1: error:\n{message}\n"

    def test_requires_each_distinct_case(self):
        first, second = (span[1] + 1 for span in self.spans)
        complete = self.error(first) + self.error(second)
        self.assertEqual(missing_rejections(1, complete, self.target, self.spans), [])
        self.assertEqual(missing_rejections(1, "\x1b[0m" + complete, self.target, self.spans), [])
        self.assertEqual(missing_rejections(0, complete, self.target, self.spans), ["first", "second"])
        self.assertEqual(missing_rejections(1, self.error(first), self.target, self.spans), ["second"])
        self.assertEqual(missing_rejections(1, self.error(first) * 2, self.target, self.spans), ["second"])
        self.assertEqual(missing_rejections(1, self.error(second), self.target, self.spans), ["first"])

    def test_rejects_baseline_and_backend_errors(self):
        first, second = (span[1] + 1 for span in self.spans)
        complete = self.error(first) + self.error(second)
        for status, output in (
            (1, complete + self.error(1)),
            (1, self.error(first) + self.error(second, "Unbound symbol")),
            (1, "compiler crashed"),
            (-11, complete),
            (1, complete + "LIQUID: ERROR"),
            (1, complete + "<no location info>: error: solver failed"),
            (1, complete + "/tmp/Support.hs:1:1: error:\nLiquid Type Mismatch\n"),
        ):
            with self.subTest(status=status, output=output):
                self.assertEqual(missing_rejections(status, output, self.target, self.spans),
                                 ["first", "second"])

    def test_spans_and_names_are_independent(self):
        lines = self.text.splitlines()
        self.assertTrue(self.text.startswith(self.source))
        for index, (_, start, end) in enumerate(self.spans):
            block = "\n".join(lines[start - 1:end])
            self.assertEqual(block.count(f"proofGuardCase{index}"), 3)
            self.assertNotIn(f"proofGuardCase{1 - index}", block)
        self.assertLess(self.spans[0][2], self.spans[1][1])

    def test_extra_declarations_are_not_batched(self):
        self.assertTrue(independent_guard(GUARD))
        self.assertFalse(independent_guard(GUARD + "helper :: ()\nhelper = ()\n"))
        self.assertFalse(independent_guard("{-@ reflect proofGuard @-}\n" + GUARD))
        self.assertFalse(independent_guard("#if FLAG\n" + GUARD + "#endif\n"))
        with self.assertRaises(ValueError):
            guard_batch(self.source, [("dependent", GUARD + "helper = ()\n")])

    def test_mixed_fixture_batches_only_independent_cases(self):
        isolated = GUARD + "helper = ()\n"
        cases = [("first", GUARD), ("second", GUARD), ("isolated", isolated),
                 ("third", GUARD), ("fourth", GUARD), ("last", GUARD)]
        batches = guard_batches(self.source, cases, 2)
        self.assertEqual([(batch, [name for name, _ in items]) for batch, items in batches],
                         [(True, ["first", "second"]), (False, ["isolated"]),
                          (True, ["third", "fourth"]), (False, ["last"])])
        self.assertEqual([case for _, items in batches for case in items], cases)
        self.assertTrue(all(not batch for batch, _ in guard_batches(self.source, cases, 1)))
        self.assertTrue(all(not batch for batch, _ in guard_batches("module Production where\n", cases, 8)))

    def test_transversal_map_projections_share_a_checked_baseline(self):
        source = guards.TRANSVERSAL_MAP_PUBLIC_SOURCE
        cases = list(guards.TRANSVERSAL_MAP_PUBLIC_GUARDS.items())
        checks = list(guards.guard_checks(source, guard_batches(source, cases, 27)))
        self.assertEqual([len(check.spans) for check in checks], [0, 27])
        for field in ("Object", "Hom"):
            self.assertIn(f"atlasTransversalMapInclusion{field} atlasTransversalMapInclusionFunctor", source)
        for observation in ("result /= atlasTransversalPreimage", "image /= mapAtlasTransversalData",
                            "result /= mapAtlasTransversalCoveredPageElement"):
            self.assertIn(observation, checks[1].source)

    def test_total_map_observations_share_a_checked_baseline(self):
        source = guards.TOTAL_MAP_PUBLIC_SOURCE
        cases = list(guards.TOTAL_MAP_PUBLIC_GUARDS.items())
        self.assertEqual(len(cases), 12)
        checks = list(guards.guard_checks(source, guard_batches(source, cases, 16)))
        self.assertEqual([len(check.spans) for check in checks], [0, 12])
        self.assertIn("totalAtlasMapUnderlying (totalAtlasMap owner singleton)", checks[0].source)
        self.assertIn("proofGuard = totalAtlasMap", cases[-2][1])
        self.assertIn("totalAtlasMap owner unchecked", cases[-1][1])
        self.assertIn("totalAtlasMapEliminate owner singleton selectedDatumAt", checks[0].source)
        self.assertIn("withTotalAtlasMap (totalAtlasMap owner singleton) selectedDatumAt region", checks[0].source)
        for observation in ("/= owner", "/= useMap owner singleton", "/= Just (singletonDominionValue"):
            self.assertIn(observation, checks[1].source)

    def test_materialized_output_clients_keep_separate_positive_baselines(self):
        for source, cases in (
            (guards.COALITION_ACTION_PUBLIC_SOURCE, guards.COALITION_ACTION_PUBLIC_GUARDS),
            (guards.MAPPED_COALITION_IMAGE_PUBLIC_SOURCE, guards.MAPPED_COALITION_IMAGE_PUBLIC_GUARDS),
            (guards.TRANSVERSAL_MATERIALIZED_DATA_PUBLIC_SOURCE,
             guards.TRANSVERSAL_MATERIALIZED_DATA_PUBLIC_GUARDS),
            (guards.CHARTER_UNIT_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_UNIT_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_COUNIT_OBSERVATION_PUBLIC_SOURCE, guards.CHARTER_COUNIT_OBSERVATION_PUBLIC_GUARDS),
            (guards.CHARTER_NATIVE_COMPOSITION_PUBLIC_SOURCE, guards.CHARTER_NATIVE_COMPOSITION_PUBLIC_GUARDS),
            (guards.CHARTER_LIFT_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_LIFT_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_LOWER_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_LOWER_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_LEFT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_LEFT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_RIGHT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_RIGHT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_NATURALITY_LEFT_PUBLIC_SOURCE, guards.CHARTER_HOM_NATURALITY_LEFT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_LEFT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_LEFT_INVERSE_PUBLIC_GUARDS),
            (guards.TRANSVERSAL_TARGET_INDEX_PUBLIC_SOURCE, guards.TRANSVERSAL_TARGET_INDEX_PUBLIC_GUARDS),
            (guards.CHARTER_LOWER_WITNESS_OBSERVATION_PUBLIC_SOURCE, guards.CHARTER_LOWER_WITNESS_OBSERVATION_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_RIGHT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_RIGHT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_NATURALITY_LEFT_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_NATURALITY_LEFT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_NATURALITY_RIGHT_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_NATURALITY_RIGHT_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_LEFT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_LEFT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_RIGHT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_RIGHT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_NATURALITY_LEFT_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_NATURALITY_LEFT_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_NATURALITY_RIGHT_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_NATURALITY_RIGHT_PUBLIC_GUARDS),
            (guards.CHARTER_LIFT_WITNESS_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_LIFT_WITNESS_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_NATURALITY_RIGHT_PUBLIC_SOURCE, guards.CHARTER_HOM_NATURALITY_RIGHT_PUBLIC_GUARDS),
        ):
            with self.subTest(source=source.split("module ", 1)[1].split()[0]):
                batches = guard_batches(source, list(cases.items()), 16)
                self.assertEqual(len(batches), 1)
                self.assertTrue(batches[0][0])
                self.assertEqual(len(batches[0][1]), len(cases))

    def test_coalition_owner_guard_changes_only_the_target(self):
        original = guards.COALITION_ACTION_PUBLIC_SOURCE
        wrong = guards.COALITION_ACTION_PUBLIC_GUARDS[
            "owned coalition mapping cannot substitute the retained target"]
        self.assertIn("withMappedCoalitionElement owner arrow source (coveredAtOwner other)", wrong)
        self.assertIn("coalitionOwnersAgree actual other element", original)
        self.assertIn("other:{Atlas ta ts td to tf | True}", wrong)
        restored = wrong.replace("proofGuard", "observedCoveredCoalition").replace(
            "| True}", "| atlasOwner other == atlasTransversalCoveredTargetOwner owner arrow}")
        self.assertIn(restored, original)
        direct = guards.COALITION_ACTION_PUBLIC_GUARDS[
            "owned coalition mapping cannot reuse validity at another owner"]
        self.assertIn("PublicCoalitionValid actual element", direct)
        self.assertIn("= coalitionCoveredElement other element", direct)

    def test_adjunction_clients_use_the_exported_refined_methods(self):
        for suffix, function, method in (
            ("LEFT_INVERSE", "chartHomEquivLeftInverse", "cartographyLeftInverseLaw"),
            ("RIGHT_INVERSE", "chartHomEquivRightInverse", "cartographyRightInverseLaw"),
            ("NATURALITY_LEFT", "chartHomEquivNaturalityLeft", "cartographyNaturalityLeftLaw"),
            ("NATURALITY_RIGHT", "chartHomEquivNaturalityRight", "cartographyNaturalityRightLaw"),
        ):
            with self.subTest(method=method):
                source = getattr(guards, f"CHARTER_ADJUNCTION_{suffix}_PUBLIC_SOURCE")
                cases = getattr(guards, f"CHARTER_ADJUNCTION_{suffix}_PUBLIC_GUARDS")
                call = f"= {method} cartographyAdjunction"
                self.assertIn(f"import Charter.Adjunction (cartographyAdjunction, {method})", source)
                self.assertIn(call, source)
                self.assertNotIn(f"= {function}", source)
                for case in cases.values():
                    self.assertIn(call, case)
                    self.assertNotIn(f"= {function}", case)

    def test_domanial_clients_use_the_exported_tuple_and_certified_lookup(self):
        source = guards.DOMANIAL_HOM_PUBLIC_SOURCE
        for method, export in (("observedLeft", "dominionAdjunction"),
                               ("observedRight", "dominionAdjunction"),
                               ("observedNaturalityLeft", "dominionLemma"),
                               ("observedNaturalityRight", "dominionLemma")):
            self.assertIn(f"{method} = case {export} of", source)
        self.assertIn("observedCanonical = domIncCoaHomEquivLeftInverseCanonical", source)
        cases = list(guards.DOMANIAL_HOM_PUBLIC_GUARDS.items())
        self.assertEqual(guard_batches(source, cases, guards.DEFAULT_BATCH_SIZE), [(True, cases)])
        functor = [case for name, case in cases if name.startswith(("Domanial hom identity", "Domanial hom composition"))]
        self.assertEqual(len(functor), 3)
        self.assertIn("proofGuard = domanialInclusionFunctorIdentity", functor[0])
        for case in functor[1:]:
            self.assertIn("proofGuard = domanialInclusionFunctorComposition", case)
        self.assertIn("/= applyInsertion", functor[1])
        self.assertIn("/= preimage", functor[2])

    def test_stable_constructor_checks_owners_and_the_selected_inverse_together(self):
        source = guards.STABLE_OWNERS_PUBLIC_SOURCE
        cases = list(guards.STABLE_OWNERS_PUBLIC_GUARDS.items())
        baseline, batch = guards.guard_checks(source, guard_batches(source, cases, 24))
        self.assertIn("stableAtlasTransversalHomOwned (atlasWitness sourceOwner)", baseline.source)
        self.assertIn("result == backward target", baseline.source)
        self.assertIn("result == otherBackward target", batch.source)
        self.assertEqual([name for name, _, _ in batch.spans], [name for name, _ in cases])
        self.assertEqual(len(batch.spans), 22)

    def test_stable_normalization_checks_raw_callbacks_alongside_codes_and_owners(self):
        source = guards.STABLE_NORMALIZATION_PUBLIC_SOURCE
        cases = list(guards.STABLE_NORMALIZATION_PUBLIC_GUARDS.items())
        self.assertEqual(Counter(name.split()[1] for name, _ in cases),
                         {"normalization": 6, "code": 2, "raw": 2, "scoped": 7})
        batches = guard_batches(source, cases, 24)
        baseline, rejections = guards.guard_checks(source, batches)
        self.assertIn("observedNormalizedRaw = normalizedRawPreimage", baseline.source)
        self.assertEqual([name for name, _, _ in rejections.spans], [name for name, _ in cases])
        self.assertIn("(stableCoalitionRawPreimage other) raw", rejections.source)

    def test_stable_composition_checks_native_actions_in_the_same_client(self):
        source = guards.STABLE_NATIVE_COMPOSITION_PUBLIC_SOURCE
        cases = list(guards.STABLE_NATIVE_COMPOSITION_PUBLIC_GUARDS.items())
        self.assertEqual(len(cases), 13)
        self.assertEqual(guard_batches(source, cases, guards.DEFAULT_BATCH_SIZE), [(True, cases)])
        self.assertIn("observedNormalized = composeStableAtlasTransversals", source)
        self.assertIn("observedStableIdentity _ = identityStableAtlasTransversal", source)
        self.assertIn("observed second first source target =", source)
        self.assertIn("composeStableAtlasTransversalsRetains second first source target", source)
        self.assertEqual(sum("normalization preserves" in name for name, _ in cases), 3)

    def test_coalizing_client_shares_one_baseline_and_one_rejection_batch(self):
        cases = list(guards.COALIZING_PUBLIC_GUARDS.items())
        source = guards.COALIZING_PUBLIC_SOURCE
        self.assertEqual(Counter(name.split()[1] for name, _ in cases),
                         {"public": 7, "observation": 3, "identity": 3, "composition": 3})
        batches = guard_batches(source, cases, guards.DEFAULT_BATCH_SIZE)
        baseline, rejections = guards.guard_checks(source, batches)
        self.assertEqual(baseline.source, source)
        self.assertEqual([name for name, _, _ in rejections.spans], [name for name, _ in cases])
        self.assertIn("coalizingFunctorHom sourceOwner targetOwner arrow", source)
        self.assertIn("observedCoalizingCompositionPreimage = coalizingFunctorCompositionPreimage", source)

    def test_chain_constructor_and_reindexing_require_the_actual_laws(self):
        cases = list(guards.CHAIN_PUBLIC_GUARDS.items())
        self.assertEqual(guard_batches(guards.CHAIN_PUBLIC_SOURCE, cases, 24), [(True, cases)])
        for name, guard in cases:
            if name.startswith("chain public constructor"):
                self.assertIn("proofGuard = chain\n", guard)
            if name.startswith("chain public reindexing"):
                self.assertIn("proofGuard = reindexChain\n", guard)

    def test_dominion_cell_and_transport_guards_batch_direct_calls(self):
        for source, guards_by_name in (
            (guards.DOMINC_DATA_PUBLIC_SOURCE, guards.DOMINC_DATA_PUBLIC_GUARDS),
            (guards.DOMINC_TRANSPORT_PUBLIC_SOURCE, guards.DOMINC_TRANSPORT_PUBLIC_GUARDS),
        ):
            cases = list(guards_by_name.items())
            self.assertEqual(guard_batches(source, cases, 16), [(True, cases)])
        transport = guards.DOMINC_TRANSPORT_PUBLIC_GUARDS
        for end in ("source", "target"):
            guard = transport[f"Dominion transport requires a valid {end} trace"]
            self.assertIn("proofGuard = dominionMapDataIdentity", guard)
            self.assertEqual(guard.count("pageElementTraceValid"), 1)
            self.assertNotIn(f"(arrow{end.title()} arrow)", guard)
        self.assertIn("proofGuard = constantPresentation",
                      transport["constant Atlas presentation requires a one-page folio"])

    def test_transposal_preconditions_are_checked_on_the_library_functions(self):
        elements = list(guards.TRANSPOSAL_ELEMENT_PUBLIC_GUARDS.items())
        self.assertEqual(guard_batches(guards.TRANSPOSAL_ELEMENT_PUBLIC_SOURCE, elements, 16),
                         [(True, elements)])
        for description, function in (
            ("owner transfer requires complete owner equality", "transposalOwnersAgree"),
            ("owner transfer requires source membership", "transposalOwnersAgree"),
            ("elements require an owning valid source", "transposalElementAt"),
            ("elements require validity for elimination", "withTransposalElementOf"),
        ):
            guard = guards.TRANSPOSAL_ELEMENT_PUBLIC_GUARDS[f"transposal {description}"]
            self.assertIn(function, guard.split("@-}")[1])
        agreement = guards.TRANSPOSAL_OBJECTS_PUBLIC_GUARDS[
            "transposal materialization requires object-map agreement evidence"]
        self.assertIn("proofGuard = transposalObjects", agreement)
        compatibility = list(guards.TRANSPOSAL_HOM_COMPATIBILITY_GUARDS.items())
        self.assertEqual(guard_batches(guards.TRANSPOSAL_HOM_COMPATIBILITY_SOURCE, compatibility, 16),
                         [(True, compatibility)])
        constructed = list(guards.TRANSPOSAL_ACTION_CONSTRUCTION_GUARDS.items())
        self.assertEqual(guard_batches(guards.TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE, constructed, 16),
                         [(True, constructed)])
        for name, guard in constructed:
            if name.startswith("materialized transposal"):
                self.assertIn("proofGuard = atlasTransposalFromAction", guard)
        native = guards.TRANSPOSAL_NATIVE_PUBLIC_GUARDS
        for description, function in (
            ("constructor requires Hom compatibility", "atlasTransposal"),
            ("owner composition requires the complete middle owner", "atlasTransposalComposeOwned"),
            ("tree target membership requires source membership", "atlasTransposalMapValid"),
            ("middle membership requires the first path", "atlasTransposalMapValid"),
            ("middle membership requires the second path domain", "atlasHomSourceAgrees"),
            ("left identity requires identity evidence", "atlasTransposalLeftIdentity"),
        ):
            self.assertIn(function, native[f"native transposal {description}"].split("@-}")[1])
        batches = guard_batches(guards.TRANSPOSAL_NATIVE_PUBLIC_SOURCE, list(native.items()), 21)
        self.assertTrue(all(batched for batched, _ in batches))
        self.assertEqual(len(batches), (len(native) + 20) // 21)
        cases = guards.TRANSPOSAL_ACTION_PUBLIC_GUARDS
        for label, function in (("requires the actual middle owner", "composeTransposalActions"),
                                ("requires forward validity", "transposalAction"),
                                ("requires inverse result validity", "transposalAction"),
                                ("requires its left inverse", "transposalAction"),
                                ("restricts the inverse law to its source domain", "transposalActionLeftInverse")):
            self.assertIn(f"proofGuard = {function}", cases[f"owned transposal action {label}"])
        selected = list(cases.items())
        self.assertEqual(guard_batches(guards.TRANSPOSAL_ACTION_PUBLIC_SOURCE, selected, 24),
                         [(True, selected)])

    def test_adjunction_shared_closure_checks_both_bundles_through_the_facade(self):
        source = guards.CHARTER_ADJUNCTION_PUBLIC_SOURCE
        self.assertEqual(source.count("module CharterAdjunctionPublicGuard where"), 1)
        self.assertIn("import Charter (cartographyAdjunction, cartographyLemma,", source)
        self.assertIn("chartHomEquivTo, chartHomEquivFrom, charterFunctorHom)", source)
        for method in ("LeftInverse", "RightInverse", "NaturalityLeft", "NaturalityRight"):
            for prefix, bundle in (("Public", "cartographyAdjunction"), ("Lemma", "cartographyLemma")):
                observed = f"observed{prefix}{method}"
                self.assertEqual(source.count(f"{{-@ {observed} ::"), 1)
                self.assertEqual(source.count(f"{observed} = cartography{method}Law {bundle}"), 1)
        cases = list(guards.CHARTER_ADJUNCTION_PUBLIC_GUARDS.items())
        self.assertEqual(len(cases), 30)
        batches = guard_batches(source, cases, 16)
        self.assertEqual([(batch, len(items)) for batch, items in batches], [(True, 16), (True, 14)])

    def test_result_delegation_preserves_the_mutated_signature(self):
        source = """
{-@ observed :: value:Int -> {result:Int | result == value} @-}
observed
  :: Int -> Int
observed value = libraryCall value
"""
        direct = public_observation_guard(source, "observed", "result ==", "result /=")
        self.assertIn("proofGuard value = libraryCall value", direct)
        delegated = public_observation_guard(
            source, "observed", "result ==", "result /=", delegate_postcondition=True)
        self.assertIn("result /= value", delegated)
        self.assertIn("proofGuard\n  :: Int -> Int", delegated)
        self.assertTrue(delegated.endswith("proofGuard = observed\n"))
        self.assertNotIn("libraryCall", delegated)

    def test_observation_selection_distinguishes_shared_name_prefixes(self):
        source = """
{-@ observedImageElimination :: value:Int -> {result:Int | result == value} @-}
observedImageElimination :: Int -> Int
observedImageElimination value = value

{-@ observedImage :: value:Int -> {result:Int | result == value} @-}
observedImage :: Int -> Int
observedImage value = observedImageElimination value
"""
        guard = public_observation_guard(source, "observedImage", "result ==", "result /=")
        self.assertTrue(independent_guard(guard))
        self.assertIn("proofGuard value = observedImageElimination value", guard)
        self.assertNotIn("proofGuardElimination", guard)
        self.assertIn("result /= value", guard)

    def test_guard_roots_keep_unrelated_clients_and_drop_transitive_imports(self):
        modules = {
            "Wrapper": (None, "", ["Middle"]),
            "Middle": (None, "", ["Leaf"]),
            "Leaf": (None, "", []),
            "Other": (None, "", ["Leaf"]),
        }
        selected = {"Leaf", "Wrapper", "Other", "Data.Proxy", "ExamplePublicGuard"}
        self.assertEqual(guards.guard_roots(modules, selected), ["Other", "Wrapper"])

    def test_dry_run_never_invokes_a_compiler(self):
        with tempfile.TemporaryDirectory(prefix="datra-guard-plan-test-") as directory:
            root = Path(directory)
            plan = root / "dist-newstyle/cache/plan.json"
            plan.parent.mkdir(parents=True)
            plan.write_text(json.dumps({"install-plan": [{
                "pkg-name": "datra-haskell", "component-name": "lib", "id": "test-library",
                "depends": ["liquidhaskell-test"], "dist-dir": str(root / "build"),
            }]}))
            output = io.StringIO()
            with patch.object(guards, "HASKELL", root), contextlib.redirect_stdout(output):
                with patch.object(guards.subprocess, "run", side_effect=AssertionError("unexpected compiler")):
                    guards.run(pattern="^counit assembly", dry_run=True)
                    # The alternate plan is authoritative even without a default plan.
                    alternative = root / "experimental"
                    (alternative / "cache").mkdir(parents=True)
                    plan.rename(alternative / "cache/plan.json")
                    guards.run(pattern="^counit assembly", dry_run=True, build_dir=alternative)
            self.assertIn("separate positive baseline", output.getvalue())
            self.assertRegex(output.getvalue(), r"Planned \d+ proof guards in \d+ compiler calls")


class FocusedGuardCacheTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.cache = self.root / "dist-newstyle/alignment-liquid"
        self.cache.mkdir(parents=True)
        self.results = self.cache / ".proof-guards"
        source = self.root / "src"
        (source / "DatraCore").mkdir(parents=True)
        self.header = source / "DatraCore/LiquidPlugin.h"
        self.header.write_text("")
        self.leaf = source / "Leaf.hs"
        self.leaf.write_text("module Leaf where\n")
        (source / "Facade.hs").write_text("module Facade where\nimport Leaf\n")
        (self.root / "cabal.project").write_text("packages: .\n")
        library = {"id": "test", "pkg-name": "datra-haskell", "component-name": "lib",
                   "dist-dir": str(self.root), "depends": ["liquidhaskell-test"]}
        plan = {"compiler-id": "test-ghc", "install-plan": [library]}
        path = self.root / "dist-newstyle/cache/plan.json"
        path.parent.mkdir()
        path.write_text(json.dumps(plan))
        self.cases = {"test first": GUARD, "test second": GUARD}
        self.solver = "test solver"
        self.calls = []
        self.failure = None
        for replacement in (
            patch.dict(os.environ, CABAL_PROJECT="cabal.project"),
            patch.multiple(liquid, HASKELL=self.root, CACHE=self.cache),
            patch.multiple(guards, HASKELL=self.root, ORDINAL_PUBLIC_GUARDS=self.cases,
                           ORDINAL_PUBLIC_SOURCE="module ExamplePublicGuard where\nimport Facade\n"),
            patch.object(subprocess, "run", side_effect=self.compiler),
        ):
            replacement.start()
            self.addCleanup(replacement.stop)
        config = liquid.verification_configuration(plan, library, "cabal.project", os.environ, self.solver)
        modules = liquid.source_modules()
        fingerprints = {}
        for name in liquid.dependency_order(modules, ["Facade"]):
            _, text, imports = modules[name]
            fingerprints[name] = liquid.module_fingerprint(config, text, imports, modules, fingerprints)
            liquid.write_stamp(self.cache / f"{name}.checked.json", fingerprint=fingerprints[name])
            for suffix in (".hi", ".o"):
                (self.cache / (name + suffix)).write_bytes(b"checked")

    def compiler(self, command, **kwargs):
        if command == ["z3", "-version"]:
            return subprocess.CompletedProcess(command, 0, self.solver, "")
        target = Path(command[-1])
        source = target.read_text()
        self.calls.append(source)
        if self.failure == "baseline":
            return subprocess.CompletedProcess(command, 1, "LIQUID: ERROR", "")
        if "proofGuard" not in source:
            return subprocess.CompletedProcess(command, 0, "LIQUID: SAFE", "")
        errors = [f"{target}:{line}:1: error:\nLiquid Type Mismatch\n"
                  for line, text in enumerate(source.splitlines(), 1) if text.startswith("proofGuard")]
        if self.failure == "partial":
            errors = errors[:1]
        return subprocess.CompletedProcess(command, 1, "".join(errors), "")

    def check(self, **options):
        output = io.StringIO()
        self.calls.clear()
        with contextlib.redirect_stdout(output):
            guards.run(pattern="^test ", interface_dir=self.cache, **options)
        return output.getvalue()

    def test_exact_replay_and_independent_baseline(self):
        self.assertIn("2 compiler calls", self.check(dry_run=True))
        self.assertFalse(self.results.exists())
        self.assertIn("2 compiler calls", self.check())
        self.assertIn("0 compiler calls", self.check())
        self.assertFalse(self.calls)
        self.cases["test second"] += "\n"
        self.assertIn("1 compiler call", self.check())
        self.assertIn("proofGuardCase1", self.calls[0])
        self.assertIn("2 compiler calls", self.check(fresh=True))
        self.assertIn("2 compiler calls", self.check(batch_size=1))
        with patch.object(guards, "ORDINAL_PUBLIC_SOURCE", guards.ORDINAL_PUBLIC_SOURCE + "\n"):
            self.assertIn("2 compiler calls", self.check(dry_run=True))

    def test_isolated_type_guard_reuse_needs_exact_diagnostic_and_interface(self):
        source = 'module ExamplePublicGuard where\n#include "LiquidPlugin.h"\nimport Facade\n'

        def check(**kwargs):
            self.calls.clear()
            output = io.StringIO()
            with patch.object(guards, "CONFEDERATION_PRESENTATION_PUBLIC_SOURCE", source), \
                    contextlib.redirect_stdout(output):
                guards.run(pattern="^confederation tree cannot give one", interface_dir=self.cache, **kwargs)
            return output.getvalue()

        def compiler(command, **kwargs):
            if command == ["z3", "-version"]:
                return self.compiler(command, **kwargs)
            target = Path(command[-1])
            body = target.read_text()
            self.calls.append(body)
            line = body.split("proofGuard =")[0].count("\n") + 1
            if self.failure == "outside":
                line = 1
            expected = "Void" if self.failure == "wrong" else "Bool"
            return subprocess.CompletedProcess(command, 1, f"{target}:{line}:1: error: Couldn't match type {expected}", "")

        with patch.object(subprocess, "run", side_effect=compiler):
            self.assertIn("1 compiler call", check())
            self.assertNotIn("LiquidPlugin.h", self.calls[0])
            self.assertIn("0 compiler calls", check())
            self.assertFalse(self.calls)
            for self.failure in ("outside", "wrong"):
                with self.assertRaisesRegex(SystemExit, "Type guard did not produce"):
                    check(fresh=True)
                self.assertIn("1 compiler call", check(dry_run=True))
            self.failure = None
            check()
            (self.cache / "Leaf.hi").write_bytes(b"changed")
            self.assertIn("1 compiler call", check(dry_run=True))
        a = guards.GuardCheck(source, [("name", 1, 1)], False, ("Bool",))
        b = guards.GuardCheck(source, a.spans, False, ("Void",))
        self.assertNotEqual(a.stamp(self.cache, "context"), b.stamp(self.cache, "context"))

    def test_only_current_transitive_certificates_allow_reuse(self):
        self.check()
        for path in (self.header, self.leaf, self.cache / "Leaf.checked.json"):
            original = path.read_bytes()
            path.write_bytes(original + b"\n{-@ changed @-}\n")
            self.assertIn("2 compiler calls", self.check(dry_run=True))
            path.write_bytes(original)
        self.solver += " changed"
        self.assertIn("2 compiler calls", self.check(dry_run=True))
        self.solver = "test solver"
        self.assertIn("0 compiler calls", self.check(dry_run=True))
        (self.cache / "Leaf.hi").write_bytes(b"replaced")
        self.assertIn("2 compiler calls", self.check())
        (self.cache / "Leaf.o").unlink()
        self.assertIn("2 compiler calls", self.check())
        self.assertIn("2 compiler calls", self.check(dry_run=True))

    def test_guard_cannot_read_a_plan_mid_configuration(self):
        with liquid.compiler_lock(), patch.object(liquid, "library_plan", wraps=liquid.library_plan) as read:
            with self.assertRaisesRegex(SystemExit, "Another focused"):
                self.check()
            read.assert_not_called()
            self.assertIn("2 compiler calls", self.check(dry_run=True))
            read.assert_called_once()
        self.assertEqual(self.calls, [])

    def test_plan_scans_sources_once_and_fails_closed_on_unknown_imports(self):
        self.check()
        with patch.multiple(guards, CHAIN_PUBLIC_SOURCE=guards.ORDINAL_PUBLIC_SOURCE + "import Missing\n",
                            CHAIN_PUBLIC_GUARDS=self.cases), \
                patch.object(liquid, "source_modules", wraps=liquid.source_modules) as scan:
            plan = self.check(dry_run=True)
            self.assertIn("4 proof guards in 2 compiler calls", plan)
            self.assertIn("verify-liquid-plan MODULES='Facade'", plan)
            scan.assert_called_once()

    def test_mid_check_dependency_change_prevents_recording_results(self):
        def edit_leaf(*args):
            self.leaf.write_text("module Leaf where\n-- changed\n")

        with patch.object(guards, "compile_guard", side_effect=edit_leaf):
            self.check()
        self.assertFalse(self.results.exists())
        self.leaf.write_text("module Leaf where\n")
        self.assertIn("2 compiler calls", self.check(dry_run=True))

    def test_failed_rechecks_cannot_leave_successful_stamps(self):
        self.check()
        self.failure = "partial"
        with self.assertRaisesRegex(SystemExit, "did not reject every case: test second\\n"):
            self.check(fresh=True)
        self.assertIn("1 compiler call", self.check(dry_run=True))
        self.failure = "baseline"
        with self.assertRaisesRegex(SystemExit, "baseline failed"):
            self.check(fresh=True)
        self.assertIn("2 compiler calls", self.check(dry_run=True))


if __name__ == "__main__":
    unittest.main()
