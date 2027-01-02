"""Check that batching cannot turn partial or unrelated failures into a pass."""
import unittest
import ast
from collections import Counter
import contextlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from unittest.mock import patch

from check_alignment import declarations
import check_proof_guards as guards
import check_liquid_modules as liquid
from check_proof_guards import missing_rejections, guard_batch, guard_batches, independent_guard, public_observation_guard


GUARD = """
{-@ proofGuard :: () -> {v:() | False} @-}
proofGuard :: () -> ()
proofGuard value = value
"""


class BatchedGuardTests(unittest.TestCase):
    def test_sequence_data_guards_distinguish_the_two_halves_of_each_map(self):
        source = guards.SEQUENCE_DATA_PUBLIC_SOURCE
        cases = guards.SEQUENCE_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedDecoder = sequenceDatumDominion", baseline.source)
        self.assertIn("observedInsertion = sequenceDatumInsertion", baseline.source)
        for name, change, retained in (
            ("radix", "sequenceDatumRank (count + 1)", "sequenceDatumLookup count"),
            ("decoder radix", "sequenceDatumLookup (count + 1)", "sequenceDatumRank count"),
            ("forward function", "applyInsertion mapping /=", "preimage mapping =="),
            ("chosen preimage", "preimage mapping /=", "applyInsertion mapping =="),
        ):
            guard = cases["sequence datum retains " + name]
            self.assertIn(change, guard)
            self.assertIn(retained, guard)

    def test_atlas_reindexing_checks_the_payload_independently_of_its_lookup_key(self):
        source = guards.ATLAS_OWNED_ELEMENT_PUBLIC_SOURCE
        cases = guards.ATLAS_OWNED_ELEMENT_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 24))
        self.assertEqual(len(batch.spans), 24)
        weakened = cases["Atlas owned-element native index requires its actual lookup"]
        self.assertIn("atlasPageCell owner index", weakened)
        self.assertNotIn("== Just index", weakened)
        self.assertIn("pageElementIndexOrigin index == originPageElement", weakened)
        self.assertIn("== Just (pageElementIndexTrace index)", weakened)
        for field in ("occurrence", "page", "position", "trace"):
            wrong = cases["Atlas owned-element trace retains the " + field]
            self.assertEqual(wrong.count("/="), 1)
            self.assertIn("withAtlasCellTrace owner page positions", wrong)
        self.assertIn("== Just (SomePageElement result)", baseline.source)
        changed = cases["Atlas owned-element lookup excludes a replacement with the same trace"]
        self.assertIn("== Just (SomePageElement candidate)", changed)
        for field in ("pageElementPage", "pageElementPosition", "pageElementTrace"):
            self.assertIn(f"{field} candidate == {field} (ownedPageElement source)", changed)
        self.assertIn("atlasOwnedElement owner source", baseline.source)
        self.assertIn("proofGuard = observedLookup", changed)
        normalized = cases["Atlas owned-element lookup requires the normalization domain"]
        self.assertIn("normalizeAtlasOwnedElement owner source", normalized)
        self.assertNotIn("ownedPageElementDomain source", normalized)

    def test_native_lookup_guards_distinguish_trace_payload_and_owner(self):
        source = guards.OWNING_TRANSPOSAL_PUBLIC_SOURCE
        cases = guards.OWNING_TRANSPOSAL_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedReindex = ownedTransposalLookup", baseline.source)
        payload = cases["owning transposal indexing requires payload agreement"]
        self.assertIn("pageElementTraceValid (atlasPageElements owner) source", payload)
        self.assertNotIn("pageElementLookupResult", payload)
        self.assertIn("proofGuard = indexedOwnedTransposalAt", payload)
        owner = cases["owning transposal reindex requires owner equality"]
        self.assertNotIn("ownedTransposalElementOwner source", owner)
        self.assertIn("== Just (ownedTransposalElementRaw source)", owner)
        page = guards.OWNED_PAGE_ELEMENT_PUBLIC_GUARDS
        padding = page["owned page-element reindex after normalization may discard padding"]
        self.assertIn("pageElementPage (ownedPageElement (normalizeOwnedPageElement source))", padding)
        self.assertIn("== Just (SomePageElement (ownedPageElement source))", padding)

    def test_merge_inclusion_checks_index_and_tagged_membership_on_both_sides(self):
        source = guards.MERGE_INCLUSION_PUBLIC_SOURCE
        cases = guards.MERGE_INCLUSION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertIn("withMergePageElementAt merged page position", baseline.source)
        for side, opposite in (("left", "Right"), ("right", "Left")):
            indexed = cases[f"merge inclusion {side} retains indexed cell"]
            self.assertIn("/= Just (SomePageElement result)", indexed)
            tag = cases[f"merge inclusion {side} retains tag"]
            self.assertIn(f"image == AtlasMerge{opposite}Datum", tag)
            missing = cases[f"merge inclusion {side} requires image position"]
            self.assertNotIn("pageElementPosition target", missing)
            self.assertIn("mergeOccurrenceTraceValid left right target", missing)
            self.assertIn(f"proofGuard = {side}MergeIncludedImage", missing)

    def test_merge_owner_restricts_both_injections_without_changing_the_callbacks(self):
        source = guards.MERGE_OWNER_PUBLIC_SOURCE
        cases = guards.MERGE_OWNER_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertIn("normalizeAtlasElement merged value", baseline.source)
        for side, position in (("left", "pageElementPosition source"), ("right", "rightMergePosition left source")):
            self.assertIn(f"pageElementPosition value == {position}", baseline.source)
            inverse = cases[f"merge owner {side} retains inverse"]
            self.assertIn(f"preimage mapping /= preimage (mergeComponent AtlasMerge{side.title()} {side} source)", inverse)
            actual = cases[f"merge owner {side} requires actual image"]
            self.assertNotIn("image == applyInsertion", actual)
            self.assertIn(f"proofGuard = {side}MergeAccepted", actual)
            missing = cases[f"merge owner {side} requires inverse position"]
            self.assertNotIn("pageElementPosition value", missing)
            self.assertIn(f"proofGuard = {side}MergeAt", missing)
            self.assertIn("not (atlasAcceptsDatum merged value",
                          cases[f"merge owner {side} retains applied membership"])

    def test_merge_comparison_uses_common_page_and_the_exact_four_occurrences(self):
        source = guards.MERGE_ORDER_PUBLIC_SOURCE
        cases = guards.MERGE_ORDER_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertIn("folioPageOrderType (atlasFolio left) page", baseline.source)
        changed = cases["merge order right retains common width"]
        self.assertIn("folioPageOrderType (atlasFolio left) (pageElementPage source)", changed)
        for side in ("left", "right"):
            for name, var in (("first source", "x"), ("second source", "y"),
                              ("first target", "p"), ("second target", "q")):
                missing = cases[f"merge order {side} requires {name}"]
                self.assertNotIn(f"SomePageElement {var} == transposalElementSource", missing)
                self.assertIn(f"proofGuard = {side}MergeOrder", missing)

    def test_merge_inverse_observes_interval_owner_and_exact_image(self):
        source = guards.MERGE_PREIMAGE_PUBLIC_SOURCE
        cases = guards.MERGE_PREIMAGE_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertIn("observedInterval = intervalPreimage", baseline.source)
        self.assertIn("proofGuard = intervalRoundtrip", cases["merge inverse interval requires source bound"])
        for side in ("left", "right"):
            self.assertIn(f"proofGuard = {side}MergeInverse", cases[f"merge inverse {side} requires owner"])
            for coordinate in ("page", "position"):
                missing = cases[f"merge inverse {side} requires image {coordinate}"]
                self.assertNotIn(f"somePageElement{coordinate.title()} (transposalElementSource image)", missing)
                self.assertIn(f"proofGuard = {side}MergeInverse", missing)
            self.assertIn("result /= ownedTransposalPreimageRaw", cases[f"merge inverse {side} retains projection"])
            for mode in ("owning", "raw"):
                self.assertIn(">= 0 &&", cases[f"merge inverse {side} retains {mode} root"])

    def test_merge_naturality_requires_the_actual_action_and_accepted_image(self):
        source = guards.MERGE_NATURAL_PUBLIC_SOURCE
        cases = guards.MERGE_NATURAL_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertIn("observedSquare = mergeComponentSquare", baseline.source)
        for label, claim in (("action", "== mergeDataMap left right"),
                             ("actual image", "image == applyInsertion"),
                             ("accepted image", "atlasAcceptsDatum merged (arrowSource lifted) image")):
            missing = cases[f"merge naturality square requires {label}"]
            self.assertNotIn(claim, missing)
            self.assertIn("proofGuard = mergeComponentSquare", missing)

    def test_merge_raw_guards_keep_both_inputs_separate(self):
        source = guards.MERGE_MORPHISM_PUBLIC_SOURCE
        cases = guards.MERGE_MORPHISM_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedSuffix = inclusionTraceSuffix", baseline.source)
        for side in ("left", "right"):
            missing = cases[f"merge morphism {side} requires transport"]
            self.assertNotIn("somePageElementTransported first second", missing)
            self.assertIn(f"proofGuard = {side}MergeArrow", missing)
            self.assertIn("/= Just (SomePageElement result)", cases[f"merge morphism {side} retains indexed object"])
            self.assertNotIn(f"Extent.cellTraceValid {side} source <=>", cases[f"merge morphism {side} retains invalidity"])

    def test_merge_actions_keep_the_actual_component_and_object_maps(self):
        source = guards.MERGE_ALLOCATED_PUBLIC_SOURCE
        cases = guards.MERGE_ALLOCATED_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        for side in ("left", "right"):
            self.assertIn(f"observed{side.title()}Action = {side}MergeAction", baseline.source)
            self.assertIn("mapAtlasMorphismActionComponent action /= mergeComponentFor",
                          cases[f"merge allocated {side} retains component"])
            self.assertIn(f"mapAtlasMorphismActionObject action /= {side}MergeObject",
                          cases[f"merge allocated {side} retains object"])
            for label, requirement in guards.MERGE_ALLOCATED_REQUIREMENTS.items():
                weakened = cases[f"merge allocated {side} requires {label}"]
                self.assertNotIn(requirement, weakened)
                self.assertIn(f"proofGuard = {side}MergeAction", weakened)

    def test_merge_ordered_guards_track_the_packet_and_public_inverse(self):
        source = guards.MERGE_ORDERED_PUBLIC_SOURCE
        cases = guards.MERGE_ORDERED_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedNormalized = inclusionNormalized", baseline.source)
        self.assertNotIn("folioLength (atlasFolio owner)", cases["merge ordered requires depth"])
        for side in ("left", "right"):
            self.assertIn(f"orderedObjectPreimage packet /= {side}MergeObjectPreimage",
                          cases[f"merge ordered {side} retains inverse"])
            self.assertIn("/= orderedObjectPreimageFor", cases[f"merge ordered {side} retains inverse map"])
            self.assertIn(f"{side}OrderedAction atlasObjectMap", cases[f"merge ordered {side} retains construction"])
            for method in ("packet", "ordered"):
                for label, requirement in guards.MERGE_ALLOCATED_REQUIREMENTS.items():
                    self.assertNotIn(requirement, cases[f"merge ordered {side} {method} requires {label}"])

    def test_sequence_ordered_requires_each_retained_authority(self):
        source = guards.SEQUENCE_ORDERED_PUBLIC_SOURCE
        cases = guards.SEQUENCE_ORDERED_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedOrdered = atlasSequenceMemberOrderedTransposal", baseline.source)
        self.assertIn("withSequencePageElementAt target page position", baseline.source)
        changed = cases["sequence ordered retains object map"]
        self.assertIn("/= mapTransposalMorphismElement (atlasMorphismActionFor", changed)
        self.assertIn("sequenceMemberAction atlasObjectMap members i owner target", changed)
        for label, removed in (("selected member", "memberAt (memberList members)"),
                               ("target folio", "atlasSequenceFolio members"),
                               ("target membership", "atlasMembership (sequenceCellContains members)"),
                               ("target map", "sequenceDataMap members")):
            weakened = cases["sequence ordered requires " + label]
            self.assertNotIn(removed, weakened)
            self.assertIn("proofGuard = atlasSequenceMemberOrderedTransposal", weakened)
            self.assertIn("== Just (atlasOwner target)", weakened)
        weakened = cases["sequence ordered requires successful lookup"]
        self.assertNotIn("traceLookupPresent", weakened)
        self.assertIn("== Just raw", weakened)

    def test_sequence_order_compares_the_two_lookups_and_both_actual_images(self):
        source = guards.SEQUENCE_ORDER_PUBLIC_SOURCE
        cases = guards.SEQUENCE_ORDER_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedCommon = transposalOrderAt", baseline.source)
        self.assertIn("observedPosition = sequenceMemberPositionAt", baseline.source)
        self.assertIn("observedNormal = sequenceMemberNormalized", baseline.source)
        missing = cases["sequence order requires first lookup"]
        self.assertNotIn("positionAtPage page x", missing)
        self.assertIn("positionAtPage page y == Just q", missing)
        self.assertIn("proofGuard = transposalOrderAt", missing)
        missing = cases["sequence order requires second callback"]
        self.assertNotIn("transposalElementSource second", missing)
        self.assertIn("transposalElementSource first", missing)
        self.assertIn("proofGuard = sequencePrimitiveOrder", missing)
        self.assertIn("/= atlasTransposalElementLT first second", cases["sequence order retains primitive order"])

    def test_sequence_member_action_checks_both_callbacks_and_the_transported_image(self):
        source = guards.SEQUENCE_MEMBER_ACTION_PUBLIC_SOURCE
        cases = guards.SEQUENCE_MEMBER_ACTION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedAction = sequenceMemberAction", baseline.source)
        self.assertIn("observedInverse = sequenceMemberAt", baseline.source)
        self.assertIn("observedApply = sequenceMemberApply", baseline.source)
        self.assertIn("observedSquare = sequenceMemberSquare", baseline.source)
        component = cases["sequence allocated retains component"]
        self.assertIn("mapAtlasMorphismActionObject action == sequenceMemberObject", component)
        self.assertIn("mapAtlasMorphismActionComponent action /= componentFor", component)
        square = cases["sequence allocated requires actual image"]
        self.assertIn("atlasAcceptsDatum target (arrowSource lifted) image", square)
        self.assertNotIn("image == applyInsertion", square)
        self.assertIn("proofGuard = sequenceMemberSquare", square)
        self.assertIn("preimage mapping /= preimage", cases["sequence allocated retains inverse"])

    def test_sequence_morphism_tests_suffix_direction_and_native_lookup_independently(self):
        source = guards.SEQUENCE_MORPHISM_PUBLIC_SOURCE
        cases = guards.SEQUENCE_MORPHISM_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedSuffix = sequenceMemberTraceSuffix", baseline.source)
        self.assertIn("observedPrefix = memberPrefixTrace", baseline.source)
        self.assertIn("observedTrace = sequenceMemberTraceLookup", baseline.source)
        reversed_suffix = cases["sequence morphism retains suffix direction"]
        self.assertIn("traceSuffix xs ys", reversed_suffix)
        self.assertIn("traceSuffix (sequenceMemberTrace members i ys) (sequenceMemberTrace members i xs)", reversed_suffix)
        no_suffix = cases["sequence morphism requires source suffix"]
        self.assertNotIn("traceSuffix xs ys", no_suffix)
        self.assertIn("proofGuard = sequenceMemberTraceSuffix", no_suffix)
        no_lookup = cases["sequence morphism requires target trace"]
        self.assertNotIn("sequenceOccurrenceTraceValid", no_lookup)
        self.assertIn("pageElementPage target == pageElementPage source + 1", no_lookup)
        self.assertIn("pageElementPosition target == sequenceMemberPosition", no_lookup)
        self.assertIn("proofGuard = sequenceMemberTraceLookup", no_lookup)
        self.assertIn("proofGuard = sequenceMemberArrow", cases["sequence morphism requires source transport"])
        self.assertIn("proofGuard = sequenceMemberObject", cases["sequence morphism requires object folio"])
        indexed = cases["sequence morphism retains indexed object"]
        self.assertIn("Extent.cellTraceValid owner source =>", indexed)
        self.assertIn("/= Just (SomePageElement result)", indexed)
        self.assertIn("proofGuard = observedObject", indexed)

    def test_sequence_inclusion_checks_ordinal_interval_and_selected_image(self):
        source = guards.SEQUENCE_INCLUSION_PUBLIC_SOURCE
        cases = guards.SEQUENCE_INCLUSION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedInverse = sequenceMemberPositionPreimage", baseline.source)
        self.assertIn("observedElement = sequenceMemberElement", baseline.source)
        self.assertIn("observedImage = sequenceMemberIncludedImage", baseline.source)
        inverse = cases["sequence inclusion retains reconstruction"]
        self.assertIn("ordinalLT x width", inverse)
        self.assertIn("x /= position", inverse)
        self.assertIn("result /= Nothing", inverse)
        guard = cases["sequence inclusion requires image position"]
        self.assertNotIn("pageElementPosition target", guard)
        self.assertIn("sequenceOccurrenceTraceValid members target", guard)
        self.assertIn("pageElementPage target == pageElementPage source + 1", guard)
        self.assertIn("proofGuard = sequenceMemberIncludedImage", guard)
        self.assertNotIn("atlasFolio target", cases["sequence inclusion requires target folio"])
        self.assertIn("AtlasSequenceDatum (i + 1)", cases["sequence inclusion retains member tag"])
        indexed = cases["sequence inclusion retains indexed element"]
        self.assertIn("pageElementLookupResult (pageElementIndex (atlasPageElements target)", indexed)
        self.assertIn("/= Just (SomePageElement result)", indexed)
        self.assertIn("proofGuard = observedElement", indexed)

    def test_sequence_action_checks_real_premises_and_both_insertion_directions(self):
        source = guards.SEQUENCE_ACTION_PUBLIC_SOURCE
        cases = guards.SEQUENCE_ACTION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedAssembly = atlasSequence", baseline.source)
        self.assertIn("preimage (sequenceDataMap members arrow) datum", baseline.source)
        self.assertIn("(sequenceCellContainsPreserved members arrow)", baseline.source)
        self.assertIn("proofGuard _ _ _ = ()", cases["sequence action requires a preservation proof"])
        witness = cases["sequence action rejects an empty insertion witness"]
        self.assertIn("sequenceDatumInsertion", witness)
        self.assertIn("(const ())", witness)
        for endpoint, other in (("source", "target"), ("target", "source")):
            guard = cases[f"sequence action requires {endpoint} trace"]
            self.assertNotIn(f"sequenceOccurrenceTraceValid members (arrow{endpoint.title()} arrow)", guard)
            self.assertIn(f"sequenceOccurrenceTraceValid members (arrow{other.title()} arrow)", guard)
            self.assertIn("proofGuard = sequenceCellContainsPreserved", guard)
        self.assertIn("datum /= retagSequenceDatum", cases["sequence action retains retagged value"])
        self.assertIn("result /= sequenceDatumPreimage", cases["sequence action retains source inverse"])
        allocation = cases["sequence action allocates map"]
        self.assertIn("proofGuard = atlasSequence", allocation)
        self.assertIn("/= sequenceDataMap members", allocation)
        self.assertIn("== sequenceDominionAt members", allocation)

    def test_sequence_resolution_guards_distinguish_tag_rank_and_selected_owner(self):
        source = guards.SEQUENCE_RESOLUTION_PUBLIC_SOURCE
        cases = guards.SEQUENCE_RESOLUTION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), len(cases)))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("import AtlasSequence.Resolution", baseline.source)
        self.assertIn("observedCellDominion = sequenceDominionAt", baseline.source)
        self.assertIn("unrank result /= sequenceDatumLookup", cases["sequence selection retains decoder function"])
        tag = cases["sequence selection retains component tag"]
        rank = cases["sequence selection retains component rank"]
        self.assertIn("i /= tag && Extent.cellContainsRank owner source n", tag)
        self.assertIn("i == tag && Extent.cellContainsRank owner source (n + 1)", rank)
        self.assertIn("preimage (sequenceMemberComponent i owner source)", baseline.source)
        other = cases["sequence selection retains other member rejection"]
        self.assertIn("tag /= i => found /= Nothing", other)
        self.assertIn("tag == i => found == preimage", other)
        missing = cases["sequence selection requires inclusion source"]
        self.assertNotIn("sequenceSourceCell members occurrence", missing)
        self.assertIn("atlasAcceptsDatum owner source datum", missing)
        self.assertIn("proofGuard = sequenceMemberImageAt", missing)
        for key, required, skipped in (
            ("selected extent owner", "pageElementPage occurrence == 0", "memberAt (memberList members)"),
            ("origin page", "memberAt (memberList members)", "pageElementPage occurrence == 0"),
        ):
            guard = cases["sequence selection requires " + key]
            self.assertIn(required, guard)
            self.assertNotIn(skipped, guard)
            self.assertIn("sequenceCellContains members occurrence", guard)

    def test_nonempty_guard_reuse_requires_current_local_interfaces(self):
        source = "import Data.List.NonEmpty (NonEmpty)\nimport Atlas\n"
        modules = {"Atlas": (None, "", [])}
        with patch.object(liquid, "checked_interfaces", return_value=None) as interfaces:
            self.assertIsNone(guards.guard_context(source, None, [], {}, modules))
            interfaces.assert_called_once()
            interfaces.return_value = {"Atlas": "checked"}
            self.assertIsNotNone(guards.guard_context(source, None, [], {}, modules))
            self.assertIsNone(guards.guard_context(source + "import Untracked\n", None, [], {}, modules))

    def test_cell_dominion_checks_membership_and_decoder_owners_independently(self):
        source = guards.CELL_DOMINION_PUBLIC_SOURCE
        cases = guards.CELL_DOMINION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertIn("observedOrigin = atlasExtentObservation", baseline.source)
        for label, omitted, retained in (("membership", "other", "decoder"), ("decoder", "decoder", "other")):
            direct = cases[f"cell dominion requires the {label} owner"]
            self.assertNotIn(omitted + " == owner", direct)
            self.assertIn(retained + " == owner", direct)
            self.assertIn("atlasCellDominionObservation owner source use", direct)

    def test_covered_element_clients_share_one_public_baseline(self):
        source = guards.COVERED_OBSERVATION_PUBLIC_SOURCE
        cases = guards.COVERED_OBSERVATION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 50))
        self.assertEqual([name for name, _, _ in batch.spans], list(cases))
        self.assertNotIn(".Internal", baseline.source)
        self.assertIn("observedHit = atlasCoveredAtResult", baseline.source)
        hit = "atlasCoverageAt owner source candidate == Just (datum, witness)"
        direct = cases["covered result requires the successful lookup"]
        self.assertNotIn(hit, direct)
        self.assertIn("proofGuard = atlasCoveredAtResult", direct)
        invalid = cases["covered result retains the complete hit"]
        self.assertIn(hit, invalid)
        self.assertIn("atlasCoveredAt owner source candidate /=", invalid)
        self.assertIn("result /= Nothing <=>", cases["covered result retains lookup failure"])
        concrete = cases["covered-element packaging rejects unrelated coverage evidence"]
        self.assertIn("-> CoverageWitness a s d -> CoveredPageElement a s d", concrete)
        direct = cases["covered-element packaging requires coverage at the indexed result"]
        self.assertIn("-> CoverageWitness a s d -> AtlasCoveredPageElement (AtlasObject a s d)", direct)
        self.assertIn("let packed = atlasCoveredByWitness owner source datum witness", direct)
        indexed = cases["covered-element packaging checks evidence before indexed conversion"]
        self.assertIn("Just (atlasCoveredByWitness owner source datum witness)", indexed)

    def test_atlas_facade_covers_local_operations_and_accounts_for_reexports(self):
        facade = guards.ATLAS_PRESENTATION_SOURCE.read_text()
        header, body = facade.split(") where", 1)
        exports = set(re.findall(r"\b[a-z]\w*", header.split("module Atlas\n", 1)[1]))
        # A qualified import is a worker call inside a wrapper, not a re-export.
        forwarded = set()
        for names in re.findall(r"^import Atlas\.[\w.]+\s+\((.*?)\)[ \t]*$", body, re.M | re.S):
            forwarded.update(re.findall(r"\b[a-z]\w*", names))
        local = exports - forwarded
        self.assertEqual(len(exports), 99)
        self.assertEqual(len(local), 13)
        self.assertEqual(local, set(declarations(facade)["refinements"]))

        source = guards.ATLAS_FACADE_PUBLIC_SOURCE
        cases = guards.ATLAS_FACADE_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 76))
        self.assertEqual(len(batch.spans), 76)
        for method in ("Direct", "Build"):
            for field in ("page owner", "action"):
                self.assertIn(f"proofGuard = observed{method}", cases[f"Atlas facade {method} retains {field}"])
        for method, witness in (("Identity", "atlasIdentityWitness"), ("Composition", "atlasCompositionWitness"),
                                ("Coherence", "atlasCoherenceWitness"), ("Disjoint", "atlasDisjointWitness")):
            checks = [case for name, case in cases.items() if name.startswith(f"Atlas facade {method} requires ")]
            self.assertTrue(checks)
            for case in checks:
                self.assertIn("proofGuard = " + witness, case)
        self.assertIn("pageElementLT l r", guards.public_observation(source, "observedMissing"))
        for method, constructor in (("All", "atlasDataAction"), ("Restricted", "atlasRestrictedDataAction")):
            self.assertIn(constructor, guards.public_observation(source, "observed" + method))
            for field in ("domain", "membership", "dominion", "insertion"):
                case = cases[f"Atlas facade {method} retains {field}"]
                self.assertIn(f"proofGuard = observed{method}", case)
        for endpoint in ("source", "target"):
            case = cases[f"Atlas facade Restricted requires {endpoint} membership"]
            self.assertIn("proofGuard = atlasRestrictedDataAction", case)
        self.assertIn("import Atlas\n", source)
        self.assertNotIn("import Atlas.", source)
        for fixture in (baseline.source, "\n".join(cases.values())):
            implementation = re.sub(r"\{-@.*?@-\}", "", fixture, flags=re.S)
            self.assertEqual(local - set(re.findall(r"\b[a-z]\w*", implementation)), set())
        for method in ("Presentation", "Build"):
            for law in ("identity", "composition", "coherence", "disjointness"):
                weakened = cases[f"Atlas facade {method} requires {law}"]
                self.assertIn("Predicate p c a", weakened)
                self.assertIn(r"(\_ ", weakened)

    def test_kan_observer_requires_both_moves_and_rejects_the_target(self):
        source = guards.KAN_OBSERVER_PUBLIC_SOURCE
        cases = guards.KAN_OBSERVER_PUBLIC_GUARDS
        self.assertNotIn(".Internal", source)
        self.assertIn("withLeftKanExtensionValue (leftKanExtensionValue", source)
        self.assertIn("kanObserver s", source)
        self.assertIn("observedFixed s k", source)
        self.assertIn("h after (composeAtlasHoms", source)
        self.assertIn("h after (presheafCompose", source)
        self.assertIn("h before path (mapStableDataTransversal s f x)", source)
        owner = cases["Kan observer cannot recover the intermediate owner"]
        self.assertIn("o == atlasWitnessOwner w", owner)
        self.assertNotIn("o == k", owner)
        self.assertIn("kanObserver s h", owner)
        for dropped, retained in (("composeAtlasHoms", "presheafCompose"), ("presheafCompose", "composeAtlasHoms")):
            guard = cases[f"Kan observer requires {dropped}"]
            self.assertNotIn(dropped, guard)
            self.assertIn(retained, guard)
            self.assertIn("proofGuard = kanObserver", guard)
            claim = cases[f"Kan observer respects {dropped}"]
            self.assertEqual(claim.count("/="), 1)
            self.assertIn("proofGuard = kanObserverLookup", claim)

    def test_kan_representative_checks_the_packaged_maps_and_both_endpoints(self):
        source = guards.KAN_REPRESENTATIVE_PUBLIC_SOURCE
        cases = guards.KAN_REPRESENTATIVE_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 7)
        self.assertIn("mapDataTransformation representativePresheaf f", baseline.source)
        self.assertIn("Presentation owner (presheafCompose path f) x", baseline.source)
        self.assertIn("Presentation owner path (k x)", baseline.source)
        self.assertIn("h == representativeHom k", baseline.source)
        self.assertIn("dataTransformationHomNaturality (observedHom k)", baseline.source)
        self.assertNotIn("import StableDataTransversal.Internal", baseline.source)
        for endpoint in ("Source", "Target"):
            self.assertIn(f"presheaf{endpoint} h /= Just representativePresheaf", batch.source)

    def test_stable_transversal_shares_the_action_suite_and_the_observer_client(self):
        source = guards.STABLE_DATA_TRANSVERSAL_PUBLIC_SOURCE
        cases = guards.STABLE_DATA_TRANSVERSAL_PUBLIC_GUARDS
        self.assertIn("import StableDataTransversal\n", source)
        self.assertNotIn(".Internal", source)
        self.assertIn("kanObserverLookup", source)
        for label in guards.DATA_TRANSVERSAL_PUBLIC_GUARDS:
            self.assertIn("stable " + label, cases)
        self.assertIn("composeStableAtlasTransversals g f", cases["stable data transversal maps composition contravariantly"])
        middle = cases["stable data transversal requires the same middle action"]
        self.assertNotIn("stableDataTransversalTarget f == stableDataTransversalSource g", middle)
        self.assertIn("composeStableDataTransversalHoms", middle)
        self.assertTrue(all(guards.independent_guard(case) for case in cases.values()))

    def test_stable_extension_checks_both_lookups_and_functor_fields_together(self):
        source = guards.STABLE_DATA_TRANSVERSAL_PUBLIC_SOURCE
        cases = guards.STABLE_DATA_TRANSVERSAL_PUBLIC_GUARDS
        _, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 78))
        self.assertEqual(len(batch.spans), len(cases))
        self.assertEqual(len(cases), len(guards.DATA_TRANSVERSAL_PUBLIC_GUARDS)
                         + len(guards.KAN_OBSERVER_PUBLIC_GUARDS) + 8)
        self.assertIn("/= leftKanExtensionValue w (presheafCompose u f) x", batch.source)
        self.assertIn("/= leftKanExtensionValue w u (mapStableDataTransversalHom h x)", batch.source)
        self.assertIn("not (transformationIdentity out)", batch.source)
        self.assertIn("not (presheafCompatible out)", batch.source)
        for field in ("Object", "Hom"):
            self.assertIn("stableDataTransversalExtension" + field + " extension", batch.source)
        for case in ("requires the actual stable endpoints", "rejects mismatched intermediate actions"):
            self.assertNotIn("stableDataTransversalCompatible h", cases["stable extension " + case])

    def test_confederal_presheaf_shares_the_action_checks_and_tests_each_inverse(self):
        source = guards.CONFEDERAL_PRESHEAF_SOURCE
        cases = guards.CONFEDERAL_PRESHEAF_GUARDS
        # Reduce both inverse applications before checking the negative batch.
        self.assertIn('LIQUID "--etabeta"', source)
        _, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 25))
        self.assertEqual(len(batch.spans), 25)
        self.assertIn("composeAtlasConfederationHoms g f", source)
        self.assertIn("stableConfederalDataTarget f == stableConfederalDataSource g", source)
        self.assertNotIn("AtlasTransversal", source)
        self.assertNotIn("DataTransversal", source)
        self.assertIn("/= composeAtlasConfederationHoms (representedPath rep x) f", batch.source)
        self.assertIn("/= composeAtlasConfederationHoms (emptyPath x) f", batch.source)
        for name, retained, omitted in (("path", "pack (unpack y)", "unpack (pack x)"),
                                         ("report", "unpack (pack x)", "pack (unpack y)")):
            case = cases["confederal representation recovers every " + name]
            self.assertIn(retained, case)
            self.assertNotIn(omitted, case)

    def test_singleton_guard_reuses_only_verified_local_interfaces(self):
        source = guards.SINGLETON_PUBLIC_SOURCE
        modules = liquid.source_modules()
        self.assertIn("import Data.Maybe (fromJust)", source)
        with patch.object(liquid, "checked_interfaces", return_value=None) as interfaces:
            self.assertIsNone(guards.guard_context(source, None, [], {}, modules))
            interfaces.assert_called_once()
            self.assertIn("StableConfederalData", interfaces.call_args.args[-1])
            interfaces.return_value = "verified"
            self.assertIsNotNone(guards.guard_context(source, None, [], {}, modules))
            self.assertIsNone(guards.guard_context(source + "import Untracked\n", None, [], {}, modules))

    def test_singleton_restriction_observes_lookups_before_kan_elimination(self):
        source = guards.SINGLETON_PUBLIC_SOURCE
        cases = guards.SINGLETON_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual(len(batch.spans), 25)
        self.assertIn("import StableConfederalData\n", source)
        self.assertNotIn("StableConfederalData.Internal", source)
        self.assertIn("readSingleton o (singletonStep", baseline.source)
        self.assertIn("observedBuild = restrictStableConfederalDataToStableAtlases", baseline.source)
        self.assertIn("observedMap = forgottenMapReport", baseline.source)
        self.assertNotIn("StableComponentOwners s t f", cases["singleton checks lifted owners"])
        self.assertNotIn("h (singletonStep a s f p)", cases["singleton requires the lookup equation"])
        self.assertNotIn("kanObserverAction k", cases["singleton checks the Kan action"])
        for change, original in (("symbolic", "presheafCompose"), ("presheaf", "composeAtlasHoms")):
            case = cases[f"singleton respects {change} composition"]
            self.assertIn(original + " (stableAtlasTransversalHom f) u) p) o k ==", case)
            self.assertEqual(case.count("p) o k /="), 1)

    def test_horizontal_sum_requires_both_actions_and_balanced_observers(self):
        source = guards.DAY_PUBLIC_SOURCE
        cases = guards.DAY_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 14)
        self.assertIn("import HorizontalSum\n", source)
        self.assertNotIn("HorizontalSum.Internal", source)
        self.assertIn("mergeAtlasConfederationHoms ls rs lt rt f g", baseline.source)
        self.assertIn("mapStableConfederalData l f x", baseline.source)
        self.assertIn("mapStableConfederalData r g y", baseline.source)
        self.assertNotIn("FamilyBetween s t f", cases["Day checks office owners"])
        self.assertIn("h (lookupInSurvey m) == h (lookupInReports l r m)", baseline.source)
        self.assertIn("withHorizontalSumValue (presentHorizontalSum p)", baseline.source)
        self.assertIn("horizontalSumObserver l r (\\p -> p) (\\_ -> ())", batch.source)
        for side, omitted, retained in (("left", "a c f", "b d g"), ("right", "b d g", "a c f")):
            case = cases[f"Day requires the {side} endpoints"]
            self.assertNotIn("BetweenConfederalActions " + omitted, case)
            self.assertIn("BetweenConfederalActions " + retained, case)

    def test_transversal_presheaf_checks_actions_and_middle_through_the_facade(self):
        source = guards.DATA_TRANSVERSAL_PUBLIC_SOURCE
        cases = guards.DATA_TRANSVERSAL_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 21))
        self.assertEqual(len(batch.spans), 21)
        self.assertIn("import DataTransversal\n", source)
        self.assertNotIn("import DataTransversal.", source)
        self.assertIn("composeAtlasTransversals g f", baseline.source)
        for requirement, omitted, retained in (
            ("identity law", "identityAtlasTransversal", "composeAtlasTransversals"),
            ("composition law", "composeAtlasTransversals", "identityAtlasTransversal"),
        ):
            guard = cases["data transversal requires the " + requirement]
            self.assertNotIn(omitted, guard)
            self.assertIn(retained, guard)
            self.assertIn("dataTransversal act unit compose", guard)
        middle = cases["data transversal requires the same middle action"]
        self.assertNotIn("dataTransversalTarget f == dataTransversalSource g", middle)
        self.assertIn("dataTransversalCompatible f", middle)
        self.assertIn("proofGuard = composeDataTransversalHoms", middle)

    def test_effect_clients_reuse_the_same_baseline(self):
        source = guards.STABLE_EFFECT_PUBLIC_SOURCE
        cases = (guards.STABLE_ENDOFUNCTOR_PUBLIC_GUARDS | guards.STABLE_MONAD_PUBLIC_GUARDS
                 | guards.STABLE_KLEISLI_PUBLIC_GUARDS)
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 48))
        self.assertEqual(len(batch.spans), 40)
        self.assertIn("import StableConfederalDataMonoidal\n", baseline.source)
        self.assertIn("import StableConfederalDataKleisli\n", baseline.source)

    def test_endofunctor_checks_report_laws_and_order_on_the_same_family(self):
        source = guards.STABLE_EFFECT_PUBLIC_SOURCE
        cases = guards.STABLE_ENDOFUNCTOR_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 9))
        self.assertEqual(len(batch.spans), 9)
        self.assertIn("import StableConfederalDataMonoidal\n", baseline.source)
        self.assertNotIn("import StableConfederalDataMonoidal.", source)
        for omitted, retained in (("identity", "composition"), ("composition", "identity")):
            case = cases["stable endofunctor requires " + omitted]
            self.assertNotIn("PreservesConfederal" + omitted.title(), case)
            self.assertIn("PreservesConfederal" + retained.title(), case)
            self.assertIn("stableConfederalDataEndofunctor obj arr unit compose", case)
        order = cases["stable endofunctor preserves order"]
        self.assertIn("composeStableConfederalDataHoms f g", order)
        self.assertIn("stableConfederalEndofunctorComposition k d d d g f p", order)
        self.assertIn("k e e identityStableConfederalDataHom", cases["stable endofunctor uses the supplied action"])

    def test_monad_checks_both_maps_five_laws_and_the_bind_actions(self):
        source = guards.STABLE_EFFECT_PUBLIC_SOURCE
        cases = guards.STABLE_MONAD_PUBLIC_GUARDS
        both = guards.STABLE_ENDOFUNCTOR_PUBLIC_GUARDS | cases
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(both.items()), 32))
        self.assertEqual(len(batch.spans), 25)
        self.assertIn("import StableConfederalDataMonoidal\n", baseline.source)
        for label, omitted in (("natural unit", "UnitNatural"), ("natural join", "JoinNatural"),
                               ("left unit", "LeftUnit"), ("right unit", "RightUnit"),
                               ("associative join", "Associativity")):
            case = cases["stable monad requires " + label]
            self.assertNotIn("Confederal" + omitted, case)
            self.assertIn("stableConfederalDataMonad k unit join eta mu left right assoc", case)
        self.assertIn("mapMonadObject m other", cases["stable monad compares the transformed inputs"])
        self.assertIn("horizontalSum other r", cases["stable monad transforms the actual sum"])
        self.assertIn("ConfederalInto (mapMonadObject k m) f", cases["stable monad retains the original source"])
        self.assertIn("stableConfederalJoin k u", cases["stable monad evaluates bind at the supplied report"])

    def test_kleisli_checks_the_middle_join_order_and_both_associations(self):
        source = guards.STABLE_EFFECT_PUBLIC_SOURCE
        cases = guards.STABLE_KLEISLI_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 15)
        self.assertIn("import StableConfederalDataKleisli\n", baseline.source)
        self.assertNotIn("StableConfederalDataKleisli.Internal", source)
        apply = cases["stable Kleisli applies the retained arrow"]
        self.assertIn("mapStableConfederalKleisliHom h p /= mapStableConfederalDataHom", apply)
        self.assertIn("proofGuard = observedKleisliApply", apply)
        self.assertIn("stableConfederalFmap k other", cases["stable Kleisli maps at the actual middle"])
        join = cases["stable Kleisli uses the selected join"]
        self.assertIn("mapStableConfederalDataHom extra", join)
        self.assertNotIn("stableConfederalJoin k u", join)
        self.assertIn("stableConfederalKleisliEvaluateCompose k m u g f p", join)
        order = cases["stable Kleisli distinguishes the two orders"]
        self.assertIn("composeStableConfederalKleisliHoms k d d f g", order)
        self.assertIn("stableConfederalKleisliBind k d d f g", order)
        self.assertIn("KleisliInto k u g", cases["stable Kleisli requires the continuation source"])
        self.assertIn("KleisliInto k m f", cases["stable Kleisli retains the original source"])

    def test_fubini_guards_require_seven_laws_and_lift_the_same_observers(self):
        source = guards.STABLE_FUBINI_PUBLIC_SOURCE
        cases = guards.STABLE_FUBINI_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual(len(batch.spans), 26)
        self.assertIn("import StableConfederalDataMonoidal\n", baseline.source)
        self.assertNotIn(".Internal", source)
        self.assertIn("c:ConfederalFubini t other", cases["stable Fubini requires both comparison endpoints"])
        for private in ("monadAction", "monadTarget", "monadUnitAt", "monadJoinAt"):
            self.assertNotIn(private, source)
        self.assertIn("ConfederalFubiniJoin t other c", cases["stable Fubini uses the selected monad"])
        self.assertIn("ConfederalFubiniBraid t base extra", cases["stable Fubini uses the selected comparison"])
        for name, label in (("Natural", "naturality"), ("Pure", "return"), ("Join", "join"),
                            ("LeftUnit", "left unit"), ("RightUnit", "right unit"),
                            ("Assoc", "associativity"), ("Braid", "symmetry")):
            erased = cases["stable Fubini requires " + label]
            self.assertIn("ConfederalFubini" + name + " ", erased)
            self.assertIn("commutativeStableConfederalDataMonad base c", erased)
            self.assertEqual(erased.count("(\\_ "), 1)
            self.assertIn("-> ())", erased)
            conclusion = cases["stable Fubini checks " + label]
            self.assertEqual(conclusion.count(" /="), 1)
            if label in ("left unit", "right unit", "associativity", "symmetry"):
                self.assertEqual(conclusion.count(" =="), 1)
                dropped = cases["stable Fubini requires agreement for " + label]
                self.assertEqual(dropped.count(" =="), 1)
                self.assertIn("mapStableConfederalData (mapMonadObject k d)", dropped)
        self.assertIn("stableConfederalBind k l u first f", cases["stable Fubini checks both orders of bind"])

    def test_program_client_checks_selected_effect_middle_target_and_order(self):
        source = guards.STABLE_PROGRAM_PUBLIC_SOURCE
        cases = guards.STABLE_PROGRAM_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 11)
        self.assertIn("import qualified StableConfederalDataKleisli.Syntax as K", baseline.source)
        self.assertNotIn(".Internal", source)
        package = cases["stable program checks the chosen package"]
        self.assertIn("KleisliInto j u f", package)
        self.assertIn("K.run k (K.step u f)", package)
        middle = cases["stable program matches the middle action"]
        self.assertIn("KleisliBetween k other u g", middle)
        self.assertIn("K.do", middle)
        self.assertIn("K.step m f", middle)
        target = cases["stable program keeps the final target"]
        self.assertIn("d == m", target)
        self.assertIn("K.target (K.step m f K.>> K.step u g)", target)
        for order, program in [("forward", "K.step d f K.>=> K.step d g"),
                               ("reverse", "K.step d g K.<=< K.step d f")]:
            case = cases["stable program preserves " + order + " order"]
            self.assertIn(program, case)
            self.assertIn("stableConfederalKleisliBind k d d g f", case)

    def test_map_federation_checks_both_navigation_endpoints_and_the_selected_map(self):
        source = guards.ATLAS_MAP_FEDERATION_PUBLIC_SOURCE
        cases = guards.ATLAS_MAP_FEDERATION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 9))
        self.assertEqual(len(batch.spans), 9)
        self.assertIn("import AtlasMapFederation\n", baseline.source)
        self.assertNotIn("import AtlasMapFederation.", source)
        self.assertIn("m == choose n", baseline.source)
        self.assertIn("forgetAtlasFederationToDataTransformation (atlasMapFederationAtlasFederation p)", source)
        for check, removed, retained in (
            ("identity endpoint", "presheafEndpoint", "presheafTarget"),
            ("concrete target", "presheafTarget", "presheafEndpoint"),
        ):
            case = cases["atlas map federation checks the " + check]
            self.assertIn("proofGuard = atlasMapFederationAtlasMap", case)
            self.assertNotIn(removed, case)
            self.assertIn(retained, case)
        owner = cases["atlas map federation requires an owned callback"]
        self.assertNotIn("ExpeditionOwner", owner)
        self.assertIn("NavigationInto (forgetAtlasFederationToDataTransformation f) n", owner)
        self.assertIn("proofGuard = atlasMapFederation", owner)

    def test_restricted_presheaf_checks_both_targets_and_the_returned_owner(self):
        source = guards.DATA_TRANSFORMATION_MAP_PUBLIC_SOURCE
        cases = guards.DATA_TRANSFORMATION_MAP_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 19))
        self.assertEqual(len(batch.spans), 19)
        self.assertIn("m == choose n", baseline.source)
        self.assertIn("import DataTransformationMap\n", source)
        self.assertNotIn("import DataTransformationMap.", source)
        for description, omitted, retained in (
            ("the concrete target", "presheafTarget", "presheafEndpoint"),
            ("the target on an identity", "presheafEndpoint", "presheafTarget"),
        ):
            guard = cases["data transformation map requires " + description]
            self.assertNotIn(omitted, guard)
            self.assertIn(retained, guard)
            self.assertIn("proofGuard = dataTransformationMapAtlasMap", guard)
        owner = cases["data transformation map requires the representing owner"]
        self.assertNotIn("ExpeditionOwner", owner)
        self.assertIn("NavigationInto d n", owner)
        self.assertIn("proofGuard = dataTransformationMap", owner)
        for requirement in ("a compatible path", "the source action", "the target action"):
            case = cases["data transformation map requires " + requirement]
            self.assertIn("dataTransformationMapHomNaturality", case)

    def test_expedition_requires_the_owner_even_with_one_shared_nominal_index(self):
        source = guards.EXPEDITION_PUBLIC_SOURCE
        cases = guards.EXPEDITION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 16)
        self.assertIn("atlasWitnessOwnersEqual w (atlasMapAtlas (expeditionAtlasMap e))", baseline.source)
        self.assertNotIn("import Expedition.", baseline.source)
        owner = cases["expedition requires the actual representing owner"]
        self.assertIn("AtlasMap a -> Navigation a v -> Expedition a v", owner)
        self.assertIn("proofGuard = expeditionFromNavigation", owner)
        self.assertNotIn("atlasWitnessOwner", owner)
        for law in ("a Yoneda path", "the component inverse"):
            self.assertIn("proofGuard = expedition\n", cases["expedition requires " + law])
        decoder = cases["expedition preserves unrestricted lookup"]
        self.assertIn("out /= navigationPreimage (expeditionNavigation e) y", decoder)

    def test_navigation_checks_the_source_and_decoder_independently(self):
        source = guards.NAVIGATION_PUBLIC_SOURCE
        cases = guards.NAVIGATION_PUBLIC_GUARDS
        self.assertIn("import Navigation\n", source)
        self.assertNotIn("import Navigation.", source)
        self.assertEqual(len(cases), 12)
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 12))
        self.assertFalse(baseline.spans)
        self.assertEqual(len(batch.spans), 12)
        for removed, retained, description in [
            ("presheafCompatible h", "presheafSource h", "agreement of intermediate actions"),
            ("presheafSource h", "presheafCompatible h", "a representable source"),
            ("== Just u", "presheafSource h", "recovery at every component"),
        ]:
            case = cases["navigation requires " + description]
            self.assertIn("proofGuard = navigation", case)
            self.assertNotIn(removed, case)
            self.assertIn(retained, case)
        decoder = cases["navigation uses the supplied decoder on every value"]
        self.assertIn("out /= back y", decoder)
        self.assertIn("navigationPreimage (navigation w h back law)", decoder)
        self.assertIn("navigationLeftInverse n u", cases["navigation needs equal images to cancel"])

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

    def test_joint_fold_check_shares_both_compiler_calls(self):
        source, cases = guards.confederation_fold_client(r"^confederation (fusion|result) ")
        self.assertEqual(len(cases), 15)
        self.assertEqual(source.count("module "), 1)
        self.assertNotIn('"--etabeta"', source)
        baseline, batch = guards.guard_checks(
            source, guard_batches(source, list(cases.items()), guards.DEFAULT_BATCH_SIZE))
        self.assertIn("observedFusion = foldAtlasMergePresentationFusion", baseline.source)
        self.assertIn("observedMergedResult left right", baseline.source)
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertEqual(cases, guards.CONFEDERATION_RESULT_GUARDS | guards.CONFEDERATION_FUSION_GUARDS)
        self.assertEqual(guards.confederation_fold_client(None), (source, cases))

    def test_focused_fold_checks_retain_their_own_imports_and_certificates(self):
        self.assertEqual(guards.confederation_fold_client("requires the actual leaf"),
                         (guards.CONFEDERATION_FUSION_PUBLIC_SOURCE, guards.CONFEDERATION_FUSION_GUARDS))
        self.assertNotIn("AtlasConfederation.Result", guards.CONFEDERATION_FUSION_PUBLIC_SOURCE)
        self.assertEqual(guards.confederation_fold_client("drop the left child"),
                         (guards.CONFEDERATION_RESULT_PUBLIC_SOURCE, guards.CONFEDERATION_RESULT_GUARDS))
        self.assertNotIn("observedFusion", guards.CONFEDERATION_RESULT_PUBLIC_SOURCE)

    def test_confederation_result_opens_the_original_owner_at_every_entry_point(self):
        source = guards.CONFEDERATION_RESULT_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_RESULT_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 10)
        self.assertIn('LIQUID "--ple-local"', baseline.source)
        for name in ("observedAtomResult", "observedSingletonResult", "observedReindexedResult"):
            self.assertIn("ple " + name + " @-}", baseline.source)
        for call in ("withAtlasMergePresentationAtlas tree", "withAtlasConfederationResultingAtlas family",
                     "forgetAtlasConfederationTags family"):
            self.assertIn(call + " atlasOwner", baseline.source)
        for label, expected in (
            ("exchange the children", "mergeAtlasPresentations (atlasConfederationPresentation right) (atlasConfederationPresentation left)"),
            ("drop the right child", "atlasConfederationPresentation left"),
            ("drop the left child", "atlasConfederationPresentation right"),
        ):
            mutation = cases["confederation result cannot " + label]
            self.assertIn("(" + expected + ")", mutation)
            self.assertIn("observedFamilyResult (mergeAtlasConfederations left right)", mutation)

    def test_tagged_fold_requires_each_local_equation_and_the_original_order(self):
        source = guards.CONFEDERATION_FUSION_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_FUSION_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 5)
        self.assertIn("observedFusion = foldAtlasMergePresentationFusion", baseline.source)
        for label, equation in (
            ("the empty case", "base == observe empty"),
            ("the actual leaf", "observe (atom w) == leaf w"),
            ("the binary step", "observe (join x y) == combine (observe x) (observe y)"),
        ):
            body = cases["confederation fusion requires " + label]
            self.assertNotIn(equation, body)
            self.assertIn("proofGuard = foldAtlasMergePresentationFusion", body)
        swapped = cases["confederation fusion requires the branch order"]
        self.assertIn("combine (observe y) (observe x)", swapped)
        result = cases["confederation fusion requires the complete result"]
        self.assertIn("/= foldAtlasMergePresentation base leaf combine tree", result)

    def test_confederation_arrows_share_a_baseline_and_keep_individual_rejections(self):
        source = guards.CONFEDERATION_ARROW_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_COMPONENT_GUARDS | guards.CONFEDERATION_HOM_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 38))
        self.assertEqual(baseline.source, source)
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertEqual(len(batch.spans), 38)
        self.assertEqual(source.count('module '), 1)

    def test_confederation_hom_checks_the_two_selections_independently(self):
        cases = guards.CONFEDERATION_HOM_GUARDS
        source = guards.CONFEDERATION_ARROW_PUBLIC_SOURCE
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 20))
        self.assertIn("observedFamily = atlasConfederationHom", baseline.source)
        self.assertIn("observedPath = mapAtlasConfederationComponent", baseline.source)
        self.assertEqual(len(batch.spans), 20)
        for law, symbol in (("left identity", "LeftIdentity"), ("right identity", "RightIdentity"),
                            ("associativity", "Associativity")):
            case = cases[f"confederation hom checks {law}"]
            self.assertIn("proofGuard = atlasConfederationHom" + symbol, case)
            self.assertIn("/=", case)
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

    def test_atlas_evaluation_checks_both_routes_and_actual_owners(self):
        source = guards.ATLAS_EVALUATION_PUBLIC_SOURCE
        cases = guards.ATLAS_EVALUATION_PUBLIC_GUARDS
        self.assertIn("import Atlas\n", source)
        self.assertNotIn(".Internal", source)
        for label, method in (
            ("raw callback", "atlasMorphismPagination"),
            ("raw element", "mapAtlasMorphismElement"),
            ("raw source", "mapAtlasMorphismArrow"),
            ("materialized pagination", "atlasHomPagination"),
            ("materialized element", "mapAtlasHomElement"),
            ("materialized arrow", "mapAtlasHomArrow"),
        ):
            self.assertIn("proofGuard = " + method, cases["Atlas evaluation " + label])
        invalid = cases["Atlas evaluation requires actual ownership"]
        self.assertNotIn("SymbolicHomOwned", invalid)
        self.assertIn("morphismSourceOwner (materializeAtlasHom witness hom) == atlasWitnessOwner witness", invalid)
        self.assertIn("MorphismCompatible (materializeAtlasHom witness hom)", invalid)
        for route in ("raw", "materialized", "symbolic"):
            first = cases[f"Atlas evaluation {route} source"]
            second = cases[f"Atlas evaluation {route} target"]
            self.assertIn("somePageElementArrowSource result /=", first)
            self.assertIn("somePageElementArrowTarget result ==", first)
            self.assertIn("somePageElementArrowTarget result /=", second)
            self.assertIn("somePageElementArrowSource result ==", second)
        symbolic = cases["Atlas evaluation symbolic source"]
        self.assertEqual(symbolic.count("materializeAtlasHomObjects witness hom"), 2)
        self.assertIn("mapAtlasHomArrow witness hom edge", symbolic)
        self.assertIn("result /= normalizeSomeAtlasElement owner source",
                      cases["Atlas evaluation identity normalizes"])

    def test_pagination_requires_both_arrow_laws_through_the_public_api(self):
        source = guards.PAGINATION_PUBLIC_SOURCE
        cases = guards.PAGINATION_PUBLIC_GUARDS
        self.assertIn("import Pagination\n", source)
        self.assertNotIn(".Internal", source)
        for label, removed, retained in (
            ("precedence", "somePageElementPrecedes", "somePageElementTransported"),
            ("transport", "somePageElementTransported", "somePageElementPrecedes"),
        ):
            case = cases["pagination constructor requires " + label]
            self.assertIn("proofGuard = paginationMorphism", case)
            self.assertIn(removed + " sourceValue targetValue", case)
            self.assertIn(retained + " sourceValue targetValue", case)
            result = case.split("proof:() |")[1]
            self.assertNotIn(removed, result)
            self.assertIn(retained, result)
            self.assertIn("mapPaginationObject result == mapObject", result)

    def test_pagination_checks_categorical_order_and_separate_endpoints(self):
        cases = guards.PAGINATION_PUBLIC_GUARDS
        self.assertIn("proofGuard = Category.id", cases["pagination category identity action"])
        self.assertIn("proofGuard = (Category..)", cases["pagination category composition action"])
        sequential = cases["pagination category pointwise composition"]
        self.assertIn("result /= mapPaginationObject second (mapPaginationObject first x)", sequential)
        self.assertIn("mapPaginationObject (second Category.. first) x", sequential)
        for label, changed, fixed in (("source", "Source", "Target"), ("target", "Target", "Source")):
            case = cases["pagination coherence " + label]
            self.assertIn("somePageElementArrow" + changed + " result /=", case)
            self.assertIn("somePageElementArrow" + fixed + " result ==", case)
            self.assertIn("normalizePaginationArrow value edge", case)
            self.assertIn("withPageElementArrow (mapPaginationArrow morphism edge)",
                          cases["pagination unpacked " + label])
        twice = cases["pagination applying coherence twice"]
        self.assertIn("observedCoherentObject value (normalizePaginationElement value x)", twice)
        self.assertIn("result /= somePageElement (normalizePaginationElement value x)", twice)

    def test_atlas_map_checks_the_full_inclusion_and_projections(self):
        cases = guards.ATLAS_MAP_PUBLIC_GUARDS
        source = guards.ATLAS_MAP_PUBLIC_SOURCE
        self.assertIn("import AtlasMap\n", source)
        self.assertNotIn(".Internal", source)
        self.assertIn("atlasMapInclusionHom atlasMapInclusionFunctor", source)
        self.assertIn("atlasMapInclusionObject atlasMapInclusionFunctor", source)
        for label, method in (
            ("materializes the included arrow", "materializeAtlasHom"),
            ("projects the included pagination", "atlasHomPagination"),
            ("projects the entire padded cell", "mapAtlasHomElement"),
            ("projects the entire page arrow", "mapAtlasHomArrow"),
        ):
            self.assertIn(f"result /= {method} (atlasMapAtlas owner) (atlasMapHomUnderlying arrow)",
                          cases["Atlas map Hom " + label])
        image = cases["Atlas map Hom data retains the complete image"]
        self.assertIn("image /= mapAtlasHomData", image)
        self.assertIn("materializedImageSource image == occurrence", image)
        self.assertIn("materializedImageTargetOwner image == homTargetOwner", image)
        invalid = cases["Atlas map Hom data requires a valid occurrence"]
        self.assertNotIn("atlasWitnessElementValid", invalid)
        self.assertIn("SymbolicHomOwned", invalid)
        self.assertIn("proofGuard = mapAtlasMapHomData", invalid)
        self.assertIn("proofGuard = atlasMapCoversDatum", cases["Atlas map coverage requires a valid cell"])

    def test_materialization_checks_join_and_object_function_through_the_public_imports(self):
        source = guards.MATERIALIZATION_PUBLIC_SOURCE
        cases = guards.MATERIALIZATION_PUBLIC_GUARDS
        self.assertIn("import Atlas.Materialization\n", source)
        self.assertNotIn(".Internal", source)
        self.assertNotIn("import AtlasTransposal", source)
        self.assertIn("mapAtlasMorphismObject result /= mapAtlasMorphismActionElement action",
                      cases["materialization primitive object function"])
        join = cases["materialization composition checks join"]
        self.assertIn("MorphismCompatible first", join)
        self.assertIn("MorphismCompatible second", join)
        self.assertNotIn("morphismTargetOwner first == morphismSourceOwner second", join)
        for name in ("observedSymbolic", "observedMaterialized"):
            self.assertIn(name + " preserves sequential execution", cases)
            self.assertNotIn(name + " preserves sequential execution", guards.EXECUTION_AGREEMENT_PUBLIC_GUARDS)
            for premise in ("SymbolicHomOwned witness first", "SymbolicHomOwned (targetAtlasWitness witness first) second"):
                self.assertNotIn(premise, cases[name + " requires " + premise])

    def test_composite_client_checks_naturality_premises_on_the_public_operation(self):
        cases = guards.COMPOSITE_ACTION_PUBLIC_GUARDS
        for endpoint, other in (("source", "target"), ("target", "source")):
            guard = cases[f"composite naturality requires the owning {endpoint} endpoint"]
            self.assertIn("proofGuard = composeAtlasMorphismNaturality", guard)
            premise = "PublicNaturalityCellValid (atlasMorphismSource first) (arrow{} arrow)"
            self.assertNotIn(premise.format(endpoint.title()), guard)
            self.assertIn(premise.format(other.title()), guard)
        self.assertIn("result /= preimage (composeInsertions", cases["composite component retains the chosen inverse"])

    def test_complete_selection_distinguishes_maps_from_actions(self):
        alternative = guards.COMPLETE_ACTION_PUBLIC_GUARDS[
            "complete actions can differ despite matching owners and object maps"]
        self.assertIn("mapAtlasMorphismObject other == mapAtlasMorphismObject actual", alternative)
        self.assertIn("completeAtlasMorphismAction other", alternative)
        self.assertIn("withAtlasMorphismAction actual", alternative)
        for part in ("packet", "first", "second", "composed"):
            guard = guards.COMPLETE_IMAGE_PUBLIC_GUARDS[
                f"complete image selection retains the {part} primitive"]
            self.assertIn("selected /= completeMorphismPrimitive", guard)
            self.assertIn("withComplete", guard)
            if part == "composed":
                self.assertIn("composeAtlasMorphismActions secondAction firstAction", guard)

    def test_morphism_client_checks_the_owned_mapping_in_both_directions(self):
        source = guards.PRIMITIVE_MORPHISM_PUBLIC_SOURCE
        cases = guards.PRIMITIVE_MORPHISM_PUBLIC_GUARDS
        self.assertIn("import Atlas.Morphism\n", source)
        self.assertNotIn("LiquidInternal", source)
        self.assertIn("ownedInsertionMapping packet /= mapping", cases["owned insertion complete mapping"])
        self.assertIn("mapped /= applyInsertion (ownedInsertionMapping packet) datum",
                      cases["owned insertion application uses stored map"])
        self.assertIn("result /= preimage (ownedInsertionMapping packet) datum",
                      cases["owned insertion inverse uses stored preimage"])
        self.assertIn("result /= Just datum", cases["owned insertion left inverse"])
        self.assertIn("proofGuard = atlasMorphismActionNaturality",
                      cases["primitive morphism naturality requires accepted source data"])

    def test_morphism_requires_matching_owned_payloads(self):
        cases = guards.PRIMITIVE_MORPHISM_PUBLIC_GUARDS
        weaker = cases["primitive native requires the mapped payload"]
        for field in ("pageElementPage", "pageElementPosition", "pageElementTrace"):
            self.assertIn(field + " (ownedPageElement y) ==", weaker)
        self.assertNotIn("ownedPageElement y == mapAtlasMorphismActionObject", weaker)
        for side in ("source", "target"):
            claim = cases[f"primitive native requires the {side} domain"]
            self.assertEqual(claim.count("ownedPageElementLookup"), 2)
            self.assertIn("not (NativeAt", cases[f"primitive native retains the {side} lookup"])
        self.assertIn("ownedInsertionMapping packet /=", cases["primitive native retains Mapping"])
        self.assertIn("/= identityAtlasObjectMap", cases["complete identity action retains its map witness"])
        self.assertIn("/= atlasObjectMap",
                      guards.COMPOSITE_ACTION_PUBLIC_GUARDS["complete composite action retains its map witness"])

    def test_page_public_client_checks_cells_and_final_index_requirements(self):
        source = guards.PAGE_PUBLIC_SOURCE
        cases = guards.PAGE_PUBLIC_GUARDS
        baseline, *batches = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertIn("import PageElements\n", baseline.source)
        self.assertNotIn(".Internal", baseline.source)
        self.assertEqual([len(batch.spans) for batch in batches], [16, 16, 16, 9])
        for label, changed, kept in (
            ("singleton last cell retains the origin value", "originChain", "lastChain"),
            ("last cell retains the final chain and value", "lastChain", "originChain"),
        ):
            guard = cases["page public " + label]
            self.assertIn("result /= Trace.PageElementCell (" + changed, guard)
            self.assertIn("result == Trace.PageElementCell (" + kept, guard)
        self.assertIn("result /= see (Trace.pageElementCell x)", cases["page public arbitrary value observer"])
        self.assertIn("normalizePageElement category x) /=", cases["page public idempotence"])
        no_page = cases["final region indexing requires a final-page occurrence"]
        no_trace = cases["page public final index requires a valid trace"]
        self.assertIn("pageElementTraceValid category occurrence", no_page)
        self.assertNotIn("Trace.pageElementPage occurrence", no_page)
        self.assertIn("Trace.pageElementPage occurrence", no_trace)
        self.assertNotIn("pageElementTraceValid category occurrence", no_trace)
        for snippet in (no_page, no_trace):
            self.assertIn("proofGuard = finalPageElementIndex", snippet)
            self.assertIn("result == chainIndex", snippet)

    def test_page_structure_checks_preserve_cells_and_both_hidden_endpoints(self):
        source = guards.PAGE_STRUCTURE_PUBLIC_SOURCE
        cases = guards.PAGE_STRUCTURE_GUARDS
        baseline, *batches = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertNotIn(".Internal", baseline.source)
        self.assertEqual([len(batch.spans) for batch in batches], [16, 16, 16, 8])
        self.assertIn("result /= see (pageElementCell x)", cases["page structure arbitrary cell observer"])
        self.assertIn("somePageElementCell result /= somePageElementCell x",
                      cases["page structure hidden normalized cell"])
        for end in ("source", "target"):
            self.assertIn(f"{end} /= somePageElementArrow{end.title()} packed",
                          cases[f"page structure unpacked {end}"])
            self.assertIn(f"arrow position requires the {end} trace shape", cases)

    def test_native_trace_guards_cover_both_lookup_paths_and_the_chosen_inverse(self):
        source = guards.PAGE_TRACE_PUBLIC_SOURCE
        cases = guards.PAGE_TRACE_GUARDS
        baseline, *batches = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual([len(batch.spans) for batch in batches], [16, 16])
        self.assertIn("import PageElements.TraceChain", baseline.source)
        self.assertNotIn(".Internal", baseline.source)
        self.assertIn("chainLookup (pageTraceChain pages page) position",
                      cases["trace public chain lookup at position"])
        self.assertIn("result /= folioTraceLookup pages page position", cases["trace public native lookup"])
        self.assertIn("chainLookup result /= pageTraceLookup pages page",
                      cases["trace public chain lookup function"])
        self.assertIn("orderedPreimage result /= pageTraceNext pages page", cases["trace public preimage"])
        self.assertIn("orderedApply result /= previousPageTrace pages page", cases["trace public forward"])
        self.assertIn("native trace chains cannot widen their accepted carrier", cases)

    def test_folio_construction_and_lookup_guards_batch_through_public_modules(self):
        raw = guards.FOLIO_PRESENTATION_PUBLIC_GUARDS
        public = guards.FOLIO_PUBLIC_GUARDS
        for source, cases, sizes in (
                (guards.FOLIO_PRESENTATION_PUBLIC_SOURCE, raw, [16, 5]),
                (guards.FOLIO_PUBLIC_SOURCE, public, [16, 9])):
            baseline, *batches = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
            self.assertNotIn(".Internal", baseline.source)
            self.assertEqual([len(batch.spans) for batch in batches], sizes)
            self.assertTrue(all(batch.public_batch for batch in batches))
        self.assertIn("OriginFolio 0", raw["folio origins reject a zero cached length"])
        self.assertIn("SnocPage (FolioStep (folioLengthData pages) pages transition)",
                      raw["folio append rejects an unchanged cached length"])
        self.assertIn("unop (folioOriginToFinal result) /=", public["folio public append composite"])
        self.assertIn("consolidationPreimage (unop (composeFolioMaps g f))",
                      raw["folio presentation composed preimage"])
        for end in ("source", "target"):
            wrong = public[f"folio public {end} uses the reverse arrow"]
            self.assertIn(f"pageOrder{end.title()} order", wrong)
            self.assertIn(f"ordered{end.title()} mapping", wrong)

    def test_consolidation_category_guards_use_the_public_instances(self):
        source = guards.CONSOLIDATION_CATEGORY_PUBLIC_SOURCE
        cases = guards.CONSOLIDATION_CATEGORY_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 6)
        self.assertIn("import Consolidation\n", baseline.source)
        self.assertNotIn(".Internal", baseline.source)
        for kind in ("ordinary", "opposite", "carrier"):
            identity = cases[f"consolidation category {kind} identity"]
            compose = cases[f"consolidation category {kind} compose"]
            self.assertIn("proofGuard = Category.id", identity)
            self.assertIn("proofGuard = (Category..)", compose)
            self.assertIn("/=", identity)
            self.assertIn("/=", compose)

        modules = {"Consolidation": (None, "", []), "Consolidation.Core": (None, "", [])}
        with patch.object(liquid, "checked_interfaces", return_value={"Consolidation": "checked"}):
            self.assertIsNotNone(guards.guard_context(source, None, [], {}, modules))

    def test_consolidation_public_guards_retain_both_functions_and_opposite_order(self):
        source = guards.CONSOLIDATION_PUBLIC_SOURCE
        cases = guards.CONSOLIDATION_GUARDS
        baseline, *batches = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertIn("import Consolidation.Core", baseline.source)
        self.assertNotIn("Consolidation.Internal", baseline.source)
        self.assertEqual([len(batch.spans) for batch in batches], [16, 16])
        forward = cases["consolidation checks the composite map function"]
        section = cases["consolidation checks the composite preimage function"]
        self.assertIn("applyConsolidation out /= composeFunctions (applyConsolidation g) (applyConsolidation f)", forward)
        self.assertIn("consolidationPreimage out == composeFunctions", forward)
        self.assertIn("applyConsolidation out == composeFunctions", section)
        self.assertIn("consolidationPreimage out /= composeFunctions (consolidationPreimage f) (consolidationPreimage g)", section)
        opposite = cases["consolidation checks the opposite preimage"]
        self.assertIn("result /= consolidationPreimage (unop g) (consolidationPreimage (unop f) y)", opposite)
        self.assertIn("consolidationPreimage (unop (composeCoconsolidations g f)) y", opposite)
        self.assertIn("restrictedConsolidation", cases["consolidation checks the accepted preimage"])
        self.assertIn("consolidationPointSurjective", cases["consolidation checks the pointwise section"])

    def test_ordinal_laws_guard_each_side_of_the_interval_and_lift(self):
        source = guards.ORDINAL_LAWS_PUBLIC_SOURCE
        cases = guards.ORDINAL_LAWS_PUBLIC_GUARDS
        baseline, *batches = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual([len(batch.spans) for batch in batches], [16, 8])
        self.assertNotIn("DatraOrdinal.Internal", baseline.source)
        lower = "not (ordinalLT x prefix)"
        upper = "ordinalLT x (addOrdinals prefix suffix)"
        total = "total == addOrdinals x y"
        width = "len (ordinalCoefficients total) == len (ordinalCoefficients x)"
        for label, removed, kept in (
            ("subtraction requires the lower bound", lower, upper),
            ("subtraction requires the upper bound", upper, lower),
            ("lifting requires the actual sum", total, width),
            ("lifting requires the unchanged width", width, total),
        ):
            with self.subTest(label=label):
                clause = cases["ordinal law " + label]
                self.assertNotIn(removed, clause)
                self.assertIn(kept, clause)
        self.assertIn("addCoefficientsLift leading xs ys zs", baseline.source)
        self.assertIn("ordinalLongNotBelowOmega (ordinalCoefficients x)", baseline.source)
        self.assertIn("ordinalAtNaturalRank width code", baseline.source)

    def test_ordinal_encoding_checks_each_inverse_through_the_public_api(self):
        source = guards.ORDINAL_PUBLIC_SOURCE
        cases = guards.ORDINAL_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), len(cases))
        self.assertIn("import DatraOrdinal.Laws (ordinalDecodeEncode)", baseline.source)
        self.assertNotIn("DatraOrdinal.Internal", baseline.source)
        manifest = json.loads((guards.ROOT / "datra-lean/lean-correspondence.json").read_text())
        implementations = {
            entry["haskell_declaration"]: entry["lean_declaration"] for entry in manifest["theorems"]
            if entry["haskell_file"].endswith("/NaturalEncoding.hs")
        }
        for label, proof, theorem in (
            ("recovers both coordinates", "unpairPair", "unpairNatural_pair"),
            ("recovers every pair code", "pairUnpair", "pair_unpairNatural"),
            ("preserves the entire coefficient list", "decodeEncode", "decode_encode"),
            ("recovers every list code", "encodeDecode", "encode_decode"),
        ):
            with self.subTest(proof=proof):
                self.assertEqual(implementations[proof], theorem)
                self.assertIn(f"proofGuard = {proof}", cases["ordinal public encoding " + label])
        ordinal = cases["ordinal public encoding retains the ordinal"]
        self.assertIn("ordinal (decodeNaturalList (encodeNaturalList (ordinalCoefficients value)))", ordinal)
        self.assertIn("result /= value", ordinal)

    def test_dominion_client_separates_the_raw_decoder_and_checked_lookup(self):
        source = guards.DOMINION_PUBLIC_SOURCE
        cases = guards.DOMINION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 13)
        self.assertIn("import Dominion\n", baseline.source)
        self.assertNotIn("Dominion.Internal", baseline.source)
        enumeration = cases["Dominion enumeration retains every decoder result"]
        self.assertIn("elementAt (embed owner) index", enumeration)
        self.assertIn("result /= unrank owner index", enumeration)
        self.assertNotIn("lookupRank", enumeration)
        miss = cases["Dominion rank lookup preserves a missing candidate"]
        self.assertIn("unrank owner index == Nothing", miss)
        self.assertIn("result /= Nothing", miss)
        reject = cases["Dominion rank lookup discards an off-image decoder result"]
        self.assertIn("unrank owner index == Just value", reject)
        self.assertIn("then Just value else Just value", reject)
        self.assertIn("lookupRank owner index", reject)
        self.assertIn("proofGuard = memberDominion", cases["existential Dominion packaging cannot discard membership"])

    def test_dominion_component_clients_require_the_actual_origin_and_decode_raw_data(self):
        for prefix, source, cases in (
            ("ranked", guards.RANKED_COALITION_PUBLIC_SOURCE, guards.RANKED_COALITION_PUBLIC_GUARDS),
            ("chained", guards.CHAINED_COALITION_PUBLIC_SOURCE, guards.CHAINED_COALITION_PUBLIC_GUARDS),
        ):
            baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
            self.assertEqual(len(batch.spans), len(cases))
            self.assertEqual(sum(label.startswith(prefix + " component ") for label in cases), 3)
            self.assertIn("preimage insertion (cellValue datum)", baseline.source)
            self.assertIn("SomePageElement target == originPageElement", baseline.source)
            wrong_origin = cases[f"{prefix} component inverse requires the owning origin"]
            self.assertIn("cellTraceValid", wrong_origin)
            self.assertNotIn("originPageElement", wrong_origin)
            self.assertIn(f"proofGuard = {prefix}ComponentLeftInverse", wrong_origin)
            self.assertIn("result /= preimage", batch.source)
            self.assertIn("/= Just value", batch.source)

    def test_dominion_traversals_observe_both_public_arrows_in_one_batch(self):
        source = guards.DOMINION_TRAVERSAL_PUBLIC_SOURCE
        cases = guards.DOMINION_TRAVERSAL_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 10)
        self.assertNotIn("import DomanialInclusion.Internal", baseline.source)
        self.assertNotIn("import DomanialInclusion.Traversal", baseline.source)
        for prefix, args in (("ranked", "source target insertion"), ("chained", "target insertion source")):
            call = f"{prefix}DominionInsertionTraversal {args}"
            self.assertIn(f"stableCoalitionRawPreimage ({call}) raw", baseline.source)
            self.assertIn(f"{prefix}CoalitionInsertion target insertion", baseline.source)
            self.assertIn(f"{prefix}ComponentLeftInverse target insertion", baseline.source)
            self.assertEqual(sum(label.startswith(prefix + " traversal ") for label in cases), 5)
            decoder = cases[f"{prefix} traversal retains the component decoder"]
            self.assertIn(f"{prefix}ComponentBackward other", decoder)
            self.assertIn(f"{prefix}CoalitionInsertion target insertion", decoder)
            self.assertIn(f"{prefix}CoalitionInsertion target other", batch.source)
            self.assertIn(f"result /= coalitionInsertionPreimage source ({prefix}CoalitionInsertion", batch.source)

    def test_chained_insertion_has_a_restricted_image_and_unrestricted_lookup(self):
        source = guards.CHAINED_COALITION_PUBLIC_SOURCE
        cases = guards.CHAINED_COALITION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 16)
        self.assertIn("import ChainedDominionAtlas.Coalition", baseline.source)
        forward = cases["chained coalition insertion retains its mapped value"]
        self.assertIn("coalitionElementValid (chainedDominionAtlas owner) element", forward)
        self.assertIn("coalitionElementSource element == originPageElement", forward)
        self.assertIn("forward input", forward)
        inverse = cases["chained coalition insertion preserves every supplied lookup"]
        self.assertIn("result /= preimage insertion (chainedCoalitionValue element)", inverse)
        self.assertIn("backward element", inverse)
        self.assertNotIn("coalitionElementValid", inverse)
        self.assertNotIn("originPageElement", inverse)

    def test_chained_workers_check_the_complete_action_without_coalition_imports(self):
        clients = (
            (guards.CHAINED_PRESENTATION_PUBLIC_SOURCE, guards.CHAINED_PRESENTATION_PUBLIC_GUARDS, 20),
            (guards.CHAINED_OWNER_PUBLIC_SOURCE, guards.CHAINED_OWNER_PUBLIC_GUARDS, 9),
            (guards.CHAINED_CANONICAL_PUBLIC_SOURCE, guards.CHAINED_CANONICAL_PUBLIC_GUARDS, 5),
            (guards.CHAINED_COVERAGE_PUBLIC_SOURCE, guards.CHAINED_COVERAGE_PUBLIC_GUARDS, 4),
        )
        for source, cases, size in clients:
            baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 20))
            self.assertEqual(len(batch.spans), size)
            self.assertNotIn("ChainedDominionAtlas", liquid.source_imports(baseline.source))
            self.assertNotIn(".Internal", baseline.source)
        presentation = guards.CHAINED_PRESENTATION_PUBLIC_GUARDS
        self.assertIn("result /= cellPreimage", presentation["chained presentation retains the selected partial inverse"])
        self.assertIn("/= chainedDominionDataMap", presentation["chained assembly retains its arrow action"])
        owner = guards.CHAINED_COVERAGE_PUBLIC_GUARDS["chained coverage map retains the exact source owner"]
        self.assertIn("atlasWitnessOwner (atlasMapAtlas result) /= atlasOwner (chainedDominionAtlas retained)", owner)
        self.assertIn("proofGuard = chainedDominionAtlasMap", owner)

    def test_index_transport_requires_more_than_equal_owners(self):
        source = guards.INDEXED_MATERIALIZATION_PUBLIC_SOURCE
        cases = guards.INDEXED_MATERIALIZATION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 16)
        self.assertNotIn(".Internal", baseline.source)
        self.assertIn("observedTransport = transportMaterializedMorphism", baseline.source)
        self.assertIn("observedRaw = materializeAtlasObjectHom", baseline.source)
        prefix = "indexed materialization "
        owners = cases[prefix + "agreement cannot use only the owners"]
        self.assertIn("morphismSourceOwner second == morphismSourceOwner first", owners)
        self.assertIn("morphismTargetOwner second == morphismTargetOwner first", owners)
        self.assertNotIn("materializedMorphismIdentity second", owners)
        self.assertIn("proofGuard = materializedMorphismIdentityAgrees", owners)
        compatible = cases[prefix + "ownership requires compatible arrows"]
        witness = cases[prefix + "ownership requires the supplied witness"]
        self.assertIn("atlasWitnessOwner witness", compatible)
        self.assertNotIn("morphismOwnersCompatible raw", compatible)
        self.assertNotIn("atlasWitnessOwner witness", witness)
        self.assertIn("morphismOwnersCompatible raw", witness)

    def test_public_recipe_guards_check_both_sides_of_the_construction(self):
        source = guards.CONSTRUCTION_PUBLIC_SOURCE
        cases = guards.CONSTRUCTION_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 8))
        self.assertEqual(len(batch.spans), 8)
        self.assertIn("import PageElements.Construction", baseline.source)
        self.assertIn("import Atlas.Construction", baseline.source)
        self.assertNotIn(".Internal", baseline.source)
        self.assertIn("paginationFromPageElements (constructPageElements recipe)", baseline.source)
        method = cases["stable construction method retains the original pagination"]
        self.assertIn("atlasPresentationPagination presentation /= atlasPagination owner", method)
        self.assertIn("proofGuard = atlasDataPresentation", method)
        other = cases["stable construction retains the original pagination"]
        self.assertIn("atlasPagination other /= atlasPagination owner", other)
        self.assertIn("atlasPagination value == atlasPagination other", other)
        for key in ("fixed Atlas", "stable"):
            description = cases[f"{key} construction retains its complete presentation"]
            self.assertIn("atlasDescription value /=", description)
            self.assertIn("atlasPagination value ==", description)

    def test_native_page_projections_and_data_images_share_one_public_client(self):
        source = guards.NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE
        cases = guards.NATIVE_DATA_IMAGE_EXACT_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual(len(batch.spans), 16)
        for api in ("AtlasTransposal", "OrderedAtlasTransposal"):
            self.assertIn("import " + api + "\n", baseline.source)
            self.assertNotIn("import " + api + ".", baseline.source)
        for part in ("pagination", "element", "arrow"):
            title = f"transposal projection ordered {part} retains the "
            native = cases[title + "transposal"]
            hom = cases[title + "Hom"]
            self.assertRegex(native, r"result /= \w+ witness \(orderedAtlasTransposalTransposal arrow\)")
            self.assertRegex(native, r"result == \w+ witness \(orderedAtlasTransposalHom arrow\)")
            self.assertRegex(hom, r"result == \w+ witness \(orderedAtlasTransposalTransposal arrow\)")
            self.assertRegex(hom, r"result /= \w+ witness \(orderedAtlasTransposalHom arrow\)")
        lookup = cases["transposal projection ordered lookup retains the chosen inverse"]
        self.assertIn("result /= atlasTransposalPreimage (orderedAtlasTransposalTransposal arrow) y", lookup)
        self.assertIn("proofGuard = orderedAtlasTransposalPreimage", lookup)

    def test_federation_uses_both_owners_lookups_and_the_distinct_rank_callback(self):
        source, cases = guards.ATLAS_FEDERATION_CLIENT
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 32))
        self.assertEqual(len(batch.spans), 32)
        self.assertIn("import AtlasFederation\n", baseline.source)
        self.assertNotIn("import AtlasFederation.", baseline.source)
        for side, owner, cell in (("left", "l", "u"), ("right", "r", "v")):
            weak = cases[f"Atlas federation requires the {side} owner"]
            self.assertIn("proofGuard = atlasFederation", weak)
            self.assertNotIn(f"atlasConfederationComponent family {owner})", weak)
            weak = cases[f"Atlas federation covers every accepted {side} datum"]
            self.assertIn("proofGuard = separatedCorrespondingPageElements", weak)
            self.assertNotIn(f"atlasAcceptsDatum {owner} (ownedPageElement {cell})", weak)
            self.assertIn(f"not (FederationHit {owner} {cell})",
                          cases[f"Atlas federation recovers {side} lookup"])
        for name in ("Evidence", "Separation"):
            for branch, result in (("distinct", "Just"), ("equal", "Nothing")):
                wrong = cases[f"Atlas federation {name} preserves the {branch} rank result"]
                self.assertIn(f"v /= {result}", wrong)
                self.assertIn(f"atlasFederation{name} (atlasFederation family check) l r", wrong)

    def test_horizontal_sum_client_observes_each_tag_path_and_inverse_pair(self):
        source, cases = guards.ATLAS_HORIZONTAL_SUM_CLIENT
        baseline, first, second = guards.guard_checks(source, guard_batches(source, list(cases.items()), 24))
        self.assertEqual([len(first.spans), len(second.spans)], [24, 24])
        self.assertIn("import AtlasHorizontalSum\n", baseline.source)
        self.assertNotIn("import AtlasHorizontalSum.", baseline.source)
        for side in ("left", "right"):
            weak = cases[f"Atlas horizontal sum pair requires {side} actual target"]
            self.assertIn("proofGuard = atlasHorizontalSumHom", weak)
            self.assertNotIn(f"Witness {side[0]}s) {side} ==", weak)
        for name in ("Braider", "Associator", "LeftUnitor", "RightUnitor"):
            for projection in ("fst", "snd"):
                guard = cases[f"Atlas horizontal sum {name} retains {projection}"]
                self.assertIn(f"{projection} p /=", guard)
                self.assertIn(f"case atlas{name} ", guard)
        for label, body in cases.items():
            if " preserves " in label:
                self.assertEqual(body.count("| True}"), 1)
                self.assertIn("path == identityAtlasConfederationComponentHom" if label.endswith("tag")
                              else "next == ", body)
        self.assertIn("atlasConfederationComponent (atlasHorizontalSum (atlasHorizontalSum l m) r) (Left (Right tag))",
                      baseline.source)
        self.assertIn("atlasConfederationComponent (atlasHorizontalSum l (atlasHorizontalSum m r)) (Right (Left tag))",
                      baseline.source)
        self.assertIn("AssociateAt l m r h (Left (Right tag)) next path", baseline.source)
        self.assertIn("UnassociateAt l m r h (Right (Left tag)) next path", baseline.source)

    def test_canonical_confederation_guard_preserves_each_selected_path_and_tag(self):
        source = guards.CONFEDERATION_CANONICAL_PUBLIC_SOURCE
        cases = guards.CONFEDERATION_CANONICAL_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 39))
        self.assertIn("import AtlasConfederation\n", baseline.source)
        self.assertNotIn("import AtlasConfederation.", baseline.source)
        self.assertEqual(len(batch.spans), 39)
        self.assertIn("targetIdentity (atlasConfederationWitness right)", baseline.source)
        self.assertIn("(mapAtlasConfederationIndex w h tag, mapAtlasConfederationComponent w h tag)", baseline.source)
        for field, fact in (("primitive", "PacksFamilyAction"), ("index", "StoredFamilyIndex"),
                            ("component", "StoredFamilyPath")):
            body = cases["canonical confederation projects the stored " + field]
            self.assertIn("not (" + fact, body)
            self.assertEqual(body.count("not ("), 1)
        for name in ("singleton", "left", "right", "paired left", "paired right"):
            title = "canonical confederation " + name + " selects the original "
            tag, path = cases[title + "tag"], cases[title + "path"]
            self.assertRegex(tag, r"next:[^|]+\| True\}")
            self.assertNotRegex(path, r"next:[^|]+\| True\}")
            self.assertRegex(path, r"path:AtlasConfederationComponentHom \|\s*True\}")
            self.assertNotRegex(tag, r"path:AtlasConfederationComponentHom \|\s*True\}")
            for body in (tag, path):
                self.assertIn("ActionAt ", body)
                self.assertNotIn("= observed", body)
        for side, other in (("left", "right"), ("right", "left")):
            weak = cases[f"canonical confederation pair requires {side} actual target"]
            for branch in (side, other):
                observation = f"targetAtlasConfederationWitness (atlasConfederationWitness {branch[0]}s) {branch} =="
                self.assertEqual(observation in weak, branch == other)
            self.assertIn("proofGuard = mergeAtlasConfederationHoms", weak)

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

    def test_ordered_constructor_checks_both_retention_and_the_callback(self):
        source = guards.ORDERED_TRANSPOSAL_PUBLIC_SOURCE
        cases = guards.ORDERED_TRANSPOSAL_PUBLIC_GUARDS
        baseline, batch = guards.guard_checks(source, guard_batches(source, list(cases.items()), 16))
        self.assertEqual([label for label, _, _ in batch.spans], list(cases))
        self.assertIn("observedOrderConstructor _ = orderedAtlasTransposal", baseline.source)
        self.assertIn("raw = ownedTransposalElementRaw left", baseline.source)
        self.assertIn("orderedAtlasTransposalOwnedOrder witness result raw right", baseline.source)
        self.assertIn("orderedAtlasTransposalLeftInverse result left", baseline.source)
        changed = cases["ordered transposal constructor retains the supplied transposal"]
        self.assertIn("orderedAtlasTransposalTransposal result /= transposal", changed)
        missing = cases["ordered transposal constructor requires the order guarantee"]
        self.assertIn("atlasTransposalElementLT left right", missing)
        self.assertNotIn("mapAtlasTransposalObject transposal", missing)
        self.assertIn("orderedAtlasTransposalTransposal result == transposal", missing)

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
            mutated = [case for case in guards.CHARTER_ADJUNCTION_PUBLIC_GUARDS.values()
                       if f"proofGuard = cartography{method}Law cartographyLemma" in case]
            self.assertEqual(len(mutated), 1)
            self.assertIn("/= mapMaterializedTransversalImage", mutated[0])
        cases = list(guards.CHARTER_ADJUNCTION_PUBLIC_GUARDS.items())
        self.assertEqual(len(cases), 42)
        batches = guard_batches(source, cases, 21)
        self.assertEqual([(batch, len(items)) for batch, items in batches], [(True, 21), (True, 21)])

    def test_adjunction_client_applies_the_public_maps_with_their_original_evidence(self):
        source = guards.CHARTER_ADJUNCTION_PUBLIC_SOURCE
        self.assertNotIn("import Charter.", source)
        for worker, method, operation, result, premises in (
            (guards.CHARTER_MAP_WITNESS_PUBLIC_SOURCE, "observedFunctor", "charterFunctorHom",
             "chartMap", ("CharterWitnessOwned", "CharterWitnessBackward", "CharterWitnessLeftInverse")),
            (guards.CHARTER_LIFT_WITNESS_PUBLIC_SOURCE, "observedHomMap", "chartHomEquivTo",
             "chartLift", ("CharterWitnessOwned",)),
            (guards.CHARTER_LOWER_PUBLIC_SOURCE, "observedFrom", "chartHomEquivFrom",
             "composeAtlasTransversals", ("CounitLeftInverse",)),
        ):
            original = guards.public_observation(worker, method).strip()
            self.assertIn(original, source)
            self.assertIn(f"{method} = {operation}", original)
            cases = [case for case in guards.CHARTER_ADJUNCTION_PUBLIC_GUARDS.values()
                     if f"proofGuard = {operation}" in case]
            self.assertEqual(len(cases), len(premises) + 1)
            self.assertTrue(any(f"result /= {result}" in case and all(p in case for p in premises)
                                for case in cases))
            dropped = [tuple(p for p in premises if p not in case) for case in cases
                       if f"result == {result}" in case]
            self.assertCountEqual(dropped, [(p,) for p in premises])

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

    def test_public_typecheck_collects_one_baseline_and_all_cases_before_compiling(self):
        for batch_size, expected in ((2, [0, 2]), (1, [0, 1, 1])):
            with self.subTest(batch_size=batch_size), patch.object(liquid, "check") as compiler:
                self.check(typecheck=True, clients=["ExamplePublicGuard"], batch_size=batch_size)
                compiler.assert_called_once()
                sources = compiler.call_args.kwargs["typecheck_clients"]
                self.assertEqual([s.count("{-@ proofGuard") for s in sources], expected)
                self.assertTrue(all("module ExamplePublicGuard where" in s for s in sources))
                self.assertFalse(self.calls)
                self.assertFalse((self.cache / ".proof-guards").exists())

    def test_public_typecheck_skips_ghc_rejections_and_never_uses_checked_interfaces(self):
        with patch.object(liquid, "check") as compiler, patch.object(liquid, "library_plan") as plan, \
                contextlib.redirect_stdout(io.StringIO()):
            guards.run(typecheck=True, clients=["OwnedPageElementPublicGuard"], dry_run=True,
                       interface_dir=self.root / "absent", build_dir="isolated")
        compiler.assert_called_once()
        options = compiler.call_args.kwargs
        self.assertTrue(options["dry_run"])
        self.assertEqual(options["build_dir"], "isolated")
        client = guards.OWNED_PAGE_ELEMENT_PUBLIC_SOURCE
        cases = list(guards.OWNED_PAGE_ELEMENT_PUBLIC_GUARDS.items())
        expected = list(guards.guard_checks(client, guard_batches(client, cases, guards.DEFAULT_BATCH_SIZE)))
        self.assertEqual(len(options["typecheck_clients"]), len(expected))
        for source in options["typecheck_clients"]:
            self.assertNotIn("proofGuard owned source = owned {", source)
            self.assertNotIn("proofGuard domain source = OwnedPageElement", source)
        plan.assert_not_called()

    def test_exact_clients_intersect_descriptions_and_keep_type_checks(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            guards.run(dry_run=True, clients=["MaterializationPublicGuard", "PrimitiveMorphismPublicGuard"])
        self.assertIn("Planned 137 proof guards in 11 compiler calls", out.getvalue())
        self.assertNotIn("Atlas.Presheaf", out.getvalue())
        with contextlib.redirect_stdout(io.StringIO()) as out:
            guards.run(dry_run=True, clients=["MaterializationPublicGuard"], pattern="^symbolic composition ")
        self.assertNotIn("CompositionCasesPublicGuard", out.getvalue())
        self.assertIn("Planned 5 proof guards", out.getvalue())
        with contextlib.redirect_stdout(io.StringIO()) as out:
            guards.run(dry_run=True, clients=["OwnedPageElementPublicGuard"])
        self.assertIn("Planned 23 proof guards", out.getvalue())
        self.assertIn("isolated type guard", out.getvalue())
        with contextlib.redirect_stdout(io.StringIO()) as out:
            guards.run(dry_run=True, clients=["ConfederationFusionPublicGuard"])
        self.assertIn("ConfederationFusionPublicGuard", out.getvalue())
        self.assertNotIn("ConfederationResultPublicGuard", out.getvalue())
        with self.assertRaisesRegex(SystemExit, "UnknownPublicGuard"), contextlib.redirect_stdout(io.StringIO()):
            guards.run(dry_run=True, clients=["MaterializationPublicGuard", "UnknownPublicGuard"])

    def test_exact_client_shares_the_cached_baseline_and_batch_with_a_filter(self):
        with contextlib.redirect_stdout(io.StringIO()):
            guards.run(clients=["ExamplePublicGuard"], interface_dir=self.cache)
        self.assertEqual(len(self.calls), 2)
        self.assertIn("0 compiler calls", self.check())
        self.assertFalse(self.calls)

    def test_compiler_timing_separates_child_cpu_from_elapsed_time(self):
        # The two children run serially. Unrelated work in this process is excluded.
        samples = [os.times_result((10, 20, u, s, 0)) for u, s in ((5, 1), (7, 2), (7, 2), (11, 4))]
        with patch.object(liquid.time, "monotonic", side_effect=[0, 8, 8, 19]), \
                patch.object(guards.os, "times", side_effect=samples):
            output = self.check()
        self.assertIn("8.0s wall, 3.0s CPU", output)
        self.assertIn("11.0s wall, 6.0s CPU", output)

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
