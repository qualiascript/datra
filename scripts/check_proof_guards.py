#!/usr/bin/env python3
"""Require LiquidHaskell to reject false Atlas, coverage, and inverse laws.

Each check compiles an isolated copy of the production module using the built
library's interfaces. No failed proof or expected-failure directive enters the
library, and the temporary sources and compiler artifacts are always removed.
Run after `make -C datra-haskell verify-liquid`, or select guards with --filter
and supply --interface-dir after checking their modules with check_liquid_modules.py.
Use --batch-size to share compiler startup across independent public rejection
cases. Every case must still produce its own refinement mismatch.
"""
import argparse
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
HASKELL = ROOT / "datra-haskell"


def independent_guard(guard):
    """Batch only one annotated, unreflected test function per block."""
    annotations = re.findall(r"\{-@(.*?)@-\}", guard, re.S)
    declarations = re.findall(r"^([A-Za-z_]\w*)\b", guard, re.M)
    return (len(annotations) == 1
            and re.match(r"\s*proofGuard\s*::", annotations[0]) is not None
            and declarations.count("proofGuard") == 2
            and set(declarations) == {"proofGuard"}
            and not re.search(r"^\s*#", guard, re.M))


def guard_batch(source, cases):
    """Give independent functions distinct names and retain their line spans."""
    text = source
    spans = []
    for index, (description, guard) in enumerate(cases):
        if not independent_guard(guard):
            raise ValueError(f"Cannot batch dependent guard: {description}")
        text += "\n"
        start = text.count("\n") + 1
        text += re.sub(r"\bproofGuard\b", f"proofGuardCase{index}", guard) + "\n"
        spans.append((description, start, text.count("\n")))
    return text, spans


def guard_batches(source, cases, batch_size):
    """Batch independent public cases even when a fixture has isolated cases."""
    public = (batch_size > 1
              and re.search(r"^module\s+\w*Public\w*Guard\s+where", source, re.M)
              and not re.search(r"\bproofGuard\b", source))
    batches, pending = [], []

    def flush():
        if pending:
            batches.append((len(pending) > 1, pending.copy()))
            pending.clear()

    for case in cases:
        if public and independent_guard(case[1]):
            pending.append(case)
            if len(pending) == batch_size:
                flush()
        else:
            flush()
            batches.append((False, [case]))
    flush()
    return batches


def batch_rejected(returncode, output, target, spans):
    """Accept only refinement mismatches inside every requested case."""
    output = re.sub(r"\x1b\[[0-9;]*m", "", output)
    if (returncode != 1 or "LIQUID: ERROR" in output
            or re.search(r"^<no location info>: error", output, re.M)):
        return False
    reported = re.findall(r"^(.+?):\d+:\d+: error:", output, re.M)
    if any(path != str(target) for path in reported):
        return False
    errors = list(re.finditer(re.escape(str(target)) + r":(\d+):\d+: error:", output))
    if not errors:
        return False
    rejected = set()
    for index, error in enumerate(errors):
        end = errors[index + 1].start() if index + 1 < len(errors) else len(output)
        if "Liquid Type Mismatch" not in output[error.end():end]:
            return False
        line = int(error[1])
        case = next((i for i, (_, start, end) in enumerate(spans) if start <= line <= end), None)
        if case is None:
            return False
        rejected.add(case)
    return len(rejected) == len(spans)


SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Atlas/Presheaf.hs"
GUARDS = {
    "inhabited equality witnesses cannot prove False": """
{-@ proofGuard :: AtlasEquality a b -> { proof:() | False } @-}
proofGuard :: AtlasEquality a b -> ()
proofGuard (AtlasEquality Refl) = ()
""",
    "identity and composite constructors remain distinct": """
{-@
proofGuard :: () -> { proof:() |
  presheafIdentity == CompositeAtlasHom presheafIdentity presheafIdentity }
@-}
proofGuard :: () -> ()
proofGuard () = ()
""",
    "symbolic composition does not acquire a false left unit": """
{-@
proofGuard :: arrow:AtlasHom source target -> { proof:() |
  presheafCompose presheafIdentity arrow == arrow }
@-}
proofGuard :: AtlasHom source target -> ()
proofGuard (IdentityAtlasHom (AtlasEquality Refl)) = ()
proofGuard (PrimitiveAtlasHom _ _ _) = ()
proofGuard (CompositeAtlasHom _ _) = ()
""",
}

DATA_TRANSFORMATION_SOURCE = HASKELL / "src/DatraCore/DataTransformations/DataTransformations/DataTransformation/LiquidInternal.hs"
DATA_TRANSFORMATION_GUARDS = {
    "presheaf packaging rejects dummy identity and composition laws": """
proofGuard :: (forall source target. AtlasHom source target
  -> DataTransformationValue values target -> DataTransformationValue values source)
  -> DataTransformation values
proofGuard action = dataTransformation action (\\_ -> ()) (\\_ _ _ -> ())
""",
    "natural transformation packaging rejects dummy naturality": """
proofGuard :: DataTransformation source -> DataTransformation target
  -> (forall atlas. DataTransformationValue source atlas -> DataTransformationValue target atlas)
  -> DataTransformationNatural source target
proofGuard source target component = dataTransformationNatural source target component (\\_ _ -> ())
""",
}

DATA_TRANSFORMATION_CORE_SOURCE = HASKELL / "src/DatraCore/DataTransformations/DataTransformations/DataTransformation/Core.hs"
DATA_TRANSFORMATION_CORE_GUARDS = {
    "core " + name: guard for name, guard in DATA_TRANSFORMATION_GUARDS.items()
}
DATA_TRANSFORMATION_CORE_GUARDS["Yoneda package retains its precomposition action"] = """
{-@ proofGuard :: arrow:AtlasHom source target -> value:Yoneda represented target
      -> {proof:() | mapDataTransformation yoneda arrow value /= mapYoneda arrow value} @-}
proofGuard :: forall represented source target. AtlasHom source target -> Yoneda represented target -> ()
proofGuard = yonedaActionAgrees
"""
DATA_TRANSFORMATION_GUARDS["Yoneda natural package retains its postcomposition component"] = """
{-@ proofGuard :: arrow:AtlasHom source target -> value:Yoneda source atlas
      -> {proof:() | mapDataTransformationNatural (yonedaNatural arrow) value /= mapYonedaNatural arrow value} @-}
proofGuard :: AtlasHom source target -> Yoneda source atlas -> ()
proofGuard = yonedaComponentAgrees
"""

NATURAL_SEARCH_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/NaturalSearch.hs"
NATURAL_SEARCH_GUARDS = {
    "finite search congruence requires equality of the tested predicates": """
{-@ proofGuard :: left:(Natural -> Bool) -> right:(Natural -> Bool)
      -> candidate:Natural -> remaining:Natural
      -> {search left candidate remaining == search right candidate remaining} @-}
proofGuard :: (Natural -> Bool) -> (Natural -> Bool) -> Natural -> Natural -> ()
proofGuard left right = congruent left right (const ())
""",

    "finite search cannot return a rank beyond its interval": """
{-@ proofGuard :: matches:(Natural -> Bool) -> candidate:Natural -> remaining:Natural
      -> Maybe {found:Natural | found > candidate + remaining} @-}
proofGuard :: (Natural -> Bool) -> Natural -> Natural -> Maybe Natural
proofGuard = search
""",
    "finite search trimming requires the actually selected rank": """
{-@ proofGuard :: matches:(Natural -> Bool) -> candidate:Natural -> remaining:Natural
      -> found:{Natural | candidate <= found && matches found}
      -> {search matches candidate (found - candidate) == Just found} @-}
proofGuard :: (Natural -> Bool) -> Natural -> Natural -> Natural -> ()
proofGuard = trim
""",
    "canonical uniqueness requires least ranks, not merely successful ranks": """
{-@ proofGuard :: matches:(Natural -> Bool)
      -> left:{Natural | matches left} -> right:{Natural | matches right}
      -> {left == right} @-}
proofGuard :: (Natural -> Bool) -> Natural -> Natural -> ()
proofGuard = unique
""",
}

CHAIN_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Chain/Internal.hs"
CONSOLIDATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Consolidation/Core.hs"
CONSOLIDATION_GUARDS = {
    "restricted consolidations require accepted source values": """
{-@ proofGuard :: Consolidation {value:Int | value == 0} {value:Int | value == 0}
      -> Int -> Int @-}
proofGuard :: Consolidation Int Int -> Int -> Int
proofGuard mapping value = applyConsolidation mapping value
""",
    "opposite wrappers cannot change the preserved order": r"""
{-@ proofGuard :: Consolidation <{\x y -> x <= y}, {\x y -> x <= y}> Int Int
      -> Coconsolidation <{\x y -> x <= y}, {\x y -> x >= y}> Int Int @-}
proofGuard :: Consolidation Int Int -> Coconsolidation Int Int
proofGuard = op
""",
    "opposite monotonicity requires an ordered pair": r"""
{-@ proofGuard :: transition:Coconsolidation <{\x y -> x <= y}, {\x y -> x <= y}> Int Int
      -> left:Int -> right:Int
      -> {result:Int | result == applyConsolidation (unop transition) right
           && applyConsolidation (unop transition) left <= result} @-}
proofGuard :: Coconsolidation Int Int -> Int -> Int -> Int
proofGuard transition left right = coconsolidationMonotone transition left right
""",
}

CHAIN_GUARDS = {
    "chain reindexing rejects a constant carrier equivalence": """
proofGuard :: Chain Natural
proofGuard = reindexChain (const True) spine (const 0) (const 0) (const ()) (const ())
""",
}

CHAIN_SINGLETON_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Chain/Singleton.hs"
CHAIN_SINGLETON_GUARDS = {
    "singleton position requires evidence of a unique carrier": """
{-@ proofGuard :: page:Chain a -> selected:a -> value:a
      -> {chainPosition page value == finiteOrdinal 0} @-}
proofGuard :: Chain a -> a -> a -> ()
proofGuard page selected value = chainSingletonPosition page selected (const ()) value
""",
}

ORDERED_CONSOLIDATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Consolidation/Ordered.hs"
ORDERED_CONSOLIDATION_GUARDS = {
    "consolidation function replacement requires the forward equation": """
proofGuard :: OrderedConsolidation Int Int -> (Int -> Int) -> OrderedConsolidation Int Int
proofGuard mapping forward = withConsolidationFunctions (const True) (const True)
  mapping forward (orderedPreimage mapping) (const ()) (const ())
""",
    "consolidation function replacement retains the chosen preimage": """
proofGuard :: OrderedConsolidation Int Int -> (Int -> Int) -> OrderedConsolidation Int Int
proofGuard mapping backward = withConsolidationFunctions (const True) (const True)
  mapping (orderedApply mapping) backward (const ()) (const ())
""",

    "concrete consolidation monotonicity requires the source order": """
{-@ proofGuard :: value:OrderedConsolidation a b -> left:a -> right:a
      -> {chainPrecedes (orderedTarget value)
            (orderedApply value left) (orderedApply value right)} @-}
proofGuard :: OrderedConsolidation a b -> a -> a -> ()
proofGuard value left right = orderedMonotone value left right
""",
    "concrete consolidation composition requires matching chains": """
{-@ proofGuard :: OrderedConsolidation b c -> OrderedConsolidation a b
      -> OrderedConsolidation a c @-}
proofGuard :: OrderedConsolidation b c -> OrderedConsolidation a b -> OrderedConsolidation a c
proofGuard second first = composeOrderedConsolidations second first
""",
    "concrete consolidation identity cannot certify unrelated orders": """
{-@ proofGuard :: source:Chain a -> target:Chain a -> left:a
      -> right:{a | chainPrecedes source left right}
      -> {chainPrecedes target left right} @-}
proofGuard :: Chain a -> Chain a -> a -> a -> ()
proofGuard source target left right =
  orderedMonotone (orderedConsolidation source target identityConsolidation) left right
""",
}

POSITION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Chain/Position.hs"
POSITION_GUARDS = {
    "chain position transport requires pointwise equality": """
{-@ proofGuard :: Chain a -> (a -> Ordinal) -> Chain a @-}
proofGuard :: Chain a -> (a -> Ordinal) -> Chain a
proofGuard original position = withChainPosition (const True) original position (const ())
""",
}

ENDPOINTS_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Consolidation/Endpoints.hs"
ENDPOINTS_GUARDS = {
    "consolidation endpoint transport requires equal positions": """
{-@ proofGuard :: OrderedConsolidation a b -> Chain a -> Chain b -> OrderedConsolidation a b @-}
proofGuard :: OrderedConsolidation a b -> Chain a -> Chain b -> OrderedConsolidation a b
proofGuard mapping source target =
  withConsolidationEndpoints (const True) (const True) mapping source target (const ()) (const ())
""",
}

MERGE_ACTION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Action.hs"
MERGE_ACTION_GUARDS = {
    "public Atlas predicate construction requires action laws": """
{-@ proofGuard :: pages:Pagination.Pagination scope origin final
      -> accepts:(forall object. PageElement scope object -> cellData object -> Bool)
      -> action:{AtlasDataAction scope cellData |
           atlasActionDomain action == pageElementDomain (Pagination.paginationPageElements pages)
           && atlasActionMembership action == atlasMembership accepts}
      -> (forall atlasScope. Atlas atlasScope scope cellData origin final -> result)
      -> result @-}
proofGuard :: Pagination.Pagination scope origin final
  -> (forall object. PageElement scope object -> cellData object -> Bool)
  -> AtlasDataAction scope cellData
  -> (forall atlasScope. Atlas atlasScope scope cellData origin final -> result) -> result
proofGuard pages accepts action useAtlas = atlasForPredicate pages accepts action
  (\\_ _ -> ()) (\\_ _ _ _ -> ()) (\\_ _ _ _ -> ()) (\\_ _ _ _ _ _ _ -> ()) useAtlas
""",
    "merge action composition requires aligned endpoints": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> category:{PageElements ms () (MergeFinalCell left right) | pageElementsFolio category == atlasMergeFolio left right}
      -> second:{PageElementArrow ms middle target | pageElementTraceValid category (arrowSource second)
           && pageElementTraceValid category (arrowTarget second)}
      -> first:{PageElementArrow ms source middle | pageElementTraceValid category (arrowSource first)
           && pageElementTraceValid category (arrowTarget first)}
      -> datum:{AtlasMergeDatum source | mergeCellContains left right (normalizePageElement category (arrowSource first)) datum}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElements ms () AtlasMergePageCell -> PageElementArrow ms middle target
  -> PageElementArrow ms source middle -> AtlasMergeDatum source -> ()
proofGuard left right category second first datum =
  mergeActionComposition left right category second first () datum
""",
    "merge action identity requires accepted source data": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> category:{PageElements ms () (MergeFinalCell left right) | pageElementsFolio category == atlasMergeFolio left right}
      -> occurrence:{PageElement ms object | pageElementTraceValid category occurrence}
      -> AtlasMergeDatum object -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElements ms () AtlasMergePageCell -> PageElement ms object -> AtlasMergeDatum object -> ()
proofGuard = mergeActionIdentity
""",
    "merge action package requires the actual owning folio": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> PageElements ms () (MergeFinalCell left right) -> AtlasDataAction ms AtlasMergeDatum @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElements ms () AtlasMergePageCell -> AtlasDataAction ms AtlasMergeDatum
proofGuard = mergeDataAction
""",
    "merge data insertion requires both owning traces": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> arrow:PageElementArrow ms s t
      -> DomanialInsertion
           ({datum:AtlasMergeDatum s | mergeCellContains left right (arrowSource arrow) datum})
           ({datum:AtlasMergeDatum t | mergeCellContains left right (arrowTarget arrow) datum}) @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElementArrow ms s t
  -> DomanialInsertion (AtlasMergeDatum s) (AtlasMergeDatum t)
proofGuard = mergeDataMap
""",
}

MERGE_TRANSPORT_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Transport.hs"
MERGE_TRANSPORT_GUARDS = {
    "merge raw membership preservation requires target ownership": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> arrow:{PageElementArrow ms s t | mergeOccurrenceTraceValid left right (arrowSource arrow)}
      -> datum:{AtlasMergeDatum s | mergeCellContains left right (arrowSource arrow) datum} -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElementArrow ms s t -> AtlasMergeDatum s -> ()
proofGuard = mergeCellContainsPreserved
""",
    "merge raw membership preservation requires an accepted source datum": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> arrow:{PageElementArrow ms s t | mergeOccurrenceTraceValid left right (arrowSource arrow)
           && mergeOccurrenceTraceValid left right (arrowTarget arrow)}
      -> AtlasMergeDatum s -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElementArrow ms s t -> AtlasMergeDatum s -> ()
proofGuard = mergeCellContainsPreserved
""",
    "merge native witnesses require a successful owning lookup": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0} -> position:Ordinal -> [Ordinal] -> Maybe AtlasMergePageCell @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Ordinal -> [Ordinal]
  -> Maybe AtlasMergePageCell
proofGuard = mergeLookupNative
""",
    "merge resolver totality requires the owning trace": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> occurrence:PageElement ms object -> {mergePositionResolvable left right occurrence} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElement ms object -> ()
proofGuard = mergeOccurrenceResolvable
""",
    "merge full lookup requires an accepted native cell": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
      -> page:{Natural | page > 0} -> AtlasMergePageCell -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> ()
proofGuard = mergeFullCellLookup
""",
    "merge padded positions require both component bounds": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page >= folioLength (atlasFolio left)}
      -> cell:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) page cell}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> ()
proofGuard = mergePaddedPreviousPosition
""",
    "merge resolved transport requires target resolver coordinates": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> arrow:{PageElementArrow ms s t |
           mergeOccurrenceTraceValid left right (arrowSource arrow)
           && mergeOccurrenceTraceValid left right (arrowTarget arrow)}
      -> source:{AtlasMergeSource ls rs | mergeSourceValid left right source
           && mergeResolvedAt left (arrowSource arrow) source}
      -> target:{AtlasMergeSource ls rs | mergeSourceValid left right target}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElementArrow ms s t
  -> AtlasMergeSource ls rs -> AtlasMergeSource ls rs -> ()
proofGuard = mergeResolvedTransport
""",
    "merge prefix transport requires the suffix arrow": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> sourcePage:Natural -> targetPage:{Natural | targetPage <= sourcePage}
      -> source:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) sourcePage source}
      -> target:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) targetPage target}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Natural
  -> AtlasMergePageCell -> AtlasMergePageCell -> ()
proofGuard = mergePrefixNativeTransport
""",
    "merge raw transport requires the target owning trace": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> arrow:{PageElementArrow ms s t | mergeOccurrenceTraceValid left right (arrowSource arrow)
           && pageElementPage (arrowTarget arrow) > 0}
      -> source:{AtlasMergePageCell |
           mergePageContains (atlasFolio left) (atlasFolio right) (pageElementPage (arrowSource arrow) - 1) source
           && mergePagePosition (folioPageOrderType (atlasFolio left) (pageElementPage (arrowSource arrow) - 1)) source
                == pageElementPosition (arrowSource arrow)}
      -> target:{AtlasMergePageCell |
           mergePageContains (atlasFolio left) (atlasFolio right) (pageElementPage (arrowTarget arrow) - 1) target
           && mergePagePosition (folioPageOrderType (atlasFolio left) (pageElementPage (arrowTarget arrow) - 1)) target
                == pageElementPosition (arrowTarget arrow)}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElementArrow ms s t
  -> AtlasMergePageCell -> AtlasMergePageCell -> ()
proofGuard = mergeArrowNativeTransport
""",
    "merge raw transport requires the target encoded position": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> arrow:{PageElementArrow ms s t |
           mergeOccurrenceTraceValid left right (arrowSource arrow)
           && mergeOccurrenceTraceValid left right (arrowTarget arrow)
           && pageElementPage (arrowTarget arrow) > 0}
      -> source:{AtlasMergePageCell |
           mergePageContains (atlasFolio left) (atlasFolio right) (pageElementPage (arrowSource arrow) - 1) source
           && mergePagePosition (folioPageOrderType (atlasFolio left) (pageElementPage (arrowSource arrow) - 1)) source
                == pageElementPosition (arrowSource arrow)}
      -> target:{AtlasMergePageCell |
           mergePageContains (atlasFolio left) (atlasFolio right) (pageElementPage (arrowTarget arrow) - 1) target}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElementArrow ms s t
  -> AtlasMergePageCell -> AtlasMergePageCell -> ()
proofGuard = mergeArrowNativeTransport
""",
}

MERGE_ASSEMBLY_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Assembly.hs"
MERGE_ASSEMBLY_GUARDS = {
    "merge initial trace requires an accepted first-page cell": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> AtlasMergePageCell -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> AtlasMergePageCell -> ()
proofGuard = atlasMergePrefixOriginTrace
""",
    "merge initial trace cannot replace its position": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> cell:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) 0 cell}
      -> position:Ordinal
      -> {genuinePageElementTrace (atlasMergePrefix left right 1) cell == firstPageTrace position} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> AtlasMergePageCell -> Ordinal -> ()
proofGuard left right cell _ = atlasMergePrefixOriginTrace left right cell
""",
    "merge prefix trace cannot replace its head": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> depth:{Natural | depth > 0}
      -> cell:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) depth cell}
      -> position:Ordinal
      -> {genuinePageElementTrace (atlasMergePrefix left right (depth + 1)) cell
           == prependCopies 1 position
                (genuinePageElementTrace (atlasMergePrefix left right depth) (previousMergeCell left right depth cell))} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> Ordinal -> ()
proofGuard left right depth cell _ = atlasMergePrefixTrace left right depth cell
""",
    "merge prefix trace requires an accepted next-page cell": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
      -> depth:{Natural | depth > 0} -> AtlasMergePageCell -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> ()
proofGuard = atlasMergePrefixTrace
""",
    "merge genuine cell lookup requires an accepted native cell": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0 && page < atlasMergeLength left right} -> AtlasMergePageCell -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> ()
proofGuard = atlasMergeCellLookup
""",
    "merge genuine lookup rejects a padded page": """
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Ordinal -> ()
proofGuard left right position = atlasMergePageLookup left right (atlasMergeLength left right) position
""",
    "merge intermediate lookup rejects a longer prefix": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> depth:{Natural | depth > 0} -> Ordinal -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Ordinal -> ()
proofGuard left right depth position = atlasMergePrefixLookup left right (depth + 1) depth 0 position
""",

    "merge extension preserves only existing prefix lookups": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0} -> depth:{Natural | page < depth}
      -> pages:{Folio () {cell:AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) (page - 1) cell} |
           folioLengthData pages == page + 1
           && chainPosition (lastPageData pages) == mergePagePosition (folioPageOrderType (atlasFolio left) (page - 1))}
      -> position:Ordinal -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Natural
  -> Folio () AtlasMergePageCell -> Ordinal -> ()
proofGuard left right page depth pages position =
  appendRemainingLookup left right page depth pages (folioLengthData pages) position
""",

    "merge assembly requires the prefix length": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0} -> depth:{Natural | page <= depth}
      -> pages:{Folio () {cell:AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) (page - 1) cell} |
           folioLengthData pages == page
           && chainPosition (lastPageData pages) == mergePagePosition (folioPageOrderType (atlasFolio left) (page - 1))}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Natural
  -> Folio () AtlasMergePageCell -> ()
proofGuard left right page depth pages = appendRemainingPages left right page depth pages `seq` ()
""",
    "merge assembly requires the prefix endpoint": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0} -> depth:{Natural | page <= depth}
      -> pages:{Folio () {cell:AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) (page - 1) cell} |
           folioLengthData pages == page + 1}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Natural
  -> Folio () AtlasMergePageCell -> ()
proofGuard left right page depth pages = appendRemainingPages left right page depth pages `seq` ()
""",
    "merge origin collapse requires a canonical chosen cell": """
{-@ proofGuard :: contains:(AtlasMergePageCell -> Bool)
      -> Chain {cell:AtlasMergePageCell | contains cell} -> Chain () -> AtlasMergePageCell -> () @-}
proofGuard :: (AtlasMergePageCell -> Bool) -> Chain AtlasMergePageCell -> Chain () -> AtlasMergePageCell -> ()
proofGuard contains source target chosen = collapseToOrigin contains source target chosen `seq` ()
""",
}

SEQUENCE_MEMBER_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Member.hs"
SEQUENCE_MEMBER_GUARDS = {
    "sequence member predecessors require canonical traces": """
{-@ proofGuard :: member:AtlasSequenceMember -> page:Natural -> positions:[Ordinal]
      -> {memberPageContains member page (previousTrace positions)} @-}
proofGuard :: AtlasSequenceMember -> Natural -> [Ordinal] -> ()
proofGuard = memberPagePrevious
""",
    "sequence member preimages belong to their owning member": """
{-@ proofGuard :: first:AtlasSequenceMember -> second:AtlasSequenceMember -> page:Natural
      -> positions:{[Ordinal] | memberPageContains first page positions}
      -> {result:[Ordinal] | memberPageContains second (page + 1) result} @-}
proofGuard :: AtlasSequenceMember -> AtlasSequenceMember -> Natural -> [Ordinal] -> [Ordinal]
proofGuard first _ page positions = memberPageNext first page positions
""",
    "sequence member transitions require the actual page positions": """
{-@ proofGuard :: member:AtlasSequenceMember -> page:Natural
      -> Chain {positions:[Ordinal] | memberPageContains member (page + 1) positions}
      -> Chain {positions:[Ordinal] | memberPageContains member page positions} -> () @-}
proofGuard :: AtlasSequenceMember -> Natural -> Chain [Ordinal] -> Chain [Ordinal] -> ()
proofGuard member page source target = memberPageTransition member page source target `seq` ()
""",
}

SEQUENCE_PAGE_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Page.hs"
SEQUENCE_PAGE_GUARDS = {
    "sequence native selection cannot switch its member": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:Natural
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell}
      -> {member:AtlasSequenceMember | memberAt members (sequenceCellIndex cell) /= Just member} @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> AtlasSequenceMember
proofGuard = sequenceCellMember
""",
    "sequence stored predecessor cannot be replaced by identity": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0}
      -> target:{Chain {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} |
           chainPosition target == sequencePagePosition members (page - 1)}
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell}
      -> {result:AtlasSequencePageCell | result == cell} @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Chain AtlasSequencePageCell
  -> AtlasSequencePageCell -> AtlasSequencePageCell
proofGuard members page target cell = orderedApply (sequencePageTransition members page target) cell
""",
    "sequence stored preimage cannot be replaced by identity": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0}
      -> target:{Chain {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} |
           chainPosition target == sequencePagePosition members (page - 1)}
      -> cell:{AtlasSequencePageCell | sequencePageContains members (page - 1) cell}
      -> {result:AtlasSequencePageCell | result == cell} @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Chain AtlasSequencePageCell
  -> AtlasSequencePageCell -> AtlasSequencePageCell
proofGuard members page target cell = orderedPreimage (sequencePageTransition members page target) cell
""",
    "sequence transitions cannot widen their canonical carriers": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0}
      -> target:{Chain {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} |
           chainPosition target == sequencePagePosition members (page - 1)}
      -> OrderedConsolidation AtlasSequencePageCell AtlasSequencePageCell @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Chain AtlasSequencePageCell
  -> OrderedConsolidation AtlasSequencePageCell AtlasSequencePageCell
proofGuard = sequencePageTransition
""",
    "sequence transitions require the actual preceding page positions": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0}
      -> Chain {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} -> () @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Chain AtlasSequencePageCell -> ()
proofGuard members page target = sequencePageTransition members page target `seq` ()
""",
    "sequence transitions reject page zero": """
{-@ proofGuard :: [AtlasSequenceMember] -> () @-}
proofGuard :: [AtlasSequenceMember] -> ()
proofGuard members = sequencePageTransition members 0 (atlasSequencePageChain members 0) `seq` ()
""",
    "sequence page chains reject arbitrary raw cells": """
{-@ proofGuard :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> Ordinal @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> Ordinal
proofGuard members page cell = chainPosition (atlasSequencePageChain members page) cell
""",
    "sequence cell encodings preserve their accepted carriers": """
{-@ proofGuard :: first:([Ordinal] -> Bool) -> rest:(AtlasSequencePageCell -> Bool)
      -> Either [Ordinal] AtlasSequencePageCell
      -> {cell:AtlasSequencePageCell | consContains first rest cell} @-}
proofGuard :: ([Ordinal] -> Bool) -> (AtlasSequencePageCell -> Bool)
  -> Either [Ordinal] AtlasSequencePageCell -> AtlasSequencePageCell
proofGuard = consCell
""",
}

SEQUENCE_ASSEMBLY_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Assembly.hs"
SEQUENCE_ASSEMBLY_GUARDS = {
    "sequence initial trace requires an accepted first-page cell": """
{-@ proofGuard :: NonEmpty AtlasSequenceMember -> AtlasSequencePageCell -> () @-}
proofGuard :: NonEmpty AtlasSequenceMember -> AtlasSequencePageCell -> ()
proofGuard = atlasSequencePrefixOriginTrace
""",
    "sequence initial trace cannot replace its position": """
{-@ proofGuard :: members:NonEmpty AtlasSequenceMember
      -> cell:{AtlasSequencePageCell | sequencePageContains (memberList members) 0 cell}
      -> position:Ordinal
      -> {genuinePageElementTrace (atlasSequencePrefix members 1) cell == firstPageTrace position} @-}
proofGuard :: NonEmpty AtlasSequenceMember -> AtlasSequencePageCell -> Ordinal -> ()
proofGuard members cell _ = atlasSequencePrefixOriginTrace members cell
""",
    "sequence prefix trace cannot replace its head": """
{-@ proofGuard :: members:NonEmpty AtlasSequenceMember -> depth:{Natural | depth > 0}
      -> cell:{AtlasSequencePageCell | sequencePageContains (memberList members) depth cell}
      -> position:Ordinal
      -> {genuinePageElementTrace (atlasSequencePrefix members (depth + 1)) cell
           == prependCopies 1 position
                (genuinePageElementTrace (atlasSequencePrefix members depth)
                  (previousSequenceCell (memberList members) depth cell))} @-}
proofGuard :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequencePageCell -> Ordinal -> ()
proofGuard members depth cell _ = atlasSequencePrefixTrace members depth cell
""",
    "sequence prefix trace requires an accepted next-page cell": """
{-@ proofGuard :: NonEmpty AtlasSequenceMember -> depth:{Natural | depth > 0} -> AtlasSequencePageCell -> () @-}
proofGuard :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequencePageCell -> ()
proofGuard = atlasSequencePrefixTrace
""",
    "sequence genuine cell lookup requires an accepted native cell": """
{-@ proofGuard :: members:NonEmpty AtlasSequenceMember
      -> page:{Natural | page > 0 && page < atlasSequenceLength members} -> AtlasSequencePageCell -> () @-}
proofGuard :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequencePageCell -> ()
proofGuard = atlasSequenceCellLookup
""",
    "sequence genuine lookup rejects a padded page": """
proofGuard :: NonEmpty AtlasSequenceMember -> Ordinal -> ()
proofGuard members position = atlasSequencePageLookup members (atlasSequenceLength members) position
""",
    "sequence intermediate lookup rejects a longer prefix": """
{-@ proofGuard :: NonEmpty AtlasSequenceMember -> depth:{Natural | depth > 0} -> Ordinal -> () @-}
proofGuard :: NonEmpty AtlasSequenceMember -> Natural -> Ordinal -> ()
proofGuard members depth position = atlasSequencePrefixLookup members (depth + 1) depth 0 position
""",

    "sequence extension preserves only existing prefix lookups": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0} -> depth:{Natural | page < depth}
      -> pages:{Folio () {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} |
           folioLengthData pages == page + 1
           && chainPosition (lastPageData pages) == sequencePagePosition members (page - 1)}
      -> position:Ordinal -> () @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Natural -> Folio () AtlasSequencePageCell -> Ordinal -> ()
proofGuard members page depth pages position =
  appendRemainingLookup members page depth pages (folioLengthData pages) position
""",

    "sequence assembly requires the prefix length": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0} -> depth:{Natural | page <= depth}
      -> pages:{Folio () {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} |
           folioLengthData pages == page
           && chainPosition (lastPageData pages) == sequencePagePosition members (page - 1)} -> () @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Natural -> Folio () AtlasSequencePageCell -> ()
proofGuard members page depth pages = appendRemainingPages members page depth pages `seq` ()
""",
    "sequence assembly requires the prefix endpoint": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:{Natural | page > 0} -> depth:{Natural | page <= depth}
      -> pages:{Folio () {cell:AtlasSequencePageCell | sequencePageContains members (page - 1) cell} |
           folioLengthData pages == page + 1} -> () @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> Natural -> Folio () AtlasSequencePageCell -> ()
proofGuard members page depth pages = appendRemainingPages members page depth pages `seq` ()
""",
    "sequence assembly requires an inhabited first member": """
{-@ proofGuard :: () -> AtlasSequencePageCell @-}
proofGuard :: () -> AtlasSequencePageCell
proofGuard () = firstCellFromList []
""",
}

REINDEX_CONSOLIDATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Consolidation/Reindex.hs"
REINDEX_CONSOLIDATION_GUARDS = {
    "consolidation reindexing requires the source inverse": """
{-@ proofGuard :: OrderedConsolidation Int Int -> OrderedConsolidation Int Int @-}
proofGuard :: OrderedConsolidation Int Int -> OrderedConsolidation Int Int
proofGuard mapping = reindexConsolidation (const True) (const True) mapping
  (const 0) id (const ()) (const ()) id id (const ()) (const ())
""",
    "consolidation reindexing requires the target inverse": """
{-@ proofGuard :: OrderedConsolidation Int Int -> OrderedConsolidation Int Int @-}
proofGuard :: OrderedConsolidation Int Int -> OrderedConsolidation Int Int
proofGuard mapping = reindexConsolidation (const True) (const True) mapping
  id id (const ()) (const ()) (const 0) id (const ()) (const ())
""",
}

SUM_CONSOLIDATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Consolidation/Sum.hs"
SUM_CONSOLIDATION_GUARDS = {
    "sum consolidations require matching endpoint positions": """
{-@ proofGuard :: OrderedConsolidation a b -> OrderedConsolidation c d
      -> Chain (Either a c) -> Chain (Either b d)
      -> OrderedConsolidation (Either a c) (Either b d) @-}
proofGuard :: OrderedConsolidation a b -> OrderedConsolidation c d
  -> Chain (Either a c) -> Chain (Either b d)
  -> OrderedConsolidation (Either a c) (Either b d)
proofGuard = sumConsolidationsBetween
""",
    "sum consolidation monotonicity requires the source order": """
{-@ proofGuard :: left:OrderedConsolidation a b -> right:OrderedConsolidation c d
      -> first:Either a c -> second:Either a c
      -> {result:Either b d | sumPrecedes (orderedTarget left) (orderedTarget right)
            (sumApply left right first) result} @-}
proofGuard :: OrderedConsolidation a b -> OrderedConsolidation c d
  -> Either a c -> Either a c -> Either b d
proofGuard left right first second =
  sumApplyMonotone left right first (sumApply left right first) second
""",
    "sum consolidation cannot exchange summand tags": """
{-@ proofGuard :: left:OrderedConsolidation a b -> right:OrderedConsolidation a b
      -> value:a -> {result:Either b b | result == Left (orderedApply left value)} @-}
proofGuard :: OrderedConsolidation a b -> OrderedConsolidation a b -> a -> Either b b
{-@ ple proofGuard @-}
proofGuard left right value = sumApply left right (Right value)
""",
}

PAGE_TRACE_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/PageElements/TraceChain.hs"
PAGE_TRACE_GUARDS = {
    "padded trace lookup requires a padded page": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural -> position:Ordinal
      -> previous:{[Ordinal] | folioTraceLookup pages (page - 1) position == Just previous}
      -> () @-}
proofGuard :: Folio origin final -> Natural -> Ordinal -> [Ordinal] -> ()
proofGuard = folioLookupPaddedStep
""",
    "trace consolidations require the actual position functions": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural
      -> Chain {positions:[Ordinal] | pageTraceContains pages (page + 1) positions}
      -> Chain {positions:[Ordinal] | pageTraceContains pages page positions}
      -> OrderedConsolidation
           {positions:[Ordinal] | pageTraceContains pages (page + 1) positions}
           {positions:[Ordinal] | pageTraceContains pages page positions} @-}
proofGuard :: Folio origin final -> Natural -> Chain [Ordinal] -> Chain [Ordinal]
  -> OrderedConsolidation [Ordinal] [Ordinal]
proofGuard pages page source target = pageTraceTransition pages page source target
""",
    "trace consolidations reject an unowned input trace": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural
      -> OrderedConsolidation
           {positions:[Ordinal] | pageTraceContains pages (page + 1) positions}
           {positions:[Ordinal] | pageTraceContains pages page positions}
      -> [Ordinal] -> [Ordinal] @-}
proofGuard :: Folio origin final -> Natural -> OrderedConsolidation [Ordinal] [Ordinal]
  -> [Ordinal] -> [Ordinal]
proofGuard _ _ mapping positions = orderedApply mapping positions
""",
    "trace monotonicity requires an ordered source pair": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural
      -> first:{[Ordinal] | pageTraceContains pages (page + 1) first}
      -> second:{[Ordinal] | pageTraceContains pages (page + 1) second}
      -> {tracePrecedes (previousTrace first) (previousTrace second)} @-}
proofGuard :: Folio origin final -> Natural -> [Ordinal] -> [Ordinal] -> ()
proofGuard pages page first second = pageTracePreviousMonotone pages page first second
""",
    "trace monotonicity requires the owning page": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural
      -> first:[Ordinal] -> second:{[Ordinal] | tracePrecedes first second}
      -> {tracePrecedes (previousTrace first) (previousTrace second)} @-}
proofGuard :: Folio origin final -> Natural -> [Ordinal] -> [Ordinal] -> ()
proofGuard pages page first second = pageTracePreviousMonotone pages page first second
""",
    "trace preimages require membership in the source page": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural -> positions:[Ordinal]
      -> {result:[Ordinal] | pageTraceContains pages (page + 1) result} @-}
proofGuard :: Folio origin final -> Natural -> [Ordinal] -> [Ordinal]
proofGuard = pageTraceNext
""",
    "trace predecessors require membership in the source page": """
{-@ proofGuard :: pages:Folio origin final -> page:Natural -> positions:[Ordinal]
      -> {pageTraceContains pages page (previousTrace positions)} @-}
proofGuard :: Folio origin final -> Natural -> [Ordinal] -> ()
proofGuard = pageTracePrevious
""",
    "native trace chains cannot widen their accepted carrier": """
{-@ proofGuard :: Folio origin final -> Natural -> Chain [Ordinal] @-}
proofGuard :: Folio origin final -> Natural -> Chain [Ordinal]
proofGuard = pageTraceChain
""",
}

MERGE_PAGE_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Page.hs"
MERGE_PAGE_GUARDS = {
    "merge stored forward map cannot change components": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0}
      -> positions:{[Ordinal] | pageTraceContains (atlasFolio left) page positions}
      -> {result:AtlasMergePageCell | result == AtlasMergeRightCell (previousTrace positions)} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> [Ordinal] -> AtlasMergePageCell
proofGuard left right page positions =
  orderedApply (mergePageTransition left right page (atlasMergePageChain left right (page - 1)))
    (AtlasMergeLeftCell positions)
""",
    "merge stored preimage cannot choose the other component": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0}
      -> positions:{[Ordinal] | pageTraceContains (atlasFolio left) (page - 1) positions}
      -> {result:AtlasMergePageCell |
           result == AtlasMergeRightCell (pageTraceNext (atlasFolio left) (page - 1) positions)} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> [Ordinal] -> AtlasMergePageCell
proofGuard left right page positions =
  orderedPreimage (mergePageTransition left right page (atlasMergePageChain left right (page - 1)))
    (AtlasMergeLeftCell positions)
""",

    "merge transitions cannot widen their canonical carriers": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0}
      -> target:{Chain {cell:AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) (page - 1) cell} |
           chainPosition target == mergePagePosition (folioPageOrderType (atlasFolio left) (page - 1))}
      -> OrderedConsolidation AtlasMergePageCell AtlasMergePageCell @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Chain AtlasMergePageCell
  -> OrderedConsolidation AtlasMergePageCell AtlasMergePageCell
proofGuard = mergePageTransition
""",
    "merge transitions require the actual preceding page positions": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0}
      -> Chain {cell:AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) (page - 1) cell}
      -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Chain AtlasMergePageCell -> ()
proofGuard left right page target = mergePageTransition left right page target `seq` ()
""",
    "merge transitions reject page zero": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> ()
proofGuard left right = mergePageTransition left right 0 (atlasMergePageChain left right 0) `seq` ()
""",
    "merge preimages cannot use the other component as their inverse": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0}
      -> positions:{[Ordinal] | pageTraceContains (atlasFolio left) (page - 1) positions}
      -> {cell:AtlasMergePageCell |
           previousMergeCell left right page cell == AtlasMergeLeftCell positions} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> [Ordinal] -> AtlasMergePageCell
proofGuard left _ page positions =
  AtlasMergeRightCell (pageTraceNext (atlasFolio left) (page - 1) positions)
""",
    "merge predecessors reject page zero": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> cell:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) 0 cell}
      -> AtlasMergePageCell @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> AtlasMergePageCell -> AtlasMergePageCell
proofGuard left right cell = previousMergeCell left right 0 cell
""",
    "merge predecessors cannot switch the owning component": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0}
      -> positions:{[Ordinal] | pageTraceContains (atlasFolio left) page positions}
      -> {cell:AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) (page - 1) cell} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> [Ordinal] -> AtlasMergePageCell
proofGuard left _ page positions =
  previousPageTrace (atlasFolio left) (page - 1) positions `seq`
    AtlasMergeRightCell (previousTrace positions)
""",
    "merge page chains cannot accept arbitrary component traces": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Chain AtlasMergePageCell @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> Chain AtlasMergePageCell
proofGuard = atlasMergePageChain
""",
}



STABLE_NORMALIZATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module StableNormalizationPublicGuard where
import StableAtlasTransversal

{-@ observedStableComposition :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> {result:StableAtlasTransversal source target |
           stableCoalitionSourceOwner result == (if stableCoalitionSourceOwner first == Nothing then stableCoalitionSourceOwner second else stableCoalitionSourceOwner first)
           && stableCoalitionTargetOwner result == (if stableCoalitionTargetOwner second == Nothing then stableCoalitionTargetOwner first else stableCoalitionTargetOwner second)
           && (stableCoalitionOwnersCompatible result <=>
             (stableCoalitionOwnersCompatible first && stableCoalitionOwnersCompatible second
              && (stableCoalitionTargetOwner first == Nothing || stableCoalitionSourceOwner second == Nothing
                || stableCoalitionTargetOwner first == stableCoalitionSourceOwner second)))} @-}
observedStableComposition :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> StableAtlasTransversal source target
observedStableComposition = composeStableAtlasTransversals

{-@ observedStableCompatible :: second:{StableAtlasTransversal middle target | stableCoalitionOwnersCompatible second}
      -> first:{StableAtlasTransversal source middle | stableCoalitionOwnersCompatible first
           && (stableCoalitionTargetOwner first == Nothing || stableCoalitionSourceOwner second == Nothing
             || stableCoalitionTargetOwner first == stableCoalitionSourceOwner second)}
      -> {result:StableAtlasTransversal source target | stableCoalitionOwnersCompatible result} @-}
observedStableCompatible :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> StableAtlasTransversal source target
observedStableCompatible = observedStableComposition
"""


def stable_normalization_guard(old, new):
    contract = STABLE_NORMALIZATION_PUBLIC_SOURCE.split("{-@ observedStableCompatible", 1)[1]
    return ("{-@ proofGuard" + contract.replace("observedStableCompatible", "proofGuard")
            .replace(old, new).replace("proofGuard = observedStableComposition", "proofGuard = observedStableCompatible"))


STABLE_NORMALIZATION_PUBLIC_GUARDS = {
    "stable normalization requires the first subtree certificate": stable_normalization_guard(
        "stableCoalitionOwnersCompatible first\n           &&", "True\n           &&"),
    "stable normalization requires the second subtree certificate": stable_normalization_guard(
        "stableCoalitionOwnersCompatible second}", "True}"),
    "stable normalization requires the actual join owner": stable_normalization_guard(
        "(stableCoalitionTargetOwner first == Nothing || stableCoalitionSourceOwner second == Nothing\n             || stableCoalitionTargetOwner first == stableCoalitionSourceOwner second)", "True"),
    "stable normalization cannot invent an incompatible result": stable_normalization_guard(
        "| stableCoalitionOwnersCompatible result}", "| not (stableCoalitionOwnersCompatible result)}"),
    "stable normalization retains its first actual source": r"""
{-@ proofGuard :: second:StableAtlasTransversal middle target
      -> first:{StableAtlasTransversal source middle | stableCoalitionSourceOwner first /= Nothing}
      -> {result:StableAtlasTransversal source target | stableCoalitionSourceOwner result /= stableCoalitionSourceOwner first} @-}
proofGuard :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> StableAtlasTransversal source target
proofGuard = observedStableComposition
""",
    "stable normalization retains its last actual mapped target": r"""
{-@ proofGuard :: second:{StableAtlasTransversal middle target | stableCoalitionTargetOwner second /= Nothing}
      -> first:StableAtlasTransversal source middle
      -> {result:StableAtlasTransversal source target | stableCoalitionTargetOwner result /= stableCoalitionTargetOwner second} @-}
proofGuard :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> StableAtlasTransversal source target
proofGuard = observedStableComposition
""",
}


STABLE_CODE_NORMALIZATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module StableCodeNormalizationPublicGuard where
import Numeric.Natural (Natural)
import StableAtlasTransversal
import DomanialInsertion.Core (composePartialInverses)

{-@ observedNormalizedForward :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle -> code:Natural
      -> {stableCoalitionForwardCodes (composeStableAtlasTransversals second first) code
           == composePartialInverses (stableCoalitionForwardCodes second) (stableCoalitionForwardCodes first) code} @-}
observedNormalizedForward :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle -> Natural -> ()
observedNormalizedForward = normalizedForwardCodes

{-@ observedNormalizedInverse :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle -> code:Natural
      -> {stableCoalitionInverseCodes (composeStableAtlasTransversals second first) code
           == composePartialInverses (stableCoalitionInverseCodes first) (stableCoalitionInverseCodes second) code} @-}
observedNormalizedInverse :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle -> Natural -> ()
observedNormalizedInverse = normalizedInverseCodes
"""


def stable_code_normalization_guard(name, old, new):
    block = STABLE_CODE_NORMALIZATION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


STABLE_CODE_NORMALIZATION_PUBLIC_GUARDS = {
    "stable code normalization preserves forward composition order": stable_code_normalization_guard(
        "observedNormalizedForward",
        "composePartialInverses (stableCoalitionForwardCodes second) (stableCoalitionForwardCodes first)",
        "composePartialInverses (stableCoalitionForwardCodes first) (stableCoalitionForwardCodes second)"),
    "stable code normalization preserves inverse composition order": stable_code_normalization_guard(
        "observedNormalizedInverse",
        "composePartialInverses (stableCoalitionInverseCodes first) (stableCoalitionInverseCodes second)",
        "composePartialInverses (stableCoalitionInverseCodes second) (stableCoalitionInverseCodes first)"),
}


STABLE_SCOPED_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module StableScopedPublicGuard where
import Atlas (Atlas, AtlasObject, atlasPageElements)
import Atlas.Witness (atlasOwner, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Coalition.Element (CoalitionElement, CoalitionData, coalitionElementValid, coalitionElementSource)
import DomanialInsertion (DomanialInsertion, applyInsertion, preimage)
import PageElements (originPageElement)
import StableAtlasTransversal

{-@ predicate PublicCanonical O V = coalitionElementValid O V
      && coalitionElementSource V == originPageElement (atlasPageElements O) @-}


{-@ scopedForwardAt :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> DomanialInsertion ({v:CoalitionData sa ss sd | PublicCanonical sourceOwner v})
           ({v:CoalitionData ta ts td | PublicCanonical targetOwner v})
      -> source:{CoalitionData sa ss sd | PublicCanonical sourceOwner source}
      -> {target:CoalitionData ta ts td | PublicCanonical targetOwner target} @-}
scopedForwardAt :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
scopedForwardAt _ _ = applyInsertion

{-@ scopedBackwardAt :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> DomanialInsertion ({v:CoalitionData sa ss sd | PublicCanonical sourceOwner v})
           ({v:CoalitionData ta ts td | PublicCanonical targetOwner v})
      -> target:{CoalitionData ta ts td | PublicCanonical targetOwner target}
      -> Maybe ({source:CoalitionData sa ss sd | PublicCanonical sourceOwner source}) @-}
scopedBackwardAt :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  -> CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)
scopedBackwardAt _ _ = preimage

{-@ observedScopedForward :: targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target |
           stableCoalitionOwnersCompatible arrow
           && (stableCoalitionTargetOwner arrow == Nothing || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))}
      -> (forall o f. owner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f
           -> {source:CoalitionElement source | PublicCanonical owner source})
      -> {target:CoalitionElement target | PublicCanonical targetOwner target} @-}
observedScopedForward :: Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target
  -> (forall o f. Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f -> CoalitionElement source)
  -> CoalitionElement target
observedScopedForward targetOwner arrow makeSource =
  withStableAtlasTransversalCoalitionInsertion targetOwner arrow $ \sourceOwner insertion ->
    scopedForwardAt sourceOwner targetOwner insertion (makeSource sourceOwner)

{-@ observedScopedBackward :: targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target |
           stableCoalitionOwnersCompatible arrow
           && (stableCoalitionTargetOwner arrow == Nothing || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))}
      -> target:{CoalitionElement target | PublicCanonical targetOwner target}
      -> (forall o f. sourceOwner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f |
            stableCoalitionSourceOwner arrow == Just (atlasOwner sourceOwner)
            || (stableCoalitionSourceOwner arrow == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner)}
           -> {source:CoalitionElement source | PublicCanonical sourceOwner source} -> result)
      -> Maybe result @-}
observedScopedBackward :: Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target
  -> CoalitionElement target
  -> (forall o f. Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f -> CoalitionElement source -> result)
  -> Maybe result
observedScopedBackward targetOwner arrow target useSource =
  withStableAtlasTransversalCoalitionInsertion targetOwner arrow $ \sourceOwner insertion ->
    case scopedBackwardAt sourceOwner targetOwner insertion target of
      Nothing -> Nothing
      Just source -> Just (useSource sourceOwner source)
"""


def stable_scoped_guard(name, old, new):
    block = STABLE_SCOPED_PUBLIC_SOURCE.split("{-@ " + name + " ::", 1)[1]
    block = block.split("\n{-@ observedScopedBackward", 1)[0]
    return ("{-@ proofGuard ::" + block.replace(name, "proofGuard").replace(old, new))


STABLE_SCOPED_PUBLIC_GUARDS = {
    "stable scoped insertion requires recursive owner compatibility": stable_scoped_guard(
        "observedScopedForward", "stableCoalitionOwnersCompatible arrow", "True"),
    "stable scoped insertion requires its actual terminal owner": stable_scoped_guard(
        "observedScopedForward",
        "(stableCoalitionTargetOwner arrow == Nothing || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))", "True"),
    "stable scoped insertion requires cached source validity": stable_scoped_guard(
        "observedScopedForward", "PublicCanonical owner source",
        "coalitionElementSource source == originPageElement (atlasPageElements owner)"),
    "stable scoped insertion requires the canonical source origin": stable_scoped_guard(
        "observedScopedForward", "PublicCanonical owner source", "coalitionElementValid owner source"),
    "stable scoped insertion requires canonical inverse inputs": stable_scoped_guard(
        "observedScopedBackward", "target:{CoalitionElement target | PublicCanonical targetOwner target}",
        "target:CoalitionElement target"),
    "stable scoped insertion cannot change the recovered source owner": stable_scoped_guard(
        "observedScopedBackward", "stableCoalitionSourceOwner arrow == Just (atlasOwner sourceOwner)",
        "stableCoalitionSourceOwner arrow /= Just (atlasOwner sourceOwner)"),
    "stable scoped insertion cannot return a noncanonical inverse": stable_scoped_guard(
        "observedScopedBackward", "PublicCanonical sourceOwner source", "not (PublicCanonical sourceOwner source)"),
}

COALIZING_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CoalizingPublicGuard where
import Atlas (Atlas, AtlasObject, atlasPageElements)
import Atlas.Witness (atlasOwner, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Coalition.Element (CoalitionElement, CoalitionData, coalitionElementValid, coalitionElementSource)
import DomanialInsertion (DomanialInsertion, applyInsertion, preimage)
import PageElements (originPageElement)
import StableAtlasTransversal
import Coalition (coalizingFunctorHom, stableCoalitionMap)

{-@ predicate PublicCanonical O V = coalitionElementValid O V
      && coalitionElementSource V == originPageElement (atlasPageElements O) @-}


{-@ scopedForwardAt :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> DomanialInsertion ({v:CoalitionData sa ss sd | PublicCanonical sourceOwner v})
           ({v:CoalitionData ta ts td | PublicCanonical targetOwner v})
      -> source:{CoalitionData sa ss sd | PublicCanonical sourceOwner source}
      -> {target:CoalitionData ta ts td | PublicCanonical targetOwner target} @-}
scopedForwardAt :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
scopedForwardAt _ _ = applyInsertion

{-@ scopedBackwardAt :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> DomanialInsertion ({v:CoalitionData sa ss sd | PublicCanonical sourceOwner v})
           ({v:CoalitionData ta ts td | PublicCanonical targetOwner v})
      -> target:{CoalitionData ta ts td | PublicCanonical targetOwner target}
      -> Maybe ({source:CoalitionData sa ss sd | PublicCanonical sourceOwner source}) @-}
scopedBackwardAt :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  -> CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)
scopedBackwardAt _ _ = preimage

{-@ observedCoalizingForward :: sourceOwner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target | stableCoalitionOwnersCompatible arrow
           && (stableCoalitionSourceOwner arrow == Just (atlasOwner sourceOwner)
               || (stableCoalitionSourceOwner arrow == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner))
           && (stableCoalitionTargetOwner arrow == Nothing
               || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))}
      -> source:{CoalitionElement source | PublicCanonical sourceOwner source}
      -> {target:CoalitionElement target | PublicCanonical targetOwner target} @-}
observedCoalizingForward :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target -> CoalitionElement source -> CoalitionElement target
observedCoalizingForward sourceOwner targetOwner arrow =
  scopedForwardAt sourceOwner targetOwner (coalizingFunctorHom sourceOwner targetOwner arrow)

{-@ observedCoalizingBackward :: sourceOwner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target | stableCoalitionOwnersCompatible arrow
           && (stableCoalitionSourceOwner arrow == Just (atlasOwner sourceOwner)
               || (stableCoalitionSourceOwner arrow == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner))
           && (stableCoalitionTargetOwner arrow == Nothing
               || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))}
      -> target:{CoalitionElement target | PublicCanonical targetOwner target}
      -> Maybe ({source:CoalitionElement source | PublicCanonical sourceOwner source}) @-}
observedCoalizingBackward :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target -> CoalitionElement target -> Maybe (CoalitionElement source)
observedCoalizingBackward sourceOwner targetOwner arrow =
  scopedBackwardAt sourceOwner targetOwner (stableCoalitionMap sourceOwner targetOwner arrow)
"""


def coalizing_public_guard(name, old, new):
    block = COALIZING_PUBLIC_SOURCE.split("{-@ " + name + " ::", 1)[1]
    block = block.split("\n{-@ observedCoalizingBackward", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard ::" + block.replace(name, "proofGuard").replace(old, new)


COALIZING_PUBLIC_GUARDS = {
    "coalizing public map requires recursive owner compatibility": coalizing_public_guard(
        "observedCoalizingForward", "stableCoalitionOwnersCompatible arrow", "True"),
    "coalizing public map requires its actual source owner": coalizing_public_guard(
        "observedCoalizingForward",
        "(stableCoalitionSourceOwner arrow == Just (atlasOwner sourceOwner)\n               || (stableCoalitionSourceOwner arrow == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner))",
        "True"),
    "coalizing public map requires its actual target owner": coalizing_public_guard(
        "observedCoalizingForward",
        "(stableCoalitionTargetOwner arrow == Nothing\n               || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))", "True"),
    "coalizing public map requires cached source validity": coalizing_public_guard(
        "observedCoalizingForward", "PublicCanonical sourceOwner source",
        "coalitionElementSource source == originPageElement (atlasPageElements sourceOwner)"),
    "coalizing public map requires the canonical source origin": coalizing_public_guard(
        "observedCoalizingForward", "PublicCanonical sourceOwner source", "coalitionElementValid sourceOwner source"),
    "coalizing public inverse requires canonical target inputs": coalizing_public_guard(
        "observedCoalizingBackward", "target:{CoalitionElement target | PublicCanonical targetOwner target}",
        "target:CoalitionElement target"),
    "coalizing public inverse cannot return a noncanonical source": coalizing_public_guard(
        "observedCoalizingBackward", "PublicCanonical sourceOwner source", "not (PublicCanonical sourceOwner source)"),
}



COALIZING_OBSERVATION_SOURCE = COALIZING_PUBLIC_SOURCE.replace(
    "coalitionElementValid, coalitionElementSource)",
    "coalitionElementValid, coalitionElementSource, coalitionElementCode)").replace(
    "import DomanialInsertion (DomanialInsertion, applyInsertion, preimage)",
    "import DomanialInsertion.Core (DomanialInsertion (..))") + r"""
{-@ observedCoalizingForwardCodes
      :: sourceOwner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target | StableCoalitionOwned sourceOwner targetOwner arrow}
      -> source:{CoalitionElement source | PublicCanonical sourceOwner source}
      -> {stableCoalitionForwardCodes arrow (coalitionElementCode source)
           == Just (coalitionElementCode (applyInsertion (stableCoalitionMap sourceOwner targetOwner arrow) source))} @-}
observedCoalizingForwardCodes
  :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target -> CoalitionElement source -> ()
observedCoalizingForwardCodes sourceOwner targetOwner arrow =
  scopedInsertionForwardObservation (stableCoalitionInsertionData sourceOwner targetOwner arrow)

{-@ observedCoalizingInverseCodes
      :: sourceOwner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target | StableCoalitionOwned sourceOwner targetOwner arrow}
      -> target:{CoalitionElement target | PublicCanonical targetOwner target}
      -> {stableCoalitionInverseCodes arrow (coalitionElementCode target)
           == coalitionMaybeCode (preimage (stableCoalitionMap sourceOwner targetOwner arrow) target)} @-}
observedCoalizingInverseCodes
  :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target -> CoalitionElement target -> ()
observedCoalizingInverseCodes sourceOwner targetOwner arrow =
  scopedInsertionInverseObservation (stableCoalitionInsertionData sourceOwner targetOwner arrow)

{-@ observedCoalitionCodeEquality :: owner:Atlas a s d o f
      -> left:{CoalitionData a s d | PublicCanonical owner left}
      -> right:{CoalitionData a s d | PublicCanonical owner right
           && coalitionElementCode left == coalitionElementCode right}
      -> {left == right} @-}
observedCoalitionCodeEquality :: Atlas a s d o f -> CoalitionData a s d -> CoalitionData a s d -> ()
observedCoalitionCodeEquality = coalitionCodeExtensionality
"""


def coalizing_observation_guard(name, old, new):
    prefix = "{-@ " + name
    block = COALIZING_OBSERVATION_SOURCE.split(prefix, 1)[1]
    block = block.split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


COALIZING_OBSERVATION_GUARDS = {
    "coalizing observation retains its exact forward result": coalizing_observation_guard(
        "observedCoalizingForwardCodes", "== Just (coalitionElementCode (applyInsertion",
        "/= Just (coalitionElementCode (applyInsertion"),
    "coalizing observation retains every inverse result": coalizing_observation_guard(
        "observedCoalizingInverseCodes", "== coalitionMaybeCode (preimage",
        "/= coalitionMaybeCode (preimage"),
    "coalizing observation needs canonical data for code extensionality": coalizing_observation_guard(
        "observedCoalitionCodeEquality", "PublicCanonical owner right",
        "coalitionElementSource right == originPageElement (atlasPageElements owner)"),
}


COALIZING_LAWS_PUBLIC_SOURCE = COALIZING_PUBLIC_SOURCE.split("{-@ scopedForwardAt", 1)[0].replace(
    "{-# LANGUAGE CPP #-}",
    "{-# LANGUAGE CPP #-}\n{-# LANGUAGE AllowAmbiguousTypes #-}\n{-# LANGUAGE ScopedTypeVariables #-}\n{-# LANGUAGE TypeApplications #-}").replace(
    "import DomanialInsertion (DomanialInsertion, applyInsertion, preimage)",
    "import DomanialInsertion.Core (DomanialInsertion (..), composePartialInverses)").replace(
    "import Coalition (coalizingFunctorHom, stableCoalitionMap)",
    "import Coalition (stableCoalitionMap, coalizingIdentityMap, coalizingFunctorIdentity, coalizingFunctorComposition, coalizingFunctorCompositionPreimage)") + r"""
{-@ observedCoalizingIdentity :: owner:Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f
      -> element:{CoalitionElement object | PublicCanonical owner element}
      -> {applyInsertion (coalizingIdentityMap owner) element == element
           && preimage (coalizingIdentityMap owner) element == Just element} @-}
observedCoalizingIdentity :: forall object o f. Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f -> CoalitionElement object -> ()
observedCoalizingIdentity = coalizingFunctorIdentity @object

{-@ observedCoalizingComposition
      :: sourceOwner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> middleOwner:Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> first:{StableAtlasTransversal source middle | StableCoalitionOwned sourceOwner middleOwner first}
      -> second:{StableAtlasTransversal middle target | StableCoalitionOwned middleOwner targetOwner second}
      -> element:{CoalitionElement source | PublicCanonical sourceOwner element}
      -> {applyInsertion (stableCoalitionMap sourceOwner targetOwner (composeStableAtlasTransversals second first)) element
           == applyInsertion (stableCoalitionMap middleOwner targetOwner second)
                (applyInsertion (stableCoalitionMap sourceOwner middleOwner first) element)} @-}
observedCoalizingComposition
  :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source middle
  -> StableAtlasTransversal middle target
  -> CoalitionElement source -> ()
observedCoalizingComposition = coalizingFunctorComposition

{-@ observedCoalizingCompositionPreimage
      :: sourceOwner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> middleOwner:Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> first:{StableAtlasTransversal source middle | StableCoalitionOwned sourceOwner middleOwner first}
      -> second:{StableAtlasTransversal middle target | StableCoalitionOwned middleOwner targetOwner second}
      -> target:{CoalitionElement target | PublicCanonical targetOwner target}
      -> {preimage (stableCoalitionMap sourceOwner targetOwner (composeStableAtlasTransversals second first)) target
           == composePartialInverses (preimage (stableCoalitionMap sourceOwner middleOwner first))
                (preimage (stableCoalitionMap middleOwner targetOwner second)) target} @-}
observedCoalizingCompositionPreimage
  :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source middle -> StableAtlasTransversal middle target -> CoalitionElement target -> ()
observedCoalizingCompositionPreimage = coalizingFunctorCompositionPreimage
"""


def coalizing_law_guard(name, old, new):
    block = COALIZING_LAWS_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


COALIZING_LAWS_PUBLIC_GUARDS = {
    "coalizing identity preserves its exact forward result": coalizing_law_guard(
        "observedCoalizingIdentity", "element == element", "element /= element"),
    "coalizing identity preserves its exact inverse result": coalizing_law_guard(
        "observedCoalizingIdentity", "element == Just element", "element /= Just element"),
    "coalizing identity requires canonical input": coalizing_law_guard(
        "observedCoalizingIdentity", "PublicCanonical owner element", "True"),
    "coalizing composition preserves its exact forward result": coalizing_law_guard(
        "observedCoalizingComposition", "== applyInsertion", "/= applyInsertion"),
    "coalizing composition requires the actual middle owner": coalizing_law_guard(
        "observedCoalizingComposition", "StableCoalitionOwned middleOwner targetOwner second",
        "stableCoalitionOwnersCompatible second && (stableCoalitionTargetOwner second == Nothing || stableCoalitionTargetOwner second == Just (atlasOwner targetOwner))"),
    "coalizing composition preserves every inverse result": coalizing_law_guard(
        "observedCoalizingCompositionPreimage", "== composePartialInverses", "/= composePartialInverses"),
}


MATERIALIZATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module MaterializationPublicGuard where
import Atlas
import Atlas.Materialization
import PageElements.Structure (SomePageElement)

{-@ observedSymbolicMap :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {result:SomePageElement (AtlasObjectPaginationScope target) |
           result == mapSymbolicHomElement witness hom occurrence} @-}
observedSymbolicMap :: AtlasWitness source -> AtlasHom source target
  -> SomePageElement (AtlasObjectPaginationScope source)
  -> SomePageElement (AtlasObjectPaginationScope target)
observedSymbolicMap witness hom occurrence =
  materializeAtlasHomObjects witness hom occurrence `seq`
    mapAtlasMorphismObject (materializeAtlasHom witness hom) occurrence

{-@ observedMaterialization :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) |
           morphismSourceOwner morphism == homSourceOwner witness hom
           && morphismTargetOwner morphism == homTargetOwner witness hom} @-}
observedMaterialization
  :: AtlasWitness source
  -> AtlasHom source target
  -> AtlasMorphism
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
observedMaterialization = materializeAtlasHom

{-@ observedHomTarget :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {result:AtlasWitness target | atlasWitnessOwner result == homTargetOwner witness hom} @-}
observedHomTarget
  :: AtlasWitness source
  -> AtlasHom source target
  -> AtlasWitness target
observedHomTarget = targetAtlasWitness

{-@ observedMorphismTarget :: morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitness (AtlasObject ta ts td) |
           atlasWitnessOwner witness == morphismTargetOwner morphism} @-}
observedMorphismTarget
  :: forall sa ta ss ts sd td. AtlasMorphism
       sa ta
       ss ts sd td
  -> AtlasWitness
       (AtlasObject ta ts td)
observedMorphismTarget = atlasMorphismTargetWitness

{-@ observedMaterializedIdentity :: owner:Atlas a s d o f
      -> {result:AtlasMorphism a a s s d d |
           morphismSourceOwner result == atlasOwner owner
           && morphismTargetOwner result == atlasOwner owner} @-}
observedMaterializedIdentity
  :: Atlas a s d o f
  -> AtlasMorphism a a s s d d
observedMaterializedIdentity = identityAtlasMorphism

{-@ observedMaterializedComposition :: second:AtlasMorphism ma ta ms ts md td
      -> first:AtlasMorphism sa ma ss ms sd md
      -> {result:AtlasMorphism sa ta ss ts sd td |
           morphismSourceOwner result == morphismSourceOwner first
           && morphismTargetOwner result == morphismTargetOwner second} @-}
observedMaterializedComposition
  :: AtlasMorphism
       ma ta
       ms ts md td
  -> AtlasMorphism
       sa ma
       ss ms sd md
  -> AtlasMorphism
       sa ta
       ss ts sd td
observedMaterializedComposition = composeAtlasMorphisms

{-@ observedMaterializedPrimitive :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {result:AtlasMorphism sa ta ss ts sd td |
           morphismSourceOwner result == atlasOwner (atlasMorphismSource action)
           && morphismTargetOwner result == atlasOwner (atlasMorphismTarget action)} @-}
observedMaterializedPrimitive :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphism sa ta ss ts sd td
observedMaterializedPrimitive = atlasMorphism

{-@ observedSourceWitness :: morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitness (AtlasObject sa ss sd) |
           atlasWitnessOwner witness == morphismSourceOwner morphism} @-}
observedSourceWitness :: AtlasMorphism sa ta ss ts sd td -> AtlasWitness (AtlasObject sa ss sd)
observedSourceWitness = atlasMorphismSourceWitness

{-@ observedHomSourceWitness :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {result:AtlasWitness source | atlasWitnessOwner result == homSourceOwner witness hom} @-}
observedHomSourceWitness :: AtlasWitness source -> AtlasHom source target -> AtlasWitness source
observedHomSourceWitness = sourceAtlasWitness
"""


MATERIALIZATION_PUBLIC_SOURCE += r"""

{-@ observedSymbolicIdentity :: witness:AtlasWitness object
      -> {hom:AtlasHom object object | SymbolicHomOwned witness hom} @-}
observedSymbolicIdentity :: AtlasWitness object -> AtlasHom object object
observedSymbolicIdentity _ = identityAtlasHom

{-@ observedSymbolicPrimitive :: witness:AtlasWitness source
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> morphism:{AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) | MorphismCompatible morphism
           && morphismSourceOwner morphism == atlasWitnessOwner witness}
      -> {hom:AtlasHom source target | SymbolicHomOwned witness hom} @-}
observedSymbolicPrimitive :: AtlasWitness source
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> AtlasHom source target
observedSymbolicPrimitive _ sourceEquality targetEquality morphism = atlasHomFor sourceEquality targetEquality morphism

{-@ observedSymbolicComposition :: witness:AtlasWitness source
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first}
      -> second:{AtlasHom middle target | SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> {hom:AtlasHom source target | SymbolicHomOwned witness hom} @-}
observedSymbolicComposition :: AtlasWitness source -> AtlasHom source middle
  -> AtlasHom middle target -> AtlasHom source target
observedSymbolicComposition witness first second =
  symbolicHomComposeOwned witness first second `seq` composeAtlasHoms second first

{-@ observedOwnedHom :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> {HomCompatible witness hom} @-}
observedOwnedHom :: AtlasWitness source -> AtlasHom source target -> ()
observedOwnedHom witness hom = materializeAtlasHom witness hom `seq` ()

{-@ observedSymbolicRecovery :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom
           && homSourceOwner witness hom == atlasWitnessOwner witness}
      -> {SymbolicHomOwned witness hom} @-}
observedSymbolicRecovery :: AtlasWitness source -> AtlasHom source target -> ()
observedSymbolicRecovery witness hom = materializeAtlasHom witness hom `seq` ()

{-@ observedOwnedSource :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> {homSourceOwner witness hom == atlasWitnessOwner witness} @-}
observedOwnedSource :: AtlasWitness source -> AtlasHom source target -> ()
observedOwnedSource = symbolicHomSourceMatches
"""


def materialization_guard(name, old, new):
    block = MATERIALIZATION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


MATERIALIZATION_PUBLIC_GUARDS = {
    "materialization preserves the symbolic object map": materialization_guard(
        "observedSymbolicMap", "result == mapSymbolicHomElement witness hom occurrence",
        "result /= mapSymbolicHomElement witness hom occurrence"),
    "materialization map agreement cannot prove False": materialization_guard(
        "observedSymbolicMap", "result == mapSymbolicHomElement witness hom occurrence", "False"),
    "symbolic recovery requires compatible materialization": materialization_guard(
        "observedSymbolicRecovery", "HomCompatible witness hom", "True"),
    "symbolic recovery requires actual source ownership": materialization_guard(
        "observedSymbolicRecovery", "homSourceOwner witness hom == atlasWitnessOwner witness", "True"),
    "symbolic primitive requires compatible materialized syntax": materialization_guard(
        "observedSymbolicPrimitive", "MorphismCompatible morphism", "True"),
    "symbolic primitive requires the actual source owner": materialization_guard(
        "observedSymbolicPrimitive", "morphismSourceOwner morphism == atlasWitnessOwner witness", "True"),
    "symbolic composition requires first ownership": materialization_guard(
        "observedSymbolicComposition", "SymbolicHomOwned witness first", "True"),
    "symbolic composition requires second ownership": materialization_guard(
        "observedSymbolicComposition", "SymbolicHomOwned (targetAtlasWitness witness first) second", "True"),
    "symbolic composition requires the actual intermediate owner": materialization_guard(
        "observedSymbolicComposition", "SymbolicHomOwned (targetAtlasWitness witness first) second",
        "symbolicHomCompatible second"),
    "symbolic materialization requires compatibility": materialization_guard(
        "observedOwnedHom", "SymbolicHomOwned witness hom",
        "symbolicHomSourceOwner hom == Just (atlasWitnessOwner witness)"),
    "symbolic materialization requires source ownership": materialization_guard(
        "observedOwnedHom", "SymbolicHomOwned witness hom", "symbolicHomCompatible hom"),
    "symbolic materialization cannot contradict compatibility": materialization_guard(
        "observedOwnedHom", "{HomCompatible witness hom}", "{not (HomCompatible witness hom)}"),
    "symbolic owner agreement is consistent": materialization_guard(
        "observedOwnedSource", "homSourceOwner witness hom == atlasWitnessOwner witness", "False"),

    "materialization source witness retains the actual source owner": materialization_guard(
        "observedSourceWitness", "== morphismSourceOwner morphism", "/= morphismSourceOwner morphism"),
    "materialization source witness of a Hom retains the actual source owner": materialization_guard(
        "observedHomSourceWitness", "== homSourceOwner witness hom", "/= homSourceOwner witness hom"),
    "materialization source witness cannot substitute the supplied witness": materialization_guard(
        "observedHomSourceWitness", "== homSourceOwner witness hom", "== atlasWitnessOwner witness"),
    "materialization retains its actual source owner": materialization_guard(
        "observedMaterialization", "== homSourceOwner witness hom", "/= homSourceOwner witness hom"),
    "materialization retains its actual target owner": materialization_guard(
        "observedMaterialization", "== homTargetOwner witness hom", "/= homTargetOwner witness hom"),
    "materialization cannot replace a primitive source by the supplied witness": materialization_guard(
        "observedMaterialization", "== homSourceOwner witness hom", "== atlasWitnessOwner witness"),
    "materialization target witness retains the recovered target": materialization_guard(
        "observedHomTarget", "== homTargetOwner witness hom", "/= homTargetOwner witness hom"),
    "materialization morphism witness retains the stored target": materialization_guard(
        "observedMorphismTarget", "== morphismTargetOwner morphism", "/= morphismTargetOwner morphism"),
    "materialization identity retains the supplied owner": materialization_guard(
        "observedMaterializedIdentity", "morphismTargetOwner result == atlasOwner owner", "morphismTargetOwner result /= atlasOwner owner"),
    "materialization composition cannot substitute the intermediate owner": materialization_guard(
        "observedMaterializedComposition", "== morphismTargetOwner second", "== morphismTargetOwner first"),
    "materialization primitive cannot substitute its target for its source": materialization_guard(
        "observedMaterializedPrimitive", "morphismSourceOwner result == atlasOwner (atlasMorphismSource action)",
        "morphismSourceOwner result == atlasOwner (atlasMorphismTarget action)"),
}


IDENTITY_MORPHISM_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module IdentityMorphismPublicGuard where
import Atlas
import Atlas.Morphism (identityAtlasMorphismAction, identityAtlasMorphismComponent)
import DomanialInsertion (DomanialInsertion)
import PageElements (PageElement)

{-@ observedIdentityAction :: owner:Atlas a s d o f
      -> {action:AtlasMorphismAction IdentityAtlasObjectMap a a s s d d o f o f |
           atlasMorphismSource action == owner
           && atlasMorphismTarget action == owner
           && mapAtlasMorphismActionObject action == identityAtlasMorphismObject owner
           && mapAtlasMorphismActionComponent action == identityAtlasMorphismComponent owner} @-}
observedIdentityAction :: Atlas a s d o f
  -> AtlasMorphismAction IdentityAtlasObjectMap a a s s d d o f o f
observedIdentityAction = identityAtlasMorphismAction

{-@ observedIdentityComponent :: owner:Atlas a s d o f
      -> source:PageElement s object
      -> DomanialInsertion
           ({datum:d object | atlasAcceptsDatum owner source datum})
           ({datum:d (AtlasMappedObject IdentityAtlasObjectMap object) |
              atlasAcceptsDatum owner (identityAtlasMorphismObject owner source) datum}) @-}
observedIdentityComponent :: Atlas a s d o f -> PageElement s object
  -> DomanialInsertion (d object) (d (AtlasMappedObject IdentityAtlasObjectMap object))
observedIdentityComponent = identityAtlasMorphismComponent
"""


def identity_morphism_guard(name, old, new):
    block = IDENTITY_MORPHISM_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


IDENTITY_MORPHISM_PUBLIC_GUARDS = {
    "complete identity action retains its source owner": identity_morphism_guard(
        "observedIdentityAction", "atlasMorphismSource action == owner", "atlasMorphismSource action /= owner"),
    "complete identity action retains its target owner": identity_morphism_guard(
        "observedIdentityAction", "atlasMorphismTarget action == owner", "atlasMorphismTarget action /= owner"),
    "complete identity action retains its object callback": identity_morphism_guard(
        "observedIdentityAction", "== identityAtlasMorphismObject owner", "/= identityAtlasMorphismObject owner"),
    "complete identity action retains its component callback": identity_morphism_guard(
        "observedIdentityAction", "== identityAtlasMorphismComponent owner", "/= identityAtlasMorphismComponent owner"),
    "complete identity component requires source membership": identity_morphism_guard(
        "observedIdentityComponent", "atlasAcceptsDatum owner source datum", "True"),
    "complete identity component retains target membership": identity_morphism_guard(
        "observedIdentityComponent", "atlasAcceptsDatum owner (identityAtlasMorphismObject owner source) datum",
        "not (atlasAcceptsDatum owner (identityAtlasMorphismObject owner source) datum)"),
}

IDENTITY_MORPHISM_STORAGE_GUARDS = {
    "complete identity insertion certificate cannot prove False": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> source:PageElement s object -> {proof:() | False} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ()
proofGuard owner source =
  case coherencePacket (AtlasEquality Refl) owner source of
    OwnedAtlasInsertion _ _ _ _ _ -> ()
""",
    "complete identity naturality certificate cannot prove False": r"""
{-@ proofGuard :: Atlas a s d o f -> PageElement s source -> PageElement s target -> {proof:() | False} @-}
proofGuard :: forall a s d o f source target. Atlas a s d o f -> PageElement s source -> PageElement s target -> ()
proofGuard _ _ _ =
  case coherenceNaturalityPacket @a @s @d @o @f @source @target @source @target
      (AtlasEquality Refl) (AtlasEquality Refl) of
    CoherenceNaturality _ -> ()
""",
}


def public_observation_guard(source, name, old, new, *, delegate_postcondition=False):
    block = source.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    guard = "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)
    if delegate_postcondition:
        # The independently checked baseline proves the original postcondition.
        # Use this only for result mutations: delegating a weakened precondition
        # would test the fixture's signature instead of the library's requirement.
        definition = re.search(r"^proofGuard\b(?!\s*::)", guard, re.M)
        assert definition is not None
        guard = guard[:definition.start()] + f"proofGuard = {name}\n"
    return guard


STABLE_OWNERS_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module StableOwnersPublicGuard where
import Atlas
import AtlasCoveredPageElement (AtlasCoveredPageElement)
import Atlas.Materialization
import AtlasTransposal
import AtlasTransposal.Element (transposalWitnessElementValid)
import AtlasTransversal
import StableAtlasTransversal
import Coalition.Element
import PageElements (originPageElement)

{-@ observedConstructor :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransversalOwners sourceOwner targetOwner (atlasTransversalOrderedTransposal arrow)
           && CoveredTransversalOwned sourceOwner arrow
           && atlasTransversalCoveredTargetOwner sourceOwner arrow == atlasOwner targetOwner}
      -> {proof:() | stableOriginPreserved sourceOwner targetOwner arrow}
      -> backward:(CoalitionData ta ts td -> Maybe ({value:CoalitionData sa ss sd |
           coalitionElementValid sourceOwner value
           && coalitionElementSource value == originPageElement (atlasPageElements sourceOwner)}))
      -> (value:{CoalitionData sa ss sd | coalitionElementValid sourceOwner value
           && coalitionElementSource value == originPageElement (atlasPageElements sourceOwner)}
           -> {backward (mapCoalitionElement sourceOwner arrow value) == Just value})
      -> {result:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           stableAtlasTransversalTransversal result == arrow
           && StableCoalitionOwned sourceOwner targetOwner result
           && stableCoalitionSourceOwner result == Just (atlasOwner sourceOwner)
           && stableCoalitionTargetOwner result == Just (atlasOwner targetOwner)
           && SymbolicHomOwned (atlasWitness sourceOwner) (stableAtlasTransversalHom result)} @-}
observedConstructor :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> (CoalitionData sa ss sd -> ())
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
observedConstructor sourceOwner targetOwner arrow origin backward inverse =
  let result = stableAtlasTransversal sourceOwner targetOwner arrow origin backward inverse
  in stableAtlasTransversalHomOwned (atlasWitness sourceOwner) result `seq` result

{-@ observedObjects :: witness:AtlasWitness source
      -> arrow:{StableAtlasTransversal source target | TransposalOwnedBy witness (stableAtlasTransversalTransposal arrow)}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapStableAtlasTransversalObject arrow source == mapAtlasHomObject witness (stableAtlasTransversalHom arrow) source} @-}
observedObjects :: AtlasWitness source -> StableAtlasTransversal source target -> AtlasTransposalElement source -> ()
observedObjects = stableAtlasTransversalHomObjects

{-@ observedStableCovered :: arrow:{StableAtlasTransversal source target |
           atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal arrow)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (stableAtlasTransversalTransversal arrow) source}
      -> AtlasCoveredPageElement target @-}
observedStableCovered :: StableAtlasTransversal source target
  -> AtlasCoveredPageElement source -> AtlasCoveredPageElement target
observedStableCovered = mapStableAtlasTransversalCoveredPageElement

{-@ observedStablePreservesCoverage :: arrow:{StableAtlasTransversal source target |
           atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal arrow)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (stableAtlasTransversalTransversal arrow) source}
      -> AtlasCoveredPageElement target @-}
observedStablePreservesCoverage :: StableAtlasTransversal source target
  -> AtlasCoveredPageElement source -> AtlasCoveredPageElement target
observedStablePreservesCoverage = stableAtlasTransversalPreservesCoverage
"""


def stable_owners_guard(name, old, new):
    return public_observation_guard(STABLE_OWNERS_PUBLIC_SOURCE, name, old, new)


STABLE_OWNERS_PUBLIC_GUARDS = {
    "stable covered mapping requires compatible owners": stable_owners_guard(
        "observedStableCovered", "atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal arrow)", "True"),
    "stable covered mapping requires accepted source coverage": stable_owners_guard(
        "observedStableCovered", "atlasTransversalCoveredSourceValid (stableAtlasTransversalTransversal arrow) source", "True"),
    "stable coverage preservation requires compatible owners": stable_owners_guard(
        "observedStablePreservesCoverage", "atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal arrow)", "True"),
    "stable coverage preservation requires accepted source coverage": stable_owners_guard(
        "observedStablePreservesCoverage", "atlasTransversalCoveredSourceValid (stableAtlasTransversalTransversal arrow) source", "True"),
    "stable construction retains its coalition source owner": stable_owners_guard(
        "observedConstructor", "stableCoalitionSourceOwner result ==", "stableCoalitionSourceOwner result /="),
    "stable construction retains its coalition target owner": stable_owners_guard(
        "observedConstructor", "stableCoalitionTargetOwner result ==", "stableCoalitionTargetOwner result /="),
    "stable construction requires its owning coverage action": stable_owners_guard(
        "observedConstructor", "CoveredTransversalOwned sourceOwner arrow", "True"),
    "stable construction requires its actual coverage target": stable_owners_guard(
        "observedConstructor", "atlasTransversalCoveredTargetOwner sourceOwner arrow == atlasOwner targetOwner", "True"),
    "stable construction requires endpoint ownership": stable_owners_guard(
        "observedConstructor", "TransversalOwners sourceOwner targetOwner (atlasTransversalOrderedTransposal arrow)", "True"),
    "stable construction requires compatible intermediate owners": stable_owners_guard(
        "observedConstructor", "TransversalOwners sourceOwner targetOwner (atlasTransversalOrderedTransposal arrow)",
        "(atlasTransposalSourceOwner (atlasTransversalTransposal arrow) == Nothing || atlasTransposalSourceOwner (atlasTransversalTransposal arrow) == Just (atlasOwner sourceOwner)) && ((atlasTransposalTargetOwner (atlasTransversalTransposal arrow) == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner) || atlasTransposalTargetOwner (atlasTransversalTransposal arrow) == Just (atlasOwner targetOwner))"),
    "stable construction requires the actual source owner": stable_owners_guard(
        "observedConstructor", "TransversalOwners sourceOwner targetOwner (atlasTransversalOrderedTransposal arrow)",
        "TransposalCompatible (atlasTransversalTransposal arrow) && ((atlasTransposalTargetOwner (atlasTransversalTransposal arrow) == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner) || atlasTransposalTargetOwner (atlasTransversalTransposal arrow) == Just (atlasOwner targetOwner))"),
    "stable construction requires the actual target owner": stable_owners_guard(
        "observedConstructor", "TransversalOwners sourceOwner targetOwner (atlasTransversalOrderedTransposal arrow)",
        "TransposalCompatible (atlasTransversalTransposal arrow) && (atlasTransposalSourceOwner (atlasTransversalTransposal arrow) == Nothing || atlasTransposalSourceOwner (atlasTransversalTransposal arrow) == Just (atlasOwner sourceOwner))"),
    "stable construction retains the supplied transversal": stable_owners_guard(
        "observedConstructor", "stableAtlasTransversalTransversal result == arrow", "stableAtlasTransversalTransversal result /= arrow"),
    "stable construction retains included Hom ownership": stable_owners_guard(
        "observedConstructor", "&& SymbolicHomOwned (atlasWitness sourceOwner) (stableAtlasTransversalHom result)",
        "&& not (SymbolicHomOwned (atlasWitness sourceOwner) (stableAtlasTransversalHom result))"),
    "stable construction requires its origin law": stable_owners_guard(
        "observedConstructor", "stableOriginPreserved sourceOwner targetOwner arrow", "True"),
    "stable object agreement requires ownership": stable_owners_guard(
        "observedObjects", "TransposalOwnedBy witness (stableAtlasTransversalTransposal arrow)", "True"),
    "stable object agreement requires accepted input": stable_owners_guard(
        "observedObjects", "transposalWitnessElementValid witness source", "True"),
    "stable object agreement retains the mapped object": stable_owners_guard(
        "observedObjects", "== mapAtlasHomObject", "/= mapAtlasHomObject"),
}


ATLAS_MAP_OWNER_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasMapOwnerPublicGuard where
import Atlas
import AtlasMap
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers)
import AtlasExtent (cellTraceValid)
import PageElements (PageElement, originPageElement)
import PageElements.Structure (SomePageElement (..))

{-@ observedConstruction :: owner:Atlas a s d o f
      -> covers:(forall object. source:{PageElement s object | cellTraceValid owner source
             && SomePageElement source == originPageElement (atlasPageElements owner)}
           -> datum:{d object | atlasAcceptsDatum owner source datum}
           -> {witness:CoverageWitness a s d | coverageWitnessCovers owner source datum witness})
      -> {result:AtlasMap (AtlasObject a s d) |
           atlasWitnessOwner (atlasMapAtlas result) == atlasOwner owner} @-}
observedConstruction :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> CoverageWitness a s d)
  -> AtlasMap (AtlasObject a s d)
observedConstruction owner covers = atlasMap owner covers

{-@ observedExtentOwner :: value:AtlasMap (AtlasObject a s d)
      -> {owner:AtlasOwner | owner == atlasWitnessOwner (atlasMapAtlas value)} @-}
observedExtentOwner :: AtlasMap (AtlasObject a s d) -> AtlasOwner
observedExtentOwner value = withAtlasMapExtent value (\owner _ _ _ -> atlasOwner owner)
"""


ATLAS_MAP_OWNER_PUBLIC_GUARDS = {
    "Atlas map constructor retains its owning Atlas": public_observation_guard(
        ATLAS_MAP_OWNER_PUBLIC_SOURCE, "observedConstruction",
        "atlasWitnessOwner (atlasMapAtlas result) ==", "atlasWitnessOwner (atlasMapAtlas result) /=",
        delegate_postcondition=True),
    "Atlas map extent exposes its actual owner": public_observation_guard(
        ATLAS_MAP_OWNER_PUBLIC_SOURCE, "observedExtentOwner", "owner ==", "owner /=",
        delegate_postcondition=True),
}


ATLAS_MAP_EXTENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasMapExtentPublicGuard where
import Atlas
import AtlasMap
import AtlasCoveredPageElement (CoveredPageElement, coveredPageElementValid, coveredPageElementSource)
import PageElements (PageElement)
import PageElements.Structure (SomePageElement (..))

{-@ observedSource :: source:PageElement s extent
      -> {covered:CoveredPageElement a s d | coveredPageElementSource covered == SomePageElement source}
      -> {result:Bool | result} @-}
observedSource :: PageElement s extent -> CoveredPageElement a s d -> Bool
observedSource _ _ = True

{-@ observedExtentCoverage :: value:AtlasMap (AtlasObject a s d)
      -> choose:(forall o f extent. owner:Atlas a s d o f -> source:PageElement s extent
           -> Maybe ({datum:d extent | atlasAcceptsDatum owner source datum}))
      -> {result:Bool | result} @-}
observedExtentCoverage :: AtlasMap (AtlasObject a s d)
  -> (forall o f extent. Atlas a s d o f -> PageElement s extent -> Maybe (d extent))
  -> Bool
observedExtentCoverage value choose =
  withAtlasMapExtent value (\owner source _ covers ->
    case choose owner source of
      Nothing -> True
      Just datum -> coveredPageElementValid owner (covers datum))

{-@ observedExtentSource :: value:AtlasMap (AtlasObject a s d)
      -> choose:(forall o f extent. owner:Atlas a s d o f -> source:PageElement s extent
           -> Maybe ({datum:d extent | atlasAcceptsDatum owner source datum}))
      -> {result:Bool | result} @-}
observedExtentSource :: AtlasMap (AtlasObject a s d)
  -> (forall o f extent. Atlas a s d o f -> PageElement s extent -> Maybe (d extent))
  -> Bool
observedExtentSource value choose =
  withAtlasMapExtent value (\owner source _ covers ->
    case choose owner source of
      Nothing -> True
      Just datum -> observedSource source (covers datum))
"""

ATLAS_MAP_EXTENT_PUBLIC_GUARDS = {
    "Atlas map extent coverage is valid for its supplied owner": public_observation_guard(
        ATLAS_MAP_EXTENT_PUBLIC_SOURCE, "observedExtentCoverage",
        "{result:Bool | result}", "{result:Bool | not result}", delegate_postcondition=True),
    "Atlas map extent coverage retains its source occurrence": public_observation_guard(
        ATLAS_MAP_EXTENT_PUBLIC_SOURCE, "observedExtentSource",
        "{result:Bool | result}", "{result:Bool | not result}", delegate_postcondition=True),
}


ATLAS_MAP_HOM_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasMapHomPublicGuard where
import Atlas
import AtlasMap
import Atlas.Witness (atlasWitnessElementValid)
import Atlas.Materialization (homTargetOwner, symbolicHomTargetMatches)
import PageElements (PageElement)

{-@ observedWrapper :: hom:AtlasHom source target
      -> {result:AtlasMapHom source target | atlasMapHomUnderlying result == hom} @-}
observedWrapper :: AtlasHom source target -> AtlasMapHom source target
observedWrapper = atlasMapHom

{-@ observedIdentity :: {result:AtlasMapHom object object |
      atlasMapHomUnderlying result == identityAtlasHom} @-}
observedIdentity :: AtlasMapHom object object
observedIdentity = identityAtlasMapHom

{-@ observedHomComposition :: second:AtlasMapHom middle target -> first:AtlasMapHom source middle
      -> {result:AtlasMapHom source target | atlasMapHomUnderlying result
           == composeAtlasHoms (atlasMapHomUnderlying second) (atlasMapHomUnderlying first)} @-}
observedHomComposition :: AtlasMapHom middle target -> AtlasMapHom source middle -> AtlasMapHom source target
observedHomComposition = composeAtlasMapHoms

{-@ observedIdentityData :: owner:AtlasMap object
      -> occurrence:{PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid (atlasMapAtlas owner) occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope object) (AtlasObjectAtlasScope object)
           (AtlasObjectPaginationScope object) (AtlasObjectPaginationScope object)
           (AtlasObjectCellData object) (AtlasObjectCellData object) cell |
           materializedImageSourceOwner image == materializedImageTargetOwner image} @-}
observedIdentityData :: forall object cell. AtlasMap object -> PageElement (AtlasObjectPaginationScope object) cell
  -> AtlasMorphismImage (AtlasObjectAtlasScope object) (AtlasObjectAtlasScope object)
       (AtlasObjectPaginationScope object) (AtlasObjectPaginationScope object)
       (AtlasObjectCellData object) (AtlasObjectCellData object) cell
observedIdentityData owner occurrence =
  let arrow = identityAtlasMapHom :: AtlasMapHom object object
  in symbolicHomTargetMatches (atlasMapAtlas owner) (atlasMapHomUnderlying arrow) `seq`
     mapAtlasMapHomData owner arrow occurrence

{-@ observedMapData :: owner:AtlasMap source
      -> arrow:{AtlasMapHom source target | SymbolicHomOwned (atlasMapAtlas owner) (atlasMapHomUnderlying arrow)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid (atlasMapAtlas owner) occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner (atlasMapAtlas owner)
           && materializedImageTargetOwner image == homTargetOwner (atlasMapAtlas owner) (atlasMapHomUnderlying arrow)} @-}
observedMapData :: AtlasMap source -> AtlasMapHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedMapData = mapAtlasMapHomData
"""


def atlas_map_hom_guard(name, old, new):
    return public_observation_guard(ATLAS_MAP_HOM_PUBLIC_SOURCE, name, old, new)


ATLAS_MAP_HOM_PUBLIC_GUARDS = {
    "Atlas map Hom wrapper retains its exact arrow": atlas_map_hom_guard(
        "observedWrapper", "atlasMapHomUnderlying result ==", "atlasMapHomUnderlying result /="),
    "Atlas map Hom identity retains its underlying arrow": atlas_map_hom_guard(
        "observedIdentity", "atlasMapHomUnderlying result ==", "atlasMapHomUnderlying result /="),
    "Atlas map Hom composition retains its underlying arrow": atlas_map_hom_guard(
        "observedHomComposition", "           == composeAtlasHoms", "           /= composeAtlasHoms"),
    "Atlas map Hom identity data retains its source owner": atlas_map_hom_guard(
        "observedIdentityData", "materializedImageSourceOwner image ==", "materializedImageSourceOwner image /="),
    "Atlas map Hom data requires its owning source": atlas_map_hom_guard(
        "observedMapData", "SymbolicHomOwned (atlasMapAtlas owner) (atlasMapHomUnderlying arrow)", "True"),
    "Atlas map Hom data retains its source occurrence": atlas_map_hom_guard(
        "observedMapData", "materializedImageSource image ==", "materializedImageSource image /="),
    "Atlas map Hom data retains its source owner": atlas_map_hom_guard(
        "observedMapData", "materializedImageSourceOwner image ==", "materializedImageSourceOwner image /="),
    "Atlas map Hom data retains its target owner": atlas_map_hom_guard(
        "observedMapData", "materializedImageTargetOwner image ==", "materializedImageTargetOwner image /="),
}


TRANSVERSAL_MAP_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalMapPublicGuard where
import Atlas
import AtlasMap (AtlasMap, atlasMapAtlas)
import Atlas.Witness (atlasWitnessElementValid)
import AtlasTransposal (atlasTransposalTargetWitness)
import AtlasTransversal
import AtlasTransversalMap
import AtlasCoveredPageElement (AtlasCoveredPageElement)
import PageElements (PageElement)

{-@ observedWrapper :: arrow:AtlasTransversal source target
      -> {result:AtlasTransversalMap source target | atlasTransversalMapTransversal result == arrow} @-}
observedWrapper :: AtlasTransversal source target -> AtlasTransversalMap source target
observedWrapper = atlasTransversalMap

{-@ observedMapComposition :: second:AtlasTransversalMap middle target -> first:AtlasTransversalMap source middle
      -> {result:AtlasTransversalMap source target | atlasTransversalMapTransversal result
           == composeAtlasTransversals (atlasTransversalMapTransversal second) (atlasTransversalMapTransversal first)} @-}
observedMapComposition :: AtlasTransversalMap middle target -> AtlasTransversalMap source middle
  -> AtlasTransversalMap source target
observedMapComposition = composeAtlasTransversalMaps

{-@ observedMapData :: owner:AtlasMap source
      -> arrow:{AtlasTransversalMap source target |
           TransposalOwnedBy (atlasMapAtlas owner) (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid (atlasMapAtlas owner) occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner (atlasMapAtlas owner)
           && materializedImageTargetOwner image == atlasWitnessOwner
                (atlasTransposalTargetWitness (atlasMapAtlas owner)
                  (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)))} @-}
observedMapData :: AtlasMap source -> AtlasTransversalMap source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedMapData = mapAtlasTransversalMapData

{-@ observedMapCoverage :: arrow:{AtlasTransversalMap source target |
           atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (atlasTransversalMapTransversal arrow) source}
      -> AtlasCoveredPageElement target @-}
observedMapCoverage :: AtlasTransversalMap source target
  -> AtlasCoveredPageElement source -> AtlasCoveredPageElement target
observedMapCoverage = mapAtlasTransversalMapCoveredPageElement
"""


def transversal_map_guard(name, old, new):
    return public_observation_guard(TRANSVERSAL_MAP_PUBLIC_SOURCE, name, old, new)


TRANSVERSAL_MAP_PUBLIC_GUARDS = {
    "transversal map wrapper retains its exact arrow": transversal_map_guard(
        "observedWrapper", "atlasTransversalMapTransversal result ==", "atlasTransversalMapTransversal result /="),
    "transversal map composition retains its normalized arrow": transversal_map_guard(
        "observedMapComposition", "           == composeAtlasTransversals", "           /= composeAtlasTransversals"),
    "transversal map data requires its owning source": transversal_map_guard(
        "observedMapData", "TransposalOwnedBy (atlasMapAtlas owner) (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))", "True"),
    "transversal map data retains its source occurrence": transversal_map_guard(
        "observedMapData", "materializedImageSource image ==", "materializedImageSource image /="),
    "transversal map data retains its source owner": transversal_map_guard(
        "observedMapData", "materializedImageSourceOwner image ==", "materializedImageSourceOwner image /="),
    "transversal map data retains its target owner": transversal_map_guard(
        "observedMapData", "materializedImageTargetOwner image ==", "materializedImageTargetOwner image /="),
    "transversal map coverage requires compatible owners": transversal_map_guard(
        "observedMapCoverage", "atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)", "True"),
    "transversal map coverage requires accepted source coverage": transversal_map_guard(
        "observedMapCoverage", "atlasTransversalCoveredSourceValid (atlasTransversalMapTransversal arrow) source", "True"),
}


STABLE_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Internal.hs"
STABLE_GUARDS = {
    "stable join requires its actual mapped target owner": r"""
{-@ proofGuard
      :: first:StableTransversalAction source middle sa ss sd so sf ma ms md mo mf ro rf
      -> second:{StableTransversalAction middle target ma ms md mo2 mf2 ta ts td to tf no nf |
           True}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource first) source}
      -> {StableCoalitionValid (stableActionSource second) (applyInsertion (stableActionInsertion first) source)} @-}
proofGuard
  :: StableTransversalAction source middle sa ss sd so sf ma ms md mo mf ro rf
  -> StableTransversalAction middle target ma ms md mo2 mf2 ta ts td to tf no nf
  -> CoalitionData sa ss sd -> ()
proofGuard = stableActionNextSourceValid
""",
    "stable join cannot substitute its declared target owner": r"""
{-@ proofGuard
      :: first:StableTransversalAction source middle sa ss sd so sf ma ms md mo mf ro rf
      -> second:{StableTransversalAction middle target ma ms md mo2 mf2 ta ts td to tf no nf |
           atlasOwner (stableActionSource second) == atlasOwner (stableActionTarget first)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource first) source}
      -> {StableCoalitionValid (stableActionSource second) (applyInsertion (stableActionInsertion first) source)} @-}
proofGuard
  :: StableTransversalAction source middle sa ss sd so sf ma ms md mo mf ro rf
  -> StableTransversalAction middle target ma ms md mo2 mf2 ta ts td to tf no nf
  -> CoalitionData sa ss sd -> ()
proofGuard = stableActionNextSourceValid
""",
    "stored stable mapped images retain target validity": """
{-@ proofGuard :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> value:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) value}
      -> {image:CoalitionData ta ts td |
           not (coalitionElementValid (stableActionMappedTarget action) image)} @-}
proofGuard :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard action value =
  stableActionForwardValid action value `seq` applyInsertion (stableActionInsertion action) value
""",
    "stored stable mapped images retain the canonical target origin": """
{-@ proofGuard :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> value:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) value}
      -> {image:CoalitionData ta ts td |
           coalitionElementSource image /= originPageElement (atlasPageElements (stableActionMappedTarget action))} @-}
proofGuard :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard action value =
  stableActionForwardValid action value `seq` applyInsertion (stableActionInsertion action) value
""",
    "composed inverse packages retain source validity on arbitrary raw targets": """
{-@ proofGuard :: first:CoalitionInverseData a s d o f ma ms md
      -> (CoalitionData ta ts td -> Maybe (CoalitionData ma ms md))
      -> CoalitionData ta ts td
      -> Maybe ({source:CoalitionData a s d |
           not (coalitionElementValid (coalitionInverseOwner first) source)}) @-}
proofGuard :: CoalitionInverseData a s d o f ma ms md
  -> (CoalitionData ta ts td -> Maybe (CoalitionData ma ms md))
  -> CoalitionData ta ts td -> Maybe (CoalitionData a s d)
proofGuard first second target =
  coalitionInverseFunction (composeCoalitionInverseData first second) target
""",
    "stored stable insertions require canonical source inputs": """
{-@ proofGuard :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> {value:CoalitionData sa ss sd | True} -> CoalitionData ta ts td @-}
proofGuard :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard action value = applyInsertion (stableActionInsertion action) value
""",
    "stored stable insertions retain the actual forward action": """
{-@ proofGuard :: source:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           StableTransversalOwners source target arrow}
      -> {proof:() | stableOriginPreserved source target arrow}
      -> mapped:{Atlas ta ts td mo mf | atlasOwner mapped == atlasOwner target}
      -> insertion:DomanialInsertion ({value:CoalitionData sa ss sd | StableCoalitionValid source value})
           (CoalitionData ta ts td)
      -> (value:{CoalitionData sa ss sd | StableCoalitionValid source value}
           -> {StableCoalitionValid mapped (applyInsertion insertion value)})
      -> StableTransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf mo mf @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
  -> Atlas ta ts td mo mf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  -> (CoalitionData sa ss sd -> ())
  -> StableTransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf mo mf
proofGuard = StableTransversalAction AtlasObjectEquality AtlasObjectEquality
""",
    "stable inverses must retain source validity outside the forward image": """
{-@ proofGuard :: source:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           StableTransversalOwners source target arrow}
      -> {proof:() | stableOriginPreserved source target arrow}
      -> backward:(CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
      -> (value:{CoalitionData sa ss sd | StableCoalitionValid source value}
            -> {backward (mapCoalitionElement source arrow value) == Just value})
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> (CoalitionData sa ss sd -> ())
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
proofGuard = stableAtlasTransversal
""",
    "stable transversals reject an inverse that drops every image": """
{-@
proofGuard
  :: sourceAtlas:Atlas sa ss sd so sf
  -> targetAtlas:Atlas ta ts td to tf
  -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
       StableTransversalOwners sourceAtlas targetAtlas transversal}
  -> { proof:() | stableOriginPreserved sourceAtlas targetAtlas transversal }
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
@-}
proofGuard
  :: Atlas sa ss sd so sf
  -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> ()
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
proofGuard sourceAtlas targetAtlas transversal originProof =
  stableAtlasTransversal sourceAtlas targetAtlas transversal originProof
    (const Nothing) (const ())
""",
}


DOMINC_DATA_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Data.hs"
DOMINC_PRESENTATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Presentation.hs"
DOMINC_PRESENTATION_GUARDS = {
    "Dominion owner storage requires constant membership": """
{-@ proofGuard :: presentation:{AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () () |
      folioLength (pageElementsFolio (paginationPageElements (atlasPresentationPagination presentation))) == 1
      && atlasActionMap (atlasPresentationAction presentation) == constantDataMap}
      -> value:{Atlas owner (DominionPaginationScope a) (DominionCellData a) () () |
        atlasDescription value == presentation && atlasPagination value == atlasPresentationPagination presentation}
      -> DominionAtlas owner a @-}
proofGuard :: AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () ()
  -> Atlas owner (DominionPaginationScope a) (DominionCellData a) () ()
  -> DominionAtlas owner a
proofGuard presentation value = retainDominionAtlas presentation value
""",
    "Dominion owner storage requires identity insertion": """
{-@ proofGuard :: presentation:{AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () () |
      folioLength (pageElementsFolio (paginationPageElements (atlasPresentationPagination presentation))) == 1
      && atlasActionMembership (atlasPresentationAction presentation) == atlasMembership acceptsConstantDatum}
      -> value:{Atlas owner (DominionPaginationScope a) (DominionCellData a) () () |
        atlasDescription value == presentation && atlasPagination value == atlasPresentationPagination presentation}
      -> DominionAtlas owner a @-}
proofGuard :: AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () ()
  -> Atlas owner (DominionPaginationScope a) (DominionCellData a) () ()
  -> DominionAtlas owner a
proofGuard presentation value = retainDominionAtlas presentation value
""",
    "Dominion owner accepts every constant datum": """
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> occurrence:PageElement (DominionPaginationScope a) object
      -> datum:DominionCellData a object
      -> {not (atlasAcceptsDatum (dominionAtlas owner) occurrence datum)} @-}
proofGuard :: DominionAtlas owner a
  -> PageElement (DominionPaginationScope a) object -> DominionCellData a object -> ()
proofGuard = dominionAcceptsDatum
""",
    "Dominion owner storage requires a one-page Atlas": """
{-@ proofGuard :: presentation:{AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () () |
      atlasActionMembership (atlasPresentationAction presentation) == atlasMembership acceptsConstantDatum
      && atlasActionMap (atlasPresentationAction presentation) == constantDataMap}
      -> value:{Atlas owner (DominionPaginationScope a) (DominionCellData a) () () |
        atlasDescription value == presentation && atlasPagination value == atlasPresentationPagination presentation}
      -> DominionAtlas owner a @-}
proofGuard :: AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () ()
  -> Atlas owner (DominionPaginationScope a) (DominionCellData a) () ()
  -> DominionAtlas owner a
proofGuard presentation value = retainDominionAtlas presentation value
""",
    "Dominion owner observation retains its one-page certificate": """
{-@ proofGuard :: DominionAtlas owner a
      -> {value:Atlas owner (DominionPaginationScope a) (DominionCellData a) () () |
           folioLength (atlasFolio value) /= 1} @-}
proofGuard :: DominionAtlas owner a
  -> Atlas owner (DominionPaginationScope a) (DominionCellData a) () ()
proofGuard = dominionAtlas
""",
    "canonical Dominion allocation retains its one-page certificate": """
{-@ proofGuard :: CanonicalDominion a => Proxy a
      -> {value:Atlas (CanonicalDominionAtlasScope a) (DominionPaginationScope a) (DominionCellData a) () () |
           folioLength (atlasFolio value) /= 1} @-}
proofGuard :: forall a. CanonicalDominion a => Proxy a
  -> Atlas (CanonicalDominionAtlasScope a) (DominionPaginationScope a) (DominionCellData a) () ()
proofGuard _ = dominionAtlas (canonicalDominionAtlas @a)
""",
    "Dominion pagination recipe retains its one-page contract": """
{-@ proofGuard :: Proxy (DominionPaginationRecipe a)
      -> {pages:Folio () () | folioLength pages /= 1} @-}
proofGuard :: Proxy (DominionPaginationRecipe a) -> Folio () ()
proofGuard = pageElementsRecipe
""",
    "Dominion presentation retains its one-page recipe": """
{-@ proofGuard :: Dominion a
      -> {presentation:AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () () |
           folioLength (pageElementsFolio (paginationPageElements (atlasPresentationPagination presentation))) > 1} @-}
proofGuard :: Dominion a -> AtlasPresentation (DominionPaginationScope a) (DominionCellData a) () ()
proofGuard = dominionPresentation
""",
    "constant Atlas presentation requires a one-page folio": """
{-@ proofGuard :: Pagination scope origin final -> Dominion a
      -> AtlasPresentation scope (DominionCellData a) origin final @-}
proofGuard :: Pagination scope origin final -> Dominion a
  -> AtlasPresentation scope (DominionCellData a) origin final
proofGuard = constantPresentation
""",
    "same-page position requires valid owning traces": """
{-@ proofGuard :: category:PageElements scope origin final
      -> arrow:{PageElementArrow scope source target |
           pageElementPage (arrowSource arrow) == pageElementPage (arrowTarget arrow)}
      -> {pageElementPosition (arrowSource arrow) == pageElementPosition (arrowTarget arrow)} @-}
proofGuard :: PageElements scope origin final -> PageElementArrow scope source target -> ()
proofGuard = samePagePosition
""",
    "same-page position requires equal page numbers": """
{-@ proofGuard :: category:PageElements scope origin final
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> {pageElementPosition (arrowSource arrow) == pageElementPosition (arrowTarget arrow)} @-}
proofGuard :: PageElements scope origin final -> PageElementArrow scope source target -> ()
proofGuard = samePagePosition
""",
}


DOMINC_TRANSPORT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module DominionTransportPublicGuard where
import Atlas (Atlas, atlasPageElements, atlasDescription, atlasPresentationAction,
  atlasActionMap, normalizeAtlasArrow, mapAtlasData, atlasDescriptionMap)
import DomanialInclusion.Presentation
  (DominionAtlas, DominionPaginationScope, dominionAtlas, dominionMapDataIdentity)
import DomanialInclusion.Data (DominionCellData, identityCellMap, identityCellPreimage)
import DomanialInsertion.Core (DomanialInsertion (..))
import PageElements (pageElementTraceValid)
import PageElements.Structure (PageElementArrow, arrowSource, arrowTarget)

{-@ observedDescriptionMap :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements owner) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements owner) (arrowTarget arrow)}
      -> {mapAtlasData owner arrow ==
           atlasActionMap (atlasPresentationAction (atlasDescription owner))
             (normalizeAtlasArrow owner arrow)} @-}
observedDescriptionMap :: Atlas a s d o f -> PageElementArrow s source target -> ()
observedDescriptionMap = atlasDescriptionMap

{-@ observedTransport :: owner:DominionAtlas ownerScope a
      -> arrow:{PageElementArrow (DominionPaginationScope a) source target |
           pageElementTraceValid (atlasPageElements (dominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (dominionAtlas owner)) (arrowTarget arrow)}
      -> {applyInsertion (mapAtlasData (dominionAtlas owner) arrow) == identityCellMap
           && preimage (mapAtlasData (dominionAtlas owner) arrow) == identityCellPreimage} @-}
observedTransport :: DominionAtlas owner a
  -> PageElementArrow (DominionPaginationScope a) source target -> ()
observedTransport = dominionMapDataIdentity
"""
DOMINC_TRANSPORT_PUBLIC_GUARDS = {
    "Dominion transport retains the entire identity forward map": r"""
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> arrow:{PageElementArrow (DominionPaginationScope a) source target |
           pageElementTraceValid (atlasPageElements (dominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (dominionAtlas owner)) (arrowTarget arrow)}
      -> {applyInsertion (mapAtlasData (dominionAtlas owner) arrow) /= identityCellMap} @-}
proofGuard :: DominionAtlas owner a
  -> PageElementArrow (DominionPaginationScope a) source target -> ()
proofGuard = observedTransport
""",
    "Dominion transport retains the entire identity decoder": r"""
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> arrow:{PageElementArrow (DominionPaginationScope a) source target |
           pageElementTraceValid (atlasPageElements (dominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (dominionAtlas owner)) (arrowTarget arrow)}
      -> {preimage (mapAtlasData (dominionAtlas owner) arrow) /= identityCellPreimage} @-}
proofGuard :: DominionAtlas owner a
  -> PageElementArrow (DominionPaginationScope a) source target -> ()
proofGuard = observedTransport
""",
    "Dominion transport requires valid owning traces": r"""
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> arrow:PageElementArrow (DominionPaginationScope a) source target
      -> {applyInsertion (mapAtlasData (dominionAtlas owner) arrow) == identityCellMap
           && preimage (mapAtlasData (dominionAtlas owner) arrow) == identityCellPreimage} @-}
proofGuard :: DominionAtlas owner a
  -> PageElementArrow (DominionPaginationScope a) source target -> ()
proofGuard = observedTransport
""",
    "Atlas transport retains the exact normalized presentation insertion": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements owner) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements owner) (arrowTarget arrow)}
      -> {mapAtlasData owner arrow /=
           atlasActionMap (atlasPresentationAction (atlasDescription owner))
             (normalizeAtlasArrow owner arrow)} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> ()
proofGuard = observedDescriptionMap
""",
}


DOMINC_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module DominionActionPublicGuard where
import Atlas (Atlas, AtlasMappedObject, AtlasObjectMap, atlasPageElements, mapPrimitiveElement)
import DomanialInclusion.Action (OriginObjectMap, constantObject, constantObjectPreservesArrow)
import PageElements (PageElement, pageElementTraceValid)
import PageElements.Structure
  ( SomePageElement, pageElementPage, pageElementPosition, pageElementTrace, pageElementCell
  , somePageElementPrecedes, somePageElementTransported )

{-@ observedConstantObject :: owner:Atlas a ts d o f
      -> target:{PageElement ts targetObject | pageElementTraceValid (atlasPageElements owner) target}
      -> PageElement ss sourceObject
      -> {result:PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject) |
           pageElementTraceValid (atlasPageElements owner) result
           && pageElementPage result == pageElementPage target
           && pageElementPosition result == pageElementPosition target
           && pageElementTrace result == pageElementTrace target
           && pageElementCell result == pageElementCell target} @-}
observedConstantObject :: Atlas a ts d o f -> PageElement ts targetObject
  -> PageElement ss sourceObject -> PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject)
observedConstantObject = constantObject

{-@ observedConstantPageLaw :: witness:AtlasObjectMap (OriginObjectMap targetObject)
      -> sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> targetOccurrence:{PageElement ts targetObject |
           pageElementTraceValid (atlasPageElements targetAtlas) targetOccurrence}
      -> source:SomePageElement ss -> destination:SomePageElement ss
      -> {result:Bool | result} @-}
observedConstantPageLaw :: AtlasObjectMap (OriginObjectMap targetObject)
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> SomePageElement ss -> SomePageElement ss -> Bool
observedConstantPageLaw witness sourceAtlas targetAtlas targetOccurrence source destination =
  constantObjectPreservesArrow witness sourceAtlas targetAtlas targetOccurrence source destination `seq`
    (somePageElementPrecedes
       (mapPrimitiveElement witness sourceAtlas targetAtlas (constantObject targetAtlas targetOccurrence) source)
       (mapPrimitiveElement witness sourceAtlas targetAtlas (constantObject targetAtlas targetOccurrence) destination)
     && somePageElementTransported
       (mapPrimitiveElement witness sourceAtlas targetAtlas (constantObject targetAtlas targetOccurrence) source)
       (mapPrimitiveElement witness sourceAtlas targetAtlas (constantObject targetAtlas targetOccurrence) destination))
"""
DOMINC_ACTION_PUBLIC_GUARDS = {
    "constant inclusion objects retain every target field": r"""
{-@ proofGuard :: owner:Atlas a ts d o f
      -> target:{PageElement ts targetObject | pageElementTraceValid (atlasPageElements owner) target}
      -> PageElement ss sourceObject
      -> {result:PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject) |
           pageElementPage result /= pageElementPage target
           || pageElementPosition result /= pageElementPosition target
           || pageElementTrace result /= pageElementTrace target
           || pageElementCell result /= pageElementCell target} @-}
proofGuard :: Atlas a ts d o f -> PageElement ts targetObject
  -> PageElement ss sourceObject -> PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject)
proofGuard = observedConstantObject
""",
    "constant inclusion objects require a valid owning target": r"""
{-@ proofGuard :: owner:Atlas a ts d o f
      -> target:PageElement ts targetObject -> PageElement ss sourceObject
      -> {result:PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject) |
           pageElementTraceValid (atlasPageElements owner) result} @-}
proofGuard :: Atlas a ts d o f -> PageElement ts targetObject
  -> PageElement ss sourceObject -> PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject)
proofGuard = observedConstantObject
""",
    "constant inclusion objects cannot switch the target owner": r"""
{-@ proofGuard :: owner:Atlas a ts d o f -> other:Atlas a ts d o f
      -> target:{PageElement ts targetObject | pageElementTraceValid (atlasPageElements owner) target}
      -> PageElement ss sourceObject
      -> {result:PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject) |
           pageElementTraceValid (atlasPageElements other) result} @-}
proofGuard :: Atlas a ts d o f -> Atlas a ts d o f -> PageElement ts targetObject
  -> PageElement ss sourceObject -> PageElement ts (AtlasMappedObject (OriginObjectMap targetObject) sourceObject)
proofGuard owner _ = observedConstantObject owner
""",
    "constant inclusion page law retains normalized order and transport": r"""
{-@ proofGuard :: witness:AtlasObjectMap (OriginObjectMap targetObject)
      -> sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> targetOccurrence:{PageElement ts targetObject |
           pageElementTraceValid (atlasPageElements targetAtlas) targetOccurrence}
      -> source:SomePageElement ss -> destination:SomePageElement ss
      -> {result:Bool | not result} @-}
proofGuard :: AtlasObjectMap (OriginObjectMap targetObject)
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> SomePageElement ss -> SomePageElement ss -> Bool
proofGuard = observedConstantPageLaw
""",
}


DOMINC_MAPPED_COMPONENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
module DominionMappedComponentPublicGuard where
import Atlas (Atlas, AtlasObjectMap, AtlasMappedObject, atlasPageElements, atlasAcceptsDatum)
import Coalition.Element (CoalitionData, coalitionElementAt, coalitionElementValid, coalitionElementSource, coalitionElementReaches)
import DomanialInsertion.Core (DomanialInsertion (..), composePartialInverses)
import DomanialInclusion.Action (constantComponentInsertion)
import DomanialInclusion.Component (coalitionComponentMap, acceptedDominionPreimage)
import DomanialInclusion.Data (DominionCellData, dominionCellProjectionPreimage, domIncHomFromValue)
import DomanialInclusion.Presentation (DominionAtlas, DominionPaginationScope, dominionAtlas)
import PageElements (PageElement, pageElementTraceValid, originPageElement)
import PageElements.Structure (SomePageElement (..))
{-@ observedMappedComponent :: witness:AtlasObjectMap objectMap
      -> sourceOwner:DominionAtlas owner a
      -> targetAtlas:Atlas atlasScope scope cellData origin final
      -> target:{PageElement scope targetObject | pageElementTraceValid (atlasPageElements targetAtlas) target}
      -> mapObject:(forall object. PageElement (DominionPaginationScope a) object
           -> {occurrence:PageElement scope (AtlasMappedObject objectMap object) |
                pageElementTraceValid (atlasPageElements targetAtlas) occurrence
                && SomePageElement occurrence == SomePageElement target})
      -> forward:(a -> {element:CoalitionData atlasScope scope cellData |
           coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element target})
      -> backward:(forall object. PageElement scope object -> cellData object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement scope object |
           pageElementTraceValid (atlasPageElements targetAtlas) occurrence
           && SomePageElement occurrence == SomePageElement target}
           -> value:a -> {backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value})
      -> source:PageElement (DominionPaginationScope a) sourceObject
      -> {result:DomanialInsertion
           ({datum:DominionCellData a sourceObject | atlasAcceptsDatum (dominionAtlas sourceOwner) source datum})
           ({datum:cellData (AtlasMappedObject objectMap sourceObject) |
             atlasAcceptsDatum targetAtlas (mapObject source) datum}) |
           applyInsertion result == domIncHomFromValue
             (coalitionComponentMap targetAtlas (mapObject source) forward)
           && preimage result == acceptedDominionPreimage sourceOwner source
             (composePartialInverses dominionCellProjectionPreimage (backward (mapObject source)))} @-}
observedMappedComponent :: AtlasObjectMap objectMap
  -> DominionAtlas owner a
  -> Atlas atlasScope scope cellData origin final
  -> PageElement scope targetObject
  -> (forall object. PageElement (DominionPaginationScope a) object -> PageElement scope (AtlasMappedObject objectMap object))
  -> (a -> CoalitionData atlasScope scope cellData)
  -> (forall object. PageElement scope object -> cellData object -> Maybe a)
  -> (forall object. PageElement scope object -> a -> ())
  -> PageElement (DominionPaginationScope a) sourceObject
  -> DomanialInsertion (DominionCellData a sourceObject)
       (cellData (AtlasMappedObject objectMap sourceObject))
observedMappedComponent = constantComponentInsertion

{-@ observedAcceptedPreimage :: owner:DominionAtlas ownerScope a
      -> source:PageElement (DominionPaginationScope a) object
      -> backward:(b -> Maybe (DominionCellData a object)) -> value:b
      -> {result:Maybe ({datum:DominionCellData a object | atlasAcceptsDatum (dominionAtlas owner) source datum}) |
           result == backward value} @-}
observedAcceptedPreimage :: DominionAtlas owner a -> PageElement (DominionPaginationScope a) object
  -> (b -> Maybe (DominionCellData a object)) -> b -> Maybe (DominionCellData a object)
observedAcceptedPreimage = acceptedDominionPreimage
"""

def mapped_component_guard(old, new):
    contract = DOMINC_MAPPED_COMPONENT_PUBLIC_SOURCE.split("{-@ observedMappedComponent", 1)[1]
    contract = "{-@ observedMappedComponent" + contract.split("{-@ observedAcceptedPreimage", 1)[0]
    assert old in contract
    return contract.replace(old, new, 1).replace("observedMappedComponent", "proofGuard").replace(
        "proofGuard = constantComponentInsertion", "proofGuard = observedMappedComponent")

DOMINC_MAPPED_COMPONENT_PUBLIC_GUARDS = {
    "mapped inclusion source acceptance preserves every decoder result": r"""
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> source:PageElement (DominionPaginationScope a) object
      -> backward:(b -> Maybe (DominionCellData a object)) -> value:b
      -> {result:Maybe (DominionCellData a object) | result /= backward value} @-}
proofGuard :: DominionAtlas owner a -> PageElement (DominionPaginationScope a) object
  -> (b -> Maybe (DominionCellData a object)) -> b -> Maybe (DominionCellData a object)
proofGuard = observedAcceptedPreimage
""",
    "mapped inclusion components require a constant target occurrence": mapped_component_guard(
        "&& SomePageElement occurrence == SomePageElement target", ""),
    "mapped inclusion components require coalition reachability": mapped_component_guard(
        "&& coalitionElementReaches element target", ""),
    "mapped inclusion components require inverse evidence": mapped_component_guard(
        "{backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value}", "()"),
    "mapped inclusion components retain their forward callback": mapped_component_guard(
        "applyInsertion result == domIncHomFromValue", "applyInsertion result /= domIncHomFromValue"),
    "mapped inclusion components retain their raw decoder": mapped_component_guard(
        "preimage result == acceptedDominionPreimage", "preimage result /= acceptedDominionPreimage"),
}

# Changing an allocation while retaining its nominal scope must not change the
# owner whose membership the mapped component certifies.
_mapped_wrong_owner = mapped_component_guard(
    "atlasAcceptsDatum targetAtlas (mapObject source) datum",
    "atlasAcceptsDatum otherAtlas (mapObject source) datum")
_mapped_wrong_owner = _mapped_wrong_owner.replace(
    "      -> targetAtlas:Atlas atlasScope scope cellData origin final",
    "      -> otherAtlas:Atlas atlasScope scope cellData origin final\n"
    "      -> targetAtlas:Atlas atlasScope scope cellData origin final", 1).replace(
    "  -> Atlas atlasScope scope cellData origin final\n",
    "  -> Atlas atlasScope scope cellData origin final\n"
    "  -> Atlas atlasScope scope cellData origin final\n", 1).replace(
    "proofGuard = observedMappedComponent",
    "proofGuard witness sourceOwner _ = observedMappedComponent witness sourceOwner")
DOMINC_MAPPED_COMPONENT_PUBLIC_GUARDS[
    "mapped inclusion components retain the actual target owner"] = _mapped_wrong_owner


WITNESS_EQUALITY_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module WitnessEqualityPublicGuard where
import Atlas
import Atlas.Witness (atlasWitnessOwnersEqual, atlasWitnessFor)
import AtlasTransposal.Element
import AtlasTransposal.Objects (atlasHomWitnessObjectsAgree, mapAtlasHomObject)

{-@ observedWitness :: first:AtlasWitnessData object a s d
      -> second:{AtlasWitnessData object a s d | atlasWitnessOwner second == atlasWitnessOwner first}
      -> {result:AtlasWitnessData object a s d | result == second} @-}
observedWitness :: AtlasWitnessData object a s d -> AtlasWitnessData object a s d -> AtlasWitnessData object a s d
observedWitness first second = atlasWitnessOwnersEqual first second `seq` first

{-@ observedConstructedWitness :: AtlasObjectEquality object a s d -> AtlasObjectEquality object a s d
      -> Atlas a s d o f -> {True} @-}
observedConstructedWitness :: AtlasObjectEquality object a s d -> AtlasObjectEquality object a s d
  -> Atlas a s d o f -> ()
observedConstructedWitness firstEquality secondEquality owner =
  observedWitness (atlasWitnessFor firstEquality owner) (atlasWitnessFor secondEquality owner) `seq` ()

{-@ observedWitnessMap :: first:AtlasWitness source
      -> second:{AtlasWitness source | atlasWitnessOwner second == atlasWitnessOwner first}
      -> hom:{AtlasHom source target | HomCompatible first hom}
      -> source:AtlasTransposalElement source
      -> {result:AtlasTransposalElement target | result == mapAtlasHomObject second hom source} @-}
observedWitnessMap :: AtlasWitness source -> AtlasWitness source -> AtlasHom source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target
observedWitnessMap first second hom source =
  atlasHomWitnessObjectsAgree first second hom source `seq` mapAtlasHomObject first hom source

{-@ observedElement :: first:TransposalElementData a s d
      -> second:{TransposalElementData a s d | transposalElementSource second == transposalElementSource first}
      -> {result:TransposalElementData a s d | result == second} @-}
observedElement :: TransposalElementData a s d -> TransposalElementData a s d -> TransposalElementData a s d
observedElement first second = transposalElementsEqual first second `seq` first
"""


def witness_equality_guard(name, old, new):
    block = WITNESS_EQUALITY_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


WITNESS_EQUALITY_PUBLIC_GUARDS = {
    "witness equality requires the complete owner": witness_equality_guard(
        "observedWitness", "atlasWitnessOwner second == atlasWitnessOwner first", "True"),
    "witness equality retains the same witness": witness_equality_guard(
        "observedWitness", "result == second", "result /= second"),
    "equal owner evidence cannot prove False": witness_equality_guard(
        "observedWitness", "result == second", "False"),
    "constructing two witnesses cannot prove False": witness_equality_guard(
        "observedConstructedWitness", "{True}", "{False}"),
    "Hom witness independence requires the complete owner": witness_equality_guard(
        "observedWitnessMap", "atlasWitnessOwner second == atlasWitnessOwner first", "True"),
    "Hom witness observation requires compatibility": witness_equality_guard(
        "observedWitnessMap", "HomCompatible first hom", "True"),
    "Hom witness independence retains the whole element": witness_equality_guard(
        "observedWitnessMap", "result == mapAtlasHomObject second hom source", "result /= mapAtlasHomObject second hom source"),
    "Hom witness independence cannot prove False": witness_equality_guard(
        "observedWitnessMap", "result == mapAtlasHomObject second hom source", "False"),
    "element equality requires the actual occurrence": witness_equality_guard(
        "observedElement", "transposalElementSource second == transposalElementSource first", "True"),
    "element equality retains the whole element": witness_equality_guard(
        "observedElement", "result == second", "result /= second"),
    "element equality cannot prove False": witness_equality_guard(
        "observedElement", "result == second", "False"),
}


SYMBOLIC_COMPOSITION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module SymbolicCompositionPublicGuard where
import Atlas
import Atlas.Materialization
import PageElements.Structure (SomePageElement)

{-@ observedTarget :: witness:AtlasWitness source -> first:AtlasHom source middle
      -> second:AtlasHom middle target
      -> {result:AtlasWitness target |
           result == targetAtlasWitness (targetAtlasWitness witness first) second} @-}
observedTarget :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target -> AtlasWitness target
observedTarget witness first second =
  symbolicHomComposeTarget witness second first `seq`
    targetAtlasWitness witness (composeAtlasHoms second first)

{-@ observedNormalization :: morphism:{AtlasMorphism sa ta ss ts sd td | MorphismCompatible morphism}
      -> sourceOwner:{Atlas sa ss sd so sf | atlasOwner sourceOwner == morphismSourceOwner morphism}
      -> targetOwner:{Atlas ta ts td to tf | atlasOwner targetOwner == morphismTargetOwner morphism}
      -> occurrence:SomePageElement ss
      -> {mapAtlasMorphismObject morphism (normalizeSomeAtlasElement sourceOwner occurrence)
            == mapAtlasMorphismObject morphism occurrence
           && normalizeSomeAtlasElement targetOwner (mapAtlasMorphismObject morphism occurrence)
            == mapAtlasMorphismObject morphism occurrence} @-}
observedNormalization :: AtlasMorphism sa ta ss ts sd td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf -> SomePageElement ss -> ()
observedNormalization = morphismObjectsNormalized

{-@ observedHomNormalization :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> sourceOwner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceOwner == atlasWitnessOwner witness}
      -> targetOwner:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetOwner == homTargetOwner witness hom}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness hom (normalizeSomeAtlasElement sourceOwner occurrence)
            == mapSymbolicHomElement witness hom occurrence
           && normalizeSomeAtlasElement targetOwner (mapSymbolicHomElement witness hom occurrence)
            == mapSymbolicHomElement witness hom occurrence} @-}
observedHomNormalization :: AtlasWitness source -> AtlasHom source target
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
observedHomNormalization = symbolicHomObjectsNormalized
"""


EXECUTION_AGREEMENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ExecutionAgreementPublicGuard where
import Atlas
import Atlas.Materialization
import AtlasTransposal
import AtlasTransposal.Element (transposalWitnessElementValid)
import AtlasTransposal.Objects (atlasHomCompositionObjects)
import OrderedAtlasTransposal
import PageElements.Structure (SomePageElement)

{-@ observedSymbolic :: witness:AtlasWitness source
      -> second:AtlasHom middle target
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness (composeAtlasHoms second first) occurrence
           == mapSymbolicHomElement (targetAtlasWitness witness first) second
                (mapSymbolicHomElement witness first occurrence)} @-}
observedSymbolic :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
observedSymbolic = symbolicHomComposeObjects

{-@ observedMaterialized :: witness:AtlasWitness source
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first}
      -> second:{AtlasHom middle target | SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapAtlasMorphismObject (materializeAtlasHom witness (composeAtlasHoms second first)) occurrence
           == mapAtlasMorphismObject (materializeAtlasHom (targetAtlasWitness witness first) second)
                (mapAtlasMorphismObject (materializeAtlasHom witness first) occurrence)} @-}
observedMaterialized :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
observedMaterialized = materializedHomComposeObjects

{-@ observedHom :: witness:AtlasWitness source
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first}
      -> second:{AtlasHom middle target | SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> source:AtlasTransposalElement source
      -> {mapAtlasHomObject witness (composeAtlasHoms second first) source
           == mapAtlasHomObject (targetAtlasWitness witness first) second (mapAtlasHomObject witness first source)} @-}
observedHom :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target
  -> AtlasTransposalElement source -> ()
observedHom = atlasHomCompositionObjects

{-@ observedNative :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapAtlasTransposalObject arrow source == mapAtlasHomObject witness (atlasTransposalHom arrow) source} @-}
observedNative :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
observedNative = atlasTransposalHomObjects

{-@ observedOrdered :: witness:AtlasWitness source
      -> ordered:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasWitnessOwner witness))}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapOrderedAtlasTransposalObject ordered source == mapAtlasHomObject witness (orderedAtlasTransposalHom ordered) source} @-}
observedOrdered :: AtlasWitness source -> OrderedAtlasTransposal source target
  -> AtlasTransposalElement source -> ()
observedOrdered = orderedAtlasTransposalHomObjects

"""


def execution_agreement_guard(name, old, new):
    block = EXECUTION_AGREEMENT_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


EXECUTION_AGREEMENT_PUBLIC_GUARDS = {}
for _name in ("observedSymbolic", "observedMaterialized", "observedHom"):
    for _premise in ("SymbolicHomOwned witness first", "SymbolicHomOwned (targetAtlasWitness witness first) second"):
        EXECUTION_AGREEMENT_PUBLIC_GUARDS[_name + " requires " + _premise] = execution_agreement_guard(
            _name, _premise, "True")
    EXECUTION_AGREEMENT_PUBLIC_GUARDS[_name + " preserves sequential execution"] = execution_agreement_guard(
        _name, "           ==", "           /=")
for _name, _compatibility, _ownership in (
    ("observedNative", "TransposalCompatible arrow",
     "atlasTransposalSourceOwner arrow == Nothing\n                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness)"),
    ("observedOrdered", "TransposalCompatible (orderedAtlasTransposalTransposal ordered)",
     "atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing\n                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasWitnessOwner witness)"),
):
    for _label, _premise in (("compatible owners", _compatibility), ("actual source owner", _ownership),
                             ("accepted normalized source", "transposalWitnessElementValid witness source")):
        EXECUTION_AGREEMENT_PUBLIC_GUARDS[_name + " requires " + _label] = execution_agreement_guard(
            _name, _premise, "True")
    EXECUTION_AGREEMENT_PUBLIC_GUARDS[_name + " preserves native execution"] = execution_agreement_guard(
        _name, "source == mapAtlasHomObject", "source /= mapAtlasHomObject")


def symbolic_composition_guard(name, old, new):
    block = SYMBOLIC_COMPOSITION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


SYMBOLIC_COMPOSITION_PUBLIC_GUARDS = {
    "symbolic composition retains the entire recovered target": symbolic_composition_guard(
        "observedTarget", "result == targetAtlasWitness", "result /= targetAtlasWitness"),
    "symbolic target preservation cannot prove False": symbolic_composition_guard(
        "observedTarget", "result == targetAtlasWitness (targetAtlasWitness witness first) second", "False"),
    "symbolic composition cannot replace its intermediate witness": r"""
{-@ proofGuard :: witness:AtlasWitness object -> first:AtlasHom object object
      -> second:AtlasHom object target
      -> {result:AtlasWitness target | result == targetAtlasWitness witness second} @-}
proofGuard :: AtlasWitness object -> AtlasHom object object -> AtlasHom object target -> AtlasWitness target
proofGuard = observedTarget
""",
    "morphism normalization requires compatible syntax": symbolic_composition_guard(
        "observedNormalization", "MorphismCompatible morphism", "True"),
    "morphism normalization requires its actual source owner": symbolic_composition_guard(
        "observedNormalization", "atlasOwner sourceOwner == morphismSourceOwner morphism", "True"),
    "morphism normalization requires its actual target owner": symbolic_composition_guard(
        "observedNormalization", "atlasOwner targetOwner == morphismTargetOwner morphism", "True"),
    "morphism normalization preserves the source action": symbolic_composition_guard(
        "observedNormalization", "mapAtlasMorphismObject morphism (normalizeSomeAtlasElement sourceOwner occurrence)\n            ==",
        "mapAtlasMorphismObject morphism (normalizeSomeAtlasElement sourceOwner occurrence)\n            /="),
    "morphism normalization fixes the target action": symbolic_composition_guard(
        "observedNormalization", "normalizeSomeAtlasElement targetOwner (mapAtlasMorphismObject morphism occurrence)\n            ==",
        "normalizeSomeAtlasElement targetOwner (mapAtlasMorphismObject morphism occurrence)\n            /="),
    "normalization stability does not make every raw source normalized": symbolic_composition_guard(
        "observedNormalization",
        "mapAtlasMorphismObject morphism (normalizeSomeAtlasElement sourceOwner occurrence)\n            == mapAtlasMorphismObject morphism occurrence\n           && normalizeSomeAtlasElement targetOwner (mapAtlasMorphismObject morphism occurrence)\n            == mapAtlasMorphismObject morphism occurrence",
        "normalizeSomeAtlasElement sourceOwner occurrence == occurrence"),
    "symbolic normalization requires ownership": symbolic_composition_guard(
        "observedHomNormalization", "SymbolicHomOwned witness hom", "True"),
    "symbolic normalization requires its witnessed source owner": symbolic_composition_guard(
        "observedHomNormalization", "atlasOwner sourceOwner == atlasWitnessOwner witness", "True"),
    "symbolic normalization requires its actual target owner": symbolic_composition_guard(
        "observedHomNormalization", "atlasOwner targetOwner == homTargetOwner witness hom", "True"),
    "symbolic normalization preserves the source action": symbolic_composition_guard(
        "observedHomNormalization", "mapSymbolicHomElement witness hom (normalizeSomeAtlasElement sourceOwner occurrence)\n            ==",
        "mapSymbolicHomElement witness hom (normalizeSomeAtlasElement sourceOwner occurrence)\n            /="),
    "symbolic normalization fixes the target action": symbolic_composition_guard(
        "observedHomNormalization", "normalizeSomeAtlasElement targetOwner (mapSymbolicHomElement witness hom occurrence)\n            ==",
        "normalizeSomeAtlasElement targetOwner (mapSymbolicHomElement witness hom occurrence)\n            /="),
}


PRIMITIVE_HOM_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module PrimitiveHomPublicGuard where
import Atlas
import Atlas.Materialization (atlasHomFor)
import Atlas.Witness (AtlasObjectEquality)
import PageElements.Structure (SomePageElement)

{-@ observedPrimitive :: witness:AtlasWitness source
      -> morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target)
      -> hom:{AtlasHom source target | symbolicHomPrimitiveMorphism hom == Just morphism}
      -> {result:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) | result == morphism} @-}
observedPrimitive :: AtlasWitness source
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> AtlasHom source target
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
observedPrimitive witness _ hom = materializeAtlasHom witness hom

{-@ observedIndexed :: witness:AtlasWitness source
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target)
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {result:SomePageElement (AtlasObjectPaginationScope target) | result == mapAtlasMorphismObject morphism occurrence} @-}
observedIndexed :: AtlasWitness source
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> SomePageElement (AtlasObjectPaginationScope source) -> SomePageElement (AtlasObjectPaginationScope target)
observedIndexed witness sourceEquality targetEquality morphism occurrence =
  mapAtlasMorphismObject (observedPrimitive witness morphism (atlasHomFor sourceEquality targetEquality morphism)) occurrence

{-@ observedLiftedAction :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> occurrence:SomePageElement ss
      -> {result:SomePageElement ts | result == mapAtlasMorphismActionElement action occurrence} @-}
observedLiftedAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> SomePageElement ss -> SomePageElement ts
observedLiftedAction action occurrence = mapAtlasMorphismObject (atlasMorphism action) occurrence

"""


def primitive_hom_guard(name, old, new):
    block = PRIMITIVE_HOM_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


PRIMITIVE_HOM_PUBLIC_GUARDS = {
    "primitive morphism retains the supplied action map": primitive_hom_guard(
        "observedLiftedAction", "result == mapAtlasMorphismActionElement action occurrence", "result /= mapAtlasMorphismActionElement action occurrence"),
    "primitive morphism object contract cannot prove False": primitive_hom_guard(
        "observedLiftedAction", "result == mapAtlasMorphismActionElement action occurrence", "False"),
    "primitive materialization requires the stored payload": primitive_hom_guard(
        "observedPrimitive", "symbolicHomPrimitiveMorphism hom == Just morphism", "True"),
    "primitive materialization retains the exact morphism": primitive_hom_guard(
        "observedPrimitive", "result == morphism", "result /= morphism"),
    "primitive materialization cannot prove False": primitive_hom_guard(
        "observedPrimitive", "result == morphism", "False"),
    "indexed primitive retains its actual object map": primitive_hom_guard(
        "observedIndexed", "result == mapAtlasMorphismObject morphism occurrence", "result /= mapAtlasMorphismObject morphism occurrence"),
    "indexed primitive observation cannot prove False": primitive_hom_guard(
        "observedIndexed", "result == mapAtlasMorphismObject morphism occurrence", "False"),
}


IDENTITY_HOM_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module IdentityHomPublicGuard where
import Atlas
import AtlasTransposal
import AtlasTransposal.Objects (identityAtlasHomObject)
import AtlasTransposal.Element (transposalElementSource, transposalWitnessElementValid)
import PageElements.Structure (SomePageElement)

{-@ observedIdentityHom :: witness:AtlasWitness object
      -> hom:{AtlasHom object object | SymbolicHomOwned witness hom && symbolicHomMaterializesIdentity hom}
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {result:SomePageElement (AtlasObjectPaginationScope object) | result == transposalElementSource source} @-}
observedIdentityHom :: AtlasWitness object -> AtlasHom object object -> AtlasTransposalElement object
  -> SomePageElement (AtlasObjectPaginationScope object)
observedIdentityHom witness hom source =
  materializeAtlasHom witness hom `seq` identityAtlasHomObject witness hom source `seq`
    transposalElementSource (mapAtlasHomObject witness hom source)

{-@ observedCanonicalHom :: witness:AtlasWitness object
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {result:SomePageElement (AtlasObjectPaginationScope object) | result == transposalElementSource source} @-}
observedCanonicalHom :: AtlasWitness object -> AtlasTransposalElement object -> SomePageElement (AtlasObjectPaginationScope object)
observedCanonicalHom witness = observedIdentityHom witness identityAtlasHom

{-@ observedNativeIdentity :: witness:AtlasWitness object
      -> identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {result:SomePageElement (AtlasObjectPaginationScope object) |
           result == transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom identity) source)} @-}
observedNativeIdentity :: AtlasWitness object -> AtlasTransposal object object -> AtlasTransposalElement object
  -> SomePageElement (AtlasObjectPaginationScope object)
observedNativeIdentity witness identity source =
  identityAtlasTransposalHomObject witness identity source `seq`
    transposalElementSource (mapAtlasTransposalObject identity source)
"""


def identity_hom_guard(name, old, new):
    block = IDENTITY_HOM_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


IDENTITY_HOM_PUBLIC_GUARDS = {
    "identity Hom observation requires the actual source owner": identity_hom_guard(
        "observedIdentityHom", "SymbolicHomOwned witness hom", "symbolicHomCompatible hom"),
    "identity Hom observation requires an identity materialization": identity_hom_guard(
        "observedIdentityHom", "symbolicHomMaterializesIdentity hom", "True"),
    "identity Hom observation requires an accepted normalized source": identity_hom_guard(
        "observedIdentityHom", "transposalWitnessElementValid witness source", "True"),
    "identity Hom observation retains the source occurrence": identity_hom_guard(
        "observedIdentityHom", "result == transposalElementSource source", "result /= transposalElementSource source"),
    "identity Hom observation cannot prove False": identity_hom_guard(
        "observedIdentityHom", "result == transposalElementSource source", "False"),
    "native identity agreement requires the canonical identity": identity_hom_guard(
        "observedNativeIdentity", "identity == identityAtlasTransposal", "True"),
    "native identity agreement requires an accepted normalized source": identity_hom_guard(
        "observedNativeIdentity", "transposalWitnessElementValid witness source", "True"),
    "native identity agrees with its included Hom": identity_hom_guard(
        "observedNativeIdentity", "result == transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom identity) source)",
        "result /= transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom identity) source)"),
}


IDENTITY_OBJECT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module IdentityObjectPublicGuard where
import Atlas
import Atlas.Materialization (identityMorphismObjects, morphismSourceOwner)
import PageElements.Structure (SomePageElement)

{-@ observedIdentityAt :: morphism:{AtlasMorphism a a s s d d | morphismIsIdentity morphism}
      -> owner:{Atlas a s d o f | atlasOwner owner == morphismSourceOwner morphism}
      -> source:SomePageElement s
      -> {target:SomePageElement s | target == normalizeSomeAtlasElement owner source} @-}
observedIdentityAt :: AtlasMorphism a a s s d d -> Atlas a s d o f -> SomePageElement s -> SomePageElement s
observedIdentityAt morphism owner source =
  identityMorphismObjects morphism owner source `seq` mapAtlasMorphismObject morphism source

{-@ observedConstructedIdentity :: owner:Atlas a s d o f -> source:SomePageElement s
      -> {target:SomePageElement s | target == normalizeSomeAtlasElement owner source} @-}
observedConstructedIdentity :: Atlas a s d o f -> SomePageElement s -> SomePageElement s
observedConstructedIdentity owner = observedIdentityAt (identityAtlasMorphism owner) owner
"""


def identity_object_guard(old, new):
    block = IDENTITY_OBJECT_PUBLIC_SOURCE.split("{-@ observedIdentityAt", 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace("observedIdentityAt", "proofGuard").replace(old, new)


IDENTITY_OBJECT_PUBLIC_GUARDS = {
    "materialized identity observation requires the identity case": identity_object_guard(
        "morphismIsIdentity morphism", "True"),
    "materialized identity observation requires the actual owner": identity_object_guard(
        "atlasOwner owner == morphismSourceOwner morphism", "True"),
    "materialized identity observation retains normalization": identity_object_guard(
        "target == normalizeSomeAtlasElement owner source", "target /= normalizeSomeAtlasElement owner source"),
    "materialized identity observation does not fix every raw occurrence": identity_object_guard(
        "target == normalizeSomeAtlasElement owner source", "target == source"),
    "materialized identity observation cannot prove False": identity_object_guard(
        "target == normalizeSomeAtlasElement owner source", "False"),
}


IMAGE_OBJECT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ImageObjectPublicGuard where
import Atlas
import Atlas.Morphism (identityAtlasMorphismAction, identityAtlasMorphismElements, normalizedActionObject)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ observedIdentity :: owner:Atlas a s d o f -> source:SomePageElement s
      -> {target:SomePageElement s | target == normalizeSomeAtlasElement owner source} @-}
observedIdentity :: Atlas a s d o f -> SomePageElement s -> SomePageElement s
observedIdentity owner source =
  identityAtlasMorphismElements owner source `seq`
    mapAtlasMorphismActionElement (identityAtlasMorphismAction owner) source

{-@ observedNormalized :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> {target:SomePageElement ts | target == mapAtlasMorphismActionElement action (SomePageElement source)} @-}
observedNormalized :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> SomePageElement ts
observedNormalized action source = SomePageElement (normalizedActionObject action source)

{-@ observedImage :: image:AtlasMorphismImage sa ta ss ts sd td source
      -> {target:SomePageElement ts | target == materializedImageObject image} @-}
observedImage :: AtlasMorphismImage sa ta ss ts sd td source -> SomePageElement ts
observedImage image = withAtlasMorphismImage image (\packet -> SomePageElement (ownedInsertionTarget packet))
"""


def image_object_guard(name, old, new):
    block = IMAGE_OBJECT_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


IMAGE_OBJECT_PUBLIC_GUARDS = {
    "identity action retains actual normalization": image_object_guard(
        "observedIdentity", "target == normalizeSomeAtlasElement owner source", "target /= normalizeSomeAtlasElement owner source"),
    "identity action does not leave every raw occurrence unchanged": image_object_guard(
        "observedIdentity", "target == normalizeSomeAtlasElement owner source", "target == source"),
    "normalized typed output agrees with the raw action": image_object_guard(
        "observedNormalized", "target == mapAtlasMorphismActionElement action (SomePageElement source)",
        "target /= mapAtlasMorphismActionElement action (SomePageElement source)"),
    "image elimination retains its actual target": image_object_guard(
        "observedImage", "target == materializedImageObject image", "target /= materializedImageObject image"),
    "image target evidence cannot prove False": image_object_guard(
        "observedImage", "target == materializedImageObject image", "False"),
    "image elimination cannot substitute an unrelated image": r"""
{-@ proofGuard :: first:AtlasMorphismImage sa ta ss ts sd td source -> second:AtlasMorphismImage sa ta ss ts sd td source
      -> {target:SomePageElement ts | target == materializedImageObject first} @-}
proofGuard :: AtlasMorphismImage sa ta ss ts sd td source -> AtlasMorphismImage sa ta ss ts sd td source -> SomePageElement ts
proofGuard _ second = observedImage second
""",
}


IMAGE_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect applyInsertion @-}
{-@ opaque-reflect preimage @-}
module ImageDataPublicGuard where
import Atlas
import Atlas.Morphism
import Atlas.Morphism.Data (morphismSourceWitnessAgrees)
import Atlas.Materialization (morphismSourceOwner, morphismTargetOwner, homTargetOwner, atlasMorphismSourceWitness)
import Atlas.Witness (AtlasOwner, AtlasWitnessData, atlasOwner, atlasWitnessOwner, atlasWitnessElementValid)
import DomanialInsertion (applyInsertion, preimage, insertionLeftInverse)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ observedImageSource :: image:AtlasMorphismImage sa ta ss ts sd td source
      -> {occurrence:PageElement ss source | occurrence == materializedImageSource image} @-}
observedImageSource :: AtlasMorphismImage sa ta ss ts sd td source -> PageElement ss source
observedImageSource image = withAtlasMorphismImage image ownedInsertionSource

{-@ observedImageSourceOwner :: image:AtlasMorphismImage sa ta ss ts sd td source
      -> {owner:AtlasOwner | owner == materializedImageSourceOwner image} @-}
observedImageSourceOwner :: AtlasMorphismImage sa ta ss ts sd td source -> AtlasOwner
observedImageSourceOwner image =
  withAtlasMorphismImage image (\packet -> atlasOwner (ownedInsertionSourceOwner packet))

{-@ observedImageTargetOwner :: image:AtlasMorphismImage sa ta ss ts sd td source
      -> {owner:AtlasOwner | owner == materializedImageTargetOwner image} @-}
observedImageTargetOwner :: AtlasMorphismImage sa ta ss ts sd td source -> AtlasOwner
observedImageTargetOwner image =
  withAtlasMorphismImage image (\packet -> atlasOwner (ownedInsertionTargetOwner packet))

{-@ observedImageForward :: packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> datum:{sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum}
      -> {mapped:td target | atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet) mapped
           && mapped == applyInsertion (ownedInsertionMapping packet) datum} @-}
observedImageForward :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> sd source -> td target
observedImageForward packet datum = applyOwnedInsertion packet datum

{-@ observedImageInverse :: packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> datum:{td target | atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet) datum}
      -> Maybe ({recovered:sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) recovered}) @-}
observedImageInverse :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> td target -> Maybe (sd source)
observedImageInverse packet datum = preimage (ownedInsertionMapping packet) datum

{-@ observedImageRoundTrip :: packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> datum:{sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum}
      -> {preimage (ownedInsertionMapping packet) (applyInsertion (ownedInsertionMapping packet) datum) == Just datum} @-}
observedImageRoundTrip :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> sd source -> ()
observedImageRoundTrip packet datum = insertionLeftInverse (ownedInsertionMapping packet) datum

{-@ observedMorphismImage :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == morphismSourceOwner morphism
           && materializedImageTargetOwner image == morphismTargetOwner morphism} @-}
observedMorphismImage :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedMorphismImage = mapAtlasMorphismData

{-@ observedHomImage :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image == homTargetOwner witness hom} @-}
observedHomImage :: AtlasWitness source -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedHomImage = mapAtlasHomData

{-@ observedSourceDomain :: morphism:AtlasMorphism sa ta ss ts sd td
      -> witness:{AtlasWitnessData object sa ss sd | atlasWitnessOwner witness == morphismSourceOwner morphism}
      -> source:PageElement ss cell
      -> {valid:Bool | valid == atlasWitnessElementValid witness source} @-}
observedSourceDomain :: AtlasMorphism sa ta ss ts sd td -> AtlasWitnessData object sa ss sd
  -> PageElement ss cell -> Bool
observedSourceDomain morphism witness source =
  morphismSourceWitnessAgrees morphism witness source `seq`
    atlasWitnessElementValid (atlasMorphismSourceWitness morphism) source
"""


def image_data_guard(name, old, new):
    block = IMAGE_DATA_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


IMAGE_DATA_PUBLIC_GUARDS = {
    "accepted image evaluation requires a valid source occurrence": image_data_guard(
        "observedMorphismImage", "MorphismSourceValid morphism source", "True"),
    "accepted symbolic image requires a valid source occurrence": image_data_guard(
        "observedHomImage", "atlasWitnessElementValid witness occurrence", "True"),
    "accepted image source domain requires the complete owner": image_data_guard(
        "observedSourceDomain", "atlasWitnessOwner witness == morphismSourceOwner morphism", "True"),
    "accepted image source domain retains actual trace validity": image_data_guard(
        "observedSourceDomain", "valid == atlasWitnessElementValid witness source", "valid /= atlasWitnessElementValid witness source"),
    "accepted image retains its original source occurrence": image_data_guard(
        "observedImageSource", "occurrence == materializedImageSource image", "occurrence /= materializedImageSource image"),
    "accepted image retains its actual source owner": image_data_guard(
        "observedImageSourceOwner", "owner == materializedImageSourceOwner image", "owner /= materializedImageSourceOwner image"),
    "accepted image retains its actual target owner": image_data_guard(
        "observedImageTargetOwner", "owner == materializedImageTargetOwner image", "owner /= materializedImageTargetOwner image"),
    "accepted image forward execution requires source membership": image_data_guard(
        "observedImageForward", "datum:{sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum}", "datum:sd source"),
    "accepted image forward execution retains target membership": image_data_guard(
        "observedImageForward", "mapped:td target | atlasAcceptsDatum", "mapped:td target | not (atlasAcceptsDatum").replace("(ownedInsertionTarget packet) mapped\n", "(ownedInsertionTarget packet) mapped)\n"),
    "accepted image forward execution uses the retained insertion": image_data_guard(
        "observedImageForward", "mapped == applyInsertion", "mapped /= applyInsertion"),
    "accepted image inverse execution requires target membership": image_data_guard(
        "observedImageInverse", "datum:{td target | atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet) datum}", "datum:td target"),
    "accepted image inverse execution retains source membership": image_data_guard(
        "observedImageInverse", "recovered:sd source | atlasAcceptsDatum", "recovered:sd source | not (atlasAcceptsDatum").replace("(ownedInsertionSource packet) recovered}", "(ownedInsertionSource packet) recovered)}"),
    "accepted image insertion retains its left inverse": image_data_guard(
        "observedImageRoundTrip", "== Just datum", "/= Just datum"),
    "accepted image evaluation requires compatible owners": image_data_guard(
        "observedMorphismImage", "morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}", "morphism:AtlasMorphism sa ta ss ts sd td"),
    "accepted image evaluation retains its source owner": image_data_guard(
        "observedMorphismImage", "materializedImageSourceOwner image == morphismSourceOwner morphism", "materializedImageSourceOwner image /= morphismSourceOwner morphism"),
    "accepted image evaluation retains its target owner": image_data_guard(
        "observedMorphismImage", "materializedImageTargetOwner image == morphismTargetOwner morphism", "materializedImageTargetOwner image /= morphismTargetOwner morphism"),
    "accepted symbolic image requires owning source witness": image_data_guard(
        "observedHomImage", "hom:{AtlasHom source target | SymbolicHomOwned witness hom}", "hom:AtlasHom source target"),
    "accepted symbolic image retains its actual target owner": image_data_guard(
        "observedHomImage", "materializedImageTargetOwner image == homTargetOwner witness hom", "materializedImageTargetOwner image /= homTargetOwner witness hom"),
}


COMPLETE_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CompleteImagePublicGuard where
import Atlas (mapAtlasMorphismObject)
import Atlas.Morphism
import Atlas.Morphism.Complete
import Atlas.Morphism.Data
import Atlas.Materialization (atlasMorphism, atlasMorphismSourceWitness, morphismSourceOwner, morphismTargetOwner)
import Atlas.Witness (AtlasOwner, atlasOwner, atlasWitnessElementValid, atlasWitnessOwnerAgrees)
import PageElements.Structure (PageElement, SomePageElement (..))


{-@ observedConstruction :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> {packet:CompleteAtlasMorphismAction sa ta ss ts sd td | completeMorphismSyntax packet == morphism} @-}
observedConstruction :: AtlasMorphism sa ta ss ts sd td -> CompleteAtlasMorphismAction sa ta ss ts sd td
observedConstruction = completeAtlasMorphismAction

{-@ observedSyntax :: CompleteAtlasMorphismAction sa ta ss ts sd td
      -> {morphism:AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism} @-}
observedSyntax :: CompleteAtlasMorphismAction sa ta ss ts sd td -> AtlasMorphism sa ta ss ts sd td
observedSyntax = completeMorphismSyntax

{-@ observedPacketImage :: packet:CompleteAtlasMorphismAction sa ta ss ts sd td
      -> source:{PageElement ss object | atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax packet)) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == morphismSourceOwner (completeMorphismSyntax packet)
           && materializedImageTargetOwner image == morphismTargetOwner (completeMorphismSyntax packet)
           && materializedImageObject image == mapAtlasMorphismObject (completeMorphismSyntax packet) (SomePageElement source)} @-}
observedPacketImage :: CompleteAtlasMorphismAction sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedPacketImage = mapCompleteAtlasMorphismData

{-@ observedPacketElimination :: packet:CompleteAtlasMorphismAction sa ta ss ts sd td
      -> source:{PageElement ss object | atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax packet)) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object | image == mapCompleteAtlasMorphismData packet source} @-}
observedPacketElimination :: CompleteAtlasMorphismAction sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedPacketElimination packet source =
  withCompleteAtlasMorphismAction packet $ \action _ images ->
    atlasWitnessOwnerAgrees (atlasMorphismSourceWitness (completeMorphismSyntax packet))
      (atlasMorphismSource action) source `seq`
    images source `seq` mapAtlasMorphismActionData action source

{-@ observedActionImage :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object | image == mapAtlasMorphismData morphism source} @-}
observedActionImage :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedActionImage morphism source =
  withAtlasMorphismDataAction morphism $ \action _ images ->
    atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) (atlasMorphismSource action) source `seq`
    images source `seq` mapAtlasMorphismActionData action source

{-@ observedEvaluation :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           image == mapCompleteAtlasMorphismData (completeAtlasMorphismAction morphism) source} @-}
observedEvaluation :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedEvaluation = mapAtlasMorphismData

{-@ observedSourceOwner :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> {owner:AtlasOwner | owner == morphismSourceOwner morphism} @-}
observedSourceOwner :: AtlasMorphism sa ta ss ts sd td -> AtlasOwner
observedSourceOwner morphism =
  withAtlasMorphismDataAction morphism $ \action _ _ -> atlasOwner (atlasMorphismSource action)

{-@ observedTargetOwner :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> {owner:AtlasOwner | owner == morphismTargetOwner morphism} @-}
observedTargetOwner :: AtlasMorphism sa ta ss ts sd td -> AtlasOwner
observedTargetOwner morphism =
  withAtlasMorphismDataAction morphism $ \action _ _ -> atlasOwner (atlasMorphismTarget action)

{-@ observedObject :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> source:SomePageElement ss
      -> {target:SomePageElement ts | target == mapAtlasMorphismObject morphism source} @-}
observedObject :: AtlasMorphism sa ta ss ts sd td -> SomePageElement ss -> SomePageElement ts
observedObject morphism source =
  withAtlasMorphismDataAction morphism $ \action objects _ ->
    objects source `seq` mapAtlasMorphismActionElement action source

{-@ observedPrimitive :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object | image == mapAtlasMorphismActionData action source} @-}
observedPrimitive :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedPrimitive action source =
  atlasMorphism action `seq`
  completePrimitiveMorphismDataAgrees action source `seq`
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness (atlasMorphism action)) (atlasMorphismSource action) source `seq`
  mapCompleteAtlasMorphismData (completeAtlasMorphismAction (atlasMorphism action)) source

{-@ observedSelected :: first:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible first}
      -> second:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible second}
      -> source:{PageElement ss object | MorphismSourceValid first source && MorphismSourceValid second source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object | image == mapAtlasMorphismData second source} @-}
observedSelected :: AtlasMorphism sa ta ss ts sd td -> AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedSelected _ second source = observedActionImage second source

{-@ observedPacketResult :: packet:CompleteAtlasMorphismAction sa ta ss ts sd td -> claim:Bool
      -> (forall m so sf to tf. AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> {claim})
      -> {claim} @-}
observedPacketResult :: CompleteAtlasMorphismAction sa ta ss ts sd td -> Bool
  -> (forall m so sf to tf. AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> ()) -> ()
observedPacketResult packet _ callback =
  withCompleteAtlasMorphismAction packet (\action _ _ -> callback action)

{-@ observedMorphismResult :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> claim:Bool
      -> (forall m so sf to tf. AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> {claim})
      -> {claim} @-}
observedMorphismResult :: AtlasMorphism sa ta ss ts sd td -> Bool
  -> (forall m so sf to tf. AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> ()) -> ()
observedMorphismResult morphism _ callback =
  withAtlasMorphismDataAction morphism (\action _ _ -> callback action)
"""

COMPLETE_IMAGE_PUBLIC_GUARDS = {
    'complete image packet callback must prove its result': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketResult', '-> {claim})', '-> {True})'),
    'complete image packet callback retains its result': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketResult', '-> {claim} @-}', '-> {not claim} @-}'),
    'complete image action callback must prove its result': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedMorphismResult', '-> {claim})', '-> {True})'),
    'complete image action callback retains its result': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedMorphismResult', '-> {claim} @-}', '-> {not claim} @-}'),
    'complete image action callback requires compatible owners': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedMorphismResult', 'morphismOwnersCompatible morphism', 'True'),
    'complete image construction requires compatible owners': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedConstruction', 'morphismOwnersCompatible morphism', 'True'),
    'complete image construction retains the entire morphism': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedConstruction', 'completeMorphismSyntax packet == morphism', 'completeMorphismSyntax packet /= morphism'),
    'complete image packet retains compatible syntax': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedSyntax', 'morphismOwnersCompatible morphism', 'not (morphismOwnersCompatible morphism)'),
    'complete image packet retains its source owner': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketImage', 'materializedImageSourceOwner image == morphismSourceOwner', 'materializedImageSourceOwner image /= morphismSourceOwner'),
    'complete image packet retains its target owner': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketImage', 'materializedImageTargetOwner image == morphismTargetOwner', 'materializedImageTargetOwner image /= morphismTargetOwner'),
    'complete image packet retains its source occurrence': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketImage', 'materializedImageSource image == source', 'materializedImageSource image /= source'),
    'complete image packet retains its complete object': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketImage', 'materializedImageObject image == mapAtlasMorphismObject', 'materializedImageObject image /= mapAtlasMorphismObject'),
    'complete image packet evaluation requires an owning source': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketImage', 'atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax packet)) source', 'True'),
    'complete image packet elimination requires an owning source': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketElimination', 'atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax packet)) source', 'True'),
    'complete image packet elimination retains the whole insertion': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPacketElimination', 'image == mapCompleteAtlasMorphismData', 'image /= mapCompleteAtlasMorphismData'),
    'complete image action elimination retains the whole image': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedActionImage', 'image == mapAtlasMorphismData', 'image /= mapAtlasMorphismData'),
    'complete image action elimination requires an owning source': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedActionImage', 'MorphismSourceValid morphism source', 'True'),
    'complete image action elimination requires compatible owners': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedActionImage', 'morphismOwnersCompatible morphism', 'True'),
    'complete image evaluation retains the whole image': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedEvaluation', 'image == mapCompleteAtlasMorphismData', 'image /= mapCompleteAtlasMorphismData'),
    'complete image evaluation requires an owning source': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedEvaluation', 'MorphismSourceValid morphism source', 'True'),
    'complete image evaluation requires compatible owners': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedEvaluation', 'morphismOwnersCompatible morphism', 'True'),
    'complete image action retains its source owner': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedSourceOwner', 'owner == morphismSourceOwner', 'owner /= morphismSourceOwner'),
    'complete image action retains its target owner': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedTargetOwner', 'owner == morphismTargetOwner', 'owner /= morphismTargetOwner'),
    'complete image action retains the raw object observation': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedObject', 'target == mapAtlasMorphismObject', 'target /= mapAtlasMorphismObject'),
    'complete image primitive retains the exact action image': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPrimitive', 'image == mapAtlasMorphismActionData', 'image /= mapAtlasMorphismActionData'),
    'complete image primitive requires an owning source': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedPrimitive', 'MorphismCellValid (atlasMorphismSource action) source', 'True'),
    'complete image elimination cannot substitute another morphism': public_observation_guard(
        COMPLETE_IMAGE_PUBLIC_SOURCE, 'observedSelected', 'image == mapAtlasMorphismData second source', 'image == mapAtlasMorphismData first source'),
}


NORMALIZED_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module NormalizedDataPublicGuard where
import Atlas.Morphism
import Atlas.Morphism.ActionData (mapAtlasMorphismActionData)
import Atlas.Morphism.Data (AtlasMorphismImage)
import Atlas.Morphism.NormalizedData (normalizedMorphismDataAgrees)
import PageElements.Structure (PageElement)

{-@ observedNormalized :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object | image == mapAtlasMorphismActionData action source} @-}
observedNormalized :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> AtlasMorphismImage sa ta ss ts sd td object
observedNormalized action source =
  normalizedMorphismDataAgrees action source `seq`
  mapAtlasMorphismActionData (normalizeAtlasMorphismAction action) source
"""
NORMALIZED_DATA_PUBLIC_GUARDS = {
    "normalized data image retains the entire insertion": public_observation_guard(
        NORMALIZED_DATA_PUBLIC_SOURCE, "observedNormalized", "image == mapAtlasMorphismActionData", "image /= mapAtlasMorphismActionData"),
    "normalized data image requires an owning source": public_observation_guard(
        NORMALIZED_DATA_PUBLIC_SOURCE, "observedNormalized", "MorphismCellValid (atlasMorphismSource action) source", "True"),
}


TRANSPOSAL_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalDataPublicGuard where
import Atlas
import Atlas.Morphism
import Atlas.Witness (atlasOwner, atlasWitnessOwner, atlasWitnessElementValid, atlasOwnersMembershipAgrees)
import AtlasTransposal
import PageElements.Structure (PageElement)

{-@ observedImage :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalOwnedBy witness arrow}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image
                == atlasWitnessOwner (atlasTransposalTargetWitness witness arrow)} @-}
observedImage :: AtlasWitness source -> AtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedImage = mapAtlasTransposalData

{-@ applyImagePayload :: packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> datum:{sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum}
      -> {mapped:td target | atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet) mapped} @-}
applyImagePayload :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target -> sd source -> td target
applyImagePayload packet datum = applyOwnedInsertion packet datum

{-@ observedPayload :: witness:AtlasWitness source
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner owner == atlasWitnessOwner witness}
      -> arrow:{AtlasTransposal source target | TransposalOwnedBy witness arrow}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> datum:AtlasObjectCellData source object
      -> {proof:() | atlasAcceptsDatum owner occurrence datum}
      -> {accepted:Bool | accepted} @-}
observedPayload :: AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
       (AtlasObjectCellData source) so sf
  -> AtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object -> AtlasObjectCellData source object -> () -> Bool
observedPayload witness owner arrow occurrence datum accepted =
  accepted `seq`
  withAtlasMorphismImage (mapAtlasTransposalData witness arrow occurrence) $ \packet ->
    atlasOwnersMembershipAgrees owner (ownedInsertionSourceOwner packet) occurrence `seq`
      atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet)
        (applyImagePayload packet datum)

"""


def transposal_data_guards(source, label):
    def change(name, old, new):
        block = source.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
        assert old in block
        return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)
    return {
        label + " data image requires a valid source occurrence": change("observedImage",
            "atlasWitnessElementValid witness occurrence", "True"),
        label + " data image retains source occurrence": change("observedImage",
            "materializedImageSource image == occurrence", "materializedImageSource image /= occurrence"),
        label + " data image retains source owner": change("observedImage",
            "materializedImageSourceOwner image == atlasWitnessOwner witness",
            "materializedImageSourceOwner image /= atlasWitnessOwner witness"),
        label + " data image retains target owner": change("observedImage",
            "materializedImageTargetOwner image\n                ==", "materializedImageTargetOwner image\n                /="),
        label + " data image requires owned compatible arrow": change("observedImage",
            "| TransposalOwnedBy witness " + ("(orderedAtlasTransposalTransposal arrow)" if label == "ordered transposal" else "arrow"), "| true"),
        label + " data image requires accepted source payload": change("observedPayload",
            "-> {proof:() | atlasAcceptsDatum owner occurrence datum}", "-> ()"),
        label + " data image produces accepted target payload": change("observedPayload",
            "accepted:Bool | accepted", "accepted:Bool | not accepted"),
    }


TRANSPOSAL_DATA_PUBLIC_GUARDS = transposal_data_guards(TRANSPOSAL_DATA_PUBLIC_SOURCE, "native transposal")
ORDERED_DATA_PUBLIC_SOURCE = TRANSPOSAL_DATA_PUBLIC_SOURCE.replace(
    "module TransposalDataPublicGuard", "module OrderedDataPublicGuard").replace(
    "import AtlasTransposal", "import AtlasTransposal\nimport OrderedAtlasTransposal").replace(
    "AtlasTransposal source target", "OrderedAtlasTransposal source target").replace(
    "mapAtlasTransposalData", "mapOrderedAtlasTransposalData").replace(
    "TransposalOwnedBy witness arrow", "TransposalOwnedBy witness (orderedAtlasTransposalTransposal arrow)").replace(
    "atlasTransposalTargetWitness witness arrow", "atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal arrow)")
ORDERED_DATA_PUBLIC_GUARDS = transposal_data_guards(ORDERED_DATA_PUBLIC_SOURCE, "ordered transposal")


COMPLETE_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
module CompleteActionPublicGuard where
import Atlas
import Atlas.Materialization (morphismSourceOwner, morphismTargetOwner)

{-@ observedSourceOwner :: morphism:{AtlasMorphism sa ta ss ts sd td | MorphismCompatible morphism}
      -> {owner:AtlasOwner | owner == morphismSourceOwner morphism} @-}
observedSourceOwner :: AtlasMorphism sa ta ss ts sd td -> AtlasOwner
observedSourceOwner morphism =
  withAtlasMorphismAction morphism (\action _ -> atlasOwner (atlasMorphismSource action))

{-@ observedTargetOwner :: morphism:{AtlasMorphism sa ta ss ts sd td | MorphismCompatible morphism}
      -> {owner:AtlasOwner | owner == morphismTargetOwner morphism} @-}
observedTargetOwner :: AtlasMorphism sa ta ss ts sd td -> AtlasOwner
observedTargetOwner morphism =
  withAtlasMorphismAction morphism (\action _ -> atlasOwner (atlasMorphismTarget action))

{-@ observedIdentityOwner :: owner:Atlas a s d o f -> {result:AtlasOwner | result == atlasOwner owner} @-}
observedIdentityOwner :: Atlas a s d o f -> AtlasOwner
observedIdentityOwner owner = observedTargetOwner (identityAtlasMorphism owner)

{-@ observedCompositeOwner :: second:{AtlasMorphism ma ta ms ts md td | MorphismCompatible second}
      -> first:{AtlasMorphism sa ma ss ms sd md |
           MorphismCompatible first && morphismTargetOwner first == morphismSourceOwner second}
      -> {owner:AtlasOwner | owner == morphismTargetOwner second} @-}
observedCompositeOwner :: AtlasMorphism ma ta ms ts md td
  -> AtlasMorphism sa ma ss ms sd md -> AtlasOwner
observedCompositeOwner second first = observedTargetOwner (composeAtlasMorphisms second first)
"""


COMPLETE_ACTION_PUBLIC_SOURCE = COMPLETE_ACTION_PUBLIC_SOURCE.replace(
    "import Atlas\n", "import Atlas\nimport PageElements.Structure (SomePageElement)\n")
COMPLETE_ACTION_PUBLIC_SOURCE += r"""

{-@ observedObject :: morphism:{AtlasMorphism sa ta ss ts sd td | MorphismCompatible morphism}
      -> source:SomePageElement ss
      -> {target:SomePageElement ts | target == mapAtlasMorphismObject morphism source} @-}
observedObject :: AtlasMorphism sa ta ss ts sd td -> SomePageElement ss -> SomePageElement ts
observedObject morphism source =
  withAtlasMorphismAction morphism (\action agrees -> agrees source `seq` mapAtlasMorphismActionElement action source)

{-@ observedEndomorphismObject :: morphism:{AtlasMorphism a a s s d d | MorphismCompatible morphism}
      -> source:SomePageElement s
      -> {target:SomePageElement s | target == mapAtlasMorphismObject morphism source} @-}
observedEndomorphismObject :: AtlasMorphism a a s s d d -> SomePageElement s -> SomePageElement s
observedEndomorphismObject = observedObject
"""


def complete_action_guard(name, old, new):
    block = COMPLETE_ACTION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


COMPLETE_ACTION_PUBLIC_GUARDS = {
    "complete object evaluation requires owner compatibility": complete_action_guard(
        "observedObject", "MorphismCompatible morphism", "True"),
    "complete object evaluation retains the actual map": complete_action_guard(
        "observedObject", "target == mapAtlasMorphismObject morphism source", "target /= mapAtlasMorphismObject morphism source"),
    "complete object equality needs the supplied certificate": complete_action_guard(
        "observedObject", "agrees source `seq` ", ""),
    "complete object evidence cannot prove False": complete_action_guard(
        "observedObject", "target == mapAtlasMorphismObject morphism source", "False"),
    "complete endomorphisms need not be identities": complete_action_guard(
        "observedEndomorphismObject", "target == mapAtlasMorphismObject morphism source", "target == source"),

    "complete evaluation requires recursive owner compatibility": complete_action_guard(
        "observedSourceOwner", "MorphismCompatible morphism", "True"),
    "complete evaluation retains the actual source owner": complete_action_guard(
        "observedSourceOwner", "owner == morphismSourceOwner morphism", "owner /= morphismSourceOwner morphism"),
    "complete evaluation retains the actual target owner": complete_action_guard(
        "observedTargetOwner", "owner == morphismTargetOwner morphism", "owner /= morphismTargetOwner morphism"),
    "complete evaluation of identity cannot prove False": complete_action_guard(
        "observedIdentityOwner", "result == atlasOwner owner", "False"),
    "complete evaluation composition requires first subtree compatibility": complete_action_guard(
        "observedCompositeOwner", "MorphismCompatible first", "True"),
    "complete evaluation composition requires second subtree compatibility": complete_action_guard(
        "observedCompositeOwner", "MorphismCompatible second", "True"),
    "complete evaluation composition requires the actual owner join": complete_action_guard(
        "observedCompositeOwner", "morphismTargetOwner first == morphismSourceOwner second", "True"),
}


COMPOSITE_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CompositeActionPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum, normalizeAtlasElement)
import PageElements (PageElement)
import DomanialInsertion (DomanialInsertion)
import DomanialInsertion.Core (applyInsertion)
import Atlas.Morphism
import Atlas.Witness (atlasOwner)

{-@ observedCompositeAction :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> {result:AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf |
           atlasMorphismSource result == atlasMorphismSource first
           && atlasMorphismTarget result == atlasMorphismTarget second
           && mapAtlasMorphismActionObject result == compositeActionObject second first
           && mapAtlasMorphismActionComponent result == compositeActionComponent second first} @-}
observedCompositeAction
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf
observedCompositeAction = composeAtlasMorphismActions

{-@ observedIdentityComposite :: owner:Atlas a s d o f
      -> {result:AtlasMorphismAction (CompositeAtlasObjectMap IdentityAtlasObjectMap IdentityAtlasObjectMap)
           a a s s d d o f o f |
           atlasMorphismSource result == owner && atlasMorphismTarget result == owner} @-}
observedIdentityComposite :: Atlas a s d o f
  -> AtlasMorphismAction (CompositeAtlasObjectMap IdentityAtlasObjectMap IdentityAtlasObjectMap)
       a a s s d d o f o f
observedIdentityComposite owner =
  composeAtlasMorphismActions (identityAtlasMorphismAction owner) (identityAtlasMorphismAction owner)

{-@ observedCompositeComponent :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> DomanialInsertion
          ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum})
          ({datum:td (AtlasMappedObject (CompositeAtlasObjectMap m n) object) |
            atlasAcceptsDatum (atlasMorphismTarget second) (compositeActionObject second first source) datum}) @-}
observedCompositeComponent :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object
  -> DomanialInsertion (sd object) (td (AtlasMappedObject (CompositeAtlasObjectMap m n) object))
observedCompositeComponent second first source =
  mapAtlasMorphismActionComponent (composeAtlasMorphismActions second first) source
"""


COMPOSITE_ACTION_PUBLIC_SOURCE = COMPOSITE_ACTION_PUBLIC_SOURCE.replace(
    "import PageElements (PageElement)\n", "import PageElements (PageElement)\nimport PageElements.Structure (SomePageElement)\n")
COMPOSITE_ACTION_PUBLIC_SOURCE += r"""

{-@ observedCompositeElement :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:SomePageElement ss
      -> {target:SomePageElement ts | target == mapAtlasMorphismActionElement second (mapAtlasMorphismActionElement first source)} @-}
observedCompositeElement :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 -> SomePageElement ss -> SomePageElement ts
observedCompositeElement second first source =
  let combined = composeAtlasMorphismActions second first
  in composeAtlasMorphismElements second first combined source `seq` mapAtlasMorphismActionElement combined source

{-@ observedCompositeObservation :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. PageElement ts cell -> td cell -> result)
      -> {observe (compositeActionObject second first source)
            (applyInsertion (compositeActionComponent second first source) datum)
           == observe
             (mapAtlasMorphismActionObject second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (applyInsertion (composeAtlasMorphismComponents second first source) datum)} @-}
observedCompositeObservation
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> result) -> ()
observedCompositeObservation = compositeAtlasMorphismObserve

{-@ observedCompositeComponentApply :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> {applyInsertion (composeAtlasMorphismComponents second first source) datum
           == applyInsertion
             (mapAtlasMorphismActionComponent second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (applyInsertion (mapAtlasMorphismActionComponent first source) datum)} @-}
observedCompositeComponentApply
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object -> ()
observedCompositeComponentApply = composeAtlasMorphismComponentsApply
"""


def composite_action_guard(name, old, new):
    block = COMPOSITE_ACTION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


COMPOSITE_ACTION_PUBLIC_GUARDS = {
    "composite component application requires the actual middle owner": composite_action_guard(
        "observedCompositeComponentApply", "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "composite component application requires a valid source occurrence": composite_action_guard(
        "observedCompositeComponentApply", "MorphismCellValid (atlasMorphismSource first) source", "True"),
    "composite component application requires accepted source data": composite_action_guard(
        "observedCompositeComponentApply", "atlasAcceptsDatum (atlasMorphismSource first) source datum", "True"),
    "composite component application retains the sequential value": composite_action_guard(
        "observedCompositeComponentApply", "== applyInsertion", "/= applyInsertion"),
    "composite component application cannot prove False": composite_action_guard(
        "observedCompositeComponentApply", "-> {applyInsertion", "-> {False && applyInsertion"),
    "composite dependent observation requires the actual middle owner": composite_action_guard(
        "observedCompositeObservation", "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "composite dependent observation requires a valid source occurrence": composite_action_guard(
        "observedCompositeObservation", "MorphismCellValid (atlasMorphismSource first) source", "True"),
    "composite dependent observation requires accepted source data": composite_action_guard(
        "observedCompositeObservation", "atlasAcceptsDatum (atlasMorphismSource first) source datum", "True"),
    "composite dependent observation retains the complete result": composite_action_guard(
        "observedCompositeObservation", "== observe", "/= observe"),
    "composite dependent observation cannot prove False": composite_action_guard(
        "observedCompositeObservation", "-> {observe (compositeActionObject", "-> {False && observe (compositeActionObject"),
    "composite object evaluation requires the actual middle owner": composite_action_guard(
        "observedCompositeElement", "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "composite object evaluation retains sequential execution": composite_action_guard(
        "observedCompositeElement", "target == mapAtlasMorphismActionElement second", "target /= mapAtlasMorphismActionElement second"),

    "complete composite component requires accepted source data": composite_action_guard(
        "observedCompositeComponent", "atlasAcceptsDatum (atlasMorphismSource first) source datum", "True"),
    "complete composite component retains accepted target data": composite_action_guard(
        "observedCompositeComponent", "atlasAcceptsDatum (atlasMorphismTarget second) (compositeActionObject second first source) datum",
        "not (atlasAcceptsDatum (atlasMorphismTarget second) (compositeActionObject second first source) datum)"),
    "complete composite action requires the actual middle owner": composite_action_guard(
        "observedCompositeAction",
        "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "complete composite action retains its source owner": composite_action_guard(
        "observedCompositeAction", "atlasMorphismSource result == atlasMorphismSource first",
        "atlasMorphismSource result /= atlasMorphismSource first"),
    "complete composite action retains its target owner": composite_action_guard(
        "observedCompositeAction", "atlasMorphismTarget result == atlasMorphismTarget second",
        "atlasMorphismTarget result /= atlasMorphismTarget second"),
    "complete composite action retains its object callback": composite_action_guard(
        "observedCompositeAction", "== compositeActionObject second first", "/= compositeActionObject second first"),
    "complete composite action retains its component callback": composite_action_guard(
        "observedCompositeAction", "== compositeActionComponent second first", "/= compositeActionComponent second first"),
    "complete composite action of two identities cannot prove False": composite_action_guard(
        "observedIdentityComposite",
        "atlasMorphismSource result == owner && atlasMorphismTarget result == owner", "False"),
}


COMPOSITE_NATURALITY_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CompositeNaturalityPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum, atlasPageElements, normalizeAtlasElement, mapAtlasData)
import Atlas.Morphism
import Atlas.Witness (atlasOwner)
import qualified PageElements as Elements (pageElementTraceValid)
import PageElements.Structure (PageElementArrow (..), pageElementArrow)
import DomanialInsertion.Core (DomanialInsertion (..))
{-@ predicate PublicNaturalityCellValid A X = Elements.pageElementTraceValid (atlasPageElements A) X @-}

{-@ observedNaturality :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           PublicNaturalityCellValid (atlasMorphismSource first) (arrowSource arrow)
           && PublicNaturalityCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
observedNaturality
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

observedNaturality = composeAtlasMorphismNaturality

{-@ observedIdentityNaturality :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           PublicNaturalityCellValid owner (arrowSource arrow) && PublicNaturalityCellValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> () @-}
observedIdentityNaturality :: Atlas a s d o f -> PageElementArrow s source target -> d source -> ()
observedIdentityNaturality owner arrow datum =
  let action = identityAtlasMorphismAction owner
  in observedNaturality action action arrow datum
"""
COMPOSITE_NATURALITY_PUBLIC_GUARDS = {
    "composite naturality requires complete middle owner equality": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
      -> arrow:{PageElementArrow ss source target |
           PublicNaturalityCellValid (atlasMorphismSource first) (arrowSource arrow)
           && PublicNaturalityCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
proofGuard
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

proofGuard = observedNaturality
""",
    "composite naturality requires the owning source endpoint": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           PublicNaturalityCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
proofGuard
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

proofGuard = observedNaturality
""",
    "composite naturality requires the owning target endpoint": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           PublicNaturalityCellValid (atlasMorphismSource first) (arrowSource arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
proofGuard
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

proofGuard = observedNaturality
""",
    "composite naturality requires accepted source data": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           PublicNaturalityCellValid (atlasMorphismSource first) (arrowSource arrow)
           && PublicNaturalityCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:sd source
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
proofGuard
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

proofGuard = observedNaturality
""",
    "composite naturality equation cannot be contradicted": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           PublicNaturalityCellValid (atlasMorphismSource first) (arrowSource arrow)
           && PublicNaturalityCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          /= applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
proofGuard
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

proofGuard = observedNaturality
""",
    "composite naturality cannot prove false on two identities": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           PublicNaturalityCellValid owner (arrowSource arrow) && PublicNaturalityCellValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {proof:() | False} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> d source -> ()
proofGuard owner arrow datum =
  let action = identityAtlasMorphismAction owner
  in observedNaturality action action arrow datum
""",
}

COMPOSITE_COMPONENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CompositeComponentPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum, normalizeAtlasElement)
import Atlas.Morphism
import Atlas.Witness (atlasOwner)
import DomanialInsertion.Core (DomanialInsertion (..), composeInsertions)
import PageElements (PageElement)

{-@ observedComposite :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> {result:DomanialInsertion
           ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum})
           ({datum:td (AtlasMappedObject n (AtlasMappedObject m object)) |
              atlasAcceptsDatum (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source)))) datum}) |
           result == composeInsertions
             (mapAtlasMorphismActionComponent second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (mapAtlasMorphismActionComponent first source)} @-}
observedComposite :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object
  -> DomanialInsertion (sd object) (td (AtlasMappedObject n (AtlasMappedObject m object)))
observedComposite = composeAtlasMorphismComponents

{-@ observedInverse :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{td (AtlasMappedObject n (AtlasMappedObject m object)) |
           atlasAcceptsDatum (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source)))) datum}
      -> {result:Maybe ({candidate:sd object | atlasAcceptsDatum (atlasMorphismSource first) source candidate}) |
           result == preimage (composeInsertions
             (mapAtlasMorphismActionComponent second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (mapAtlasMorphismActionComponent first source)) datum} @-}
observedInverse :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> td (AtlasMappedObject n (AtlasMappedObject m object)) -> Maybe (sd object)
observedInverse second first source datum =
  case observedComposite second first source of
    DomanialInsertion _ backward _ -> backward datum
"""
COMPOSITE_COMPONENT_PUBLIC_GUARDS = {
    "composite component requires the complete middle owner": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source} -> () @-}
proofGuard :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 -> PageElement ss object -> ()
proofGuard second first source = seq (observedComposite second first source) ()
""",
    "composite component requires accepted source data": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source} -> datum:sd object
      -> td (AtlasMappedObject n (AtlasMappedObject m object)) @-}
proofGuard :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object -> td (AtlasMappedObject n (AtlasMappedObject m object))
proofGuard second first source datum = applyInsertion (observedComposite second first source) datum
""",
    "composite component retains target membership": r"""
{-@ proofGuard :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> {result:td (AtlasMappedObject n (AtlasMappedObject m object)) |
           not (atlasAcceptsDatum (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source)))) result)} @-}
proofGuard :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object -> td (AtlasMappedObject n (AtlasMappedObject m object))
proofGuard second first source datum = applyInsertion (observedComposite second first source) datum
""",
    "composite component cannot prove false on two identities": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> source:{PageElement s object | MorphismCellValid owner source} -> {proof:() | False} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ()
proofGuard owner source =
  let action = identityAtlasMorphismAction owner
  in seq (observedComposite action action source) ()
""",
}

COMPOSITE_COMPONENT_PUBLIC_GUARDS["composite component requires a valid source occurrence"] = public_observation_guard(
    COMPOSITE_COMPONENT_PUBLIC_SOURCE, "observedComposite",
    "MorphismCellValid (atlasMorphismSource first) source", "True")

ATLAS_OWNER_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasOwnerDataPublicGuard where
import Atlas (Atlas, atlasPageElements, atlasAcceptsDatum, mapAtlasData)
import Atlas.Witness (atlasOwner, atlasOwnersMembershipAgrees, atlasOwnersMapDataAgree)
import PageElements (PageElement, pageElementTraceValid)
import PageElements.Structure (PageElementArrow, arrowSource, arrowTarget)
import DomanialInsertion.Core (DomanialInsertion (..))

{-@ observedMembership :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> occurrence:PageElement s cell -> datum:d cell
      -> {atlasAcceptsDatum first occurrence datum == atlasAcceptsDatum second occurrence datum} @-}
observedMembership :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElement s cell -> d cell -> ()
observedMembership first second occurrence _ = atlasOwnersMembershipAgrees first second occurrence

{-@ observedInsertion :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements first) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements first) (arrowTarget arrow)}
      -> {mapAtlasData first arrow == mapAtlasData second arrow} @-}
observedInsertion :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElementArrow s source target -> ()
observedInsertion = atlasOwnersMapDataAgree

{-@ observedForward :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements first) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements first) (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum first (arrowSource arrow) datum}
      -> {applyInsertion (mapAtlasData first arrow) datum == applyInsertion (mapAtlasData second arrow) datum} @-}
observedForward :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElementArrow s source target -> d source -> ()
observedForward first second arrow datum =
  seq (applyInsertion (mapAtlasData first arrow) datum)
    (seq (observedMembership first second (arrowSource arrow) datum) (observedInsertion first second arrow))

{-@ observedInverse :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements first) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements first) (arrowTarget arrow)}
      -> datum:{d target | atlasAcceptsDatum first (arrowTarget arrow) datum}
      -> {preimage (mapAtlasData first arrow) datum == preimage (mapAtlasData second arrow) datum} @-}
observedInverse :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElementArrow s source target -> d target -> ()
observedInverse first second arrow datum =
  seq (preimage (mapAtlasData first arrow) datum)
    (seq (observedMembership first second (arrowTarget arrow) datum) (observedInsertion first second arrow))
"""
ATLAS_OWNER_DATA_PUBLIC_GUARDS = {
    "atlas owner data membership requires complete owner equality": r"""
{-@ proofGuard :: first:Atlas a s d o f -> second:Atlas a s d o2 f2
      -> occurrence:PageElement s cell -> datum:d cell
      -> {atlasAcceptsDatum first occurrence datum == atlasAcceptsDatum second occurrence datum} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElement s cell -> d cell -> ()
proofGuard = observedMembership
""",
    "atlas owner data membership cannot be contradicted": r"""
{-@ proofGuard :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> occurrence:PageElement s cell -> datum:d cell
      -> {atlasAcceptsDatum first occurrence datum /= atlasAcceptsDatum second occurrence datum} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElement s cell -> d cell -> ()
proofGuard = observedMembership
""",
    "atlas owner data agreement cannot prove false": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> occurrence:PageElement s cell -> datum:d cell
      -> {proof:() | False} @-}
proofGuard :: Atlas a s d o f -> PageElement s cell -> d cell -> ()
proofGuard owner occurrence datum = observedMembership owner owner occurrence datum
""",
    "atlas owner data insertion requires complete owner equality": r"""
{-@ proofGuard :: first:Atlas a s d o f -> second:Atlas a s d o2 f2
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements first) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements first) (arrowTarget arrow)}
      -> {mapAtlasData first arrow == mapAtlasData second arrow} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElementArrow s source target -> ()
proofGuard = observedInsertion
""",
    "atlas owner data insertion cannot be contradicted": r"""
{-@ proofGuard :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> arrow:{PageElementArrow s source target |
           pageElementTraceValid (atlasPageElements first) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements first) (arrowTarget arrow)}
      -> {mapAtlasData first arrow /= mapAtlasData second arrow} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElementArrow s source target -> ()
proofGuard = observedInsertion
""",
    "atlas owner data insertion requires owning arrow endpoints": r"""
{-@ proofGuard :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> arrow:PageElementArrow s source target -> {proof:() | True} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> PageElementArrow s source target -> ()
proofGuard = observedInsertion
""",
}

ATLAS_WITNESS_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasWitnessPublicGuard where
import Atlas (Atlas, atlasPageElements, normalizeAtlasElement)
import qualified Atlas as PublicAtlas (atlasWitness, withAtlasWitness)
import Atlas.Witness
import PageElements (PageElement, pageElementTraceValid)

{-@ observedOwnerAgreement :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> source:PageElement s cell
      -> {(atlasWitnessElementValid witness source <=> pageElementTraceValid (atlasPageElements owner) source)
           && normalizeAtlasWitnessElement witness source == normalizeAtlasElement owner source} @-}
observedOwnerAgreement :: AtlasWitnessData object a s d -> Atlas a s d o f -> PageElement s cell -> ()
observedOwnerAgreement = atlasWitnessOwnerAgrees

{-@ observedOwner :: witness:AtlasWitness object
      -> {owner:AtlasOwner | owner == atlasWitnessOwner witness} @-}
observedOwner :: AtlasWitness object -> AtlasOwner
observedOwner witness = withAtlasWitness witness (\AtlasObjectEquality owner -> atlasOwner owner)

{-@ observedWitness :: owner:Atlas a s d o f
      -> {witness:AtlasWitnessData (AtlasObject a s d) a s d | atlasWitnessOwner witness == atlasOwner owner} @-}
observedWitness :: Atlas a s d o f -> AtlasWitnessData (AtlasObject a s d) a s d
observedWitness owner = atlasWitnessData owner

{-@ observedIndexedWitness :: owner:Atlas a s d o f
      -> {witness:AtlasWitness (AtlasObject a s d) | atlasWitnessOwner witness == atlasOwner owner} @-}
observedIndexedWitness :: Atlas a s d o f -> AtlasWitness (AtlasObject a s d)
observedIndexedWitness owner = PublicAtlas.atlasWitness owner

{-@ observedIndexedOwner :: owner:Atlas a s d o f
      -> {result:AtlasOwner | result == atlasOwner owner} @-}
observedIndexedOwner :: Atlas a s d o f -> AtlasOwner
observedIndexedOwner owner =
  PublicAtlas.withAtlasWitness (observedIndexedWitness owner) (\_ recovered -> atlasOwner recovered)

{-@ observedNormalized :: witness:AtlasWitness object
      -> source:{PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid witness source}
      -> {result:PageElement (AtlasObjectPaginationScope object) cell |
           result == normalizeAtlasWitnessElement witness source
           && atlasWitnessElementValid witness result
           && normalizeAtlasWitnessElement witness result == result} @-}
observedNormalized :: AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> PageElement (AtlasObjectPaginationScope object) cell
observedNormalized witness source =
  atlasWitnessNormalizeValid witness source `seq` normalizeAtlasWitnessElement witness source
"""
ATLAS_WITNESS_PUBLIC_GUARDS = {
    "atlas witness indexed construction does not substitute owners": r"""
{-@ proofGuard :: first:Atlas a s d o f -> second:Atlas a s d o f
      -> {witness:AtlasWitness (AtlasObject a s d) | atlasWitnessOwner witness == atlasOwner first} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o f -> AtlasWitness (AtlasObject a s d)
proofGuard _ second = observedIndexedWitness second
""",

    "atlas witness indexed elimination retains its owner": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> {result:AtlasOwner | result /= atlasOwner owner} @-}
proofGuard :: Atlas a s d o f -> AtlasOwner
proofGuard = observedIndexedOwner
""",
    "atlas witness indexed construction cannot prove false": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> {proof:() | False} @-}
proofGuard :: Atlas a s d o f -> ()
proofGuard owner = observedIndexedWitness owner `seq` ()
""",

    "atlas witness indexed construction retains its owner": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> {witness:AtlasWitness (AtlasObject a s d) | atlasWitnessOwner witness /= atlasOwner owner} @-}
proofGuard :: Atlas a s d o f -> AtlasWitness (AtlasObject a s d)
proofGuard = observedIndexedWitness
""",

    "atlas witness agreement requires the same complete owner": r"""
{-@ proofGuard :: witness:AtlasWitnessData object a s d -> owner:Atlas a s d o f -> source:PageElement s cell
      -> {(atlasWitnessElementValid witness source <=> pageElementTraceValid (atlasPageElements owner) source)
           && normalizeAtlasWitnessElement witness source == normalizeAtlasElement owner source} @-}
proofGuard :: AtlasWitnessData object a s d -> Atlas a s d o f -> PageElement s cell -> ()
proofGuard = observedOwnerAgreement
""",
    "atlas witness agreement retains normalization": r"""
{-@ proofGuard :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> source:PageElement s cell
      -> {normalizeAtlasWitnessElement witness source /= normalizeAtlasElement owner source} @-}
proofGuard :: AtlasWitnessData object a s d -> Atlas a s d o f -> PageElement s cell -> ()
proofGuard = observedOwnerAgreement
""",
    "atlas witness agreement retains the source domain": r"""
{-@ proofGuard :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> source:PageElement s cell
      -> {atlasWitnessElementValid witness source /= pageElementTraceValid (atlasPageElements owner) source} @-}
proofGuard :: AtlasWitnessData object a s d -> Atlas a s d o f -> PageElement s cell -> ()
proofGuard = observedOwnerAgreement
""",
    "atlas witness elimination retains the entire owner": r"""
{-@ proofGuard :: witness:AtlasWitness object -> {owner:AtlasOwner | owner /= atlasWitnessOwner witness} @-}
proofGuard :: AtlasWitness object -> AtlasOwner
proofGuard = observedOwner
""",
    "atlas witness same object index does not substitute owners": r"""
{-@ proofGuard :: first:AtlasWitness object -> second:AtlasWitness object
      -> {owner:AtlasOwner | owner == atlasWitnessOwner first} @-}
proofGuard :: AtlasWitness object -> AtlasWitness object -> AtlasOwner
proofGuard _ second = observedOwner second
""",
    "atlas witness construction retains its owner": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> {witness:AtlasWitnessData (AtlasObject a s d) a s d | atlasWitnessOwner witness /= atlasOwner owner} @-}
proofGuard :: Atlas a s d o f -> AtlasWitnessData (AtlasObject a s d) a s d
proofGuard = observedWitness
""",
    "atlas witness normalization requires owning validity": r"""
{-@ proofGuard :: witness:AtlasWitness object
      -> source:PageElement (AtlasObjectPaginationScope object) cell
      -> {result:PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid witness result} @-}
proofGuard :: AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> PageElement (AtlasObjectPaginationScope object) cell
proofGuard = observedNormalized
""",
    "atlas witness normalization retains the exact occurrence": r"""
{-@ proofGuard :: witness:AtlasWitness object
      -> source:{PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid witness source}
      -> {result:PageElement (AtlasObjectPaginationScope object) cell |
           result /= normalizeAtlasWitnessElement witness source} @-}
proofGuard :: AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> PageElement (AtlasObjectPaginationScope object) cell
proofGuard = observedNormalized
""",
}

ORDERED_TRANSPOSAL_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module OrderedTransposalPublicGuard where
import Atlas (AtlasWitness)
import AtlasTransposal
import OrderedAtlasTransposal

{-@ observedOrder :: ordered:OrderedAtlasTransposal source target
      -> left:{AtlasTransposalElement source | atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) left}
      -> right:{AtlasTransposalElement source | atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) right
           && atlasTransposalElementLT left right}
      -> {atlasTransposalElementLT (mapOrderedAtlasTransposalObject ordered left) (mapOrderedAtlasTransposalObject ordered right)} @-}
observedOrder :: OrderedAtlasTransposal source target -> AtlasTransposalElement source -> AtlasTransposalElement source -> ()
observedOrder = orderedAtlasTransposalPreservesOrder

{-@ observedOwnedOrder :: witness:AtlasWitness source
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> left:{AtlasTransposalElement source | atlasTransposalElementValid witness left}
      -> right:{AtlasTransposalElement source | atlasTransposalElementValid witness right && atlasTransposalElementLT left right}
      -> {atlasTransposalElementLT (mapOrderedAtlasTransposalObject ordered left) (mapOrderedAtlasTransposalObject ordered right)} @-}
observedOwnedOrder :: AtlasWitness source -> OrderedAtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement source -> ()
observedOwnedOrder = orderedAtlasTransposalOwnedOrder

{-@ observedOrderConstructor :: witness:AtlasWitness source
      -> transposal:{AtlasTransposal source target | TransposalOwnedBy witness transposal}
      -> (left:{AtlasTransposalElement source | atlasTransposalSourceValid transposal left}
           -> right:{AtlasTransposalElement source | atlasTransposalSourceValid transposal right && atlasTransposalElementLT left right}
           -> {atlasTransposalElementLT (mapAtlasTransposalObject transposal left) (mapAtlasTransposalObject transposal right)})
      -> {result:OrderedAtlasTransposal source target | orderedAtlasTransposalTransposal result == transposal
           && TransposalOwnedBy witness (orderedAtlasTransposalTransposal result)} @-}
observedOrderConstructor :: AtlasWitness source -> AtlasTransposal source target
  -> (AtlasTransposalElement source -> AtlasTransposalElement source -> ()) -> OrderedAtlasTransposal source target
observedOrderConstructor _ = orderedAtlasTransposal

{-@ observedOrderInverse :: ordered:OrderedAtlasTransposal source target
      -> source:{AtlasTransposalElement source | atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) source}
      -> {orderedAtlasTransposalPreimage ordered (mapOrderedAtlasTransposalObject ordered source) == Just source} @-}
observedOrderInverse :: OrderedAtlasTransposal source target -> AtlasTransposalElement source -> ()
observedOrderInverse = orderedAtlasTransposalLeftInverse

{-@ observedOwnedComposition :: witness:AtlasWitness source
      -> first:{OrderedAtlasTransposal source middle | TransposalOwnedBy witness (orderedAtlasTransposalTransposal first)}
      -> second:{OrderedAtlasTransposal middle target |
           TransposalOwnedBy (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal first)) (orderedAtlasTransposalTransposal second)}
      -> {result:OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal result)} @-}
observedOwnedComposition :: AtlasWitness source -> OrderedAtlasTransposal source middle
  -> OrderedAtlasTransposal middle target -> OrderedAtlasTransposal source target
observedOwnedComposition witness first second =
  atlasTransposalComposeOwned witness (orderedAtlasTransposalTransposal first)
    (orderedAtlasTransposalTransposal second) `seq` composeOrderedAtlasTransposals second first

{-@ observedNormalizedOwners :: second:OrderedAtlasTransposal middle target
      -> first:OrderedAtlasTransposal source middle
      -> {result:OrderedAtlasTransposal source target |
           atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result)
             == atlasTransposalSourceOwner (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result)
             == atlasTransposalTargetOwner (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first))
           && (TransposalCompatible (orderedAtlasTransposalTransposal result)
             <=> TransposalCompatible (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first)))} @-}
observedNormalizedOwners
  :: OrderedAtlasTransposal middle target
  -> OrderedAtlasTransposal source middle
  -> OrderedAtlasTransposal source target
observedNormalizedOwners = composeOrderedAtlasTransposals

{-@ observedComposedLaws :: witness:AtlasWitness source
      -> first:{OrderedAtlasTransposal source middle | TransposalOwnedBy witness (orderedAtlasTransposalTransposal first)}
      -> second:{OrderedAtlasTransposal middle target |
           TransposalOwnedBy (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal first)) (orderedAtlasTransposalTransposal second)}
      -> left:{AtlasTransposalElement source | atlasTransposalElementValid witness left}
      -> right:{AtlasTransposalElement source | atlasTransposalElementValid witness right && atlasTransposalElementLT left right}
      -> {result:OrderedAtlasTransposal source target |
           TransposalOwnedBy witness (orderedAtlasTransposalTransposal result)
           && atlasTransposalElementLT (mapOrderedAtlasTransposalObject result left) (mapOrderedAtlasTransposalObject result right)
           && orderedAtlasTransposalPreimage result (mapOrderedAtlasTransposalObject result left) == Just left} @-}
observedComposedLaws :: AtlasWitness source -> OrderedAtlasTransposal source middle
  -> OrderedAtlasTransposal middle target -> AtlasTransposalElement source -> AtlasTransposalElement source
  -> OrderedAtlasTransposal source target
observedComposedLaws witness first second left right =
  let result = observedOwnedComposition witness first second
  in orderedAtlasTransposalOwnedOrder witness result left right `seq`
     atlasTransposalOwnedPath witness (orderedAtlasTransposalTransposal result) left `seq`
     orderedAtlasTransposalLeftInverse result left `seq` result
"""


def ordered_transposal_guard(observed, original, replacement="True"):
    declaration = re.split(r"\n" + re.escape(observed) + r"(?:\s+\w+)*\s*=",
        ORDERED_TRANSPOSAL_PUBLIC_SOURCE.split("{-@ " + observed + " ::", 1)[1], maxsplit=1)[0]
    assert original in declaration
    return ("{-@ " + observed + " ::" + declaration).replace(observed, "proofGuard").replace(
        original, replacement, 1) + "\nproofGuard = " + observed + "\n"


ORDERED_TRANSPOSAL_PUBLIC_GUARDS = {
    "ordered transposal composition requires the first owner certificate": ordered_transposal_guard(
        "observedOwnedComposition", "TransposalOwnedBy witness (orderedAtlasTransposalTransposal first)"),
    "ordered transposal composition requires the second owner certificate": ordered_transposal_guard(
        "observedOwnedComposition", "TransposalOwnedBy (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal first)) (orderedAtlasTransposalTransposal second)"),
    "ordered transposal composition requires the actual source owner": ordered_transposal_guard(
        "observedOwnedComposition", "TransposalOwnedBy witness (orderedAtlasTransposalTransposal first)",
        "TransposalCompatible (orderedAtlasTransposalTransposal first)"),
    "ordered transposal composition requires the actual intermediate owner": ordered_transposal_guard(
        "observedOwnedComposition", "TransposalOwnedBy (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal first)) (orderedAtlasTransposalTransposal second)",
        "TransposalCompatible (orderedAtlasTransposalTransposal second)"),
    "ordered transposal composition cannot invent incompatible owners": ordered_transposal_guard(
        "observedOwnedComposition", "TransposalOwnedBy witness (orderedAtlasTransposalTransposal result)",
        "not (TransposalCompatible (orderedAtlasTransposalTransposal result))"),
    "ordered transposal proof requires the left path domain": ordered_transposal_guard(
        "observedOrder", "atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) left"),
    "ordered transposal proof requires the right path domain": ordered_transposal_guard(
        "observedOrder", "atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) right"),
    "ordered transposal proof requires the source order": ordered_transposal_guard(
        "observedOrder", "atlasTransposalElementLT left right"),
    "ordered transposal owning proof requires complete owner evidence": ordered_transposal_guard(
        "observedOwnedOrder", "TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)"),
    "ordered transposal owning proof requires left membership": ordered_transposal_guard(
        "observedOwnedOrder", "atlasTransposalElementValid witness left"),
    "ordered transposal owning proof requires right membership": ordered_transposal_guard(
        "observedOwnedOrder", "atlasTransposalElementValid witness right"),
    "ordered transposal owning proof requires source order": ordered_transposal_guard(
        "observedOwnedOrder", "atlasTransposalElementLT left right"),
    "ordered transposal inverse requires path acceptance": ordered_transposal_guard(
        "observedOrderInverse", "atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) source"),
    "ordered transposal owning proof cannot prove false": ordered_transposal_guard(
        "observedOwnedOrder", "atlasTransposalElementLT (mapOrderedAtlasTransposalObject ordered left) (mapOrderedAtlasTransposalObject ordered right)", "False"),
}


TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalActionConstructionGuard where
import Atlas (AtlasWitness, AtlasMorphismAction, AtlasObjectAtlasScope, AtlasObjectPaginationScope,
  AtlasObjectCellData, atlasMorphismSource, atlasMorphismTarget, atlasMorphism)
import Atlas.Witness (atlasOwner, atlasWitnessOwner)
import AtlasTransposal
import AtlasTransposal.Element (transposalElementValid, transposalElementSource)
import PageElements.Structure (SomePageElement)
import AtlasTransposal.Action (mapTransposalMorphismElement)
{-@ observedActionConstruction
      :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> backward:(target:AtlasTransposalElement target
           -> Maybe ({source:AtlasTransposalElement source |
                transposalElementValid (atlasMorphismTarget action) target
                  => transposalElementValid (atlasMorphismSource action) source}))
      -> (source:{AtlasTransposalElement source | transposalElementValid (atlasMorphismSource action) source}
           -> {backward (mapTransposalMorphismElement action source) == Just source})
      -> {result:AtlasTransposal source target |
           TransposalCompatible result
           && symbolicHomPrimitiveMorphism (atlasTransposalHom result) == Just (atlasMorphism action)
           && atlasTransposalSourceOwner result == Just (atlasOwner (atlasMorphismSource action))
           && atlasTransposalTargetOwner result == Just (atlasOwner (atlasMorphismTarget action))
           && atlasTransposalSourceValid result == transposalElementValid (atlasMorphismSource action)
           && atlasTransposalPathValid result == transposalElementValid (atlasMorphismSource action)
           && mapAtlasTransposalObject result == mapTransposalMorphismElement action
           && atlasTransposalPreimage result == backward} @-}
observedActionConstruction :: AtlasWitness source -> AtlasWitness target
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> (AtlasTransposalElement target -> Maybe (AtlasTransposalElement source))
  -> (AtlasTransposalElement source -> ())
  -> AtlasTransposal source target
observedActionConstruction = atlasTransposalFromAction

{-@ observedOwnedActionConstruction
      :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> action:{AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource action) == atlasWitnessOwner sourceWitness}
      -> backward:(target:AtlasTransposalElement target
           -> Maybe ({source:AtlasTransposalElement source |
                transposalElementValid (atlasMorphismTarget action) target
                  => transposalElementValid (atlasMorphismSource action) source}))
      -> (source:{AtlasTransposalElement source | transposalElementValid (atlasMorphismSource action) source}
           -> {backward (mapTransposalMorphismElement action source) == Just source})
      -> {result:AtlasTransposal source target |
           TransposalOwnedBy sourceWitness result
           && atlasTransposalSourceOwner result == Just (atlasOwner (atlasMorphismSource action))
           && atlasTransposalTargetOwner result == Just (atlasOwner (atlasMorphismTarget action))
           && atlasTransposalSourceValid result == transposalElementValid (atlasMorphismSource action)
           && atlasTransposalPathValid result == transposalElementValid (atlasMorphismSource action)
           && mapAtlasTransposalObject result == mapTransposalMorphismElement action
           && atlasTransposalPreimage result == backward} @-}
observedOwnedActionConstruction :: AtlasWitness source -> AtlasWitness target
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> (AtlasTransposalElement target -> Maybe (AtlasTransposalElement source))
  -> (AtlasTransposalElement source -> ())
  -> AtlasTransposal source target
observedOwnedActionConstruction = atlasTransposalFromAction

{-@ observedActionHom :: witness:AtlasWitness source
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> arrow:{AtlasTransposal source target |
           mapAtlasTransposalObject arrow == mapTransposalMorphismElement action
           && symbolicHomPrimitiveMorphism (atlasTransposalHom arrow) == Just (atlasMorphism action)}
      -> occurrence:AtlasTransposalElement source
      -> {result:SomePageElement (AtlasObjectPaginationScope target) |
           result == transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom arrow) occurrence)} @-}
observedActionHom :: AtlasWitness source
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> AtlasTransposal source target -> AtlasTransposalElement source -> SomePageElement (AtlasObjectPaginationScope target)
observedActionHom witness action arrow occurrence =
  atlasTransposalActionHomObject witness action arrow occurrence `seq`
    transposalElementSource (mapAtlasTransposalObject arrow occurrence)
"""

# Exercise the public constructor followed by the public agreement proof.
_constructed_action_hom = "{-@ observedActionConstruction" + TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE.split(
    "{-@ observedActionConstruction", 1)[1].split("\n{-@ observedOwnedActionConstruction", 1)[0]
_constructed_action_hom = _constructed_action_hom.replace("observedActionConstruction", "observedConstructedActionHom")
_result_start = _constructed_action_hom.index("      -> {result:AtlasTransposal source target |")
_result_end = _constructed_action_hom.index(" @-}", _result_start)
_constructed_action_hom = (_constructed_action_hom[:_result_start]
    + "      -> occurrence:AtlasTransposalElement source\n"
    + "      -> SomePageElement (AtlasObjectPaginationScope target)"
    + _constructed_action_hom[_result_end:])
_constructed_action_hom = _constructed_action_hom.replace(
    "  -> AtlasTransposal source target\nobservedConstructedActionHom = atlasTransposalFromAction",
    "  -> AtlasTransposalElement source -> SomePageElement (AtlasObjectPaginationScope target)\n"
    "observedConstructedActionHom sourceWitness targetWitness action backward leftInverse occurrence =\n"
    "  observedActionHom sourceWitness action\n"
    "    (observedActionConstruction sourceWitness targetWitness action backward leftInverse) occurrence")
TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE += _constructed_action_hom


def transposal_action_hom_guard(old, new):
    block = TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE.split("{-@ observedActionHom", 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace("observedActionHom", "proofGuard").replace(old, new)


def transposal_action_construction_guard(original, replacement, observed="observedActionConstruction"):
    declaration = TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE.split("{-@ " + observed, 1)[1].split(
        "\n" + observed + " = ", 1)[0]
    assert original in declaration
    return ("{-@ " + observed + declaration).replace(
        observed, "proofGuard").replace(original, replacement, 1) + "\nproofGuard = " + observed + "\n"


TRANSPOSAL_ACTION_CONSTRUCTION_GUARDS = {
    "primitive native/Hom agreement requires the native map": transposal_action_hom_guard(
        "mapAtlasTransposalObject arrow == mapTransposalMorphismElement action", "True"),
    "primitive native/Hom agreement requires the included payload": transposal_action_hom_guard(
        "symbolicHomPrimitiveMorphism (atlasTransposalHom arrow) == Just (atlasMorphism action)", "True"),
    "primitive native/Hom agreement retains the same occurrence": transposal_action_hom_guard(
        "result == transposalElementSource", "result /= transposalElementSource"),
    "primitive native/Hom agreement cannot prove False": transposal_action_hom_guard(
        "result == transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom arrow) occurrence)", "False"),
    "materialized transposal requires its actual source witness": transposal_action_construction_guard(
        "atlasOwner (atlasMorphismSource action) == atlasWitnessOwner sourceWitness",
        "True", "observedOwnedActionConstruction"),
    "materialized transposal retains its source owner": transposal_action_construction_guard(
        "atlasTransposalSourceOwner result == Just", "atlasTransposalSourceOwner result /= Just"),
    "materialized transposal retains its target owner": transposal_action_construction_guard(
        "atlasTransposalTargetOwner result == Just", "atlasTransposalTargetOwner result /= Just"),
    "materialized transposal retains its forward map": transposal_action_construction_guard(
        "mapAtlasTransposalObject result == mapTransposalMorphismElement action",
        "mapAtlasTransposalObject result /= mapTransposalMorphismElement action"),
    "materialized transposal retains its inverse": transposal_action_construction_guard(
        "atlasTransposalPreimage result == backward", "atlasTransposalPreimage result /= backward"),
    "materialized transposal retains its source domain": transposal_action_construction_guard(
        "atlasTransposalSourceValid result == transposalElementValid (atlasMorphismSource action)",
        "atlasTransposalSourceValid result /= transposalElementValid (atlasMorphismSource action)"),
    "materialized transposal requires its inverse law": transposal_action_construction_guard(
        "{backward (mapTransposalMorphismElement action source) == Just source}", "()"),
    "materialized transposal requires inverse membership": transposal_action_construction_guard(
        "transposalElementValid (atlasMorphismTarget action) target\n                  => transposalElementValid (atlasMorphismSource action) source",
        "True"),
}



TRANSPOSAL_HOM_COMPATIBILITY_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalHomCompatibilityGuard where
import Atlas (Atlas, AtlasHom, AtlasWitness, materializeAtlasHom, mapAtlasMorphismObject)
import Atlas.Witness
import Atlas.Materialization (homSourceOwner, homTargetOwner)
import AtlasTransposal.Element
import AtlasTransposal.Objects

{-@ observedWitnessDomain :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {transposalWitnessElementValid witness == transposalElementValid owner} @-}
observedWitnessDomain :: AtlasWitnessData object a s d -> Atlas a s d o f -> ()
observedWitnessDomain = transposalWitnessDomainAgrees

{-@ observedWitnessDomains :: first:AtlasWitnessData object a s d
      -> second:{AtlasWitnessData other a s d | atlasWitnessOwner second == atlasWitnessOwner first}
      -> {transposalWitnessElementValid first == transposalWitnessElementValid second} @-}
observedWitnessDomains :: AtlasWitnessData object a s d -> AtlasWitnessData other a s d -> ()
observedWitnessDomains = transposalWitnessDomainsAgree

{-@ observedStructuralSource :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {owner:AtlasOwner | owner == homSourceOwner witness hom} @-}
observedStructuralSource :: AtlasWitness source -> AtlasHom source target -> AtlasOwner
observedStructuralSource = atlasHomSourceOwner

{-@ observedStructuralTarget :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {owner:AtlasOwner | owner == homTargetOwner witness hom} @-}
observedStructuralTarget :: AtlasWitness source -> AtlasHom source target -> AtlasOwner
observedStructuralTarget = atlasHomTargetOwner

{-@ observedHomObjects :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> {objects:TransposalObjects (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) |
           transposalObjectsSourceOwner objects == homSourceOwner witness hom
           && transposalObjectsTargetOwner objects == homTargetOwner witness hom
           && transposalObjectsSource objects == atlasHomSourceValid witness hom
           && transposalObjectsTarget objects == atlasHomTargetValid witness hom
           && transposalObjectsMap objects == mapAtlasHomObject witness hom} @-}
observedHomObjects :: AtlasWitness source -> AtlasHom source target
  -> TransposalObjects (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
observedHomObjects witness hom =
  seq (homTransposalObjectsRetains witness hom) (homTransposalObjects witness hom)

{-@ observedHomElement :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> sourceElement:AtlasTransposalElement source
      -> {targetElement:AtlasTransposalElement target |
           transposalElementSource targetElement == mapAtlasMorphismObject (materializeAtlasHom witness hom) (transposalElementSource sourceElement)} @-}
observedHomElement :: AtlasWitness source -> AtlasHom source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target
observedHomElement = mapAtlasHomObject
"""


def transposal_hom_compatibility_guard(name, old, new):
    block = TRANSPOSAL_HOM_COMPATIBILITY_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


TRANSPOSAL_HOM_COMPATIBILITY_GUARDS = {
    "transposal Hom element mapping requires compatibility": transposal_hom_compatibility_guard(
        "observedHomElement", "HomCompatible witness hom", "True"),
    "transposal Hom element mapping agrees with materialization": transposal_hom_compatibility_guard(
        "observedHomElement", "transposalElementSource targetElement ==", "transposalElementSource targetElement /="),
    "transposal Hom element agreement cannot prove False": transposal_hom_compatibility_guard(
        "observedHomElement", "transposalElementSource targetElement == mapAtlasMorphismObject (materializeAtlasHom witness hom) (transposalElementSource sourceElement)", "False"),
    "transposal witness domains require the actual owner": transposal_hom_compatibility_guard(
        "observedWitnessDomain", "atlasOwner owner == atlasWitnessOwner witness", "True"),
    "transposal witness domains require matching witnesses": transposal_hom_compatibility_guard(
        "observedWitnessDomains", "atlasWitnessOwner second == atlasWitnessOwner first", "True"),
    "transposal structural source cannot substitute its supplied witness": transposal_hom_compatibility_guard(
        "observedStructuralSource", "owner == homSourceOwner witness hom", "owner == atlasWitnessOwner witness"),
    "transposal structural target retains the actual owner": transposal_hom_compatibility_guard(
        "observedStructuralTarget", "owner == homTargetOwner witness hom", "owner /= homTargetOwner witness hom"),
    "transposal Hom objects require recursive compatibility": transposal_hom_compatibility_guard(
        "observedHomObjects", "HomCompatible witness hom", "True"),
    "transposal Hom objects retain the complete source domain": transposal_hom_compatibility_guard(
        "observedHomObjects", "transposalObjectsSource objects == atlasHomSourceValid witness hom",
        "transposalObjectsSource objects /= atlasHomSourceValid witness hom"),
    "transposal Hom objects retain the complete target domain": transposal_hom_compatibility_guard(
        "observedHomObjects", "transposalObjectsTarget objects == atlasHomTargetValid witness hom",
        "transposalObjectsTarget objects /= atlasHomTargetValid witness hom"),
    "transposal Hom objects retain the complete object map": transposal_hom_compatibility_guard(
        "observedHomObjects", "transposalObjectsMap objects == mapAtlasHomObject witness hom",
        "transposalObjectsMap objects /= mapAtlasHomObject witness hom"),
    "transposal witness domain agreement cannot prove False": r"""
{-@ proofGuard :: AtlasWitnessData object a s d -> {proof:() | False} @-}
proofGuard :: AtlasWitnessData object a s d -> ()
proofGuard witness = seq (transposalWitnessDomainsAgree witness witness) ()
""",
}


TRANSPOSAL_INCLUSION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalInclusionPublicGuard where
import Atlas (AtlasWitness, AtlasHom, materializeAtlasHom)
import Atlas.Witness (atlasWitnessOwner)
import Atlas.Materialization (homSourceOwner, homTargetOwner)
import AtlasTransposal
import OrderedAtlasTransposal

{-@ observedNativeInclusion :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> {hom:AtlasHom source target | SymbolicHomOwned witness hom && HomCompatible witness hom
           && homSourceOwner witness hom == atlasWitnessOwner witness
           && homTargetOwner witness hom == atlasWitnessOwner (atlasTransposalTargetWitness witness arrow)} @-}
observedNativeInclusion :: AtlasWitness source -> AtlasTransposal source target -> AtlasHom source target
observedNativeInclusion witness arrow =
  atlasTransposalHomOwned witness arrow `seq` atlasTransposalTargetWitness witness arrow `seq`
  let hom = atlasTransposalHom arrow in materializeAtlasHom witness hom `seq` hom

{-@ observedOrderedInclusion :: witness:AtlasWitness source
      -> arrow:{OrderedAtlasTransposal source target | TransposalCompatible (orderedAtlasTransposalTransposal arrow)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasWitnessOwner witness))}
      -> {hom:AtlasHom source target | SymbolicHomOwned witness hom && HomCompatible witness hom
           && homSourceOwner witness hom == atlasWitnessOwner witness
           && homTargetOwner witness hom == atlasWitnessOwner
                (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal arrow))} @-}
observedOrderedInclusion :: AtlasWitness source -> OrderedAtlasTransposal source target -> AtlasHom source target
observedOrderedInclusion witness arrow =
  orderedAtlasTransposalHomOwned witness arrow `seq`
  let hom = orderedAtlasTransposalHom arrow in materializeAtlasHom witness hom `seq` hom

{-@ observedIdentityInclusion :: witness:AtlasWitness object
      -> {hom:AtlasHom object object | HomCompatible witness hom
           && homSourceOwner witness hom == atlasWitnessOwner witness
           && homTargetOwner witness hom == atlasWitnessOwner witness} @-}
observedIdentityInclusion :: AtlasWitness object -> AtlasHom object object
observedIdentityInclusion witness =
  atlasTransposalTargetWitness witness identityAtlasTransposal `seq`
  observedNativeInclusion witness identityAtlasTransposal

{-@ observedCompositeInclusion :: witness:AtlasWitness source
      -> first:{AtlasTransposal source middle | TransposalOwnedBy witness first}
      -> second:{AtlasTransposal middle target | TransposalOwnedBy (atlasTransposalTargetWitness witness first) second}
      -> {hom:AtlasHom source target | HomCompatible witness hom
           && homSourceOwner witness hom == atlasWitnessOwner witness} @-}
observedCompositeInclusion :: AtlasWitness source -> AtlasTransposal source middle
  -> AtlasTransposal middle target -> AtlasHom source target
observedCompositeInclusion witness first second =
  atlasTransposalComposeOwned witness first second `seq`
  observedNativeInclusion witness (composeAtlasTransposals second first)
"""


def transposal_inclusion_guard(name, old, new):
    block = TRANSPOSAL_INCLUSION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block, (name, old)
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


TRANSPOSAL_INCLUSION_PUBLIC_GUARDS = {
    "native inclusion requires every join certificate": transposal_inclusion_guard(
        "observedNativeInclusion", "TransposalCompatible arrow", "True"),
    "native inclusion requires its actual source": transposal_inclusion_guard(
        "observedNativeInclusion", "atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness)", "True"),
    "native inclusion retains its target": transposal_inclusion_guard(
        "observedNativeInclusion", "homTargetOwner witness hom == atlasWitnessOwner", "homTargetOwner witness hom /= atlasWitnessOwner"),
    "native inclusion cannot contradict compatibility": transposal_inclusion_guard(
        "observedNativeInclusion", "&& HomCompatible witness hom", "&& not (HomCompatible witness hom)"),
    "ordered inclusion requires every native join certificate": transposal_inclusion_guard(
        "observedOrderedInclusion", "TransposalCompatible (orderedAtlasTransposalTransposal arrow)", "True"),
    "ordered inclusion requires its actual source": transposal_inclusion_guard(
        "observedOrderedInclusion", "atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasWitnessOwner witness)", "True"),
    "ordered inclusion retains its target": transposal_inclusion_guard(
        "observedOrderedInclusion", "homTargetOwner witness hom == atlasWitnessOwner", "homTargetOwner witness hom /= atlasWitnessOwner"),
    "composite inclusion requires the actual intermediate owner": transposal_inclusion_guard(
        "observedCompositeInclusion", "TransposalOwnedBy (atlasTransposalTargetWitness witness first) second", "TransposalCompatible second"),
    "identity inclusion retains the supplied owner": transposal_inclusion_guard(
        "observedIdentityInclusion", "homTargetOwner witness hom == atlasWitnessOwner witness", "homTargetOwner witness hom /= atlasWitnessOwner witness"),
}


TRANSPOSAL_NATIVE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalNativePublicGuard where
import Atlas (AtlasWitness, AtlasHom)
import Atlas.Witness (AtlasObjectPaginationScope, atlasWitnessOwner, atlasWitnessElementValid, normalizeAtlasWitnessElement)
import AtlasTransposal
import AtlasTransposal.Element (transposalElementSource)
import DomanialInsertion.Core (composePartialInverses)
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposal)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ observedNativeElement :: witness:AtlasWitness object
      -> source:{PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid witness source}
      -> {result:AtlasTransposalElement object | atlasTransposalElementValid witness result
           && transposalElementSource result == SomePageElement (normalizeAtlasWitnessElement witness source)} @-}
observedNativeElement :: AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> AtlasTransposalElement object
observedNativeElement = atlasTransposalElement

{-@ observedNative :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom && atlasHomSourceOwner witness hom == atlasWitnessOwner witness}
      -> backward:(targetElement:AtlasTransposalElement target
           -> Maybe ({sourceElement:AtlasTransposalElement source |
                atlasHomTargetValid witness hom targetElement => atlasHomSourceValid witness hom sourceElement}))
      -> (sourceElement:{AtlasTransposalElement source | atlasHomSourceValid witness hom sourceElement}
           -> {backward (mapAtlasHomObject witness hom sourceElement) == Just sourceElement})
      -> {result:AtlasTransposal source target |
           TransposalOwnedBy witness result
           && atlasTransposalHom result == hom
           && atlasTransposalSourceOwner result == Just (atlasWitnessOwner witness)
           && atlasTransposalTargetOwner result == Just (atlasHomTargetOwner witness hom)
           && atlasTransposalSourceValid result == atlasHomSourceValid witness hom
           && atlasTransposalPathValid result == atlasHomSourceValid witness hom
           && mapAtlasTransposalObject result == mapAtlasHomObject witness hom
           && atlasTransposalPreimage result == backward} @-}
observedNative :: AtlasWitness source -> AtlasHom source target
  -> (AtlasTransposalElement target -> Maybe (AtlasTransposalElement source))
  -> (AtlasTransposalElement source -> ()) -> AtlasTransposal source target
observedNative = atlasTransposal

{-@ observedWitnessedMap :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom && atlasHomSourceOwner witness hom == atlasWitnessOwner witness}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid witness sourceElement}
      -> {targetElement:AtlasTransposalElement target | atlasHomTargetValid witness hom targetElement} @-}
observedWitnessedMap :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source
  -> AtlasTransposalElement target
observedWitnessedMap witness hom source =
  atlasHomSourceAgrees witness hom source `seq` mapAtlasHomObject witness hom source

{-@ observedOwnedComposite :: sourceWitness:AtlasWitness source
      -> firstHom:{AtlasHom source middle | HomCompatible sourceWitness firstHom && atlasHomSourceOwner sourceWitness firstHom == atlasWitnessOwner sourceWitness}
      -> secondHom:{AtlasHom middle target |
           atlasHomSourceOwner (atlasHomTargetWitness sourceWitness firstHom) secondHom == atlasHomTargetOwner sourceWitness firstHom}
      -> first:{AtlasTransposal source middle |
           atlasTransposalPathValid first == atlasHomSourceValid sourceWitness firstHom
           && mapAtlasTransposalObject first == mapAtlasHomObject sourceWitness firstHom}
      -> second:{AtlasTransposal middle target |
           atlasTransposalPathValid second == atlasHomSourceValid (atlasHomTargetWitness sourceWitness firstHom) secondHom}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid sourceWitness sourceElement}
      -> {atlasTransposalPreimage (composeAtlasTransposals second first)
           (mapAtlasTransposalObject (composeAtlasTransposals second first) sourceElement) == Just sourceElement} @-}
observedOwnedComposite :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target
  -> AtlasTransposal source middle -> AtlasTransposal middle target -> AtlasTransposalElement source -> ()
observedOwnedComposite sourceWitness firstHom secondHom first second source =
  atlasHomSourceAgrees sourceWitness firstHom source `seq`
  atlasHomNextSourceValid sourceWitness firstHom secondHom source `seq`
  observedNativeComposite second first source

{-@ observedOwnedIdentity :: witness:AtlasWitness object
      -> {result:AtlasTransposal object object | TransposalOwnedBy witness result} @-}
observedOwnedIdentity :: AtlasWitness object -> AtlasTransposal object object
observedOwnedIdentity _ = identityAtlasTransposal

{-@ observedOwnerInverse :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalOwnedBy witness arrow}
      -> source:{AtlasTransposalElement source | atlasTransposalElementValid witness source}
      -> {atlasTransposalPreimage arrow (mapAtlasTransposalObject arrow source) == Just source} @-}
observedOwnerInverse :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
observedOwnerInverse witness arrow source =
  atlasTransposalOwnedPath witness arrow source `seq` atlasTransposalLeftInverse arrow source

{-@ observedOwnerComposite :: witness:AtlasWitness source
      -> first:{AtlasTransposal source middle | TransposalOwnedBy witness first}
      -> second:{AtlasTransposal middle target | TransposalOwnedBy (atlasTransposalTargetWitness witness first) second}
      -> {result:AtlasTransposal source target | TransposalOwnedBy witness result
           && result == composeAtlasTransposals second first} @-}
observedOwnerComposite :: AtlasWitness source -> AtlasTransposal source middle -> AtlasTransposal middle target
  -> AtlasTransposal source target
observedOwnerComposite witness first second =
  atlasTransposalComposeOwned witness first second `seq` composeAtlasTransposals second first

{-@ observedOwnerCompositeInverse :: witness:AtlasWitness source
      -> first:{AtlasTransposal source middle | TransposalOwnedBy witness first}
      -> second:{AtlasTransposal middle target | TransposalOwnedBy (atlasTransposalTargetWitness witness first) second}
      -> source:{AtlasTransposalElement source | atlasTransposalElementValid witness source}
      -> {atlasTransposalPreimage (composeAtlasTransposals second first)
           (mapAtlasTransposalObject (composeAtlasTransposals second first) source) == Just source} @-}
observedOwnerCompositeInverse :: AtlasWitness source -> AtlasTransposal source middle -> AtlasTransposal middle target
  -> AtlasTransposalElement source -> ()
observedOwnerCompositeInverse witness first second source =
  observedOwnerInverse witness (observedOwnerComposite witness first second) source

{-@ observedNativeTargetWitness :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> {result:AtlasWitness target |
           atlasTransposalTargetOwner arrow == Just (atlasWitnessOwner result)
           || (atlasTransposalTargetOwner arrow == Nothing
                && atlasWitnessOwner result == atlasWitnessOwner witness)} @-}
observedNativeTargetWitness :: AtlasWitness source -> AtlasTransposal source target -> AtlasWitness target
observedNativeTargetWitness = atlasTransposalTargetWitness

{-@ observedNativeTargetMap :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> element:{AtlasTransposalElement source |
           atlasTransposalElementValid witness element && atlasTransposalPathValid arrow element}
      -> {result:AtlasTransposalElement target |
           atlasTransposalElementValid (atlasTransposalTargetWitness witness arrow) result} @-}
observedNativeTargetMap :: AtlasWitness source -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target
observedNativeTargetMap witness arrow source =
  atlasTransposalMapValid witness arrow source `seq` mapAtlasTransposalObject arrow source

{-@ observedTreeComposite :: witness:AtlasWitness source -> first:AtlasTransposal source middle
      -> secondHom:{AtlasHom middle target |
           atlasHomSourceOwner (atlasTransposalTargetWitness witness first) secondHom
             == atlasWitnessOwner (atlasTransposalTargetWitness witness first)}
      -> second:{AtlasTransposal middle target |
           atlasTransposalPathValid second == atlasHomSourceValid (atlasTransposalTargetWitness witness first) secondHom}
      -> source:{AtlasTransposalElement source |
           atlasTransposalElementValid witness source && atlasTransposalPathValid first source}
      -> {atlasTransposalPreimage (composeAtlasTransposals second first)
           (mapAtlasTransposalObject (composeAtlasTransposals second first) source) == Just source} @-}
observedTreeComposite :: AtlasWitness source -> AtlasTransposal source middle -> AtlasHom middle target
  -> AtlasTransposal middle target -> AtlasTransposalElement source -> ()
observedTreeComposite witness first secondHom second source =
  atlasTransposalMapValid witness first source `seq`
  atlasHomSourceAgrees (atlasTransposalTargetWitness witness first) secondHom
    (mapAtlasTransposalObject first source) `seq`
  observedNativeComposite second first source

{-@ observedHomTargetWitness :: sourceWitness:AtlasWitness source -> hom:AtlasHom source target
      -> {witness:AtlasWitness target | atlasWitnessOwner witness == atlasHomTargetOwner sourceWitness hom} @-}
observedHomTargetWitness :: AtlasWitness source -> AtlasHom source target -> AtlasWitness target
observedHomTargetWitness = atlasHomTargetWitness

{-@ observedTargetMap :: sourceWitness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible sourceWitness hom && atlasHomSourceOwner sourceWitness hom == atlasWitnessOwner sourceWitness}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid sourceWitness sourceElement}
      -> {targetElement:AtlasTransposalElement target |
           atlasTransposalElementValid (atlasHomTargetWitness sourceWitness hom) targetElement} @-}
observedTargetMap :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source -> AtlasTransposalElement target
observedTargetMap sourceWitness hom source =
  atlasHomSourceAgrees sourceWitness hom source `seq`
  let target = mapAtlasHomObject sourceWitness hom source
  in atlasHomTargetAgrees sourceWitness hom (atlasHomTargetWitness sourceWitness hom) target `seq` target

{-@ observedOrdered :: transposal:AtlasTransposal source target
      -> (left:{AtlasTransposalElement source | atlasTransposalSourceValid transposal left}
           -> right:{AtlasTransposalElement source |
                atlasTransposalSourceValid transposal right && atlasTransposalElementLT left right}
           -> {atlasTransposalElementLT
                (mapAtlasTransposalObject transposal left)
                (mapAtlasTransposalObject transposal right)})
      -> OrderedAtlasTransposal source target @-}
observedOrdered :: AtlasTransposal source target
  -> (AtlasTransposalElement source -> AtlasTransposalElement source -> ())
  -> OrderedAtlasTransposal source target
observedOrdered = orderedAtlasTransposal

{-@ observedNativeRoundTrip :: transposal:AtlasTransposal source target
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalPathValid transposal sourceElement}
      -> {atlasTransposalPreimage transposal (mapAtlasTransposalObject transposal sourceElement)
            == Just sourceElement} @-}
observedNativeRoundTrip :: AtlasTransposal source target -> AtlasTransposalElement source -> ()
observedNativeRoundTrip = atlasTransposalLeftInverse

{-@ observedNativeIdentity
      :: identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> source:AtlasTransposalElement object
      -> {mapAtlasTransposalObject identity source == source
           && atlasTransposalPreimage identity source == Just source
           && atlasTransposalPathValid identity source} @-}
observedNativeIdentity :: AtlasTransposal object object -> AtlasTransposalElement object -> ()
observedNativeIdentity = identityAtlasTransposalRetains

{-@ observedNativeComposite :: second:AtlasTransposal middle target
      -> first:AtlasTransposal source middle
      -> sourceElement:{AtlasTransposalElement source |
           atlasTransposalPathValid first sourceElement
           && atlasTransposalPathValid second (mapAtlasTransposalObject first sourceElement)}
      -> {atlasTransposalPreimage (composeAtlasTransposals second first)
           (mapAtlasTransposalObject (composeAtlasTransposals second first) sourceElement)
             == Just sourceElement} @-}
observedNativeComposite :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> ()
observedNativeComposite second first source =
  composeAtlasTransposalsRetains second first source
    (mapAtlasTransposalObject second (mapAtlasTransposalObject first source)) `seq`
  atlasTransposalLeftInverse (composeAtlasTransposals second first) source

{-@ observedNativeLookup :: second:AtlasTransposal middle target -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {result:Maybe (AtlasTransposalElement source) |
           result == composePartialInverses (atlasTransposalPreimage first) (atlasTransposalPreimage second) targetElement} @-}
observedNativeLookup :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> Maybe (AtlasTransposalElement source)
observedNativeLookup second first source target =
  composeAtlasTransposalsRetains second first source target `seq`
    atlasTransposalPreimage (composeAtlasTransposals second first) target

{-@ observedNativeMap :: second:AtlasTransposal middle target -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source
      -> {result:AtlasTransposalElement target |
           result == mapAtlasTransposalObject second (mapAtlasTransposalObject first sourceElement)} @-}
observedNativeMap :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target
observedNativeMap second first source =
  composeAtlasTransposalsRetains second first source
    (mapAtlasTransposalObject second (mapAtlasTransposalObject first source)) `seq`
    mapAtlasTransposalObject (composeAtlasTransposals second first) source

{-@ observedNativeLeftIdentity :: identity:{AtlasTransposal target target | identity == identityAtlasTransposal}
      -> arrow:AtlasTransposal source target
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals identity arrow) sourceElement == mapAtlasTransposalObject arrow sourceElement
           && atlasTransposalPreimage (composeAtlasTransposals identity arrow) targetElement == atlasTransposalPreimage arrow targetElement
           && (atlasTransposalPathValid (composeAtlasTransposals identity arrow) sourceElement <=> atlasTransposalPathValid arrow sourceElement)
           && atlasTransposalSourceOwner (composeAtlasTransposals identity arrow) == atlasTransposalSourceOwner arrow
           && atlasTransposalTargetOwner (composeAtlasTransposals identity arrow) == atlasTransposalTargetOwner arrow} @-}
observedNativeLeftIdentity :: AtlasTransposal target target -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
observedNativeLeftIdentity = atlasTransposalLeftIdentity

{-@ observedNativeRightIdentity :: identity:{AtlasTransposal source source | identity == identityAtlasTransposal}
      -> arrow:AtlasTransposal source target
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals arrow identity) sourceElement == mapAtlasTransposalObject arrow sourceElement
           && atlasTransposalPreimage (composeAtlasTransposals arrow identity) targetElement == atlasTransposalPreimage arrow targetElement
           && (atlasTransposalPathValid (composeAtlasTransposals arrow identity) sourceElement <=> atlasTransposalPathValid arrow sourceElement)
           && atlasTransposalSourceOwner (composeAtlasTransposals arrow identity) == atlasTransposalSourceOwner arrow
           && atlasTransposalTargetOwner (composeAtlasTransposals arrow identity) == atlasTransposalTargetOwner arrow} @-}
observedNativeRightIdentity :: AtlasTransposal source source -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
observedNativeRightIdentity = atlasTransposalRightIdentity

{-@ observedNativeAssociativity :: third:AtlasTransposal next target
      -> second:AtlasTransposal middle next -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement == mapAtlasTransposalObject (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement
           && atlasTransposalPreimage (composeAtlasTransposals third (composeAtlasTransposals second first)) targetElement == atlasTransposalPreimage (composeAtlasTransposals (composeAtlasTransposals third second) first) targetElement
           && (atlasTransposalSourceValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalSourceValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)
           && (atlasTransposalPathValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalPathValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)
           && atlasTransposalSourceOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) == atlasTransposalSourceOwner (composeAtlasTransposals (composeAtlasTransposals third second) first)
           && atlasTransposalTargetOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) == atlasTransposalTargetOwner (composeAtlasTransposals (composeAtlasTransposals third second) first)} @-}
observedNativeAssociativity :: AtlasTransposal next target -> AtlasTransposal middle next
  -> AtlasTransposal source middle -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
observedNativeAssociativity = atlasTransposalAssociativity

"""
def native_transposal_guard(original, replacement):
    signature = TRANSPOSAL_NATIVE_PUBLIC_SOURCE.split("{-@ observedNative ::", 1)[1].split(
        "\nobservedNative = atlasTransposal", 1)[0]
    return ("{-@ observedNative ::" + signature).replace("observedNative", "proofGuard").replace(
        original, replacement, 1) + "\nproofGuard = observedNative\n"


def native_owned_composition_guard(original):
    signature = TRANSPOSAL_NATIVE_PUBLIC_SOURCE.split("{-@ observedOwnedComposite ::", 1)[1].split(
        "\nobservedOwnedComposite sourceWitness", 1)[0]
    return ("{-@ observedOwnedComposite ::" + signature).replace("observedOwnedComposite", "proofGuard").replace(
        original, "True", 1) + "\nproofGuard = observedOwnedComposite\n"


def native_law_guard(observed, original, replacement):
    signature = TRANSPOSAL_NATIVE_PUBLIC_SOURCE.split("{-@ " + observed + " ::", 1)[1].split(
        "\n" + observed + " =", 1)[0]
    return ("{-@ " + observed + " ::" + signature).replace(observed, "proofGuard").replace(
        original, replacement, 1) + "\nproofGuard = " + observed + "\n"


TRANSPOSAL_NATIVE_PUBLIC_GUARDS = {
    "native transposal constructor retains the included Hom": native_transposal_guard(
        "atlasTransposalHom result == hom", "atlasTransposalHom result /= hom"),
    "native transposal constructor requires Hom compatibility": native_transposal_guard(
        "HomCompatible witness hom", "True"),
    "native transposal owned composition requires first Hom compatibility": native_owned_composition_guard(
        "HomCompatible sourceWitness firstHom"),
    "native transposal owner proof requires compatibility at every join": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalSourceOwner arrow == Nothing
           || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness)}
      -> source:{AtlasTransposalElement source | atlasTransposalElementValid witness source}
      -> {atlasTransposalPreimage arrow (mapAtlasTransposalObject arrow source) == Just source} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard = observedOwnerInverse
""",
    "native transposal owner proof requires its actual source owner": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalCompatible arrow}
      -> source:{AtlasTransposalElement source | atlasTransposalElementValid witness source}
      -> {atlasTransposalPreimage arrow (mapAtlasTransposalObject arrow source) == Just source} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard = observedOwnerInverse
""",
    "native transposal owner proof requires witnessed membership": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalOwnedBy witness arrow}
      -> source:AtlasTransposalElement source
      -> {atlasTransposalPreimage arrow (mapAtlasTransposalObject arrow source) == Just source} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard = observedOwnerInverse
""",
    "native transposal owner composition requires the first subtree certificate": r"""
{-@ proofGuard :: witness:AtlasWitness source -> first:AtlasTransposal source middle
      -> second:{AtlasTransposal middle target | TransposalOwnedBy (atlasTransposalTargetWitness witness first) second}
      -> {result:AtlasTransposal source target | TransposalOwnedBy witness result} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source middle -> AtlasTransposal middle target
  -> AtlasTransposal source target
proofGuard = observedOwnerComposite
""",
    "native transposal owner composition requires the second subtree certificate": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> first:{AtlasTransposal source middle | TransposalOwnedBy witness first}
      -> second:{AtlasTransposal middle target | atlasTransposalSourceOwner second == Nothing
           || atlasTransposalSourceOwner second == Just (atlasWitnessOwner (atlasTransposalTargetWitness witness first))}
      -> {result:AtlasTransposal source target | TransposalOwnedBy witness result} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source middle -> AtlasTransposal middle target
  -> AtlasTransposal source target
proofGuard = observedOwnerComposite
""",
    "native transposal owner composition requires the complete middle owner": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> first:{AtlasTransposal source middle | TransposalOwnedBy witness first}
      -> second:{AtlasTransposal middle target | TransposalCompatible second}
      -> {result:AtlasTransposal source target | TransposalOwnedBy witness result} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source middle -> AtlasTransposal middle target
  -> AtlasTransposal source target
proofGuard = observedOwnerComposite
""",
    "native transposal owner proof cannot prove false": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalOwnedBy witness arrow}
      -> source:{AtlasTransposalElement source | atlasTransposalElementValid witness source}
      -> {proof:() | False} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard = observedOwnerInverse
""",
    "native transposal tree target membership requires source membership": r"""
{-@ proofGuard :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> element:{AtlasTransposalElement source | atlasTransposalPathValid arrow element}
      -> {result:AtlasTransposalElement target |
           atlasTransposalElementValid (atlasTransposalTargetWitness witness arrow) result} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target
proofGuard = observedNativeTargetMap
""",
    "native transposal tree target membership requires path acceptance": r"""
{-@ proofGuard :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> element:{AtlasTransposalElement source | atlasTransposalElementValid witness element}
      -> {result:AtlasTransposalElement target |
           atlasTransposalElementValid (atlasTransposalTargetWitness witness arrow) result} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target
proofGuard = observedNativeTargetMap
""",
    "native transposal tree target witness retains the stored owner": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalTargetOwner arrow /= Nothing}
      -> {result:AtlasWitness target | atlasTransposalTargetOwner arrow /= Just (atlasWitnessOwner result)} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasWitness target
proofGuard = observedNativeTargetWitness
""",
    "native transposal tree target witness preserves identity-only owners": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalTargetOwner arrow == Nothing}
      -> {result:AtlasWitness target | atlasWitnessOwner result /= atlasWitnessOwner witness} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasWitness target
proofGuard = observedNativeTargetWitness
""",
    "native transposal tree target witness cannot substitute its input owner": r"""
{-@ proofGuard :: first:AtlasWitness source -> second:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalTargetOwner arrow == Nothing}
      -> {result:AtlasWitness target | atlasWitnessOwner result == atlasWitnessOwner first} @-}
proofGuard :: AtlasWitness source -> AtlasWitness source -> AtlasTransposal source target -> AtlasWitness target
proofGuard _ second = observedNativeTargetWitness second
""",
    "native transposal tree target validity cannot prove false": r"""
{-@ proofGuard :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> element:{AtlasTransposalElement source |
           atlasTransposalElementValid witness element && atlasTransposalPathValid arrow element}
      -> {proof:() | False} @-}
proofGuard :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard witness arrow source = observedNativeTargetMap witness arrow source `seq` ()
""",
    "native transposal target witness membership requires its source owner": r"""
{-@ proofGuard :: sourceWitness:AtlasWitness source -> hom:{AtlasHom source target | HomCompatible sourceWitness hom}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid sourceWitness sourceElement}
      -> {targetElement:AtlasTransposalElement target |
           atlasTransposalElementValid (atlasHomTargetWitness sourceWitness hom) targetElement} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source -> AtlasTransposalElement target
proofGuard = observedTargetMap
""",
    "native transposal target witness membership requires source membership": r"""
{-@ proofGuard :: sourceWitness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible sourceWitness hom && atlasHomSourceOwner sourceWitness hom == atlasWitnessOwner sourceWitness}
      -> sourceElement:AtlasTransposalElement source
      -> {targetElement:AtlasTransposalElement target |
           atlasTransposalElementValid (atlasHomTargetWitness sourceWitness hom) targetElement} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source -> AtlasTransposalElement target
proofGuard = observedTargetMap
""",

    "native transposal target witness retains the materialized owner": r"""
{-@ proofGuard :: sourceWitness:AtlasWitness source -> hom:AtlasHom source target
      -> {witness:AtlasWitness target | atlasWitnessOwner witness /= atlasHomTargetOwner sourceWitness hom} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasWitness target
proofGuard = observedHomTargetWitness
""",
    "native transposal target witness does not substitute owners": r"""
{-@ proofGuard :: sourceWitness:AtlasWitness source -> first:AtlasHom source target -> second:AtlasHom source target
      -> {witness:AtlasWitness target | atlasWitnessOwner witness == atlasHomTargetOwner sourceWitness first} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasHom source target -> AtlasWitness target
proofGuard sourceWitness _ second = observedHomTargetWitness sourceWitness second
""",
    "native transposal target witness cannot prove false": r"""
{-@ proofGuard :: sourceWitness:AtlasWitness source -> hom:AtlasHom source target -> {proof:() | False} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> ()
proofGuard sourceWitness hom = observedHomTargetWitness sourceWitness hom `seq` ()
""",

    "native transposal associativity retains raw map": native_law_guard(
        "observedNativeAssociativity", "mapAtlasTransposalObject (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement ==", "mapAtlasTransposalObject (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement /="),
    "native transposal associativity retains every inverse lookup": native_law_guard(
        "observedNativeAssociativity", "atlasTransposalPreimage (composeAtlasTransposals third (composeAtlasTransposals second first)) targetElement ==", "atlasTransposalPreimage (composeAtlasTransposals third (composeAtlasTransposals second first)) targetElement /="),
    "native transposal associativity retains source domain": native_law_guard(
        "observedNativeAssociativity", "(atlasTransposalSourceValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalSourceValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)", "not (atlasTransposalSourceValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalSourceValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)"),
    "native transposal associativity retains path acceptance": native_law_guard(
        "observedNativeAssociativity", "(atlasTransposalPathValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalPathValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)", "not (atlasTransposalPathValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalPathValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)"),
    "native transposal associativity retains source owner": native_law_guard(
        "observedNativeAssociativity", "atlasTransposalSourceOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) ==", "atlasTransposalSourceOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) /="),
    "native transposal associativity retains target owner": native_law_guard(
        "observedNativeAssociativity", "atlasTransposalTargetOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) ==", "atlasTransposalTargetOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) /="),
    "native transposal left identity requires identity evidence": native_law_guard(
        "observedNativeLeftIdentity", "identity == identityAtlasTransposal", "True"),
    "native transposal left identity retains the raw map": native_law_guard(
        "observedNativeLeftIdentity", "mapAtlasTransposalObject (composeAtlasTransposals identity arrow) sourceElement ==", "mapAtlasTransposalObject (composeAtlasTransposals identity arrow) sourceElement /="),
    "native transposal left identity retains every inverse lookup": native_law_guard(
        "observedNativeLeftIdentity", "atlasTransposalPreimage (composeAtlasTransposals identity arrow) targetElement ==", "atlasTransposalPreimage (composeAtlasTransposals identity arrow) targetElement /="),
    "native transposal left identity retains path acceptance": native_law_guard(
        "observedNativeLeftIdentity", "(atlasTransposalPathValid (composeAtlasTransposals identity arrow) sourceElement <=> atlasTransposalPathValid arrow sourceElement)", "not (atlasTransposalPathValid (composeAtlasTransposals identity arrow) sourceElement <=> atlasTransposalPathValid arrow sourceElement)"),
    "native transposal left identity retains the source owner": native_law_guard(
        "observedNativeLeftIdentity", "atlasTransposalSourceOwner (composeAtlasTransposals identity arrow) ==", "atlasTransposalSourceOwner (composeAtlasTransposals identity arrow) /="),
    "native transposal left identity retains the target owner": native_law_guard(
        "observedNativeLeftIdentity", "atlasTransposalTargetOwner (composeAtlasTransposals identity arrow) ==", "atlasTransposalTargetOwner (composeAtlasTransposals identity arrow) /="),
    "native transposal right identity requires identity evidence": native_law_guard(
        "observedNativeRightIdentity", "identity == identityAtlasTransposal", "True"),
    "native transposal right identity retains the raw map": native_law_guard(
        "observedNativeRightIdentity", "mapAtlasTransposalObject (composeAtlasTransposals arrow identity) sourceElement ==", "mapAtlasTransposalObject (composeAtlasTransposals arrow identity) sourceElement /="),
    "native transposal right identity retains every inverse lookup": native_law_guard(
        "observedNativeRightIdentity", "atlasTransposalPreimage (composeAtlasTransposals arrow identity) targetElement ==", "atlasTransposalPreimage (composeAtlasTransposals arrow identity) targetElement /="),
    "native transposal right identity retains path acceptance": native_law_guard(
        "observedNativeRightIdentity", "(atlasTransposalPathValid (composeAtlasTransposals arrow identity) sourceElement <=> atlasTransposalPathValid arrow sourceElement)", "not (atlasTransposalPathValid (composeAtlasTransposals arrow identity) sourceElement <=> atlasTransposalPathValid arrow sourceElement)"),
    "native transposal right identity retains the source owner": native_law_guard(
        "observedNativeRightIdentity", "atlasTransposalSourceOwner (composeAtlasTransposals arrow identity) ==", "atlasTransposalSourceOwner (composeAtlasTransposals arrow identity) /="),
    "native transposal right identity retains the target owner": native_law_guard(
        "observedNativeRightIdentity", "atlasTransposalTargetOwner (composeAtlasTransposals arrow identity) ==", "atlasTransposalTargetOwner (composeAtlasTransposals arrow identity) /="),
    "native transposal retains its path domain": native_transposal_guard(
        "atlasTransposalPathValid result == atlasHomSourceValid witness hom",
        "atlasTransposalPathValid result /= atlasHomSourceValid witness hom"),
    "native transposal owned composition requires the first source owner": native_owned_composition_guard(
        "atlasHomSourceOwner sourceWitness firstHom == atlasWitnessOwner sourceWitness"),
    "native transposal owned composition requires the second source owner": native_owned_composition_guard(
        "atlasHomSourceOwner (atlasHomTargetWitness sourceWitness firstHom) secondHom == atlasHomTargetOwner sourceWitness firstHom"),
    "native transposal owned composition requires source membership": native_owned_composition_guard(
        "atlasTransposalElementValid sourceWitness sourceElement"),
    "native transposal owned composition requires the first path domain": native_owned_composition_guard(
        "atlasTransposalPathValid first == atlasHomSourceValid sourceWitness firstHom"),
    "native transposal owned composition requires the second path domain": native_owned_composition_guard(
        "atlasTransposalPathValid second == atlasHomSourceValid (atlasHomTargetWitness sourceWitness firstHom) secondHom"),
    "native transposal owned composition requires the retained first map": native_owned_composition_guard(
        "mapAtlasTransposalObject first == mapAtlasHomObject sourceWitness firstHom"),

    "native transposal witnessed map requires owner agreement": r"""
{-@ proofGuard :: witness:AtlasWitness source -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid witness sourceElement}
      -> {targetElement:AtlasTransposalElement target | atlasHomTargetValid witness hom targetElement} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source
  -> AtlasTransposalElement target
proofGuard = observedWitnessedMap
""",
    "native transposal witnessed map requires source membership": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom && atlasHomSourceOwner witness hom == atlasWitnessOwner witness}
      -> sourceElement:AtlasTransposalElement source
      -> {targetElement:AtlasTransposalElement target | atlasHomTargetValid witness hom targetElement} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source
  -> AtlasTransposalElement target
proofGuard = observedWitnessedMap
""",
    "native transposal retains its materialized source domain": native_transposal_guard(
        "atlasTransposalSourceValid result == atlasHomSourceValid witness hom",
        "atlasTransposalSourceValid result /= atlasHomSourceValid witness hom"),
    "native transposal retains its materialized map": native_transposal_guard(
        "mapAtlasTransposalObject result == mapAtlasHomObject witness hom",
        "mapAtlasTransposalObject result /= mapAtlasHomObject witness hom"),
    "native transposal retains its supplied inverse": native_transposal_guard(
        "atlasTransposalPreimage result == backward", "atlasTransposalPreimage result /= backward"),
    "native transposal requires the witnessed source owner": native_transposal_guard(
        "atlasHomSourceOwner witness hom == atlasWitnessOwner witness", "True"),
    "native transposal retains the witnessed source owner": native_transposal_guard(
        "atlasTransposalSourceOwner result == Just (atlasWitnessOwner witness)",
        "atlasTransposalSourceOwner result /= Just (atlasWitnessOwner witness)"),
    "native transposal retains the materialized target owner": native_transposal_guard(
        "atlasTransposalTargetOwner result == Just (atlasHomTargetOwner witness hom)",
        "atlasTransposalTargetOwner result /= Just (atlasHomTargetOwner witness hom)"),
    "native transposal element requires witnessed source validity": r"""
{-@ proofGuard :: witness:AtlasWitness object
      -> source:PageElement (AtlasObjectPaginationScope object) cell
      -> {result:AtlasTransposalElement object | atlasTransposalElementValid witness result} @-}
proofGuard :: AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> AtlasTransposalElement object
proofGuard = atlasTransposalElement
""",
    "native transposal element retains the witnessed occurrence": r"""
{-@ proofGuard :: witness:AtlasWitness object
      -> source:{PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid witness source}
      -> {result:AtlasTransposalElement object |
           transposalElementSource result /= SomePageElement (normalizeAtlasWitnessElement witness source)} @-}
proofGuard :: AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> AtlasTransposalElement object
proofGuard = observedNativeElement
""",
    "native transposal element cannot substitute a witness": r"""
{-@ proofGuard :: first:AtlasWitness object -> second:AtlasWitness object
      -> source:{PageElement (AtlasObjectPaginationScope object) cell | atlasWitnessElementValid second source}
      -> {result:AtlasTransposalElement object | atlasTransposalElementValid first result} @-}
proofGuard :: AtlasWitness object -> AtlasWitness object -> PageElement (AtlasObjectPaginationScope object) cell
  -> AtlasTransposalElement object
proofGuard _ second source = observedNativeElement second source
""",
    "native transposal rejects unchecked order preservation": r"""
proofGuard :: AtlasTransposal source target -> OrderedAtlasTransposal source target
proofGuard transposal = orderedAtlasTransposal transposal (\_ _ -> ())
""",
    "native transposal rejects an unchecked inverse": r"""
{-@ proofGuard :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | atlasHomSourceOwner witness hom == atlasWitnessOwner witness}
      -> backward:(targetElement:AtlasTransposalElement target
           -> Maybe ({sourceElement:AtlasTransposalElement source |
                atlasHomTargetValid witness hom targetElement => atlasHomSourceValid witness hom sourceElement}))
      -> AtlasTransposal source target @-}
proofGuard :: AtlasWitness source -> AtlasHom source target
  -> (AtlasTransposalElement target -> Maybe (AtlasTransposalElement source)) -> AtlasTransposal source target
proofGuard witness hom backward = observedNative witness hom backward (const ())
""",
    "native transposal source validity cannot prove false": r"""
{-@ proofGuard :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> sourceElement:{AtlasTransposalElement source | atlasHomSourceValid witness hom sourceElement}
      -> {proof:() | False} @-}
proofGuard :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source -> ()
proofGuard _ _ _ = ()
""",
    "native transposal inverse requires path validity": r"""
{-@ proofGuard :: transposal:AtlasTransposal source target
      -> sourceElement:AtlasTransposalElement source
      -> {atlasTransposalPreimage transposal (mapAtlasTransposalObject transposal sourceElement)
            == Just sourceElement} @-}
proofGuard :: AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard = atlasTransposalLeftInverse
""",
    "native transposal source domain does not replace path validity": r"""
{-@ proofGuard :: transposal:AtlasTransposal source target
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalSourceValid transposal sourceElement}
      -> {atlasTransposalPreimage transposal (mapAtlasTransposalObject transposal sourceElement)
            == Just sourceElement} @-}
proofGuard :: AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard = atlasTransposalLeftInverse
""",
    "native transposal path validity cannot prove false": r"""
{-@ proofGuard :: transposal:AtlasTransposal source target
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalPathValid transposal sourceElement}
      -> {proof:() | False} @-}
proofGuard :: AtlasTransposal source target -> AtlasTransposalElement source -> ()
proofGuard _ _ = ()
""",
    "native transposal composition requires the second domain": r"""
{-@ proofGuard :: second:AtlasTransposal middle target
      -> first:AtlasTransposal source middle
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalPathValid first sourceElement}
      -> {atlasTransposalPreimage (composeAtlasTransposals second first)
           (mapAtlasTransposalObject (composeAtlasTransposals second first) sourceElement)
             == Just sourceElement} @-}
proofGuard :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> ()
proofGuard second first source = atlasTransposalLeftInverse (composeAtlasTransposals second first) source
""",
    "native transposal composition requires the first domain": r"""
{-@ proofGuard :: second:AtlasTransposal middle target
      -> first:AtlasTransposal source middle
      -> sourceElement:{AtlasTransposalElement source |
           atlasTransposalPathValid second (mapAtlasTransposalObject first sourceElement)}
      -> {atlasTransposalPreimage (composeAtlasTransposals second first)
           (mapAtlasTransposalObject (composeAtlasTransposals second first) sourceElement)
             == Just sourceElement} @-}
proofGuard :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> ()
proofGuard second first source = atlasTransposalLeftInverse (composeAtlasTransposals second first) source
""",
    "native transposal composition preserves every raw inverse result": r"""
{-@ proofGuard :: second:AtlasTransposal middle target -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {result:Maybe (AtlasTransposalElement source) |
           result /= composePartialInverses (atlasTransposalPreimage first) (atlasTransposalPreimage second) targetElement} @-}
proofGuard :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> Maybe (AtlasTransposalElement source)
proofGuard = observedNativeLookup
""",
    "native transposal composition preserves the raw map": r"""
{-@ proofGuard :: second:AtlasTransposal middle target -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source
      -> {result:AtlasTransposalElement target |
           result /= mapAtlasTransposalObject second (mapAtlasTransposalObject first sourceElement)} @-}
proofGuard :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target
proofGuard = observedNativeMap
""",
    "native transposal identity preserves raw inverse results": r"""
{-@ proofGuard :: identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> sourceElement:AtlasTransposalElement object
      -> {atlasTransposalPreimage identity sourceElement == Nothing} @-}
proofGuard :: AtlasTransposal object object -> AtlasTransposalElement object -> ()
proofGuard = observedNativeIdentity
""",
}

TRANSPOSAL_OBJECTS_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalObjectsPublicGuard where
import Atlas (AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionElement)
import Atlas.Witness (AtlasOwner, atlasOwner, AtlasObjectEquality, AtlasWitnessData, atlasWitnessOwner)
import AtlasTransposal.Objects
import AtlasTransposal.Element (TransposalElementData, transposalElementValid, transposalElementSource)
import PageElements.Structure (SomePageElement)

{-@ observedObjects :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {objects:TransposalObjects sa ss sd ta ts td |
           transposalObjectsSourceOwner objects == atlasOwner (atlasMorphismSource action)
           && transposalObjectsTargetOwner objects == atlasOwner (atlasMorphismTarget action)} @-}
observedObjects :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> TransposalObjects sa ss sd ta ts td
observedObjects action = transposalObjects action (mapAtlasMorphismActionElement action) (\_ -> ())

{-@ observedObjectAgreement :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> objectMap:(SomePageElement ss -> SomePageElement ts)
      -> (source:SomePageElement ss -> {mapAtlasMorphismActionElement action source == objectMap source})
      -> {objects:TransposalObjects sa ss sd ta ts td | transposalObjectsElement objects == objectMap} @-}
observedObjectAgreement :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (SomePageElement ss -> SomePageElement ts) -> (SomePageElement ss -> ())
  -> TransposalObjects sa ss sd ta ts td
observedObjectAgreement = transposalObjects

{-@ observedRawElement :: objects:TransposalObjects sa ss sd ta ts td
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           transposalElementSource target == transposalObjectsElement objects (transposalElementSource source)} @-}
observedRawElement :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
observedRawElement = transposalObjectsMap

{-@ observedSourceOwner :: objects:TransposalObjects sa ss sd ta ts td
      -> {owner:AtlasOwner | owner == transposalObjectsSourceOwner objects} @-}
observedSourceOwner :: TransposalObjects sa ss sd ta ts td -> AtlasOwner
observedSourceOwner objects = withTransposalObjects objects (\source _ _ -> atlasOwner source)

{-@ observedTargetOwner :: objects:TransposalObjects sa ss sd ta ts td
      -> {owner:AtlasOwner | owner == transposalObjectsTargetOwner objects} @-}
observedTargetOwner :: TransposalObjects sa ss sd ta ts td -> AtlasOwner
observedTargetOwner objects = withTransposalObjects objects (\_ target _ -> atlasOwner target)

{-@ observedTargetWitness :: AtlasObjectEquality target ta ts td -> objects:TransposalObjects sa ss sd ta ts td
      -> {witness:AtlasWitnessData target ta ts td | atlasWitnessOwner witness == transposalObjectsTargetOwner objects} @-}
observedTargetWitness :: AtlasObjectEquality target ta ts td -> TransposalObjects sa ss sd ta ts td
  -> AtlasWitnessData target ta ts td
observedTargetWitness = transposalObjectsTargetWitness

{-@ observedObjectsMap :: objects:TransposalObjects sa ss sd ta ts td
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           (transposalObjectsSource objects source => transposalObjectsTarget objects target)
           && target == transposalObjectsMap objects source} @-}
observedObjectsMap :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
observedObjectsMap objects source = withTransposalObjects objects (\_ _ forward -> forward source)
"""
TRANSPOSAL_OBJECTS_PUBLIC_GUARDS = {
    "transposal materialization requires object-map agreement evidence": r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> objectMap:(SomePageElement ss -> SomePageElement ts)
      -> (SomePageElement ss -> ())
      -> TransposalObjects sa ss sd ta ts td @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (SomePageElement ss -> SomePageElement ts) -> (SomePageElement ss -> ())
  -> TransposalObjects sa ss sd ta ts td
proofGuard = observedObjectAgreement
""",
    "transposal materialization retains the raw element observation": r"""
{-@ proofGuard :: objects:TransposalObjects sa ss sd ta ts td
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           transposalElementSource target /= transposalObjectsElement objects (transposalElementSource source)} @-}
proofGuard :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
proofGuard = observedRawElement
""",
    "transposal materialization target witness retains its owner": r"""
{-@ proofGuard :: AtlasObjectEquality target ta ts td -> objects:TransposalObjects sa ss sd ta ts td
      -> {witness:AtlasWitnessData target ta ts td | atlasWitnessOwner witness /= transposalObjectsTargetOwner objects} @-}
proofGuard :: AtlasObjectEquality target ta ts td -> TransposalObjects sa ss sd ta ts td -> AtlasWitnessData target ta ts td
proofGuard = observedTargetWitness
""",
    "transposal materialization target witness does not substitute owners": r"""
{-@ proofGuard :: AtlasObjectEquality target ta ts td -> first:TransposalObjects sa ss sd ta ts td
      -> second:TransposalObjects sa ss sd ta ts td
      -> {witness:AtlasWitnessData target ta ts td | atlasWitnessOwner witness == transposalObjectsTargetOwner first} @-}
proofGuard :: AtlasObjectEquality target ta ts td -> TransposalObjects sa ss sd ta ts td
  -> TransposalObjects sa ss sd ta ts td -> AtlasWitnessData target ta ts td
proofGuard equality _ second = observedTargetWitness equality second
""",

    "transposal materialization construction retains its source owner": r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {objects:TransposalObjects sa ss sd ta ts td |
           transposalObjectsSourceOwner objects /= atlasOwner (atlasMorphismSource action)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> TransposalObjects sa ss sd ta ts td
proofGuard = observedObjects
""",
    "transposal materialization construction retains its target owner": r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {objects:TransposalObjects sa ss sd ta ts td |
           transposalObjectsTargetOwner objects /= atlasOwner (atlasMorphismTarget action)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> TransposalObjects sa ss sd ta ts td
proofGuard = observedObjects
""",
    "transposal materialization elimination retains its source owner": r"""
{-@ proofGuard :: objects:TransposalObjects sa ss sd ta ts td
      -> {owner:AtlasOwner | owner /= transposalObjectsSourceOwner objects} @-}
proofGuard :: TransposalObjects sa ss sd ta ts td -> AtlasOwner
proofGuard = observedSourceOwner
""",
    "transposal materialization elimination retains its target owner": r"""
{-@ proofGuard :: objects:TransposalObjects sa ss sd ta ts td
      -> {owner:AtlasOwner | owner /= transposalObjectsTargetOwner objects} @-}
proofGuard :: TransposalObjects sa ss sd ta ts td -> AtlasOwner
proofGuard = observedTargetOwner
""",
    "transposal materialization retains its exact object map": r"""
{-@ proofGuard :: objects:TransposalObjects sa ss sd ta ts td
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td | target /= transposalObjectsMap objects source} @-}
proofGuard :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
proofGuard = observedObjectsMap
""",
    "transposal materialization requires the source domain for target validity": r"""
{-@ proofGuard :: objects:TransposalObjects sa ss sd ta ts td
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td | transposalObjectsTarget objects target} @-}
proofGuard :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
proofGuard = observedObjectsMap
""",
}

TRANSPOSAL_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalActionPublicGuard where
import Atlas (Atlas)
import Atlas.Witness (AtlasWitnessData, atlasOwner, withAtlasWitnessData)
import AtlasTransposal.Element (TransposalElementData, transposalElementValid)
import AtlasTransposal.Action
import DomanialInsertion.Core (DomanialInsertion (..), composePartialInverses)

{-@ observedWitnessedComposition :: witness:AtlasWitnessData object a s d -> source:TransposalElementData a s d
      -> {result:TransposalElementData a s d | result == source} @-}
observedWitnessedComposition :: AtlasWitnessData object a s d -> TransposalElementData a s d -> TransposalElementData a s d
observedWitnessedComposition witness source =
  withAtlasWitnessData witness $ \_ firstOwner ->
    withAtlasWitnessData witness $ \_ secondOwner ->
      let first = identityTransposalAction firstOwner
          second = identityTransposalAction secondOwner
      in identityTransposalActionRetains firstOwner source `seq`
        identityTransposalActionRetains secondOwner source `seq`
        composeTransposalActionsMap second first source `seq`
        mapTransposalAction (composeTransposalActions second first) source

{-@ observedAction :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> forward:(source:TransposalElementData sa ss sd
           -> {target:TransposalElementData ta ts td | transposalElementValid sourceOwner source => transposalElementValid targetOwner target})
      -> backward:(target:TransposalElementData ta ts td
           -> Maybe ({source:TransposalElementData sa ss sd | transposalElementValid targetOwner target => transposalElementValid sourceOwner source}))
      -> (source:{TransposalElementData sa ss sd | transposalElementValid sourceOwner source}
           -> {backward (forward source) == Just source})
      -> {action:TransposalAction sa ss sd so sf ta ts td to tf |
           transposalActionSource action == sourceOwner && transposalActionTarget action == targetOwner
           && mapTransposalAction action == forward && transposalActionPreimage action == backward} @-}
observedAction :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (TransposalElementData sa ss sd -> TransposalElementData ta ts td)
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (TransposalElementData sa ss sd -> ()) -> TransposalAction sa ss sd so sf ta ts td to tf
observedAction = transposalAction

{-@ observedInsertion :: action:TransposalAction sa ss sd so sf ta ts td to tf
      -> {insertion:DomanialInsertion
           ({source:TransposalElementData sa ss sd | transposalElementValid (transposalActionSource action) source})
           ({target:TransposalElementData ta ts td | transposalElementValid (transposalActionTarget action) target}) |
           applyInsertion insertion == mapTransposalAction action && preimage insertion == transposalActionPreimage action} @-}
observedInsertion :: TransposalAction sa ss sd so sf ta ts td to tf
  -> DomanialInsertion (TransposalElementData sa ss sd) (TransposalElementData ta ts td)
observedInsertion = transposalActionInsertion

{-@ observedForward :: action:TransposalAction sa ss sd so sf ta ts td to tf
      -> source:{TransposalElementData sa ss sd | transposalElementValid (transposalActionSource action) source}
      -> {target:TransposalElementData ta ts td | transposalElementValid (transposalActionTarget action) target} @-}
observedForward :: TransposalAction sa ss sd so sf ta ts td to tf
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
observedForward action source = mapTransposalAction action source

{-@ observedPreimage :: action:TransposalAction sa ss sd so sf ta ts td to tf
      -> target:{TransposalElementData ta ts td | transposalElementValid (transposalActionTarget action) target}
      -> Maybe ({source:TransposalElementData sa ss sd | transposalElementValid (transposalActionSource action) source}) @-}
observedPreimage :: TransposalAction sa ss sd so sf ta ts td to tf
  -> TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd)
observedPreimage action target = transposalActionPreimage action target

{-@ observedComposition :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> {action:TransposalAction sa ss sd so sf ta ts td to tf |
           transposalActionSource action == transposalActionSource first
           && transposalActionTarget action == transposalActionTarget second} @-}
observedComposition :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalAction sa ss sd so sf ta ts td to tf
observedComposition = composeTransposalActions

{-@ observedCompositePreimage :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> target:TransposalElementData ta ts td
      -> {result:Maybe (TransposalElementData sa ss sd) |
           result == composePartialInverses (transposalActionPreimage first) (transposalActionPreimage second) target} @-}
observedCompositePreimage :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalElementData ta ts td
  -> Maybe (TransposalElementData sa ss sd)
observedCompositePreimage second first target = composeTransposalActionsPreimage second first target `seq`
  transposalActionPreimage (composeTransposalActions second first) target

{-@ observedCompositeMap :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           target == mapTransposalAction second (mapTransposalAction first source)} @-}
observedCompositeMap :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalElementData sa ss sd
  -> TransposalElementData ta ts td
observedCompositeMap second first source = composeTransposalActionsMap second first source `seq`
  mapTransposalAction (composeTransposalActions second first) source

{-@ observedIdentity :: owner:Atlas a s d o f -> source:TransposalElementData a s d
      -> {target:TransposalElementData a s d | target == source} @-}
observedIdentity :: Atlas a s d o f -> TransposalElementData a s d -> TransposalElementData a s d
observedIdentity owner source = identityTransposalActionRetains owner source `seq`
  mapTransposalAction (identityTransposalAction owner) source
"""


def transposal_action_guard(old, new):
    contract = "{-@ observedAction" + TRANSPOSAL_ACTION_PUBLIC_SOURCE.split("{-@ observedAction", 1)[1].split("\n\n{-@ observedInsertion", 1)[0]
    assert old in contract
    return contract.replace(old, new, 1).replace("observedAction", "proofGuard").replace("proofGuard = transposalAction", "proofGuard = observedAction")


TRANSPOSAL_ACTION_PUBLIC_GUARDS = {
    "owned transposal action composes independently eliminated owners": r"""
{-@ proofGuard :: witness:AtlasWitnessData object a s d -> source:TransposalElementData a s d
      -> {result:TransposalElementData a s d | result /= source} @-}
proofGuard :: AtlasWitnessData object a s d -> TransposalElementData a s d -> TransposalElementData a s d
proofGuard = observedWitnessedComposition
""",
    "owned transposal action requires forward validity": transposal_action_guard(
        "transposalElementValid sourceOwner source => transposalElementValid targetOwner target", "True"),
    "owned transposal action requires inverse result validity": transposal_action_guard(
        "transposalElementValid targetOwner target => transposalElementValid sourceOwner source", "True"),
    "owned transposal action requires its left inverse": transposal_action_guard(
        "{backward (forward source) == Just source}", "()"),
    "owned transposal action retains its source owner": transposal_action_guard(
        "transposalActionSource action == sourceOwner", "transposalActionSource action /= sourceOwner"),
    "owned transposal action retains its target owner": transposal_action_guard(
        "transposalActionTarget action == targetOwner", "transposalActionTarget action /= targetOwner"),
    "owned transposal action retains its raw map": transposal_action_guard(
        "mapTransposalAction action == forward", "mapTransposalAction action /= forward"),
    "owned transposal action retains its raw inverse": transposal_action_guard(
        "transposalActionPreimage action == backward", "transposalActionPreimage action /= backward"),
    "owned transposal action requires the actual middle owner": r"""
proofGuard :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalAction sa ss sd so sf ta ts td to tf
proofGuard = observedComposition
""",
    "owned transposal action restricts the inverse law to its source domain": r"""
proofGuard :: TransposalAction sa ss sd so sf ta ts td to tf -> TransposalElementData sa ss sd -> ()
proofGuard = transposalActionLeftInverse
""",
    "owned transposal action retains the inverse law": r"""
{-@ proofGuard :: action:TransposalAction sa ss sd so sf ta ts td to tf
      -> source:{TransposalElementData sa ss sd | transposalElementValid (transposalActionSource action) source}
      -> {transposalActionPreimage action (mapTransposalAction action source) /= Just source} @-}
proofGuard :: TransposalAction sa ss sd so sf ta ts td to tf -> TransposalElementData sa ss sd -> ()
proofGuard = transposalActionLeftInverse
""",
    "owned transposal action retains every composed raw lookup": r"""
{-@ proofGuard :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> target:TransposalElementData ta ts td
      -> {result:Maybe (TransposalElementData sa ss sd) |
           result /= composePartialInverses (transposalActionPreimage first) (transposalActionPreimage second) target} @-}
proofGuard :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalElementData ta ts td
  -> Maybe (TransposalElementData sa ss sd)
proofGuard = observedCompositePreimage
""",
    "owned transposal action retains its composed raw map": r"""
{-@ proofGuard :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           target /= mapTransposalAction second (mapTransposalAction first source)} @-}
proofGuard :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalElementData sa ss sd
  -> TransposalElementData ta ts td
proofGuard = observedCompositeMap
""",
    "owned transposal action retains raw identity": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> source:TransposalElementData a s d
      -> {target:TransposalElementData a s d | target /= source} @-}
proofGuard :: Atlas a s d o f -> TransposalElementData a s d -> TransposalElementData a s d
proofGuard = observedIdentity
""",
}


TRANSPOSAL_ELEMENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransposalElementPublicGuard where
import Atlas (Atlas, atlasPageElements, normalizeAtlasElement)
import Atlas.Witness (atlasOwner)
import AtlasTransposal.Element
import PageElements (pageElementTraceValid)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ observedOwnerTransfer :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> element:{TransposalElementData a s d | transposalElementValid first element}
      -> {result:TransposalElementData a s d | result == element && transposalElementValid second result} @-}
observedOwnerTransfer :: Atlas a s d o f -> Atlas a s d o2 f2
  -> TransposalElementData a s d -> TransposalElementData a s d
observedOwnerTransfer first second element = transposalOwnersAgree first second element `seq` element

{-@ observedElement :: owner:Atlas a s d o f
      -> source:{PageElement s object | pageElementTraceValid (atlasPageElements owner) source}
      -> {element:TransposalElementData a s d | transposalElementValid owner element
           && transposalElementSource element == SomePageElement (normalizeAtlasElement owner source)} @-}
observedElement :: Atlas a s d o f -> PageElement s object -> TransposalElementData a s d
observedElement = transposalElementAt

{-@ observedSource :: owner:Atlas a s d o f
      -> element:{TransposalElementData a s d | transposalElementValid owner element}
      -> {source:SomePageElement s | source == transposalElementSource element} @-}
observedSource :: Atlas a s d o f -> TransposalElementData a s d -> SomePageElement s
observedSource owner element = withTransposalElementOf owner element SomePageElement

{-@ observedNormalized :: owner:Atlas a s d o f
      -> element:{TransposalElementData a s d | transposalElementValid owner element}
      -> {answer:Bool | answer} @-}
observedNormalized :: Atlas a s d o f -> TransposalElementData a s d -> Bool
observedNormalized owner element = withTransposalElementOf owner element
  (\source -> normalizeAtlasElement owner source == source)

{-@ observedValid :: owner:Atlas a s d o f
      -> element:{TransposalElementData a s d | transposalElementValid owner element}
      -> {answer:Bool | answer} @-}
observedValid :: Atlas a s d o f -> TransposalElementData a s d -> Bool
observedValid owner element = withTransposalElementOf owner element
  (pageElementTraceValid (atlasPageElements owner))
"""
TRANSPOSAL_ELEMENT_PUBLIC_GUARDS = {
    "transposal owner transfer requires complete owner equality": r"""
{-@ proofGuard :: first:Atlas a s d o f -> second:Atlas a s d o2 f2
      -> element:{TransposalElementData a s d | transposalElementValid first element}
      -> {result:TransposalElementData a s d | result == element && transposalElementValid second result} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2
  -> TransposalElementData a s d -> TransposalElementData a s d
proofGuard = observedOwnerTransfer
""",
    "transposal owner transfer requires source membership": r"""
{-@ proofGuard :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> element:TransposalElementData a s d
      -> {result:TransposalElementData a s d | result == element && transposalElementValid second result} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2
  -> TransposalElementData a s d -> TransposalElementData a s d
proofGuard = observedOwnerTransfer
""",
    "transposal elements require an owning valid source": r"""
proofGuard :: Atlas a s d o f -> PageElement s object -> TransposalElementData a s d
proofGuard = observedElement
""",
    "transposal elements retain the actual owner": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> other:Atlas a s d o f
      -> source:{PageElement s object | pageElementTraceValid (atlasPageElements owner) source}
      -> {element:TransposalElementData a s d | transposalElementValid other element} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o f -> PageElement s object -> TransposalElementData a s d
proofGuard owner _ = observedElement owner
""",
    "transposal elements retain the normalized source": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | pageElementTraceValid (atlasPageElements owner) source}
      -> {element:TransposalElementData a s d |
           transposalElementSource element /= SomePageElement (normalizeAtlasElement owner source)} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> TransposalElementData a s d
proofGuard = observedElement
""",
    "transposal elements require validity for elimination": r"""
proofGuard :: Atlas a s d o f -> TransposalElementData a s d -> SomePageElement s
proofGuard = observedSource
""",
    "transposal elements expose the exact stored occurrence": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{TransposalElementData a s d | transposalElementValid owner element}
      -> {source:SomePageElement s | source /= transposalElementSource element} @-}
proofGuard :: Atlas a s d o f -> TransposalElementData a s d -> SomePageElement s
proofGuard = observedSource
""",
    "transposal elements expose normalization evidence": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{TransposalElementData a s d | transposalElementValid owner element}
      -> {answer:Bool | not answer} @-}
proofGuard :: Atlas a s d o f -> TransposalElementData a s d -> Bool
proofGuard = observedNormalized
""",
    "transposal elements expose owning validity evidence": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{TransposalElementData a s d | transposalElementValid owner element}
      -> {answer:Bool | not answer} @-}
proofGuard :: Atlas a s d o f -> TransposalElementData a s d -> Bool
proofGuard = observedValid
""",
}


DOMINC_MORPHISM_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module InclusionMorphismPublicGuard where
import Atlas
  ( Atlas, AtlasMorphismAction, AtlasObjectMap, AtlasMappedObject
  , atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, atlasPageElements, mapPrimitiveElement )
import Coalition.Element
  ( CoalitionData, coalitionElementAt, coalitionElementReaches, coalitionElementValid, coalitionElementSource )
import DomanialInclusion.Action (constantComponentInsertion)
import DomanialInclusion.Morphism (coalitionMorphismAction)
import DomanialInclusion.Data (DominionCellData)
import DomanialInclusion.Presentation (DominionAtlas, DominionPaginationScope, dominionAtlas)
import PageElements (PageElement, pageElementTraceValid, originPageElement)
import PageElements.Structure (SomePageElement (..), somePageElementPrecedes, somePageElementTransported)
{-@ observedMorphism :: witness:AtlasObjectMap objectMap
      -> sourceOwner:DominionAtlas owner a
      -> targetAtlas:Atlas atlasScope scope cellData origin final
      -> target:{PageElement scope targetObject | pageElementTraceValid (atlasPageElements targetAtlas) target}
      -> mapObject:(forall object. PageElement (DominionPaginationScope a) object
           -> {occurrence:PageElement scope (AtlasMappedObject objectMap object) |
                pageElementTraceValid (atlasPageElements targetAtlas) occurrence
                && SomePageElement occurrence == SomePageElement target})
      -> forward:(a -> {element:CoalitionData atlasScope scope cellData |
           coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element target})
      -> backward:(forall object. PageElement scope object -> cellData object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement scope object |
           pageElementTraceValid (atlasPageElements targetAtlas) occurrence
           && SomePageElement occurrence == SomePageElement target}
           -> value:a -> {backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value})
      -> pageLaw:(sourceValue:SomePageElement (DominionPaginationScope a)
           -> targetValue:{SomePageElement (DominionPaginationScope a) |
                somePageElementPrecedes sourceValue targetValue
                && somePageElementTransported sourceValue targetValue}
           -> {somePageElementPrecedes
                 (mapPrimitiveElement witness (dominionAtlas sourceOwner) targetAtlas mapObject sourceValue)
                 (mapPrimitiveElement witness (dominionAtlas sourceOwner) targetAtlas mapObject targetValue)
               && somePageElementTransported
                 (mapPrimitiveElement witness (dominionAtlas sourceOwner) targetAtlas mapObject sourceValue)
                 (mapPrimitiveElement witness (dominionAtlas sourceOwner) targetAtlas mapObject targetValue)})
      -> {action:AtlasMorphismAction objectMap owner atlasScope (DominionPaginationScope a) scope
           (DominionCellData a) cellData () () origin final |
           atlasMorphismSource action == dominionAtlas sourceOwner
           && atlasMorphismTarget action == targetAtlas
           && atlasMorphismObjectMapWitness action == witness
           && mapAtlasMorphismActionObject action == mapObject
           && mapAtlasMorphismActionComponent action
                == constantComponentInsertion witness sourceOwner targetAtlas target mapObject forward backward leftInverse} @-}
observedMorphism :: AtlasObjectMap objectMap
  -> DominionAtlas owner a
  -> Atlas atlasScope scope cellData origin final
  -> PageElement scope targetObject
  -> (forall object. PageElement (DominionPaginationScope a) object -> PageElement scope (AtlasMappedObject objectMap object))
  -> (a -> CoalitionData atlasScope scope cellData)
  -> (forall object. PageElement scope object -> cellData object -> Maybe a)
  -> (forall object. PageElement scope object -> a -> ())
  -> (SomePageElement (DominionPaginationScope a) -> SomePageElement (DominionPaginationScope a) -> ())
  -> AtlasMorphismAction objectMap owner atlasScope (DominionPaginationScope a) scope
       (DominionCellData a) cellData () () origin final
observedMorphism = coalitionMorphismAction
"""

def inclusion_morphism_guard(old, new):
    contract = "{-@ observedMorphism" + DOMINC_MORPHISM_PUBLIC_SOURCE.split("{-@ observedMorphism", 1)[1]
    assert old in contract
    return contract.replace(old, new, 1).replace("observedMorphism", "proofGuard").replace(
        "proofGuard = coalitionMorphismAction", "proofGuard = observedMorphism")


DOMINC_MORPHISM_PUBLIC_GUARDS = {
    "inclusion morphism assembly requires checked inverse evidence": inclusion_morphism_guard(
        "{backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value}", "()"),
    "inclusion morphism assembly requires a valid owning target": inclusion_morphism_guard(
        "{PageElement scope targetObject | pageElementTraceValid (atlasPageElements targetAtlas) target}",
        "PageElement scope targetObject"),
    "inclusion morphism assembly requires a constant object action": inclusion_morphism_guard(
        "&& SomePageElement occurrence == SomePageElement target", ""),
    "inclusion morphism assembly retains its source owner": inclusion_morphism_guard(
        "atlasMorphismSource action == dominionAtlas sourceOwner", "atlasMorphismSource action /= dominionAtlas sourceOwner"),
    "inclusion morphism assembly retains its target owner": inclusion_morphism_guard(
        "atlasMorphismTarget action == targetAtlas", "atlasMorphismTarget action /= targetAtlas"),
    "inclusion morphism assembly retains its object callback": inclusion_morphism_guard(
        "mapAtlasMorphismActionObject action == mapObject", "mapAtlasMorphismActionObject action /= mapObject"),
    "inclusion morphism assembly retains its entire component callback": inclusion_morphism_guard(
        "== constantComponentInsertion witness", "/= constantComponentInsertion witness"),
}
_page_law_start = DOMINC_MORPHISM_PUBLIC_SOURCE.index("      -> pageLaw:")
_page_law_end = DOMINC_MORPHISM_PUBLIC_SOURCE.index("      -> {action:", _page_law_start)
DOMINC_MORPHISM_PUBLIC_GUARDS[
    "inclusion morphism assembly requires a checked page law"] = inclusion_morphism_guard(
        DOMINC_MORPHISM_PUBLIC_SOURCE[_page_law_start:_page_law_end],
        "      -> pageLaw:(SomePageElement (DominionPaginationScope a) -> SomePageElement (DominionPaginationScope a) -> ())\n")

DOMINC_DATA_GUARDS = {
    "constant Dominion preserves the supplied forward rank": """
{-@ proofGuard :: owner:Dominion a -> value:a
      -> {result:Natural | result /= rank owner value} @-}
proofGuard :: Dominion a -> a -> Natural
proofGuard owner value = rank (constantDominion owner) (dominionCellData value)
""",
    "constant Dominion preserves successful decoding outside its rank image too": """
{-@ proofGuard :: owner:Dominion a -> index:{Natural | unrank owner index /= Nothing}
      -> {result:Maybe (DominionCellData a object) | result == Nothing} @-}
proofGuard :: Dominion a -> Natural -> Maybe (DominionCellData a object)
proofGuard owner index = unrank (constantDominion owner) index
""",
    "constant cell insertion cannot change a datum": """
{-@ proofGuard :: datum:DominionCellData a object
      -> {result:DominionCellData a object | result /= datum} @-}
proofGuard :: DominionCellData a object -> DominionCellData a object
proofGuard datum = applyInsertion identityDominionCellInsertion datum
""",
    "constant cell insertion cannot discard its inverse": """
{-@ proofGuard :: datum:DominionCellData a object
      -> {result:Maybe (DominionCellData a object) | result == Nothing} @-}
proofGuard :: DominionCellData a object -> Maybe (DominionCellData a object)
proofGuard datum = preimage identityDominionCellInsertion datum
""",
}

DOMINC_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/LiquidInternal.hs"
DOMINC_GUARDS = {
    "Dominion coalition counit requires its owning validity": """
{-@ proofGuard :: DominionAtlas owner a
      -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> a @-}
proofGuard :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> a
proofGuard owner = applyInsertion (dominionCoalitionCounit owner)
""",
    "Dominion coalition isomorphism requires its owning validity": """
{-@ proofGuard :: DominionAtlas owner a
      -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> () @-}
proofGuard :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ()
proofGuard = coaDomIncIsoLeftInverse
""",
    "Dominion coalition counit requires the canonical origin": """
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> {element:CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           coalitionElementValid (dominionAtlas owner) element} -> a @-}
proofGuard :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> a
proofGuard owner = applyInsertion (dominionCoalitionCounit owner)
""",
    "Dominion coalition counit cannot discard its inverse": """
{-@ proofGuard :: owner:DominionAtlas ownerScope a
      -> element:{CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid owner element}
      -> {result:Maybe (CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a)) |
           result == Nothing} @-}
proofGuard :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
  -> Maybe (CoalitionData owner (DominionPaginationScope a) (DominionCellData a))
proofGuard owner element = dominionCoalitionReconstruct owner element `seq`
  preimage (dominionCoalitionCounit owner) (applyInsertion (dominionCoalitionCounit owner) element)
""",
    "Dominion coalition construction retains the original value": """
{-@ proofGuard :: DominionAtlas owner a -> value:a -> {result:a | result /= value} @-}
proofGuard :: DominionAtlas owner a -> a -> a
proofGuard owner value = coalitionValue (dominionCoalitionElement owner value)
""",
    "Dominion coalition unit cannot discard its inverse": """
{-@ proofGuard :: DominionAtlas owner a -> a -> {result:Maybe a | result == Nothing} @-}
proofGuard :: DominionAtlas owner a -> a -> Maybe a
proofGuard owner value = dominionCoalitionRoundTrip owner value `seq`
  preimage (dominionCoalitionUnit owner) (applyInsertion (dominionCoalitionUnit owner) value)
""",
    "one-page coverage requires a one-page owner": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> CoverageWitness a s d @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
proofGuard = onePageCoverage
""",
    "one-page coverage requires an owning trace": """
{-@ proofGuard :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:PageElement s object
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> CoverageWitness a s d @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
proofGuard = onePageCoverage
""",
    "one-page coverage requires an accepted datum": """
{-@ proofGuard :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> d object -> CoverageWitness a s d @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
proofGuard = onePageCoverage
""",

}


DOMINC_COMPONENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module DominionComponentPublicGuard where
import Atlas (Atlas, atlasPageElements, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import Coalition.Element
  ( CoalitionData, coalitionElementAt, coalitionElementValid, coalitionElementSource, coalitionElementReaches )
import DomanialInclusion.Component (coalitionComponentInsertion, coalitionComponentMap)
import DomanialInclusion.Data
  ( DominionCellData, domIncHomFromValue, dominionCellProjectionPreimage )
import DomanialInsertion.Core (DomanialInsertion (..), composePartialInverses)
import PageElements (PageElement, originPageElement)

{-@ opaque-reflect coalitionComponentInsertion @-}

{-@ observedComponentRoundTrip :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> forward:(value -> {element:CoalitionData a s d |
           coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element target})
      -> backward:(d object -> Maybe value)
      -> law:(value:value -> {backward (coalitionElementAt owner target (forward value)) == Just value})
      -> datum:DominionCellData value sourceObject
      -> {preimage (coalitionComponentInsertion owner target forward backward law)
           (applyInsertion (coalitionComponentInsertion owner target forward backward law) datum) == Just datum} @-}
observedComponentRoundTrip :: Atlas a s d o f -> PageElement s object
  -> (value -> CoalitionData a s d) -> (d object -> Maybe value) -> (value -> ())
  -> DominionCellData value sourceObject -> ()
observedComponentRoundTrip owner target forward backward law datum =
  insertionLeftInverse (coalitionComponentInsertion owner target forward backward law) datum

{-@ observedComponentFunctions :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> forward:(value -> {element:CoalitionData a s d |
           coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element target})
      -> backward:(d object -> Maybe value)
      -> law:(value:value -> {backward (coalitionElementAt owner target (forward value)) == Just value})
      -> {result:DomanialInsertion (DominionCellData value sourceObject)
           ({datum:d object | atlasAcceptsDatum owner target datum}) |
           applyInsertion result == domIncHomFromValue (coalitionComponentMap owner target forward)
           && preimage result == composePartialInverses dominionCellProjectionPreimage backward} @-}
observedComponentFunctions :: Atlas a s d o f -> PageElement s object
  -> (value -> CoalitionData a s d) -> (d object -> Maybe value) -> (value -> ())
  -> DomanialInsertion (DominionCellData value sourceObject) (d object)
observedComponentFunctions = coalitionComponentInsertion
"""
DOMINC_COMPONENT_PUBLIC_GUARDS = {
    "coalition components retain the exact forward callback": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> forward:(value -> {element:CoalitionData a s d |
           coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element target})
      -> backward:(d object -> Maybe value)
      -> law:(value:value -> {backward (coalitionElementAt owner target (forward value)) == Just value})
      -> {result:DomanialInsertion (DominionCellData value sourceObject)
           ({datum:d object | atlasAcceptsDatum owner target datum}) |
           applyInsertion result /= domIncHomFromValue (coalitionComponentMap owner target forward)} @-}
proofGuard :: Atlas a s d o f -> PageElement s object
  -> (value -> CoalitionData a s d) -> (d object -> Maybe value) -> (value -> ())
  -> DomanialInsertion (DominionCellData value sourceObject) (d object)
proofGuard = observedComponentFunctions
""",
    "coalition components retain the complete partial inverse": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> forward:(value -> {element:CoalitionData a s d |
           coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element target})
      -> backward:(d object -> Maybe value)
      -> law:(value:value -> {backward (coalitionElementAt owner target (forward value)) == Just value})
      -> {result:DomanialInsertion (DominionCellData value sourceObject)
           ({datum:d object | atlasAcceptsDatum owner target datum}) |
           preimage result /= composePartialInverses dominionCellProjectionPreimage backward} @-}
proofGuard :: Atlas a s d o f -> PageElement s object
  -> (value -> CoalitionData a s d) -> (d object -> Maybe value) -> (value -> ())
  -> DomanialInsertion (DominionCellData value sourceObject) (d object)
proofGuard = observedComponentFunctions
""",
    "coalition components reject an inverse that drops every image": """
{-@ proofGuard :: targetAtlas:Atlas atlasScope scope cellData origin final
      -> targetOccurrence:{PageElement scope object | cellTraceValid targetAtlas targetOccurrence}
      -> (a -> {element:CoalitionData atlasScope scope cellData |
           coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element targetOccurrence})
      -> DomanialInsertion (DominionCellData a sourceObject) (cellData object) @-}
proofGuard
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> (a -> CoalitionData atlasScope scope cellData)
  -> DomanialInsertion (DominionCellData a sourceObject) (cellData object)
proofGuard targetAtlas targetOccurrence forward =
  coalitionComponentInsertion targetAtlas targetOccurrence forward
    (const Nothing) (const ())
""",
}

COALITION_ELEMENT_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Data.hs"
COALITION_PUBLIC_SOURCE = """
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module PublicCoalitionGuard where
import Coalition.Element
import Atlas (Atlas, atlasPageElements)
import AtlasCoveredPageElement
  ( CoveredPageElement, coveredPageElementValid, coverageWitnessOriginRank
  , atlasCoveredPageElementWitness )
import PageElements (originPageElement)
{-@ predicate PublicCoalitionValid A E = coalitionElementValid A E
      && coalitionElementSource E == originPageElement (atlasPageElements A) @-}
"""

COALITION_CANONICAL_GUARDS = {
    "coalition canonicalization rank equality requires equal ranks": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> left:{CoalitionData a s d | PublicCoalitionValid owner left}
      -> right:{CoalitionData a s d | PublicCoalitionValid owner right}
      -> {left == right} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> CoalitionData a s d -> ()
proofGuard = coalitionElementRankExtensionality
""",
    "coalition canonicalization round trip preserves the exact record": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{CoalitionData a s d | PublicCoalitionValid owner element}
      -> {coalitionFromCovered owner (coalitionCoveredElement owner element) /= element} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> ()
proofGuard = coalitionFromCoveredRoundTrip
""",
    "coalition canonicalization requires covered owning validity": """
{-@ proofGuard :: Atlas a s d o f -> CoveredPageElement a s d -> CoalitionData a s d @-}
proofGuard :: Atlas a s d o f -> CoveredPageElement a s d -> CoalitionData a s d
proofGuard = coalitionFromCovered
""",
    "coalition canonicalization retains the witness origin rank": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {element:CoalitionData a s d |
           coalitionElementRank element /= coverageWitnessOriginRank (atlasCoveredPageElementWitness covered)} @-}
proofGuard :: Atlas a s d o f -> CoveredPageElement a s d -> CoalitionData a s d
proofGuard = coalitionFromCovered
""",
    "coalition canonicalization retains the canonical origin": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> {covered:CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {element:CoalitionData a s d |
           coalitionElementSource element /= originPageElement (atlasPageElements owner)} @-}
proofGuard :: Atlas a s d o f -> CoveredPageElement a s d -> CoalitionData a s d
proofGuard = coalitionFromCovered
""",
    "coalition covered conversion requires owning validity": """
{-@ proofGuard :: Atlas a s d o f -> CoalitionData a s d -> CoveredPageElement a s d @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> CoveredPageElement a s d
proofGuard = coalitionCoveredElement
""",
}

COALITION_TRANSPORT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
module CoalitionTransportPublicGuard where
import Atlas (Atlas, atlasPageElements, mapAtlasData, normalizeAtlasElement)
import AtlasExtent (cellTraceValid)
import Coalition.Element
  ( CoalitionData, coalitionElementAt, coalitionElementReaches, coalitionElementValid
  , coalitionElementSource, coalitionElementAlongArrow, coalitionElementAtNormalized )
import DomanialInsertion.Core (DomanialInsertion (..))
import PageElements (PageElement, originPageElement)
import PageElements.Structure (PageElementArrow, arrowSource, arrowTarget)

{-@ observedTransport :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> element:{CoalitionData a s d | coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element (arrowSource arrow)}
      -> {coalitionElementReaches element (arrowTarget arrow)
           && coalitionElementAt owner (arrowTarget arrow) element
             == applyInsertion (mapAtlasData owner arrow)
                  (coalitionElementAt owner (arrowSource arrow) element)} @-}
observedTransport :: Atlas a s d o f -> PageElementArrow s source target -> CoalitionData a s d -> ()
observedTransport = coalitionElementAlongArrow

{-@ observedNormalization :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> element:{CoalitionData a s d | coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element target}
      -> {coalitionElementReaches element (normalizeAtlasElement owner target)
           && coalitionElementAt owner (normalizeAtlasElement owner target) element
                == coalitionElementAt owner target element} @-}
observedNormalization :: Atlas a s d o f -> PageElement s object -> CoalitionData a s d -> ()
observedNormalization = coalitionElementAtNormalized
"""


def coalition_transport_guard(name, old, new):
    contract = "{-@ " + name + COALITION_TRANSPORT_PUBLIC_SOURCE.split("{-@ " + name, 1)[1]
    contract = contract.split("\n{-@ observed", 1)[0]
    assert old in contract
    return contract.replace(old, new, 1).replace(name, "proofGuard").replace(
        "proofGuard = coalitionElementAlongArrow", "proofGuard = observedTransport").replace(
        "proofGuard = coalitionElementAtNormalized", "proofGuard = observedNormalization")


COALITION_TRANSPORT_PUBLIC_GUARDS = {
    "coalition transport retains the Atlas action equation": coalition_transport_guard(
        "observedTransport", "== applyInsertion", "/= applyInsertion"),
    "coalition transport requires valid owning arrow endpoints": coalition_transport_guard(
        "observedTransport",
        "{PageElementArrow s source target |\n"
        "           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}",
        "PageElementArrow s source target"),
    "coalition transport requires reachability of the arrow source": coalition_transport_guard(
        "observedTransport", "&& coalitionElementReaches element (arrowSource arrow)", ""),
    "coalition transport requires an owning valid coalition": coalition_transport_guard(
        "observedTransport", "coalitionElementValid owner element\n           && ", ""),
    "coalition normalization retains the transported datum": coalition_transport_guard(
        "observedNormalization", "== coalitionElementAt owner target element", "/= coalitionElementAt owner target element"),
    "coalition normalization requires a valid owning target": coalition_transport_guard(
        "observedNormalization", "{PageElement s object | cellTraceValid owner target}", "PageElement s object"),
}

COALITION_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module PublicCoalitionActionGuard where
import Atlas (Atlas, AtlasObject, atlasPageElements)
import Atlas.Witness (AtlasOwner, atlasOwner)
import AtlasTransversal (AtlasTransversal, atlasTransversalCoveredTargetOwner, identityAtlasTransversal)
import Coalition.Element
import AtlasCoveredPageElement (CoveredPageElement)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage)
import PageElements (SomePageElement, originPageElement)
{-@ predicate PublicCoalitionValid A E = coalitionElementValid A E
      && coalitionElementSource E == originPageElement (atlasPageElements A) @-}
discardMappedCoalition :: Atlas a s d o f -> CoalitionData a s d -> ()
discardMappedCoalition _ _ = ()

{-@ observedCoalitionOperation :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> first:{CoalitionData sa ss sd | PublicCoalitionValid owner first}
      -> second:{CoalitionData sa ss sd | PublicCoalitionValid owner second}
      -> {result:Bool | result} @-}
observedCoalitionOperation :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData sa ss sd -> Bool
observedCoalitionOperation owner arrow first second =
  withMappedCoalitionAction owner arrow (coalitionPairValid owner first second)

{-@ coalitionPairValid :: sourceOwner:Atlas sa ss sd so sf
      -> first:{CoalitionData sa ss sd | PublicCoalitionValid sourceOwner first}
      -> second:{CoalitionData sa ss sd | PublicCoalitionValid sourceOwner second}
      -> targetOwner:Atlas ta ts td to tf
      -> ({source:CoalitionData sa ss sd | PublicCoalitionValid sourceOwner source}
           -> {target:CoalitionData ta ts td | PublicCoalitionValid targetOwner target})
      -> {result:Bool | result} @-}
coalitionPairValid :: Atlas sa ss sd so sf -> CoalitionData sa ss sd -> CoalitionData sa ss sd
  -> Atlas ta ts td to tf -> (CoalitionData sa ss sd -> CoalitionData ta ts td) -> Bool
coalitionPairValid _ first second target forward =
  canonicalOperationSource target (forward first) `seq`
    canonicalOperationSource target (forward second) `seq`
      (coalitionElementValid target (forward first) && coalitionElementValid target (forward second))

{-@ canonicalOperationSource :: owner:Atlas a s d o f
      -> element:{CoalitionData a s d | PublicCoalitionValid owner element}
      -> {source:SomePageElement s | source == originPageElement (atlasPageElements owner)} @-}
canonicalOperationSource :: Atlas a s d o f -> CoalitionData a s d -> SomePageElement s
canonicalOperationSource _ element = coalitionElementSource element

{-@ observedExactCoalitionImage :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | PublicCoalitionValid owner source}
      -> {image:CoalitionData ta ts td | image == mapCoalitionElement owner arrow source} @-}
observedExactCoalitionImage :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
observedExactCoalitionImage owner arrow source =
  withMappedCoalitionElement owner arrow source (\_ image -> image)

{-@ observedExactCoalitionOperation :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | PublicCoalitionValid owner source}
      -> {image:CoalitionData ta ts td | image == mapCoalitionElement owner arrow source} @-}
observedExactCoalitionOperation :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
observedExactCoalitionOperation owner arrow source =
  withMappedCoalitionAction owner arrow (readCoalitionOperation owner arrow source)

{-@ readCoalitionOperation :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | PublicCoalitionValid owner source}
      -> target:Atlas ta ts td to tf
      -> ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}
           -> {image:CoalitionData ta ts td | PublicCoalitionValid target image
                && image == mapCoalitionElement owner arrow value})
      -> {image:CoalitionData ta ts td | image == mapCoalitionElement owner arrow source} @-}
readCoalitionOperation :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> Atlas ta ts td to tf
  -> (CoalitionData sa ss sd -> CoalitionData ta ts td) -> CoalitionData ta ts td
readCoalitionOperation _ _ source _ forward = forward source

{-@ observedOwnedInsertion :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> backward:(CoalitionData ta ts td -> Maybe ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}))
      -> (value:{CoalitionData sa ss sd | PublicCoalitionValid owner value}
           -> {backward (mapCoalitionElement owner arrow value) == Just value})
      -> {insertion:DomanialInsertion ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}) (CoalitionData ta ts td) |
           preimage insertion == backward} @-}
observedOwnedInsertion :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> (CoalitionData sa ss sd -> ())
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
observedOwnedInsertion owner arrow backward leftInverse =
  withMappedCoalitionAction owner arrow (assembleOwnedInsertion owner arrow backward leftInverse)

{-@ assembleOwnedInsertion :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> backward:(CoalitionData ta ts td -> Maybe ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}))
      -> (value:{CoalitionData sa ss sd | PublicCoalitionValid owner value}
           -> {backward (mapCoalitionElement owner arrow value) == Just value})
      -> target:Atlas ta ts td to tf
      -> forward:({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}
           -> {image:CoalitionData ta ts td | PublicCoalitionValid target image
                && image == mapCoalitionElement owner arrow value})
      -> {insertion:DomanialInsertion ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}) (CoalitionData ta ts td) |
           preimage insertion == backward} @-}
assembleOwnedInsertion :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)) -> (CoalitionData sa ss sd -> ())
  -> Atlas ta ts td to tf -> (CoalitionData sa ss sd -> CoalitionData ta ts td)
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
assembleOwnedInsertion owner _ backward leftInverse _ forward =
  coalitionCounitInsertion (coalitionElementValid owner) coalitionElementSource
    (originPageElement (atlasPageElements owner)) forward backward
    (\source -> forward source `seq` leftInverse source)

{-@ observedCoalitionTarget :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> {result:AtlasOwner | result == atlasTransversalCoveredTargetOwner owner arrow} @-}
observedCoalitionTarget :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner
observedCoalitionTarget owner arrow =
  withMappedCoalitionAction owner arrow (\target _ -> atlasOwner target)

{-@ observedCoalitionIdentityOwner :: owner:Atlas a s d o f -> {result:AtlasOwner | result == atlasOwner owner} @-}
observedCoalitionIdentityOwner :: Atlas a s d o f -> AtlasOwner
observedCoalitionIdentityOwner owner =
  withMappedCoalitionAction owner identityAtlasTransversal (\target _ -> atlasOwner target)
"""

COALITION_ACTION_PUBLIC_GUARDS = {
    "owned coalition image retains the raw mapper result": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | PublicCoalitionValid owner source}
      -> {image:CoalitionData ta ts td | image /= mapCoalitionElement owner arrow source} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard = observedExactCoalitionImage
""",
    "owned coalition operation retains the raw mapper result": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | PublicCoalitionValid owner source}
      -> {image:CoalitionData ta ts td | image /= mapCoalitionElement owner arrow source} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard = observedExactCoalitionOperation
""",
    "owned coalition insertion retains the supplied partial inverse": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> backward:(CoalitionData ta ts td -> Maybe ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}))
      -> (value:{CoalitionData sa ss sd | PublicCoalitionValid owner value}
           -> {backward (mapCoalitionElement owner arrow value) == Just value})
      -> {insertion:DomanialInsertion ({value:CoalitionData sa ss sd | PublicCoalitionValid owner value}) (CoalitionData ta ts td) |
           preimage insertion /= backward} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)) -> (CoalitionData sa ss sd -> ())
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
proofGuard = observedOwnedInsertion
""",
    "owned coalition operation certifies all canonical outputs for one owner": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> first:{CoalitionData sa ss sd | PublicCoalitionValid owner first}
      -> second:{CoalitionData sa ss sd | PublicCoalitionValid owner second}
      -> {result:Bool | not result} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData sa ss sd -> Bool
proofGuard = observedCoalitionOperation
""",
    "owned coalition operation requires the canonical source domain": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | coalitionElementValid owner source}
      -> CoalitionData ta ts td @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard owner arrow source =
  withMappedCoalitionAction owner arrow (\_ forward -> forward source)
""",
    "raw coalition mapping requires source owning validity": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> CoalitionData sa ss sd -> CoalitionData ta ts td @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard = mapCoalitionElement
""",
    "raw coalition mapping requires the canonical source origin": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | coalitionElementValid owner source}
      -> CoalitionData ta ts td @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
proofGuard = mapCoalitionElement
""",
    "owned coalition mapping requires source owning validity": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> CoalitionData sa ss sd -> () @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> ()
proofGuard owner arrow source =
  withMappedCoalitionElement owner arrow source discardMappedCoalition
""",
    "owned coalition mapping requires the canonical source origin": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | coalitionElementValid owner source} -> () @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> ()
proofGuard owner arrow source =
  withMappedCoalitionElement owner arrow source discardMappedCoalition
""",
    "owned coalition mapping cannot substitute the retained target": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf -> other:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoalitionData sa ss sd | PublicCoalitionValid owner source}
      -> CoveredPageElement ta ts td @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoveredPageElement ta ts td
proofGuard owner other arrow source =
  withMappedCoalitionElement owner arrow source (wrongCoalitionOwner other)

{-@ wrongCoalitionOwner :: other:Atlas a s d oo ofinal -> actual:Atlas a s d o f
      -> {element:CoalitionData a s d | PublicCoalitionValid actual element}
      -> CoveredPageElement a s d @-}
wrongCoalitionOwner :: Atlas a s d oo ofinal -> Atlas a s d o f
  -> CoalitionData a s d -> CoveredPageElement a s d
wrongCoalitionOwner other _ element = coalitionCoveredElement other element
""",
    "coalition action requires an owning compatible transversal": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner
proofGuard = observedCoalitionTarget
""",
    "coalition action retains the actual coverage target owner": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> {result:AtlasOwner | result /= atlasTransversalCoveredTargetOwner owner arrow} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner
proofGuard = observedCoalitionTarget
""",
}

COALITION_ELEMENT_GUARDS = {
    "coalition transport requires an owning target": """
{-@ proofGuard :: owner:Atlas a s d o f -> target:PageElement s object
      -> element:{CoalitionData a s d | CoalitionValid owner element
           && coalitionElementReaches element target} -> d object @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> CoalitionData a s d -> d object
proofGuard = coalitionElementAt
""",
    "coalition transport requires an actual arrow": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> {element:CoalitionData a s d | CoalitionValid owner element} -> d object @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> CoalitionData a s d -> d object
proofGuard = coalitionElementAt
""",
    "coalition transport preserves the stored origin rank": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> element:{CoalitionData a s d | CoalitionValid owner element
           && coalitionElementReaches element target}
      -> {datum:d object | atlasOriginImageRank owner target datum /= coalitionElementRank element} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> CoalitionData a s d -> d object
proofGuard = coalitionElementAt
""",
    "coalition transport retains coverage of its exact datum": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> target:{PageElement s object | cellTraceValid owner target}
      -> element:{CoalitionData a s d | CoalitionValid owner element
           && coalitionElementReaches element target}
      -> {witness:CoverageWitness a s d |
           not (coverageWitnessCovers owner target (coalitionElementAt owner target element) witness)} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> CoalitionData a s d -> CoverageWitness a s d
proofGuard = coalitionElementCoverageAt
""",
    "coalition dominion requires its owning validity": """
{-@ proofGuard :: Atlas a s d o f -> CoalitionData a s d -> Natural @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> Natural
proofGuard owner = rank (coalition owner)
""",
    "coalition dominion requires its canonical origin": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> {element:CoalitionData a s d | coalitionElementValid owner element} -> Natural @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> Natural
proofGuard owner = rank (coalition owner)
""",
    "coalition dominion recovers the exact stored record": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{CoalitionData a s d | CoalitionValid owner element}
      -> {result:Maybe (CoalitionData a s d) | result /= Just element} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> Maybe (CoalitionData a s d)
proofGuard owner element = coalitionRankRoundTrip owner element `seq`
  unrank (coalition owner) (rank (coalition owner) element)
""",
    "coalition finite decoding retains its owning validity": """
{-@ proofGuard :: owner:Atlas a s d o f -> Natural
      -> Maybe ({element:CoalitionData a s d | not (coalitionElementValid owner element)}) @-}
proofGuard :: Atlas a s d o f -> Natural -> Maybe (CoalitionData a s d)
proofGuard = coalitionUnrank
""",
    "coalition finite decoding retains its canonical origin": """
{-@ proofGuard :: owner:Atlas a s d o f -> Natural
      -> Maybe ({element:CoalitionData a s d |
           coalitionElementSource element /= originPageElement (atlasPageElements owner)}) @-}
proofGuard :: Atlas a s d o f -> Natural -> Maybe (CoalitionData a s d)
proofGuard = coalitionUnrank
""",
    "coalition finite decoding can reject a candidate": """
{-@ proofGuard :: Atlas a s d o f -> Natural
      -> {result:Maybe (CoalitionData a s d) | result /= Nothing} @-}
proofGuard :: Atlas a s d o f -> Natural -> Maybe (CoalitionData a s d)
proofGuard = coalitionUnrank
""",
    "coalition extensionality requires equal dependent views": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> left:{CoalitionData a s d | CoalitionValid owner left}
      -> right:{CoalitionData a s d | CoalitionValid owner right}
      -> {left == right} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> CoalitionData a s d -> ()
proofGuard = coalitionElementExtensionality
""",
    "coalition constructor view preserves its dependent payload": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source
           && SomePageElement source == originPageElement (atlasPageElements owner)}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
      -> {viewCoalitionElement (coalitionElement owner source datum witness) /= CoalitionView source datum} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> ()
proofGuard = coalitionElementView
""",
    "canonical coalition reconstruction preserves the stored carrier": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{CoalitionData a s d | CoalitionValid owner element}
      -> {result:CoalitionData a s d | result /= element} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> CoalitionData a s d
proofGuard owner element =
  withCoalitionElementOf owner element (\\source datum witness -> coalitionElement owner source datum witness)
""",
    "canonical coalition construction is independent of its witness": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source
           && SomePageElement source == originPageElement (atlasPageElements owner)}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> first:{CoverageWitness a s d | coverageWitnessCovers owner source datum first}
      -> second:{CoverageWitness a s d | coverageWitnessCovers owner source datum second}
      -> {coalitionElement owner source datum first /= coalitionElement owner source datum second} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> CoverageWitness a s d -> CoverageWitness a s d -> ()
proofGuard = coalitionElementWitnessIndependent
""",
    "certified coalition elimination requires its owning validity": """
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> Bool
proofGuard owner element =
  withCoalitionElementOf owner element (\\_ _ _ -> True)
""",
    "certified coalition elimination retains the cached rank": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{CoalitionData a s d | CoalitionValid owner element}
      -> {result:Bool | not result} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> Bool
proofGuard owner element =
  withCoalitionElementOf owner element
    (\\_ _ witness -> coverageWitnessOriginRank witness == coalitionElementRank element)
""",
    "certified coalition elimination retains the canonical origin": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{CoalitionData a s d | CoalitionValid owner element}
      -> {source:SomePageElement s | source /= originPageElement (atlasPageElements owner)} @-}
proofGuard :: Atlas a s d o f -> CoalitionData a s d -> SomePageElement s
proofGuard owner element =
  withCoalitionElementOf owner element (\\source _ _ -> SomePageElement source)
""",
    "public coalition elimination preserves its constructor payload": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source
           && SomePageElement source == originPageElement (atlasPageElements owner)}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
      -> useElement:(forall other. PageElement s other -> d other -> result)
      -> {withCoalitionElement (coalitionElement owner source datum witness) useElement
           /= useElement source datum} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
  -> (forall other. PageElement s other -> d other -> result) -> ()
proofGuard = coalitionElementEliminate
""",
    "public coalitions require coverage of the exact origin datum": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> origin:{PageElement s object | cellTraceValid owner origin
           && SomePageElement origin == originPageElement (atlasPageElements owner)}
      -> datum:{d object | atlasAcceptsDatum owner origin datum}
      -> CoverageWitness a s d
      -> CoalitionData a s d @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> CoverageWitness a s d -> CoalitionData a s d
proofGuard = coalitionElement
""",
    "public coalitions reject a covered cell without origin evidence": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d |
           coverageWitnessCovers owner source datum witness}
      -> CoalitionData a s d @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> CoverageWitness a s d -> CoalitionData a s d
proofGuard = coalitionElement
""",
}


TRANSVERSAL_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Internal.hs"
TRANSVERSAL_GUARDS = {
    "stored transversal operations require coverage for their retained owner": """
{-@ LIQUID "--check-var=proofGuard" @-}
{-@ proofGuard :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td)
      -> CoveredActionData sa ss sd so sf ta ts td to tf @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td)
  -> CoveredActionData sa ss sd so sf ta ts td to tf
proofGuard = CoveredActionData
""",
    "primitive transversal mapping cannot substitute its target owner": """
{-@ LIQUID "--check-var=proofGuard" @-}
{-@ proofGuard :: action:TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
      -> other:Atlas ta ts td to tf
      -> covered:{CoveredPageElement sa ss sd | coveredPageElementValid (transversalSource action) covered}
      -> {result:CoveredPageElement ta ts td | coveredPageElementValid other result} @-}
proofGuard :: TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
  -> Atlas ta ts td to tf -> CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
proofGuard action _ covered = mapTransversalAction action covered
""",
    "primitive transversal mapping retains its complete dependent image": """
{-@ LIQUID "--check-var=proofGuard" @-}
{-@ proofGuard :: action:TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
      -> covered:{CoveredPageElement sa ss sd | coveredPageElementValid (transversalSource action) covered}
      -> {result:CoveredPageElement ta ts td | coveredTransversalImage result /= transversalImageFor
           (transversalSourceEquality action) (transversalTargetEquality action)
           (transversalSource action) (transversalOrdered action) covered} @-}
proofGuard :: TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
  -> CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
proofGuard = mapTransversalAction
""",
    "primitive transversal mapping cannot substitute its coverage witness": """
{-@ LIQUID "--check-var=proofGuard" @-}
{-@ proofGuard :: action:TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
      -> other:CoverageWitness ta ts td
      -> covered:{CoveredPageElement sa ss sd | coveredPageElementValid (transversalSource action) covered}
      -> {result:CoveredPageElement ta ts td | atlasCoveredPageElementWitness result == other} @-}
proofGuard :: TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
  -> CoverageWitness ta ts td -> CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
proofGuard action _ covered = mapTransversalAction action covered
""",
    "stored transversal actions reject coverage evidence for the wrong image": """
{-@ proofGuard
      :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) | TransversalOwners sourceAtlas targetAtlas ordered}
      -> badCoverage:(covered:CoveredPageElement sa ss sd
           -> {w:CoverageWitness ta ts td |
                not (transversalImageCovered sourceAtlas targetAtlas ordered covered w)})
      -> TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoveredPageElement sa ss sd -> CoverageWitness ta ts td)
  -> TransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td) sa ss sd so sf ta ts td to tf
proofGuard sourceAtlas targetAtlas ordered coverage =
  TransversalAction AtlasObjectEquality AtlasObjectEquality sourceAtlas targetAtlas ordered coverage
""",
    "transversals reject coverage evidence for the wrong image": """
{-@
proofGuard
  :: sourceAtlas:Atlas sa ss sd so sf
  -> targetAtlas:Atlas ta ts td to tf
  -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) | TransversalOwners sourceAtlas targetAtlas ordered}
  -> badCoverage:(covered:CoveredPageElement sa ss sd
       -> {w:CoverageWitness ta ts td |
         not (transversalImageCovered sourceAtlas targetAtlas ordered covered w)})
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
@-}
proofGuard
  :: Atlas sa ss sd so sf
  -> Atlas ta ts td to tf
  -> OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoveredPageElement sa ss sd
       -> CoverageWitness ta ts td)
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
proofGuard sourceAtlas targetAtlas ordered badCoverage =
  atlasTransversal sourceAtlas targetAtlas ordered badCoverage
""",
}

TRANSVERSAL_OWNERS_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalOwnersPublicGuard where
import Atlas
import Atlas.Materialization
import AtlasTransposal
import AtlasTransposal.Element (transposalWitnessElementValid)
import OrderedAtlasTransposal
import AtlasTransversal
import AtlasCoveredPageElement (CoveredPageElement, CoverageWitness, coveredPageElementValid)

{-@ observedConstructor :: witness:AtlasWitness (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner witness}
      -> targetAtlas:Atlas ta ts td to tf
      -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner sourceAtlas))
           && ((atlasTransposalTargetOwner (orderedAtlasTransposalTransposal ordered) == Nothing && atlasOwner sourceAtlas == atlasOwner targetAtlas)
                || atlasTransposalTargetOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner targetAtlas))}
      -> coverage:(covered:{CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas covered} -> {w:CoverageWitness ta ts td |
           transversalImageCovered sourceAtlas targetAtlas ordered covered w})
      -> {result:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           atlasTransversalOrderedTransposal result == ordered
           && CoveredTransversalOwned sourceAtlas result
           && atlasTransversalCoverageSourceOwner result == Just (atlasOwner sourceAtlas)
           && atlasTransversalCoverageTargetOwner result == Just (atlasOwner targetAtlas)
           && SymbolicHomOwned witness (atlasTransversalHom result)
           && homTargetOwner witness (atlasTransversalHom result) == atlasOwner targetAtlas} @-}
observedConstructor :: AtlasWitness (AtlasObject sa ss sd) -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoveredPageElement sa ss sd -> CoverageWitness ta ts td)
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
observedConstructor witness sourceAtlas targetAtlas ordered coverage =
  let result = atlasTransversal sourceAtlas targetAtlas ordered coverage
  in atlasTransposalTargetWitness witness (atlasTransversalTransposal result) `seq`
       atlasTransversalHomOwned witness result `seq` result

{-@ observedOwned :: witness:AtlasWitness source
      -> arrow:{AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> {SymbolicHomOwned witness (atlasTransversalHom arrow)
           && homTargetOwner witness (atlasTransversalHom arrow)
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (atlasTransversalTransposal arrow))} @-}
observedOwned :: AtlasWitness source -> AtlasTransversal source target -> ()
observedOwned = atlasTransversalHomOwned

{-@ observedObjects :: witness:AtlasWitness source
      -> arrow:{AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapAtlasTransversalObject arrow source == mapAtlasHomObject witness (atlasTransversalHom arrow) source} @-}
observedObjects :: AtlasWitness source -> AtlasTransversal source target -> AtlasTransposalElement source -> ()
observedObjects = atlasTransversalHomObjects
"""


def transversal_owners_guard(name, old, new):
    return public_observation_guard(TRANSVERSAL_OWNERS_PUBLIC_SOURCE, name, old, new)


TRANSVERSAL_OWNERS_PUBLIC_GUARDS = {
    "transversal constructor requires compatible ordered owners": transversal_owners_guard(
        "observedConstructor", "TransposalCompatible (orderedAtlasTransposalTransposal ordered)", "True"),
    "transversal constructor requires its actual source owner": transversal_owners_guard(
        "observedConstructor", "atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing\n                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner sourceAtlas)", "True"),
    "transversal constructor requires its actual target owner": transversal_owners_guard(
        "observedConstructor", "((atlasTransposalTargetOwner (orderedAtlasTransposalTransposal ordered) == Nothing && atlasOwner sourceAtlas == atlasOwner targetAtlas)\n                || atlasTransposalTargetOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner targetAtlas))", "True"),
    "owned transversal construction still requires exact-image coverage": transversal_owners_guard(
        "observedConstructor", "transversalImageCovered sourceAtlas targetAtlas ordered covered w", "True"),
    "transversal construction retains the supplied ordered map": transversal_owners_guard(
        "observedConstructor", "atlasTransversalOrderedTransposal result == ordered", "atlasTransversalOrderedTransposal result /= ordered"),
    "transversal construction retains its coverage target owner": transversal_owners_guard(
        "observedConstructor", "atlasTransversalCoverageTargetOwner result == Just (atlasOwner targetAtlas)",
        "atlasTransversalCoverageTargetOwner result /= Just (atlasOwner targetAtlas)"),
    "transversal construction retains its coverage source owner": transversal_owners_guard(
        "observedConstructor", "atlasTransversalCoverageSourceOwner result == Just (atlasOwner sourceAtlas)",
        "atlasTransversalCoverageSourceOwner result /= Just (atlasOwner sourceAtlas)"),
    "included transversal Hom requires ownership": transversal_owners_guard(
        "observedOwned", "TransposalOwnedBy witness (atlasTransversalTransposal arrow)", "True"),
    "included transversal Hom retains its actual target": transversal_owners_guard(
        "observedOwned", "                == atlasWitnessOwner", "                /= atlasWitnessOwner"),
    "transversal object agreement requires ownership": transversal_owners_guard(
        "observedObjects", "TransposalOwnedBy witness (atlasTransversalTransposal arrow)", "True"),
    "transversal object agreement requires an accepted normalized source": transversal_owners_guard(
        "observedObjects", "transposalWitnessElementValid witness source", "True"),
    "transversal object agreement preserves the result": transversal_owners_guard(
        "observedObjects", "source == mapAtlasHomObject", "source /= mapAtlasHomObject"),
}

ORDERED_COMPOSITION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module OrderedCompositionPublicGuard where
import AtlasTransposal
import OrderedAtlasTransposal
import DomanialInsertion.Core (composePartialInverses)

{-@ observed :: second:OrderedAtlasTransposal middle target -> first:OrderedAtlasTransposal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {mapOrderedAtlasTransposalObject (composeOrderedAtlasTransposals second first) source
             == mapOrderedAtlasTransposalObject second (mapOrderedAtlasTransposalObject first source)
           && orderedAtlasTransposalPreimage (composeOrderedAtlasTransposals second first) target
             == composePartialInverses (orderedAtlasTransposalPreimage first) (orderedAtlasTransposalPreimage second) target
           && (atlasTransposalPathValid (orderedAtlasTransposalTransposal (composeOrderedAtlasTransposals second first)) source
             <=> (atlasTransposalPathValid (orderedAtlasTransposalTransposal first) source
               && atlasTransposalPathValid (orderedAtlasTransposalTransposal second) (mapOrderedAtlasTransposalObject first source)))} @-}
observed :: OrderedAtlasTransposal middle target -> OrderedAtlasTransposal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
observed second first source target =
  composeOrderedAtlasTransposalsRetains second first source target `seq`
  composeAtlasTransposalsRetains (orderedAtlasTransposalTransposal second)
    (orderedAtlasTransposalTransposal first) source target `seq`
  case orderedAtlasTransposalPreimage second target of
    Nothing -> ()
    Just _ -> ()
"""


def composition_action_guard(source, old, new):
    block = "{-@ observed" + source.split("{-@ observed", 1)[1]
    assert old in block
    return block.replace("observed", "proofGuard").replace(old, new)


ORDERED_COMPOSITION_PUBLIC_GUARDS = {
    "ordered normalization preserves forward execution": composition_action_guard(ORDERED_COMPOSITION_PUBLIC_SOURCE,
        "== mapOrderedAtlasTransposalObject second", "/= mapOrderedAtlasTransposalObject second"),
    "ordered normalization preserves partial inverse execution": composition_action_guard(ORDERED_COMPOSITION_PUBLIC_SOURCE,
        "== composePartialInverses", "/= composePartialInverses"),
    "ordered normalization preserves exact path acceptance": composition_action_guard(ORDERED_COMPOSITION_PUBLIC_SOURCE,
        "<=> (atlasTransposalPathValid", "<=> not (atlasTransposalPathValid"),
}

TRANSVERSAL_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalActionPublicGuard where
import AtlasTransposal
import AtlasTransversal
import DomanialInsertion.Core (composePartialInverses)

{-@ observed :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {mapAtlasTransversalObject (composeAtlasTransversals second first) source
             == mapAtlasTransversalObject second (mapAtlasTransversalObject first source)
           && atlasTransversalPreimage (composeAtlasTransversals second first) target
             == composePartialInverses (atlasTransversalPreimage first) (atlasTransversalPreimage second) target
           && (atlasTransposalPathValid (atlasTransversalTransposal (composeAtlasTransversals second first)) source
             <=> (atlasTransposalPathValid (atlasTransversalTransposal first) source
               && atlasTransposalPathValid (atlasTransversalTransposal second) (mapAtlasTransversalObject first source)))} @-}
observed :: AtlasTransversal middle target -> AtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
observed second first source target =
  composeAtlasTransversalsRetains second first source target `seq`
  composeAtlasTransposalsRetains (atlasTransversalTransposal second)
    (atlasTransversalTransposal first) source target `seq`
  case atlasTransversalPreimage second target of
    Nothing -> ()
    Just _ -> ()
"""


TRANSVERSAL_ACTION_PUBLIC_GUARDS = {
    "transversal normalization preserves forward execution": composition_action_guard(TRANSVERSAL_ACTION_PUBLIC_SOURCE,
        "== mapAtlasTransversalObject second", "/= mapAtlasTransversalObject second"),
    "transversal normalization preserves partial inverse execution": composition_action_guard(TRANSVERSAL_ACTION_PUBLIC_SOURCE,
        "== composePartialInverses", "/= composePartialInverses"),
    "transversal normalization preserves exact path acceptance": composition_action_guard(TRANSVERSAL_ACTION_PUBLIC_SOURCE,
        "<=> (atlasTransposalPathValid", "<=> not (atlasTransposalPathValid"),
}

TRANSVERSAL_COMPOSITION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalCompositionPublicGuard where
import Atlas
import Atlas.Materialization
import AtlasTransposal
import AtlasTransposal.Element (transposalWitnessElementValid)
import AtlasTransversal

{-@ observedNormalized :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> {result:AtlasTransversal source target |
           atlasTransposalSourceOwner (atlasTransversalTransposal result)
             == atlasTransposalSourceOwner (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first))
           && atlasTransposalTargetOwner (atlasTransversalTransposal result)
             == atlasTransposalTargetOwner (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first))
           && (TransposalCompatible (atlasTransversalTransposal result)
             <=> TransposalCompatible (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)))} @-}
observedNormalized :: AtlasTransversal middle target -> AtlasTransversal source middle -> AtlasTransversal source target
observedNormalized = composeAtlasTransversals

{-@ observedOwned :: witness:AtlasWitness source
      -> first:{AtlasTransversal source middle | TransposalOwnedBy witness (atlasTransversalTransposal first)}
      -> second:{AtlasTransversal middle target |
           TransposalOwnedBy (atlasTransposalTargetWitness witness (atlasTransversalTransposal first)) (atlasTransversalTransposal second)}
      -> {result:AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal result)
           && SymbolicHomOwned witness (atlasTransversalHom result)} @-}
observedOwned :: AtlasWitness source -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> AtlasTransversal source target
observedOwned witness first second =
  atlasTransversalComposeOwned witness first second `seq`
  let result = composeAtlasTransversals second first
  in atlasTransversalHomOwned witness result `seq` result

{-@ observedObjects :: witness:AtlasWitness source
      -> first:{AtlasTransversal source middle | TransposalOwnedBy witness (atlasTransversalTransposal first)}
      -> second:{AtlasTransversal middle target |
           TransposalOwnedBy (atlasTransposalTargetWitness witness (atlasTransversalTransposal first)) (atlasTransversalTransposal second)}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapAtlasTransversalObject (composeAtlasTransversals second first) source
           == mapAtlasHomObject witness (atlasTransversalHom (composeAtlasTransversals second first)) source} @-}
observedObjects :: AtlasWitness source -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> AtlasTransposalElement source -> ()
observedObjects witness first second source =
  atlasTransversalComposeOwned witness first second `seq`
    atlasTransversalHomObjects witness (composeAtlasTransversals second first) source
"""


def transversal_composition_guard(name, old, new):
    block = TRANSVERSAL_COMPOSITION_PUBLIC_SOURCE.split("{-@ " + name, 1)[1].split("\n{-@", 1)[0]
    assert old in block
    return "{-@ proofGuard" + block.replace(name, "proofGuard").replace(old, new)


TRANSVERSAL_COMPOSITION_PUBLIC_GUARDS = {
    "transversal normalization retains its native source owner": transversal_composition_guard(
        "observedNormalized", "== atlasTransposalSourceOwner", "/= atlasTransposalSourceOwner"),
    "transversal normalization retains its native target owner": transversal_composition_guard(
        "observedNormalized", "== atlasTransposalTargetOwner", "/= atlasTransposalTargetOwner"),
    "transversal normalization retains compatibility": transversal_composition_guard(
        "observedNormalized", "<=> TransposalCompatible", "<=> not (TransposalCompatible").replace(
            "(atlasTransversalTransposal first)))} @-}", "(atlasTransversalTransposal first))))} @-}"),
    "normalizing a transversal does not certify an incompatible join": r"""
{-@ proofGuard :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> {result:AtlasTransversal source target | TransposalCompatible (atlasTransversalTransposal result)} @-}
proofGuard :: AtlasTransversal middle target -> AtlasTransversal source middle -> AtlasTransversal source target
proofGuard = observedNormalized
""",
    "transversal composition requires its first owner": transversal_composition_guard(
        "observedOwned", "TransposalOwnedBy witness (atlasTransversalTransposal first)", "True"),
    "transversal composition requires its second owner": transversal_composition_guard(
        "observedOwned", "TransposalOwnedBy (atlasTransposalTargetWitness witness (atlasTransversalTransposal first)) (atlasTransversalTransposal second)", "True"),
    "owned transversal composition retains Hom ownership": transversal_composition_guard(
        "observedOwned", "&& SymbolicHomOwned witness (atlasTransversalHom result)", "&& not (SymbolicHomOwned witness (atlasTransversalHom result))"),
    "transversal composition requires the recovered middle witness": r"""
{-@ proofGuard :: witness:AtlasWitness object
      -> first:{AtlasTransversal object object | TransposalOwnedBy witness (atlasTransversalTransposal first)}
      -> second:{AtlasTransversal object target | TransposalOwnedBy witness (atlasTransversalTransposal second)}
      -> {result:AtlasTransversal object target | TransposalOwnedBy witness (atlasTransversalTransposal result)} @-}
proofGuard :: AtlasWitness object -> AtlasTransversal object object -> AtlasTransversal object target
  -> AtlasTransversal object target
proofGuard = observedOwned
""",
    "composed transversal agreement requires an accepted source": transversal_composition_guard(
        "observedObjects", "transposalWitnessElementValid witness source", "True"),
    "composed transversal agreement retains the mapped element": transversal_composition_guard(
        "observedObjects", "== mapAtlasHomObject", "/= mapAtlasHomObject"),
}

# Stable inclusion has the same public native composition obligations.
def stable_composition_source(source):
    return (source.replace("AtlasTransversal", "StableAtlasTransversal")
            .replace("atlasTransversal", "stableAtlasTransversal")
            .replace("TransversalCompositionPublicGuard", "StableCompositionPublicGuard"))


STABLE_NATIVE_COMPOSITION_PUBLIC_SOURCE = stable_composition_source(TRANSVERSAL_COMPOSITION_PUBLIC_SOURCE) + r"""

{-@ observedStableIdentity :: witness:AtlasWitness object
      -> {arrow:StableAtlasTransversal object object | TransposalOwnedBy witness (stableAtlasTransversalTransposal arrow)} @-}
observedStableIdentity :: AtlasWitness object -> StableAtlasTransversal object object
observedStableIdentity _ = identityStableAtlasTransversal
"""
STABLE_NATIVE_COMPOSITION_PUBLIC_GUARDS = {
    description.replace("transversal", "stable transversal", 1): stable_composition_source(guard)
    for description, guard in TRANSVERSAL_COMPOSITION_PUBLIC_GUARDS.items()
}

def stable_native_action_source(source):
    # Expose the intermediate map before it occurs under the native path predicate.
    return (stable_composition_source(source)
            .replace("TransversalActionPublicGuard", "StableNativeActionPublicGuard")
            .replace("  composeStableAtlasTransversalsRetains", "  mapStableAtlasTransversalObject first source `seq`\n  composeStableAtlasTransversalsRetains"))


STABLE_NATIVE_ACTION_PUBLIC_SOURCE = stable_native_action_source(TRANSVERSAL_ACTION_PUBLIC_SOURCE)
STABLE_NATIVE_ACTION_PUBLIC_GUARDS = {
    description.replace("transversal", "stable transversal", 1): stable_native_action_source(guard)
    for description, guard in TRANSVERSAL_ACTION_PUBLIC_GUARDS.items()
}


TRANSVERSAL_COVERAGE_COMPOSITION_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalCoverageCompositionGuard where
import Atlas (Atlas, AtlasObject)
import AtlasTransversal

{-@ observedCoverage :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> {result:AtlasTransversal source target |
           atlasTransversalCoverageSourceOwner result ==
             (if atlasTransversalCoverageSourceOwner first == Nothing then atlasTransversalCoverageSourceOwner second else atlasTransversalCoverageSourceOwner first)
           && atlasTransversalCoverageTargetOwner result ==
             (if atlasTransversalCoverageTargetOwner second == Nothing then atlasTransversalCoverageTargetOwner first else atlasTransversalCoverageTargetOwner second)
           && (atlasTransversalCoverageCompatible result <=>
             (atlasTransversalCoverageCompatible first && atlasTransversalCoverageCompatible second
               && (atlasTransversalCoverageTargetOwner first == Nothing || atlasTransversalCoverageSourceOwner second == Nothing
                 || atlasTransversalCoverageTargetOwner first == atlasTransversalCoverageSourceOwner second)))} @-}
observedCoverage :: AtlasTransversal middle target -> AtlasTransversal source middle -> AtlasTransversal source target
observedCoverage second first =
  let result = composeAtlasTransversals second first
  in case (atlasTransversalCoverageSourceOwner first, atlasTransversalCoverageTargetOwner second) of
    (Nothing, Nothing) -> result
    (Nothing, Just _) -> result
    (Just _, Nothing) -> result
    (Just _, Just _) -> result

{-@ observedCoverageOwned :: owner:Atlas a s d o f
      -> first:{AtlasTransversal (AtlasObject a s d) middle | CoveredTransversalOwned owner first}
      -> second:{AtlasTransversal middle target | atlasTransversalCoverageCompatible second
           && (atlasTransversalCoverageSourceOwner second == Nothing
                || atlasTransversalCoverageSourceOwner second == Just (atlasTransversalCoveredTargetOwner owner first))}
      -> {result:AtlasTransversal (AtlasObject a s d) target | CoveredTransversalOwned owner result} @-}
observedCoverageOwned :: Atlas a s d o f -> AtlasTransversal (AtlasObject a s d) middle
  -> AtlasTransversal middle target -> AtlasTransversal (AtlasObject a s d) target
observedCoverageOwned owner first second =
  atlasTransversalComposeCoverageOwned owner first second `seq` composeAtlasTransversals second first
"""


def coverage_composition_guard(name, old, new):
    return public_observation_guard(TRANSVERSAL_COVERAGE_COMPOSITION_SOURCE, name, old, new)


TRANSVERSAL_COVERAGE_COMPOSITION_GUARDS = {
    "coverage normalization retains its source owner": coverage_composition_guard(
        "observedCoverage", "atlasTransversalCoverageSourceOwner result ==", "atlasTransversalCoverageSourceOwner result /="),
    "coverage normalization retains its target owner": coverage_composition_guard(
        "observedCoverage", "atlasTransversalCoverageTargetOwner result ==", "atlasTransversalCoverageTargetOwner result /="),
    "coverage normalization preserves every join condition": coverage_composition_guard(
        "observedCoverage", "atlasTransversalCoverageCompatible result <=>", "not (atlasTransversalCoverageCompatible result) <=>"),
    "coverage normalization does not certify arbitrary joins": r"""
{-@ proofGuard :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> {result:AtlasTransversal source target | atlasTransversalCoverageCompatible result} @-}
proofGuard :: AtlasTransversal middle target -> AtlasTransversal source middle -> AtlasTransversal source target
proofGuard = observedCoverage
""",
    "coverage composition requires its first owning source": coverage_composition_guard(
        "observedCoverageOwned", "CoveredTransversalOwned owner first", "atlasTransversalCoverageCompatible first"),
    "coverage composition requires the actual intermediate owner": coverage_composition_guard(
        "observedCoverageOwned", "(atlasTransversalCoverageSourceOwner second == Nothing\n                || atlasTransversalCoverageSourceOwner second == Just (atlasTransversalCoveredTargetOwner owner first))", "True"),
}

TRANSVERSAL_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module PublicTransversalGuard where
import Atlas (Atlas, AtlasObject)
import Atlas.Witness (AtlasOwner, atlasOwner)
import AtlasTransversal (AtlasTransversal, withAtlasTransversalCoveredImage, withAtlasTransversalCoveredAction,
  atlasTransversalCoveredTargetOwner, identityAtlasTransversal)
import AtlasCoveredPageElement (CoveredPageElement, coveredPageElementValid)

{-@ observedCoveredOperation :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> first:{CoveredPageElement sa ss sd | coveredPageElementValid owner first}
      -> second:{CoveredPageElement sa ss sd | coveredPageElementValid owner second}
      -> {result:Bool | result} @-}
observedCoveredOperation :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> CoveredPageElement sa ss sd -> Bool
observedCoveredOperation owner arrow first second =
  withAtlasTransversalCoveredAction owner arrow (coveredPairValid owner first second)

{-@ coveredPairValid :: sourceOwner:Atlas sa ss sd so sf
      -> first:{CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner first}
      -> second:{CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner second}
      -> targetOwner:Atlas ta ts td to tf
      -> ({source:CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner source}
           -> {target:CoveredPageElement ta ts td | coveredPageElementValid targetOwner target})
      -> {result:Bool | result} @-}
coveredPairValid :: Atlas sa ss sd so sf -> CoveredPageElement sa ss sd -> CoveredPageElement sa ss sd
  -> Atlas ta ts td to tf -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td) -> Bool
coveredPairValid _ first second target forward =
  coveredPageElementValid target (forward first) && coveredPageElementValid target (forward second)

{-@ observedCoveredTarget :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> {result:AtlasOwner | result == atlasTransversalCoveredTargetOwner owner arrow} @-}
observedCoveredTarget :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner
observedCoveredTarget owner arrow =
  withAtlasTransversalCoveredAction owner arrow (\target _ -> atlasOwner target)

{-@ observedCoveredImage :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoveredPageElement sa ss sd | coveredPageElementValid owner source}
      -> {result:Bool | result} @-}
observedCoveredImage :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> Bool
observedCoveredImage owner arrow source =
  withAtlasTransversalCoveredImage owner arrow source coveredPageElementValid

{-@ observedIdentityOwner :: owner:Atlas a s d o f -> {result:AtlasOwner | result == atlasOwner owner} @-}
observedIdentityOwner :: Atlas a s d o f -> AtlasOwner
observedIdentityOwner owner =
  withAtlasTransversalCoveredAction owner identityAtlasTransversal (\target _ -> atlasOwner target)
"""

TRANSVERSAL_PUBLIC_GUARDS = {
    "owned transversal operation certifies all outputs for one owner": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> first:{CoveredPageElement sa ss sd | coveredPageElementValid owner first}
      -> second:{CoveredPageElement sa ss sd | coveredPageElementValid owner second}
      -> {result:Bool | not result} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> CoveredPageElement sa ss sd -> Bool
proofGuard = observedCoveredOperation
""",
    "owned transversal operation requires accepted inputs": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> CoveredPageElement sa ss sd -> CoveredPageElement ta ts td @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
proofGuard owner arrow source =
  withAtlasTransversalCoveredAction owner arrow (\_ forward -> forward source)
""",
    "owned transversal elimination requires source owning validity": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> CoveredPageElement sa ss sd -> {result:Bool | result} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> Bool
proofGuard = observedCoveredImage
""",
    "owned transversal elimination cannot replace the certified target": """
{-@ proofGuard :: owner:Atlas sa ss sd so sf -> other:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoveredPageElement sa ss sd | coveredPageElementValid owner source}
      -> {result:Bool | result} @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> Bool
proofGuard owner other arrow source =
  withAtlasTransversalCoveredImage owner arrow source (wrongOwnerValid other)

{-@ wrongOwnerValid :: other:Atlas a s d oo ofinal -> actual:Atlas a s d o f
      -> {image:CoveredPageElement a s d | coveredPageElementValid actual image}
      -> {result:Bool | result} @-}
wrongOwnerValid :: Atlas a s d oo ofinal -> Atlas a s d o f -> CoveredPageElement a s d -> Bool
wrongOwnerValid other _ image = coveredPageElementValid other image
""",
    "owned transversal operation requires compatible owning source": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {result:AtlasOwner | result == atlasTransversalCoveredTargetOwner owner arrow} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner
proofGuard = observedCoveredTarget
""",
    "owned transversal operation retains its actual target owner": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> {result:AtlasOwner | result /= atlasTransversalCoveredTargetOwner owner arrow} @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasOwner
proofGuard = observedCoveredTarget
""",
    "owned transversal identity retains the caller allocation": r"""
{-@ proofGuard :: owner:Atlas a s d o f -> {result:AtlasOwner | result /= atlasOwner owner} @-}
proofGuard :: Atlas a s d o f -> AtlasOwner
proofGuard = observedIdentityOwner
""",
}

# Coalition assembly is checked after its own public dependencies are refreshed.
# Keep these integration guards separate from the coverage-only client.
TRANSVERSAL_COALITION_PUBLIC_SOURCE = TRANSVERSAL_PUBLIC_SOURCE.replace(
    "module PublicTransversalGuard", "module TransversalCoalitionPublicGuard"
).replace("import Atlas (", "import Coalition.Element (CoalitionData, coalitionFromCovered)\nimport Atlas (", 1)

TRANSVERSAL_COALITION_PUBLIC_GUARDS = {
    "transversal coalition assembly requires certified source coverage": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> CoveredPageElement sa ss sd -> CoalitionData ta ts td @-}
proofGuard :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> CoalitionData ta ts td
proofGuard owner arrow source =
  withAtlasTransversalCoveredImage owner arrow source coalitionFromCovered
""",
    "transversal coalition assembly cannot substitute a different owner": r"""
{-@ proofGuard :: owner:Atlas sa ss sd so sf -> other:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner arrow}
      -> source:{CoveredPageElement sa ss sd | coveredPageElementValid owner source}
      -> CoalitionData ta ts td @-}
proofGuard :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd -> CoalitionData ta ts td
proofGuard owner other arrow source =
  withAtlasTransversalCoveredImage owner arrow source (wrongOwnerCanonical other)

{-@ wrongOwnerCanonical :: other:Atlas a s d oo ofinal -> actual:Atlas a s d o f
      -> {image:CoveredPageElement a s d | coveredPageElementValid actual image}
      -> CoalitionData a s d @-}
wrongOwnerCanonical :: Atlas a s d oo ofinal -> Atlas a s d o f
  -> CoveredPageElement a s d -> CoalitionData a s d
wrongOwnerCanonical other _ image = coalitionFromCovered other image
""",
}

COVERED_OWNER_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CoveredOwnerPublicGuard where
import Atlas (Atlas)
import Atlas.Witness (atlasOwner)
import AtlasCoveredPageElement
  (CoveredPageElement, coveredPageElementValid, coveredPageElementOwnersAgree)

{-@ observedDomain :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> {coveredPageElementValid first == coveredPageElementValid second} @-}
observedDomain :: Atlas a s d o f -> Atlas a s d o2 f2 -> ()
observedDomain = coveredPageElementOwnersAgree

{-@ observedValidity :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> covered:CoveredPageElement a s d
      -> {valid:Bool | valid == coveredPageElementValid first covered
           && valid == coveredPageElementValid second covered} @-}
observedValidity :: Atlas a s d o f -> Atlas a s d o2 f2 -> CoveredPageElement a s d -> Bool
observedValidity first second covered =
  observedDomain first second `seq` coveredPageElementValid first covered
"""

COVERED_OWNER_PUBLIC_GUARDS = {
    "covered owner domain requires complete owner equality": r"""
{-@ proofGuard :: first:Atlas a s d o f -> second:Atlas a s d o2 f2
      -> {coveredPageElementValid first == coveredPageElementValid second} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> ()
proofGuard = observedDomain
""",
    "covered owner domain cannot change validity": r"""
{-@ proofGuard :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> covered:CoveredPageElement a s d
      -> {valid:Bool | valid /= coveredPageElementValid second covered} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> CoveredPageElement a s d -> Bool
proofGuard = observedValidity
""",
    "covered owner domain does not certify arbitrary cached data": r"""
{-@ proofGuard :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> covered:CoveredPageElement a s d -> {valid:Bool | valid} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o2 f2 -> CoveredPageElement a s d -> Bool
proofGuard = observedValidity
""",
}

COVERAGE_PUBLIC_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/AtlasCoveredPageElement.hs"
COVERAGE_PUBLIC_GUARDS = {
    "public coverage transport requires valid cells and an accepted datum": """
{-@ proofGuard :: owner:Atlas a s d o f -> PageElementArrow s source target -> d source -> Natural -> () @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> d source -> Natural -> ()
proofGuard = coverageRankAlongArrow
""",
    "public coverage transport cannot shift the preserved code": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> candidate:Natural
      -> {coverageRankCandidate owner (arrowSource arrow) datum candidate
           == coverageRankCandidate owner (arrowTarget arrow) (applyInsertion (mapAtlasData owner arrow) datum) (candidate + 1)} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> d source -> Natural -> ()
proofGuard = coverageRankAlongArrow
""",
}

COVERAGE_REPRESENTATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/Internal.hs"
COVERAGE_REPRESENTATION_GUARDS = {
    "coverage code transport requires equal origin images": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s sourceObject | cellTraceValid owner source}
      -> datum:{d sourceObject | atlasAcceptsDatum owner source datum}
      -> target:{PageElement s targetObject | cellTraceValid owner target}
      -> targetDatum:{d targetObject | atlasAcceptsDatum owner target targetDatum}
      -> candidate:Natural
      -> {coverageRankCanonical owner source datum candidate == coverageRankCanonical owner target targetDatum candidate} @-}
proofGuard :: Atlas a s d o f -> PageElement s sourceObject -> d sourceObject
  -> PageElement s targetObject -> d targetObject -> Natural -> ()
proofGuard = coverageRankCanonicalSameOrigin
""",

    "rank witness recovery requires a certified successful index": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum} -> Natural
      -> {result:Maybe (CoverageWitness a s d) | result /= Nothing} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> Natural -> Maybe (CoverageWitness a s d)
proofGuard = coverageRankWitness
""",

    "coverage witness bounds require coverage of the requested datum": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessValid owner witness}
      -> {candidate:Natural | coverageRankCandidate owner source datum candidate} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> Natural
proofGuard = coverageWitnessBound
""",
    "witness-bounded ranking requires coverage of the requested datum": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> CoverageWitness a s d -> Natural @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> Natural
proofGuard = atlasCoverageRank
""",

    "region decoding requires the exact source origin image": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> region:{PageElement s other | cellTraceValid owner region
           && coveragePage region == coverageFinalPage owner}
      -> regionDatum:{d other | atlasAcceptsDatum owner region regionDatum}
      -> {coverageDecodedDatum
           (coverageAtRegion owner source (rank (atlasDataAt owner region) regionDatum) region) == Just datum} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> PageElement s other -> d other -> ()
proofGuard = coverageAtRegionInverse
""",
    "region decoding rejects shifting the encoded datum rank": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> region:{PageElement s other | cellTraceValid owner region
           && coveragePage region == coverageFinalPage owner}
      -> regionDatum:{d other | atlasAcceptsDatum owner region regionDatum
           && atlasOriginImageRank owner region regionDatum == atlasOriginImageRank owner source datum}
      -> {coverageDecodedDatum
           (coverageAtRegion owner source (rank (atlasDataAt owner region) regionDatum + 1) region) == Just datum} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> PageElement s other -> d other -> ()
proofGuard = coverageAtRegionInverse
""",
    "bounded coverage ranking rejects a result beyond its limit": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum} -> limit:Natural
      -> Maybe ({found:Natural | found > limit}) @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> Natural -> Maybe Natural
proofGuard = atlasCoverageRankWithin
""",
    "bounded coverage minimality requires a successful selected rank": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum} -> limit:Natural
      -> found:Natural -> earlier:{Natural | earlier < found}
      -> {not (coverageRankCandidate owner source datum earlier)} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> Natural -> Natural -> Natural -> ()
proofGuard = atlasCoverageRankLeast
""",
    "coverage witnesses reject matching caches on a nonfinal region": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> region:{PageElement s other | cellTraceValid owner region
           && coveragePage region /= coverageFinalPage owner}
      -> regionDatum:{d other | atlasAcceptsDatum owner region regionDatum}
      -> {w:CoverageWitness a s d |
           coverageWitnessCovers owner source datum w} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> PageElement s other -> d other -> CoverageWitness a s d
proofGuard owner source datum region regionDatum =
  AtlasCoverageWitness (CoverageRegionData region regionDatum
    (coverageFinalPage owner) (atlasOriginImageRank owner source datum))
""",
}

COVERED_API_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/AtlasCoveredPageElement.hs"
COVERED_API_GUARDS = {
    "certified covered elimination retains the exact witness": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> element:{CoveredPageElement a s d | coveredPageElementValid owner element}
      -> {witness:CoverageWitness a s d | witness /= atlasCoveredPageElementWitness element} @-}
proofGuard :: Atlas a s d o f -> CoveredPageElement a s d -> CoverageWitness a s d
proofGuard owner element =
  withAtlasCoveredPageElementOf owner element (\\_ _ witness -> witness)
""",
    "certified covered elimination requires its owning validity": """
proofGuard :: Atlas a s d o f -> CoveredPageElement a s d -> Bool
proofGuard owner element =
  withAtlasCoveredPageElementOf owner element (\\_ _ _ -> True)
""",
    "covered decoding retains the owning payload validity": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source} -> Natural
      -> Maybe ({element:CoveredPageElement a s d | not (coveredPageElementValid owner element)}) @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> Natural
  -> Maybe (CoveredPageElement a s d)
proofGuard = atlasCoveredAt
""",
    "coverage elimination rejects an invalid retained region": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> witness:{CoverageWitness a s d | not (coverageWitnessValid owner witness)}
      -> () @-}
proofGuard :: Atlas a s d o f -> CoverageWitness a s d -> ()
proofGuard owner witness = withAtlasCoverageWitness owner witness (\\_ _ -> ())
""",
    "coverage decoding rejects attaching its witness to another source": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> other:PageElement s object -> Natural
      -> Maybe (AtlasCoveredPageElement (AtlasObject a s d)) @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> PageElement s object -> Natural
  -> Maybe (AtlasCoveredPageElement (AtlasObject a s d))
proofGuard owner source other candidate =
  case atlasCoverageAt owner source candidate of
    Nothing -> Nothing
    Just (datum, witness) -> Just (atlasCoveredByWitness owner other datum witness)
""",
    "covered-element packaging rejects unrelated coverage evidence": """
{-@ proofGuard :: owner:Atlas a s d o f -> source:PageElement s object -> datum:d object
      -> witness:{CoverageWitness a s d |
           not (coverageWitnessCovers owner source datum witness)}
      -> AtlasCoveredPageElement (AtlasObject a s d) @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object
  -> CoverageWitness a s d -> AtlasCoveredPageElement (AtlasObject a s d)
proofGuard = atlasCoveredByWitness
""",
}


ATLAS_MAP_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Cartography/AtlasMap/Internal.hs"
ATLAS_MAP_API_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Cartography/AtlasMap/AtlasMap.hs"
ATLAS_MAP_API_GUARDS = {
    "public Atlas map construction rejects unrelated coverage": """
{-@ proofGuard :: owner:Atlas a s d o f -> CoverageWitness a s d -> AtlasMap (AtlasObject a s d) @-}
proofGuard :: Atlas a s d o f -> CoverageWitness a s d -> AtlasMap (AtlasObject a s d)
proofGuard owner witness = atlasMap owner (\\_ _ -> witness)
""",
}

ATLAS_MAP_GUARDS = {
    "stored Atlas maps reject coverage for a different extent datum": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s extent | cellTraceValid owner source
           && SomePageElement source == originPageElement (atlasPageElements owner)}
      -> wrong:(datum:{d extent | atlasAcceptsDatum owner source datum}
           -> {w:CoverageWitness a s d |
                not (coverageWitnessCovers owner source datum w)})
      -> AtlasMapData a s d o f extent @-}
proofGuard :: Atlas a s d o f -> PageElement s extent
  -> (d extent -> CoverageWitness a s d) -> AtlasMapData a s d o f extent
proofGuard = AtlasMapData
""",
    "stored Atlas maps reject a nonorigin extent": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s extent | cellTraceValid owner source
           && SomePageElement source /= originPageElement (atlasPageElements owner)}
      -> covers:(datum:{d extent | atlasAcceptsDatum owner source datum}
           -> {w:CoverageWitness a s d |
                coverageWitnessCovers owner source datum w})
      -> AtlasMapData a s d o f extent @-}
proofGuard :: Atlas a s d o f -> PageElement s extent
  -> (d extent -> CoverageWitness a s d) -> AtlasMapData a s d o f extent
proofGuard = AtlasMapData
""",
    "Atlas map coverage rejects data outside the source carrier": """
{-@ proofGuard :: value:AtlasMap (AtlasObject a s d)
      -> source:{PageElement s cell | atlasMapCellValid value source}
      -> datum:{d cell | not (atlasMapAcceptsDatum value source datum)}
      -> CoverageWitness a s d @-}
proofGuard :: AtlasMap (AtlasObject a s d) -> PageElement s cell -> d cell
  -> CoverageWitness a s d
proofGuard = atlasMapCoversDatum
""",
}


CHARTER_PRESENTATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Cartography/Charter/Allocation.hs"
CHARTER_PRESENTATION_GUARDS = {
    "Charter presentation construction rejects dummy normalized laws": """
{-@ proofGuard :: owner:Atlas a s d o f -> AtlasPresentation s (ChartedDatum a s d) o f @-}
proofGuard :: Atlas a s d o f -> AtlasPresentation s (ChartedDatum a s d) o f
proofGuard owner =
  atlasPresentationForPredicate (atlasPagination owner) (chartedDatumValid owner) (chartedAction owner)
    (\\_ _ -> ()) (\\_ _ _ _ -> ()) (\\_ _ _ _ -> ()) (\\_ _ _ _ _ _ _ -> ())
""",
    "Charter presentation retains the owning pagination": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> other:{AtlasPresentation s (ChartedDatum a s d) o f |
           atlasPresentationPagination other /= atlasPagination owner}
      -> {result:AtlasPresentation s (ChartedDatum a s d) o f |
           atlasPresentationPagination result == atlasPresentationPagination other} @-}
proofGuard :: Atlas a s d o f -> AtlasPresentation s (ChartedDatum a s d) o f
  -> AtlasPresentation s (ChartedDatum a s d) o f
proofGuard owner _ = chartedPresentation owner
""",
    "Charter presentation retains the certified cached action": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> other:{AtlasPresentation s (ChartedDatum a s d) o f |
           atlasPresentationAction other /= chartedAction owner}
      -> {result:AtlasPresentation s (ChartedDatum a s d) o f |
           atlasPresentationAction result == atlasPresentationAction other} @-}
proofGuard :: Atlas a s d o f -> AtlasPresentation s (ChartedDatum a s d) o f
  -> AtlasPresentation s (ChartedDatum a s d) o f
proofGuard owner _ = chartedPresentation owner
""",
}

CHARTER_ALLOCATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
module CharterAllocationPublicGuard where
import Atlas
import Atlas.Construction (ConstructedAtlasScope)
import AtlasExtent (cellTraceValid)
import Charter (ChartedDatum, chartAtlas, chartAtlasMembership)
import Charter.Data (chartedAction, chartedDatumValid)
import PageElements (PageElement)

{-@ observedAllocation :: owner:Atlas a s d o f
      -> {value:Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f |
           atlasPagination value == atlasPagination owner
           && atlasPresentationAction (atlasDescription value) == chartedAction owner} @-}
observedAllocation :: Atlas a s d o f
  -> Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f
observedAllocation = chartAtlas

{-@ observedMembership :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:ChartedDatum a s d object
      -> {result:Bool | result == chartedDatumValid owner source datum} @-}
observedMembership :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> Bool
observedMembership owner source datum =
  chartAtlasMembership owner source datum `seq` atlasAcceptsDatum (chartAtlas owner) source datum
"""

CHARTER_ALLOCATION_PUBLIC_GUARDS = {
    "Charter allocation retains its owning pagination": public_observation_guard(
        CHARTER_ALLOCATION_PUBLIC_SOURCE, "observedAllocation",
        "atlasPagination value ==", "atlasPagination value /="),
    "Charter allocation retains its certified cached action": public_observation_guard(
        CHARTER_ALLOCATION_PUBLIC_SOURCE, "observedAllocation",
        "atlasPresentationAction (atlasDescription value) ==", "atlasPresentationAction (atlasDescription value) /="),
    "Charter allocation membership agrees with the original cached carrier": public_observation_guard(
        CHARTER_ALLOCATION_PUBLIC_SOURCE, "observedMembership",
        "result == chartedDatumValid", "result /= chartedDatumValid"),
    "Charter allocation does not accept arbitrary cached data": public_observation_guard(
        CHARTER_ALLOCATION_PUBLIC_SOURCE, "observedMembership",
        "result == chartedDatumValid owner source datum", "result"),
    "Charter allocation membership requires the owning occurrence": public_observation_guard(
        CHARTER_ALLOCATION_PUBLIC_SOURCE, "observedMembership",
        "cellTraceValid owner source", "True"),
}


CHARTER_EXECUTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterExecutionPublicGuard where
import Atlas
import Atlas.Morphism (ownedAtlasInsertion, applyOwnedInsertion)
import AtlasExtent (cellTraceValid)
import Charter (ChartedDatum, chartAtlas, chartAtlasMembership, chartAtlasDataRank, chartAtlasDataMap)
import Charter.Data (chartedDominion, chartedUnrank, chartedCellDataRank, chartedDatumValid, chartedDataMap)
import Dominion (Dominion, rank, unrank)
import Numeric.Natural (Natural)
import PageElements.Structure (PageElement, PageElementArrow, arrowSource, arrowTarget)
{-@ opaque-reflect unrank @-}

{-@ observedDominion :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> {result:Dominion ({datum:ChartedDatum a s d object | chartedDatumValid owner source datum}) |
           rank result == chartedCellDataRank && unrank result == chartedUnrank owner source} @-}
observedDominion :: Atlas a s d o f -> PageElement s object -> Dominion (ChartedDatum a s d object)
observedDominion = chartedDominion

{-@ observedRank :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {result:Natural | result == chartedCellDataRank datum} @-}
observedRank :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> Natural
observedRank owner source datum =
  chartAtlasMembership owner source datum `seq`
  chartAtlasDataRank owner source datum `seq` rank (atlasDataAt (chartAtlas owner) source) datum

{-@ observedMap :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{ChartedDatum a s d source | chartedDatumValid owner (arrowSource arrow) datum}
      -> {result:ChartedDatum a s d target |
           atlasAcceptsDatum (chartAtlas owner) (arrowTarget arrow) result
           && result == chartedDataMap owner arrow datum} @-}
observedMap :: Atlas a s d o f -> PageElementArrow s source target
  -> ChartedDatum a s d source -> ChartedDatum a s d target
observedMap owner arrow datum =
  chartAtlasMembership owner (arrowSource arrow) datum `seq`
  chartAtlasDataMap owner arrow datum `seq`
  let charted = chartAtlas owner
      packet = ownedAtlasInsertion charted charted (arrowSource arrow) (arrowTarget arrow)
        (mapAtlasData charted arrow)
  in applyOwnedInsertion packet datum
"""

CHARTER_EXECUTION_PUBLIC_GUARDS = {
    "Charter execution retains the cached rank function": public_observation_guard(
        CHARTER_EXECUTION_PUBLIC_SOURCE, "observedDominion", "rank result ==", "rank result /="),
    "Charter execution retains the finite decoder": public_observation_guard(
        CHARTER_EXECUTION_PUBLIC_SOURCE, "observedDominion", "unrank result ==", "unrank result /="),
    "Charter execution ranks by the retained code": public_observation_guard(
        CHARTER_EXECUTION_PUBLIC_SOURCE, "observedRank", "result == chartedCellDataRank", "result /= chartedCellDataRank"),
    "Charter execution rank requires canonical data": public_observation_guard(
        CHARTER_EXECUTION_PUBLIC_SOURCE, "observedRank", "chartedDatumValid owner source datum", "True"),
    "Charter execution maps the complete cached datum": public_observation_guard(
        CHARTER_EXECUTION_PUBLIC_SOURCE, "observedMap", "result == chartedDataMap", "result /= chartedDataMap"),
    "Charter execution map requires canonical data": public_observation_guard(
        CHARTER_EXECUTION_PUBLIC_SOURCE, "observedMap", "chartedDatumValid owner (arrowSource arrow) datum", "True"),
}


CHARTER_COVERAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCoveragePublicGuard where
import Atlas (Atlas, AtlasObject, AtlasOwner, atlasOwner, atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas, withAtlasMapExtent)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers, atlasOriginImageRank)
import Charter.Data (ChartedDatum)
import Charter.Allocation (chartAtlas, chartAtlasMembership, chartAtlasOriginRank)
import Charter.Coverage (chartCoverageWitness, chartAtlasMap)
import Charter.Data (chartedDatumValid, chartedCellDataRank)
import Numeric.Natural (Natural)
import PageElements.Structure (PageElement)

{-@ observedOriginRank :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {result:Natural | result == chartedCellDataRank datum} @-}
observedOriginRank :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> Natural
observedOriginRank owner source datum =
  chartAtlasMembership owner source datum `seq`
  chartAtlasOriginRank owner source datum `seq` atlasOriginImageRank (chartAtlas owner) source datum

{-@ observedCoverage :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coverageWitnessCovers (chartAtlas owner) source datum witness} @-}
observedCoverage :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
observedCoverage = chartCoverageWitness

{-@ readMapOwner :: value:AtlasMap (AtlasObject a s d)
      -> {result:AtlasOwner | result == atlasWitnessOwner (atlasMapAtlas value)} @-}
readMapOwner :: AtlasMap (AtlasObject a s d) -> AtlasOwner
readMapOwner value = withAtlasMapExtent value (\owner _ _ _ -> atlasOwner owner)

{-@ observedMapOwner :: owner:Atlas a s d o f
      -> {result:AtlasOwner | result == atlasOwner (chartAtlas owner)} @-}
observedMapOwner :: Atlas a s d o f -> AtlasOwner
observedMapOwner owner = readMapOwner (chartAtlasMap owner)
"""

CHARTER_COVERAGE_PUBLIC_GUARDS = {
    "Charter coverage map retains its allocated owner": public_observation_guard(
        CHARTER_COVERAGE_PUBLIC_SOURCE, "observedMapOwner", "result ==", "result /="),
    "Charter coverage origin rank retains the code": public_observation_guard(
        CHARTER_COVERAGE_PUBLIC_SOURCE, "observedOriginRank", "result ==", "result /="),
    "Charter coverage origin rank requires canonical data": public_observation_guard(
        CHARTER_COVERAGE_PUBLIC_SOURCE, "observedOriginRank", "chartedDatumValid owner source datum", "True"),
    "Charter coverage witness covers the allocated datum": public_observation_guard(
        CHARTER_COVERAGE_PUBLIC_SOURCE, "observedCoverage",
        "coverageWitnessCovers (chartAtlas owner) source datum witness",
        "not (coverageWitnessCovers (chartAtlas owner) source datum witness)"),
    "Charter coverage witness requires canonical data": public_observation_guard(
        CHARTER_COVERAGE_PUBLIC_SOURCE, "observedCoverage", "chartedDatumValid owner source datum", "True"),
}


COVERED_PAYLOAD_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CoveredPayloadPublicGuard where
import Atlas (Atlas)
import AtlasCoveredPageElement
  ( CoveredPageElement, coveredPageElementValid
  , atlasCoveredByWitness, withAtlasCoveredPageElementOf
  , coveredPageElementIdentity, coveredPageElementIdentityAgrees )

{-@ observedPayload :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {result:CoveredPageElement a s d | result == covered} @-}
observedPayload :: Atlas a s d o f -> CoveredPageElement a s d -> CoveredPageElement a s d
observedPayload owner covered =
  withAtlasCoveredPageElementOf owner covered (atlasCoveredByWitness owner)

{-@ observedSamePayload :: first:CoveredPageElement a s d
      -> second:{CoveredPageElement a s d |
           coveredPageElementIdentity second == coveredPageElementIdentity first}
      -> {result:CoveredPageElement a s d | result == first} @-}
observedSamePayload :: CoveredPageElement a s d -> CoveredPageElement a s d -> CoveredPageElement a s d
observedSamePayload first second = coveredPageElementIdentityAgrees first second `seq` second
"""
COVERED_PAYLOAD_PUBLIC_GUARDS = {
    "covered payload identity recovers the complete payload": public_observation_guard(
        COVERED_PAYLOAD_PUBLIC_SOURCE, "observedSamePayload", "result == first", "result /= first"),
    "covered payload identity requires the same stored payload": public_observation_guard(
        COVERED_PAYLOAD_PUBLIC_SOURCE, "observedSamePayload",
        "coveredPageElementIdentity second == coveredPageElementIdentity first", "True"),
    "certified covered payload retains the complete datum": public_observation_guard(
        COVERED_PAYLOAD_PUBLIC_SOURCE, "observedPayload", "result == covered", "result /= covered"),
    "certified covered payload requires its owning validity": public_observation_guard(
        COVERED_PAYLOAD_PUBLIC_SOURCE, "observedPayload", "coveredPageElementValid owner covered", "True"),
}

TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalImageIndexPublicGuard where
import Atlas (Atlas, atlasOwner)
import Atlas.Witness (AtlasObjectEquality)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoveredPageElementIdentity, coveredPageElementIdentity, coveredPageElementValid )
import AtlasTransposal (atlasTransposalSourceOwner)
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposalTransposal)
import AtlasTransversal.Image

{-@ observedInput :: equality:AtlasObjectEquality object a s d -> owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> other:CoveredPageElement a s d
      -> {result:CoveredPageElementIdentity | result == coveredPageElementIdentity covered} @-}
observedInput :: AtlasObjectEquality object a s d -> Atlas a s d o f
  -> CoveredPageElement a s d -> CoveredPageElement a s d -> CoveredPageElementIdentity
observedInput equality owner covered _ =
  coveredPageElementIdentity (transportCoverageInput equality owner covered)

{-@ observedImage :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> owner:Atlas sa ss sd so sf
      -> arrow:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal arrow)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasOwner owner))}
      -> covered:{CoveredPageElement sa ss sd | coveredPageElementValid owner covered}
      -> {result:TransversalImageIdentity | result == transversalImageIdentity
           (transversalImage
             (coverageSourceWitness sourceEquality (transportCoverageOwner sourceEquality owner))
             (transportCoverageOwner sourceEquality owner) arrow
             (transportCoverageInput sourceEquality owner covered))} @-}
observedImage :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> OrderedAtlasTransposal source target
  -> CoveredPageElement sa ss sd -> TransversalImageIdentity
observedImage sourceEquality targetEquality owner arrow covered =
  transversalImageIdentity (transversalImageFor sourceEquality targetEquality owner arrow covered)

{-@ observedSameImage :: first:TransversalImage s d
      -> second:{TransversalImage s d | transversalImageIdentity second == transversalImageIdentity first}
      -> {result:TransversalImage s d | result == first} @-}
observedSameImage :: TransversalImage s d -> TransversalImage s d -> TransversalImage s d
observedSameImage first second = transversalImageIdentityAgrees first second `seq` second
"""
TRANSVERSAL_IMAGE_INDEX_PUBLIC_GUARDS = {
    "transversal image index retains the complete source payload": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedInput",
        "result == coveredPageElementIdentity covered", "result /= coveredPageElementIdentity covered"),
    "transversal image index cannot substitute another source payload": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedInput",
        "result == coveredPageElementIdentity covered", "result == coveredPageElementIdentity other"),
    "transversal image index requires valid source coverage": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedInput", "coveredPageElementValid owner covered", "True"),
    "transversal image index retains the exact native image": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedImage", "result == transversalImageIdentity", "result /= transversalImageIdentity"),
    "transversal image index evaluation requires its source owner": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedImage",
        "(atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing\n                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasOwner owner))", "True"),
    "transversal image index evaluation requires its source coverage": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedImage", "coveredPageElementValid owner covered", "True"),
    "transversal image identity recovers the complete image": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedSameImage", "result == first", "result /= first"),
    "transversal image identity requires the same stored image": public_observation_guard(
        TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, "observedSameImage",
        "transversalImageIdentity second == transversalImageIdentity first", "True"),
}

NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module NativeDataImageExactPublicGuard where
import Atlas
import Atlas.Morphism.Data
import Atlas.Materialization
import Atlas.Witness
import AtlasTransposal
import OrderedAtlasTransposal
import PageElements.Structure (PageElement)
{-@ opaque-reflect mapAtlasHomData @-}
{-@ opaque-reflect mapAtlasTransposalData @-}

{-@ observedSymbolic :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           image == mapAtlasMorphismData (materializeAtlasHom witness hom) occurrence} @-}
observedSymbolic :: AtlasWitness source -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedSymbolic = mapAtlasHomData

{-@ observedNative :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | TransposalOwnedBy witness arrow}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           image == mapAtlasHomData witness (atlasTransposalHom arrow) occurrence} @-}
observedNative :: AtlasWitness source -> AtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedNative = mapAtlasTransposalData

{-@ observedOrdered :: witness:AtlasWitness source
      -> arrow:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal arrow)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           image == mapAtlasTransposalData witness (orderedAtlasTransposalTransposal arrow) occurrence} @-}
observedOrdered :: AtlasWitness source -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedOrdered = mapOrderedAtlasTransposalData

{-@ observedWholeImage :: witness:AtlasWitness source
      -> arrow:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal arrow)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasWitnessOwner witness))}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           image == mapAtlasMorphismData
             (materializeAtlasHom witness (atlasTransposalHom (orderedAtlasTransposalTransposal arrow))) occurrence} @-}
observedWholeImage :: AtlasWitness source -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedWholeImage witness arrow occurrence =
  let native = orderedAtlasTransposalTransposal arrow
  in atlasTransposalHomOwned witness native `seq`
     mapAtlasHomData witness (atlasTransposalHom native) occurrence `seq`
     mapAtlasTransposalData witness native occurrence `seq`
     mapOrderedAtlasTransposalData witness arrow occurrence
"""
NATIVE_DATA_IMAGE_EXACT_PUBLIC_GUARDS = {
    "exact data image symbolic evaluation retains materialization": public_observation_guard(
        NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, "observedSymbolic", "image == mapAtlasMorphismData", "image /= mapAtlasMorphismData"),
    "exact data image native evaluation retains its Hom": public_observation_guard(
        NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, "observedNative", "image == mapAtlasHomData", "image /= mapAtlasHomData"),
    "exact data image ordered evaluation retains its native arrow": public_observation_guard(
        NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, "observedOrdered", "image == mapAtlasTransposalData", "image /= mapAtlasTransposalData"),
    "exact data image complete evaluation retains its insertion": public_observation_guard(
        NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, "observedWholeImage", "image == mapAtlasMorphismData", "image /= mapAtlasMorphismData"),
    "exact data image complete evaluation requires compatibility": public_observation_guard(
        NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, "observedWholeImage", "TransposalCompatible (orderedAtlasTransposalTransposal arrow)", "True"),
    "exact data image complete evaluation requires its source owner": public_observation_guard(
        NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, "observedWholeImage",
        "(atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing\n                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasWitnessOwner witness))", "True"),
}

ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module OrderedPrimitiveDataImagePublicGuard where
import Atlas
import Atlas.Morphism.Data
import Atlas.Witness
import AtlasTransposal
import OrderedAtlasTransposal
import OrderedAtlasTransposal.Action
import PageElements.Structure (PageElement)
{-@ opaque-reflect mapOrderedAtlasTransposalData @-}

{-@ observedAction :: witness:AtlasWitness source
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> arrow:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal arrow)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasWitnessOwner witness))
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal arrow))
                == Just (atlasMorphism action)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           image == mapAtlasMorphismActionData action occurrence} @-}
observedAction :: AtlasWitness source
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
observedAction witness action arrow occurrence =
  orderedAtlasTransposalActionDataAgrees witness action arrow occurrence `seq`
    mapOrderedAtlasTransposalData witness arrow occurrence
"""
ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_GUARDS = {
    "ordered primitive data image requires a valid source occurrence": public_observation_guard(
        ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedAction", "atlasWitnessElementValid witness occurrence", "True"),
    "ordered primitive data image agrees with its included action": public_observation_guard(
        ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedAction", "image == mapAtlasMorphismActionData", "image /= mapAtlasMorphismActionData"),
    "ordered primitive data image requires the included primitive": public_observation_guard(
        ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedAction",
        "symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal arrow))\n                == Just (atlasMorphism action)", "True"),
    "ordered primitive data image requires its source owner": public_observation_guard(
        ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedAction",
        "(atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Nothing\n                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal arrow) == Just (atlasWitnessOwner witness))", "True"),
}

PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module PrimitiveDataImagePublicGuard where
import Atlas (atlasAcceptsDatum)
import Atlas.Morphism
import Atlas.Morphism.Data
import Atlas.Materialization (atlasMorphism, atlasMorphismSourceWitness)
import Atlas.Witness (atlasOwnersMembershipAgrees, atlasWitnessOwnerAgrees)
import DomanialInsertion.Core (applyInsertion, preimage, insertionLeftInverse)
import PageElements.Structure (PageElement)
{-@ opaque-reflect ownedAtlasInsertion @-}

{-@ observedActionImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           image == ownedMorphismImage
             (ownedAtlasInsertion (atlasMorphismSource action) (atlasMorphismTarget action)
               source (normalizedActionObject action source)
               (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source))} @-}
observedActionImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> AtlasMorphismImage sa ta ss ts sd td object
observedActionImage = mapAtlasMorphismActionData

{-@ observedPrimitiveImage :: first:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> second:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source
           && MorphismCellValid (atlasMorphismSource second) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           image == mapAtlasMorphismActionData second source} @-}
observedPrimitiveImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> AtlasMorphismImage sa ta ss ts sd td object
observedPrimitiveImage _ second source =
  atlasMorphism second `seq`
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness (atlasMorphism second))
    (atlasMorphismSource second) source `seq`
  primitiveMorphismDataAgrees second source `seq`
  mapAtlasMorphismData (atlasMorphism second) source

{-@ observedReconstruction :: image:AtlasMorphismImage sa ta ss ts sd td object
      -> {result:AtlasMorphismImage sa ta ss ts sd td object | result == image} @-}
observedReconstruction :: AtlasMorphismImage sa ta ss ts sd td object
  -> AtlasMorphismImage sa ta ss ts sd td object
observedReconstruction image = withAtlasMorphismImage image ownedMorphismImage

{-@ observedPackedInverse :: packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> datum:{sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum}
      -> {result:Maybe (sd source) | result == Just datum} @-}
observedPackedInverse :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> sd source -> Maybe (sd source)
observedPackedInverse packet datum =
  withAtlasMorphismImage (ownedMorphismImage packet) $ \stored ->
    atlasOwnersMembershipAgrees (ownedInsertionSourceOwner packet) (ownedInsertionSourceOwner stored)
      (ownedInsertionSource packet) `seq`
    insertionLeftInverse (ownedInsertionMapping stored) datum `seq`
    preimage (ownedInsertionMapping stored) (applyOwnedInsertion stored datum)
"""
PRIMITIVE_DATA_IMAGE_PUBLIC_GUARDS = {
    "primitive data image requires a valid source occurrence": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedActionImage", "MorphismCellValid (atlasMorphismSource action) source", "True"),
    "primitive data image retains the complete normalized packet": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedActionImage", "image == ownedMorphismImage", "image /= ownedMorphismImage"),
    "primitive data image requires the normalized component": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedActionImage", "mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source", "mapAtlasMorphismActionComponent action source"),
    "primitive data image agrees with its actual action": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedPrimitiveImage", "image == mapAtlasMorphismActionData second source", "image /= mapAtlasMorphismActionData second source"),
    "primitive data image cannot substitute another action": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedPrimitiveImage", "image == mapAtlasMorphismActionData second source", "image == mapAtlasMorphismActionData first source"),
    "primitive data image elimination retains the whole image": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedReconstruction", "result == image", "result /= image"),
    "primitive data image inverse requires accepted source data": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedPackedInverse", "atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum", "True"),
    "primitive data image inverse recovers its accepted input": public_observation_guard(
        PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, "observedPackedInverse", "result == Just datum", "result /= Just datum"),
}

INDEXED_ORDERED_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module IndexedOrderedPublicGuard where
import Atlas
import Atlas.Witness
import Atlas.Morphism
import Atlas.Morphism.Index
import AtlasTransposal
import AtlasTransposal.Element
import AtlasTransposal.Action
import OrderedAtlasTransposal
import OrderedAtlasTransposal.Action
import DomanialInsertion.Core (applyInsertion, preimage, insertionLeftInverse)
import PageElements.Structure (PageElement)

{-@ observedIndex :: sourceEquality:AtlasObjectEquality source sa ss sd -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {native:AtlasMorphismAction m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource native) == atlasOwner (atlasMorphismSource action)
           && atlasOwner (atlasMorphismTarget native) == atlasOwner (atlasMorphismTarget action)
           && atlasMorphismObjectMapWitness native == atlasMorphismObjectMapWitness action
           && atlasMorphismActionIdentity native == atlasMorphismActionIdentity action} @-}
observedIndex :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
observedIndex = atlasMorphismActionFor

{-@ observedPacket :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> backward:(target:TransposalElementData ta ts td
           -> Maybe ({source:TransposalElementData sa ss sd |
                transposalElementValid (atlasMorphismTarget action) target
                  => transposalElementValid (atlasMorphismSource action) source}))
      -> (source:{TransposalElementData sa ss sd | transposalElementValid (atlasMorphismSource action) source}
           -> {backward (mapTransposalMorphismElement action source) == Just source})
      -> (left:{TransposalElementData sa ss sd | transposalElementValid (atlasMorphismSource action) left}
           -> right:{TransposalElementData sa ss sd |
                transposalElementValid (atlasMorphismSource action) right && atlasTransposalElementLT left right}
           -> {atlasTransposalElementLT (mapTransposalMorphismElement action left) (mapTransposalMorphismElement action right)})
      -> {result:OrderedMorphismAction m sa ta ss ts sd td so sf to tf |
           orderedMorphism result == action && orderedObjectPreimage result == backward} @-}
observedPacket :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (TransposalElementData sa ss sd -> ())
  -> (TransposalElementData sa ss sd -> TransposalElementData sa ss sd -> ())
  -> OrderedMorphismAction m sa ta ss ts sd td so sf to tf
observedPacket = orderedMorphismAction

{-@ observedPacketIndex :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:OrderedMorphismAction m sa ta ss ts sd td so sf to tf
      -> {native:OrderedMorphismAction m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           orderedMorphism native == atlasMorphismActionFor sourceEquality targetEquality (orderedMorphism action)
           && orderedObjectPreimage native == orderedObjectPreimageFor sourceEquality targetEquality action} @-}
observedPacketIndex :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> OrderedMorphismAction m sa ta ss ts sd td so sf to tf
  -> OrderedMorphismAction m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
observedPacketIndex = orderedMorphismActionFor

{-@ observedNative :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> action:OrderedMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> {result:OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal result)
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal result))
                == Just (atlasMorphism (orderedMorphism action))
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result)
                == Just (atlasOwner (atlasMorphismSource (orderedMorphism action)))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result)
                == Just (atlasOwner (atlasMorphismTarget (orderedMorphism action)))
           && atlasTransposalSourceValid (orderedAtlasTransposalTransposal result)
                == transposalElementValid (atlasMorphismSource (orderedMorphism action))
           && atlasTransposalPathValid (orderedAtlasTransposalTransposal result)
                == transposalElementValid (atlasMorphismSource (orderedMorphism action))
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (orderedMorphism action)
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result) == orderedObjectPreimage action} @-}
observedNative :: AtlasWitness source -> AtlasWitness target
  -> OrderedMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
observedNative = orderedAtlasTransposalFromAction

{-@ observedIndexRetains :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {identity:AtlasMorphismActionIdentity | identity == atlasMorphismActionIdentity action} @-}
observedIndexRetains :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> AtlasMorphismActionIdentity
observedIndexRetains sourceEquality targetEquality action =
  atlasMorphismActionIdentity (atlasMorphismActionFor sourceEquality targetEquality action)

{-@ observedCallbacks :: first:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> second:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismActionIdentity second == atlasMorphismActionIdentity first}
      -> {mapAtlasMorphismActionObject first == mapAtlasMorphismActionObject second
           && mapAtlasMorphismActionComponent first == mapAtlasMorphismActionComponent second} @-}
observedCallbacks :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> ()
observedCallbacks = atlasMorphismActionIdentityAgrees

{-@ observedIdentityAgrees :: first:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> second:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismActionIdentity second == atlasMorphismActionIdentity first}
      -> {first == second} @-}
observedIdentityAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> ()
observedIdentityAgrees = atlasMorphismActionIdentityAgrees

{-@ observedIndexedApply :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> native:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismActionIdentity native == atlasMorphismActionIdentity action}
      -> occurrence:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) occurrence}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) occurrence datum}
      -> {result:td (AtlasMappedObject m object) |
           atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action occurrence) result} @-}
observedIndexedApply :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> td (AtlasMappedObject m object)
observedIndexedApply action native occurrence datum =
  atlasMorphismActionIdentityAgrees action native `seq`
  let packet = ownedAtlasInsertion (atlasMorphismSource native) (atlasMorphismTarget native)
        occurrence (mapAtlasMorphismActionObject native occurrence) (mapAtlasMorphismActionComponent native occurrence)
  in applyOwnedInsertion packet datum

{-@ observedIndexedInverse :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> native:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismActionIdentity native == atlasMorphismActionIdentity action}
      -> occurrence:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) occurrence}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) occurrence datum}
      -> {preimage (mapAtlasMorphismActionComponent action occurrence)
           (applyInsertion (mapAtlasMorphismActionComponent action occurrence) datum) == Just datum} @-}
observedIndexedInverse :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
observedIndexedInverse action native occurrence datum =
  atlasMorphismActionIdentityAgrees action native `seq`
  let packet = ownedAtlasInsertion (atlasMorphismSource native) (atlasMorphismTarget native)
        occurrence (mapAtlasMorphismActionObject native occurrence) (mapAtlasMorphismActionComponent native occurrence)
  in insertionLeftInverse (ownedInsertionMapping packet) datum

"""

INDEXED_ORDERED_PUBLIC_GUARDS = {
    "indexed ordered action retains its identity package": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIndex", "atlasMorphismActionIdentity native ==", "atlasMorphismActionIdentity native /="),
    "indexed ordered action identity requires the same package": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIdentityAgrees", "atlasMorphismActionIdentity second == atlasMorphismActionIdentity first", "True"),
    "indexed ordered action retains the complete action": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIndexRetains", "identity == atlasMorphismActionIdentity action", "identity /= atlasMorphismActionIdentity action"),
    "indexed ordered component requires accepted source data": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIndexedApply", "atlasAcceptsDatum (atlasMorphismSource action) occurrence datum", "True"),
    "indexed ordered component returns accepted target data": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIndexedApply", "atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action occurrence) result", "False"),
    "indexed ordered component inverse requires accepted source data": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIndexedInverse", "atlasAcceptsDatum (atlasMorphismSource action) occurrence datum", "True"),
    "indexed ordered component inverse recovers its accepted input": public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, "observedIndexedInverse", "== Just datum", "/= Just datum"),

    'indexed ordered action retains its source owner': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedIndex', 'atlasOwner (atlasMorphismSource native) ==', 'atlasOwner (atlasMorphismSource native) /='),
    'indexed ordered action retains its target owner': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedIndex', 'atlasOwner (atlasMorphismTarget native) ==', 'atlasOwner (atlasMorphismTarget native) /='),
    'indexed ordered action retains its object-map witness': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedIndex', 'atlasMorphismObjectMapWitness native ==', 'atlasMorphismObjectMapWitness native /='),
    'indexed ordered action retains its object callback': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedCallbacks', 'mapAtlasMorphismActionObject first ==', 'mapAtlasMorphismActionObject first /='),
    'indexed ordered action retains its component callback': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedCallbacks', 'mapAtlasMorphismActionComponent first ==', 'mapAtlasMorphismActionComponent first /='),
    'indexed ordered packet retains its morphism': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacket', 'orderedMorphism result ==', 'orderedMorphism result /='),
    'indexed ordered packet retains its inverse': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacket', 'orderedObjectPreimage result ==', 'orderedObjectPreimage result /='),
    'indexed ordered packet requires inverse evidence': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacket', 'backward (mapTransposalMorphismElement action source) == Just source', 'True'),
    'indexed ordered packet requires order evidence': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacket', 'atlasTransposalElementLT (mapTransposalMorphismElement action left) (mapTransposalMorphismElement action right)', 'True'),
    'indexed ordered packet requires preimage membership': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacket',
        'transposalElementValid (atlasMorphismTarget action) target\n                  => transposalElementValid (atlasMorphismSource action) source', 'True'),
    'indexed ordered reindexing retains its morphism': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacketIndex', 'orderedMorphism native ==', 'orderedMorphism native /='),
    'indexed ordered reindexing retains its inverse': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedPacketIndex', 'orderedObjectPreimage native ==', 'orderedObjectPreimage native /='),
    'indexed ordered native arrow retains its primitive morphism': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', '== Just (atlasMorphism (orderedMorphism action))', '/= Just (atlasMorphism (orderedMorphism action))'),
    'indexed ordered native arrow retains its source owner': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', '== Just (atlasOwner (atlasMorphismSource (orderedMorphism action)))', '/= Just (atlasOwner (atlasMorphismSource (orderedMorphism action)))'),
    'indexed ordered native arrow retains its target owner': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', '== Just (atlasOwner (atlasMorphismTarget (orderedMorphism action)))', '/= Just (atlasOwner (atlasMorphismTarget (orderedMorphism action)))'),
    'indexed ordered native arrow retains its source domain': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', 'atlasTransposalSourceValid (orderedAtlasTransposalTransposal result)\n                ==', 'atlasTransposalSourceValid (orderedAtlasTransposalTransposal result)\n                /='),
    'indexed ordered native arrow retains its path domain': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', 'atlasTransposalPathValid (orderedAtlasTransposalTransposal result)\n                ==', 'atlasTransposalPathValid (orderedAtlasTransposalTransposal result)\n                /='),
    'indexed ordered native arrow retains its object map': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', 'mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)\n                ==', 'mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)\n                /='),
    'indexed ordered native arrow retains its inverse': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', 'atlasTransposalPreimage (orderedAtlasTransposalTransposal result) ==', 'atlasTransposalPreimage (orderedAtlasTransposalTransposal result) /='),
    'indexed ordered native arrow retains owner compatibility': public_observation_guard(
        INDEXED_ORDERED_PUBLIC_SOURCE, 'observedNative', 'TransposalCompatible (orderedAtlasTransposalTransposal result)', 'not (TransposalCompatible (orderedAtlasTransposalTransposal result))'),
}


IDENTITY_OBSERVATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module IdentityObservationPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum)
import Atlas.Morphism (identityAtlasMorphismObject, identityAtlasMorphismComponent, identityAtlasMorphismObserve)
import DomanialInsertion (applyInsertion)
import PageElements.Structure (PageElement)

{-@ observedIdentity :: owner:Atlas a s d o f
      -> source:PageElement s object
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> observe:(forall cell. PageElement s cell -> d cell -> result)
      -> {observe (identityAtlasMorphismObject owner source)
            (applyInsertion (identityAtlasMorphismComponent owner source) datum)
           == observe source datum} @-}
observedIdentity :: Atlas a s d o f -> PageElement s object -> d object
  -> (forall cell. PageElement s cell -> d cell -> result) -> ()
observedIdentity = identityAtlasMorphismObserve
"""

IDENTITY_OBSERVATION_PUBLIC_GUARDS = {
    "identity component observation retains the complete pair": public_observation_guard(
        IDENTITY_OBSERVATION_PUBLIC_SOURCE, "observedIdentity",
        "== observe source datum", "/= observe source datum"),
    "identity component observation requires accepted data": public_observation_guard(
        IDENTITY_OBSERVATION_PUBLIC_SOURCE, "observedIdentity",
        "atlasAcceptsDatum owner source datum", "True"),
}

ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasMapOwnerAgreementPublicGuard where
import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum)
import AtlasMap
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers)
import PageElements.Structure (PageElement)

{-@ observedOwner :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:PageElement s cell -> datum:d cell -> witness:CoverageWitness a s d
      -> {atlasMapCellValid value source == cellTraceValid owner source
           && atlasMapAcceptsDatum value source datum == atlasAcceptsDatum owner source datum
           && atlasMapWitnessCovers value source datum witness == coverageWitnessCovers owner source datum witness} @-}
observedOwner :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s cell
  -> d cell -> CoverageWitness a s d -> ()
observedOwner value owner source datum witness =
  atlasMapOwnerAgrees value owner source datum `seq`
    atlasMapCoverageAgrees value owner source datum witness
"""
ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_GUARDS = {
    "Atlas map owner agreement requires the complete owner": public_observation_guard(
        ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_SOURCE, "observedOwner",
        "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "Atlas map owner agreement retains trace validity": public_observation_guard(
        ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_SOURCE, "observedOwner", "== cellTraceValid", "/= cellTraceValid"),
    "Atlas map owner agreement retains raw membership": public_observation_guard(
        ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_SOURCE, "observedOwner", "== atlasAcceptsDatum", "/= atlasAcceptsDatum"),
    "Atlas map owner agreement retains coverage": public_observation_guard(
        ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_SOURCE, "observedOwner", "== coverageWitnessCovers", "/= coverageWitnessCovers"),
}

CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterUnitComponentPublicGuard where
import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasExtent (cellTraceValid)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedDatumValid)
import Charter.Unit.Component
import DomanialInsertion.Core (applyInsertion, preimage)
import PageElements.Structure (PageElement)

{-@ observedValue :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {charted:ChartedDatum a s d object | chartedCellDataValue charted == datum
           && chartedDatumValid owner source charted
           && atlasAcceptsDatum (chartAtlas owner) source charted} @-}
observedValue :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> d object -> ChartedDatum a s d object
observedValue = chartUnitValue

{-@ observedForward :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {charted:ChartedDatum a s d object | charted == chartUnitValue value owner source datum
           && atlasAcceptsDatum (chartAtlas owner) source charted} @-}
observedForward :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> d object -> ChartedDatum a s d object
observedForward value owner source datum = applyInsertion (chartUnitComponent value owner source) datum

{-@ observedInverse :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {result:Maybe ({recovered:d object | atlasAcceptsDatum owner source recovered}) |
           result == Just (chartedCellDataValue datum)} @-}
observedInverse :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> ChartedDatum a s d object -> Maybe (d object)
observedInverse value owner source datum =
  chartUnitPreimage owner source datum `seq` preimage (chartUnitComponent value owner source) datum

{-@ observedRoundTrip :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {chartUnitValue value owner source (chartedCellDataValue datum) == datum} @-}
observedRoundTrip :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> ChartedDatum a s d object -> ()
observedRoundTrip = chartUnitRoundTrip
"""
CHARTER_UNIT_COMPONENT_PUBLIC_GUARDS = {
    "unit component requires the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedValue",
        "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit component requires a valid source occurrence": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedValue", "cellTraceValid owner source", "True"),
    "unit component requires accepted source data": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedValue", "atlasAcceptsDatum owner source datum", "True"),
    "unit component retains the source datum": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedValue", "chartedCellDataValue charted == datum", "chartedCellDataValue charted /= datum"),
    "unit component retains canonical cached data": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedValue", "&& chartedDatumValid owner source charted", "&& not (chartedDatumValid owner source charted)"),
    "unit component forward retains the entire cached value": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedForward", "charted == chartUnitValue", "charted /= chartUnitValue"),
    "unit component forward produces accepted allocated data": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedForward", "&& atlasAcceptsDatum (chartAtlas owner) source charted", "&& not (atlasAcceptsDatum (chartAtlas owner) source charted)"),
    "unit component inverse requires accepted allocated data": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedInverse", "atlasAcceptsDatum (chartAtlas owner) source datum", "True"),
    "unit component inverse retains projection": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedInverse", "result == Just", "result /= Just"),
    "unit component round trip retains the entire canonical cache": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedRoundTrip", "(chartedCellDataValue datum) == datum", "(chartedCellDataValue datum) /= datum"),
    "unit component round trip requires accepted cached data": public_observation_guard(
        CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, "observedRoundTrip", "atlasAcceptsDatum (chartAtlas owner) source datum", "True"),
}


CHARTER_UNIT_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The allocated unit's natural data action on the owning Atlas map.
module CharterUnitActionPublicGuard where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum, atlasAcceptsDatumNormalized
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasNormalizationAgrees
  , mapAtlasData )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, IdentityAtlasObjectMap, identityAtlasObjectMap
  , identityAtlasMorphismObject, identityAtlasMorphismComponent, identityAtlasMorphismPreservesArrow
  , identityAtlasMorphismAction, atlasMorphismActionNaturality, mapPrimitiveElement
  , atlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent )
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Charter.Allocation (chartAtlas, chartAtlasDataMap)
import Charter.Data
  ( ChartedDatum, chartedDataMap, chartedCellDataEqual, chartedDatumValidNormalized )
import Charter.Unit.Component (chartUnitValue, chartUnitComponent)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, composeInsertions, composeInsertionsApply)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget, pageElementArrow
  , somePageElementPrecedes, somePageElementTransported )

import Charter.Unit.Action

{-@ observedNormalization :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {chartUnitValue value owner (normalizeAtlasElement owner source) datum
           == chartUnitValue value owner source datum} @-}
observedNormalization :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> ()
observedNormalization = chartUnitValueNormalized

{-@ observedNaturality :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {chartUnitValue value owner (arrowTarget arrow) (applyInsertion (mapAtlasData owner arrow) datum)
           == chartedDataMap owner arrow (chartUnitValue value owner (arrowSource arrow) datum)} @-}
observedNaturality :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElementArrow s source target -> d source -> ()
observedNaturality = chartUnitValueNaturality

{-@ observedIndexed :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> {component:DomanialInsertion
           ({datum:d object | atlasAcceptsDatum owner source datum})
           ({datum:ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap object) |
                atlasAcceptsDatum (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner) source) datum}) |
           component == composeInsertions (identityAtlasMorphismComponent (chartAtlas owner) source)
             (chartUnitComponent value owner source)} @-}
observedIndexed :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object
  -> DomanialInsertion (d object) (ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap object))
observedIndexed = chartUnitComponents

{-@ observedAction :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {action:AtlasMorphismAction IdentityAtlasObjectMap
           a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f |
           atlasMorphismSource action == owner && atlasMorphismTarget action == chartAtlas owner
           && atlasMorphismObjectMapWitness action == identityAtlasObjectMap
           && mapAtlasMorphismActionObject action == identityAtlasMorphismObject (chartAtlas owner)
           && mapAtlasMorphismActionComponent action == chartUnitComponents value owner} @-}
observedAction :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasMorphismAction IdentityAtlasObjectMap
       a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f
observedAction = chartUnitAction

"""

CHARTER_UNIT_ACTION_PUBLIC_GUARDS = {
    "unit action normalization retains the whole cache": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNormalization", "== chartUnitValue value owner source datum", "/= chartUnitValue value owner source datum"),
    "unit action normalization requires its owner": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNormalization", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit action normalization requires a valid occurrence": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNormalization", "cellTraceValid owner source", "True"),
    "unit action normalization requires an accepted datum": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNormalization", "atlasAcceptsDatum owner source datum", "True"),
    "unit action naturality retains the complete transported cache": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNaturality", "== chartedDataMap owner arrow", "/= chartedDataMap owner arrow"),
    "unit action naturality requires a valid source": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNaturality", "cellTraceValid owner (arrowSource arrow)", "True"),
    "unit action naturality requires a valid target": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNaturality", "cellTraceValid owner (arrowTarget arrow)", "True"),
    "unit action naturality requires an accepted datum": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedNaturality", "atlasAcceptsDatum owner (arrowSource arrow) datum", "True"),
    "unit action indexed component retains the complete insertion": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedIndexed", "component == composeInsertions", "component /= composeInsertions"),
    "unit action assembly requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedAction", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit action assembly retains its source owner": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedAction", "atlasMorphismSource action == owner", "atlasMorphismSource action /= owner"),
    "unit action assembly retains its allocated target": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedAction", "atlasMorphismTarget action == chartAtlas owner", "atlasMorphismTarget action /= chartAtlas owner"),
    "unit action assembly retains its object-map witness": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedAction", "atlasMorphismObjectMapWitness action == identityAtlasObjectMap", "atlasMorphismObjectMapWitness action /= identityAtlasObjectMap"),
    "unit action assembly retains its object callback": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedAction", "mapAtlasMorphismActionObject action == identityAtlasMorphismObject", "mapAtlasMorphismActionObject action /= identityAtlasMorphismObject"),
    "unit action assembly retains its component callback": public_observation_guard(
        CHARTER_UNIT_ACTION_PUBLIC_SOURCE, "observedAction", "mapAtlasMorphismActionComponent action == chartUnitComponents", "mapAtlasMorphismActionComponent action /= chartUnitComponents"),
}


TRANSPOSAL_RELABEL_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasTransposalElementReindexPublicGuard where

import Atlas
  ( Atlas, atlasPagination, normalizeAtlasElement, normalizeSomeAtlasElement
  , normalizeSomeAtlasElementRetains, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import AtlasTransposal.Element (transposalElementSource, transposalElementValid, transposalElementsEqual)
import AtlasTransposal.Element (TransposalElementData)

import AtlasTransposal.Element.Reindex

{-@ observedRelabel :: sourceOwner:Atlas sa s sd o f
      -> targetOwner:{Atlas ta s td o f | atlasPagination targetOwner == atlasPagination sourceOwner}
      -> source:TransposalElementData sa s sd
      -> {target:TransposalElementData ta s td |
           transposalElementSource target == normalizeSomeAtlasElement targetOwner (transposalElementSource source)
           && (transposalElementValid sourceOwner source =>
                (transposalElementValid targetOwner target
                 && transposalElementSource target == transposalElementSource source))} @-}
observedRelabel :: Atlas sa s sd o f -> Atlas ta s td o f
  -> TransposalElementData sa s sd -> TransposalElementData ta s td
observedRelabel = relabelTransposalElement

{-@ observedRoundTrip :: sourceOwner:Atlas sa s sd o f
      -> targetOwner:{Atlas ta s td o f | atlasPagination targetOwner == atlasPagination sourceOwner}
      -> source:{TransposalElementData sa s sd | transposalElementValid sourceOwner source}
      -> {relabelTransposalElement targetOwner sourceOwner
            (relabelTransposalElement sourceOwner targetOwner source) == source} @-}
observedRoundTrip :: Atlas sa s sd o f -> Atlas ta s td o f
  -> TransposalElementData sa s sd -> ()
observedRoundTrip = relabelTransposalRoundTrip

"""

TRANSPOSAL_RELABEL_PUBLIC_GUARDS = {
    "relabel retains the exact normalized raw occurrence": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRelabel", "== normalizeSomeAtlasElement", "/= normalizeSomeAtlasElement"),
    "relabel requires equal paginations": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRelabel", "atlasPagination targetOwner == atlasPagination sourceOwner", "True"),
    "relabel preserves valid membership": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRelabel", "transposalElementValid targetOwner target\n", "not (transposalElementValid targetOwner target)\n"),
    "relabel preserves the complete owning source": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRelabel", "transposalElementSource target == transposalElementSource source", "transposalElementSource target /= transposalElementSource source"),
    "relabel membership requires a valid source": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRelabel", "transposalElementValid sourceOwner source =>", "True =>"),
    "relabel round trip retains the whole element": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRoundTrip", ") == source}", ") /= source}"),
    "relabel round trip requires a valid source": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRoundTrip", "transposalElementValid sourceOwner source", "True"),
    "relabel round trip requires equal paginations": public_observation_guard(
        TRANSPOSAL_RELABEL_PUBLIC_SOURCE, "observedRoundTrip", "atlasPagination targetOwner == atlasPagination sourceOwner", "True"),
}


CHARTER_UNIT_ORDERED_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterUnitOrderedPublicGuard where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner
  , normalizeAtlasElement, normalizeSomeAtlasElement, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( IdentityAtlasObjectMap, identityAtlasMorphismAction, identityAtlasMorphismObject
  , identityAtlasMorphismElements, mapAtlasMorphismActionElement )
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Witness
  ( AtlasWitness, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, atlasWitnessElementValid )
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal
  ( atlasTransposalElementLT, atlasTransposalOrderAgrees, atlasTransposalSourceOwner, atlasTransposalTargetOwner )
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementSource, transposalElementValid, transposalElementsEqual )
import AtlasTransposal.Element.Reindex (relabelTransposalElement, relabelTransposalRoundTrip)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Unit.Action (chartUnitAction)
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposalTransposal, mapOrderedAtlasTransposalData)
import OrderedAtlasTransposal.Action
  ( OrderedMorphismAction, orderedMorphismAction, orderedMorphism, orderedObjectPreimage
  , orderedMorphismActionFor, orderedAtlasTransposalFromAction, orderedAtlasTransposalActionDataAgrees )
import PageElements.Structure (PageElement, SomePageElement (..))

import Charter.Unit.Ordered

{-@ observedElements :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:SomePageElement s
      -> {mapAtlasMorphismActionElement (chartUnitAction value owner) source
           == normalizeSomeAtlasElement (chartAtlas owner) source} @-}
observedElements :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> SomePageElement s -> ()
observedElements = chartUnitElements

{-@ observedMap :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:TransposalElementData a s d
      -> {mapTransposalMorphismElement (chartUnitAction value owner) source
           == relabelTransposalElement owner (chartAtlas owner) source} @-}
observedMap :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> TransposalElementData a s d -> ()
observedMap = chartUnitObjectMap

{-@ observedPreimage :: owner:Atlas a s d o f
      -> target:TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
      -> {result:Maybe ({source:TransposalElementData a s d |
           transposalElementValid (chartAtlas owner) target =>
             (transposalElementValid owner source && transposalElementSource source == transposalElementSource target)}) |
           result == Just (relabelTransposalElement (chartAtlas owner) owner target)} @-}
observedPreimage :: Atlas a s d o f
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> Maybe (TransposalElementData a s d)
observedPreimage = chartUnitObjectPreimage

{-@ observedLeftInverse :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{TransposalElementData a s d | transposalElementValid owner source}
      -> {chartUnitObjectPreimage owner
            (mapTransposalMorphismElement (chartUnitAction value owner) source) == Just source} @-}
observedLeftInverse :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> TransposalElementData a s d -> ()
observedLeftInverse = chartUnitObjectLeftInverse

{-@ observedOrder :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> left:{TransposalElementData a s d | transposalElementValid owner left}
      -> right:{TransposalElementData a s d | transposalElementValid owner right}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT
           (mapTransposalMorphismElement (chartUnitAction value owner) left)
           (mapTransposalMorphismElement (chartUnitAction value owner) right)} @-}
observedOrder :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> TransposalElementData a s d -> TransposalElementData a s d -> ()
observedOrder = chartUnitPreservesOrder

{-@ observedAction :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:OrderedMorphismAction IdentityAtlasObjectMap
           a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f |
           orderedMorphism result == chartUnitAction value owner
           && orderedObjectPreimage result == chartUnitObjectPreimage owner} @-}
observedAction :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> OrderedMorphismAction IdentityAtlasObjectMap
       a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f
observedAction = chartUnitOrderedAction

{-@ observedAssembly :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:OrderedAtlasTransposal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           result == orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness (chartAtlas owner))
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality (chartUnitOrderedAction value owner))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner (chartAtlas owner))} @-}
observedAssembly :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> OrderedAtlasTransposal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
observedAssembly = chartUnitOrdered

{-@ observedData :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> witness:{AtlasWitness (AtlasObject a s d) | atlasWitnessOwner witness == atlasOwner owner}
      -> source:{PageElement (AtlasObjectPaginationScope (AtlasObject a s d)) object |
           atlasWitnessElementValid witness source}
      -> {mapOrderedAtlasTransposalData witness (chartUnitOrdered value owner) source
           == mapAtlasMorphismActionData (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                (chartUnitAction value owner)) source} @-}
observedData :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasWitness (AtlasObject a s d) -> PageElement (AtlasObjectPaginationScope (AtlasObject a s d)) object -> ()
observedData = chartUnitOrderedDataFor

"""

CHARTER_UNIT_ORDERED_PUBLIC_GUARDS = {
    "unit ordered raw elements retain normalization": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedElements", "== normalizeSomeAtlasElement", "/= normalizeSomeAtlasElement"),
    "unit ordered raw elements require the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedElements", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit ordered object map retains exact relabeling": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedMap", "== relabelTransposalElement", "/= relabelTransposalElement"),
    "unit ordered object map requires the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedMap", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit ordered raw preimage always retains the relabeled result": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedPreimage", "result == Just", "result /= Just"),
    "unit ordered preimage membership requires a valid target": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedPreimage", "transposalElementValid (chartAtlas owner) target =>", "True =>"),
    "unit ordered preimage retains complete source identity": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedPreimage", "transposalElementSource source == transposalElementSource target", "transposalElementSource source /= transposalElementSource target"),
    "unit ordered left inverse recovers the whole source": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedLeftInverse", ") == Just source}", ") /= Just source}"),
    "unit ordered left inverse requires a valid source": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedLeftInverse", "transposalElementValid owner source", "True"),
    "unit ordered left inverse requires the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedLeftInverse", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit ordered action retains the complete order relation": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedOrder", "atlasTransposalElementLT left right ==", "atlasTransposalElementLT left right /="),
    "unit ordered order requires a valid left source": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedOrder", "transposalElementValid owner left", "True"),
    "unit ordered order requires a valid right source": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedOrder", "transposalElementValid owner right", "True"),
    "unit ordered packet retains its morphism": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAction", "orderedMorphism result ==", "orderedMorphism result /="),
    "unit ordered packet retains its inverse": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAction", "orderedObjectPreimage result ==", "orderedObjectPreimage result /="),
    "unit ordered packet requires the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAction", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit ordered assembly retains the native constructor": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAssembly", "result == orderedAtlasTransposalFromAction", "result /= orderedAtlasTransposalFromAction"),
    "unit ordered assembly retains compatibility": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAssembly", "&& TransposalCompatible (orderedAtlasTransposalTransposal result)", "&& not (TransposalCompatible (orderedAtlasTransposalTransposal result))"),
    "unit ordered assembly retains its source owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAssembly", "atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) ==", "atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) /="),
    "unit ordered assembly retains its target owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAssembly", "atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) ==", "atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) /="),
    "unit ordered assembly requires the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedAssembly", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit ordered data retains the native indexed image": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedData", "== mapAtlasMorphismActionData", "/= mapAtlasMorphismActionData"),
    "unit ordered data requires the witness owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedData", "atlasWitnessOwner witness == atlasOwner owner", "True"),
    "unit ordered data requires a valid source": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedData", "atlasWitnessElementValid witness source", "True"),
    "unit ordered data requires the Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, "observedData", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
}


ACCEPTED_INSERTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AcceptedInsertionPublicGuard where
import DomanialInsertion.Core (DomanialInsertion, composeInsertions, applyInsertion)
import DomanialInsertion.Accepted

{-@ observedComposition :: source:(a -> Bool) -> middle:(b -> Bool) -> target:(c -> Bool)
      -> second:DomanialInsertion ({x:b | middle x}) ({x:c | target x})
      -> first:DomanialInsertion ({x:a | source x}) ({x:b | middle x})
      -> {result:DomanialInsertion ({x:a | source x}) ({x:c | target x}) |
           result == composeInsertions second first} @-}
observedComposition :: forall b c a. (a -> Bool) -> (b -> Bool) -> (c -> Bool)
  -> DomanialInsertion b c -> DomanialInsertion a b -> DomanialInsertion a c
observedComposition = composeAcceptedInsertions

{-@ observedCompositionApply :: source:(a -> Bool) -> middle:(b -> Bool) -> target:(c -> Bool)
      -> second:DomanialInsertion ({x:b | middle x}) ({x:c | target x})
      -> first:DomanialInsertion ({x:a | source x}) ({x:b | middle x})
      -> datum:{a | source datum}
      -> {applyInsertion (composeInsertions second first) datum
           == applyInsertion second (applyInsertion first datum)} @-}
observedCompositionApply :: forall b c a. (a -> Bool) -> (b -> Bool) -> (c -> Bool)
  -> DomanialInsertion b c -> DomanialInsertion a b -> a -> ()
observedCompositionApply = composeAcceptedInsertionsApply

{-@ observedApply :: source:(a -> Bool) -> target:(b -> Bool)
      -> mapping:DomanialInsertion ({x:a | source x}) ({x:b | target x})
      -> datum:{a | source datum}
      -> {result:b | target result && result == applyInsertion mapping datum} @-}
observedApply :: (a -> Bool) -> (b -> Bool) -> DomanialInsertion a b -> a -> b
observedApply = applyAcceptedInsertion

"""

ACCEPTED_INSERTION_PUBLIC_GUARDS = {
    "accepted insertion composition retains the complete insertion": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedComposition", "result == composeInsertions", "result /= composeInsertions"),
    "accepted insertion composition requires target acceptance": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedComposition", "second:DomanialInsertion ({x:b | middle x}) ({x:c | target x})", "second:DomanialInsertion ({x:b | middle x}) c"),
    "accepted insertion composition requires the intermediate carrier": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedComposition", "first:DomanialInsertion ({x:a | source x}) ({x:b | middle x})", "first:DomanialInsertion ({x:a | source x}) b"),
    "accepted insertion composition application retains the computed value": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedCompositionApply", "== applyInsertion second", "/= applyInsertion second"),
    "accepted insertion composition application requires an accepted datum": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedCompositionApply", "datum:{a | source datum}", "datum:a"),
    "accepted insertion application retains target acceptance": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedApply", "target result &&", "not (target result) &&"),
    "accepted insertion application retains the computed value": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedApply", "result == applyInsertion", "result /= applyInsertion"),
    "accepted insertion application requires an accepted datum": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedApply", "datum:{a | source datum}", "datum:a"),
    "accepted insertion application requires target acceptance": public_observation_guard(
        ACCEPTED_INSERTION_PUBLIC_SOURCE, "observedApply", "mapping:DomanialInsertion ({x:a | source x}) ({x:b | target x})", "mapping:DomanialInsertion ({x:a | source x}) b"),
}


IDENTITY_PAYLOAD_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-# LANGUAGE GADTs #-}
module IdentityPayloadPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum)
import Atlas.Morphism (identityAtlasMorphismObject, identityAtlasMorphismComponent)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Action (identityTransversalPayload)
import DomanialInsertion.Core (applyInsertion)
import PageElements.Structure (PageElement)

{-@ observedPayload :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> observe:(forall cell. occurrence:PageElement s cell -> value:d cell
           -> {image:TransversalImage s d | image == TransversalImage occurrence value})
      -> {TransversalImage (identityAtlasMorphismObject owner source)
            (applyInsertion (identityAtlasMorphismComponent owner source) datum)
           == TransversalImage source datum} @-}
observedPayload :: forall a s d o f object. Atlas a s d o f -> PageElement s object -> d object
  -> (forall cell. PageElement s cell -> d cell -> TransversalImage s d) -> ()
observedPayload = identityTransversalPayload
"""

IDENTITY_PAYLOAD_PUBLIC_GUARDS = {
    "identity payload retains the complete dependent pair": public_observation_guard(
        IDENTITY_PAYLOAD_PUBLIC_SOURCE, "observedPayload", "== TransversalImage source datum", "/= TransversalImage source datum"),
    "identity payload requires an accepted datum": public_observation_guard(
        IDENTITY_PAYLOAD_PUBLIC_SOURCE, "observedPayload", "datum:{d object | atlasAcceptsDatum owner source datum}", "datum:d object"),
    "identity payload requires the exact dependent observer": public_observation_guard(
        IDENTITY_PAYLOAD_PUBLIC_SOURCE, "observedPayload", "image == TransversalImage occurrence value", "True"),
}


COMPOSITE_PAYLOAD_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CompositePayloadPublicGuard where
import Atlas (atlasAcceptsDatum, normalizeAtlasElement)
import Atlas.Witness (atlasOwner)
import Atlas.Morphism
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Action (compositeTransversalPayload)
import DomanialInsertion.Core (applyInsertion)
import PageElements.Structure (PageElement)

{-@ observedCompositePayload :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. occurrence:PageElement ts cell -> value:td cell
           -> {image:TransversalImage ts td | image == TransversalImage occurrence value})
      -> {TransversalImage (compositeActionObject second first source)
            (applyInsertion (compositeActionComponent second first source) datum)
           == TransversalImage
             (mapAtlasMorphismActionObject second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (applyInsertion
               (mapAtlasMorphismActionComponent second
                 (normalizeAtlasElement (atlasMorphismSource second)
                   (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
               (applyInsertion (mapAtlasMorphismActionComponent first source) datum))} @-}
observedCompositePayload
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> TransversalImage ts td) -> ()
observedCompositePayload = compositeTransversalPayload
"""

COMPOSITE_PAYLOAD_PUBLIC_GUARDS = {
    "composite payload requires the actual middle owner": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "composite payload requires a valid source occurrence": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "MorphismCellValid (atlasMorphismSource first) source", "True"),
    "composite payload requires accepted source data": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "atlasAcceptsDatum (atlasMorphismSource first) source datum", "True"),
    "composite payload requires the exact dependent observer": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "image == TransversalImage occurrence value", "True"),
    "composite payload retains the full sequential image": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "== TransversalImage\n", "/= TransversalImage\n"),
    "composite payload retains intermediate normalization": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "(normalizeAtlasElement (atlasMorphismSource second)\n                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source)))",
        "(mapAtlasMorphismActionObject first source)"),
    "composite payload cannot prove False": public_observation_guard(
        COMPOSITE_PAYLOAD_PUBLIC_SOURCE, "observedCompositePayload",
        "-> {TransversalImage (compositeActionObject", "-> {False && TransversalImage (compositeActionObject"),
}


NORMALIZED_PAYLOAD_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module NormalizedPayloadPublicGuard where
import Atlas (atlasAcceptsDatum, normalizeAtlasElement)
import Atlas.Witness (atlasOwner)
import Atlas.Morphism
import AtlasTransversal.Image.Payload (TransversalImage (..), normalizeTransversalImage)
import AtlasTransversal.Image.Normalization (normalizedActionPayload, normalizedCompositePayload)
import DomanialInsertion.Core (applyInsertion)
import PageElements.Structure (PageElement)

{-@ observedNormalizedPayload :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {TransversalImage (normalizedActionObject action source)
            (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) datum)
           == normalizeTransversalImage (atlasMorphismTarget action)
             (TransversalImage
               (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) source))
               (applyInsertion
                 (mapAtlasMorphismActionComponent action (normalizeAtlasElement (atlasMorphismSource action) source)) datum))} @-}
observedNormalizedPayload :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
observedNormalizedPayload = normalizedActionPayload

{-@ observedNormalizedCompositePayload :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. occurrence:PageElement ts cell -> value:td cell
           -> {image:TransversalImage ts td | image == TransversalImage occurrence value})
      -> {TransversalImage (normalizedActionObject (composeAtlasMorphismActions second first) source)
            (applyInsertion
              (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction (composeAtlasMorphismActions second first)) source) datum)
           == TransversalImage (normalizedActionObject second (normalizedActionObject first source))
             (applyInsertion
               (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction second) (normalizedActionObject first source))
               (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction first) source) datum))} @-}
observedNormalizedCompositePayload
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> TransversalImage ts td) -> ()
observedNormalizedCompositePayload = normalizedCompositePayload
"""

NORMALIZED_PAYLOAD_PUBLIC_GUARDS = {
    "normalized action payload requires a valid source occurrence": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedPayload",
        "MorphismCellValid (atlasMorphismSource action) source", "True"),
    "normalized action payload requires accepted source data": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedPayload",
        "atlasAcceptsDatum (atlasMorphismSource action) source datum", "True"),
    "normalized action payload retains the complete image": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedPayload",
        "== normalizeTransversalImage", "/= normalizeTransversalImage"),
    "normalized composite payload requires the actual middle owner": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedCompositePayload",
        "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "normalized composite payload requires a valid source occurrence": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedCompositePayload",
        "MorphismCellValid (atlasMorphismSource first) source", "True"),
    "normalized composite payload requires accepted source data": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedCompositePayload",
        "atlasAcceptsDatum (atlasMorphismSource first) source datum", "True"),
    "normalized composite payload requires the exact dependent observer": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedCompositePayload",
        "image == TransversalImage occurrence value", "True"),
    "normalized composite payload retains the full sequential image": public_observation_guard(
        NORMALIZED_PAYLOAD_PUBLIC_SOURCE, "observedNormalizedCompositePayload",
        "== TransversalImage (normalizedActionObject second", "/= TransversalImage (normalizedActionObject second"),
}


ACTION_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ActionImagePublicGuard where
import Atlas (atlasAcceptsDatum, normalizeAtlasElement)
import Atlas.Witness (atlasOwner)
import Atlas.Morphism
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Evaluation (actionTransversalImage)
import AtlasTransversal.Image.Action (actionTransversalImageAgrees)
import AtlasTransversal.Image.Normalization
  (actionTransversalImageNormalizedInput, compositeActionTransversalImage)
import DomanialInsertion.Core (applyInsertion)
import PageElements.Structure (PageElement)

{-@ observedActionImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {actionTransversalImage action source datum
           == TransversalImage (normalizedActionObject action source)
             (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) datum)} @-}
observedActionImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
observedActionImage = actionTransversalImageAgrees

{-@ observedNormalizedInput :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {actionTransversalImage action (normalizeAtlasElement (atlasMorphismSource action) source) datum
           == actionTransversalImage action source datum} @-}
observedNormalizedInput :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
observedNormalizedInput = actionTransversalImageNormalizedInput

{-@ observedCompositeImage :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. occurrence:PageElement ts cell -> value:td cell
           -> {image:TransversalImage ts td | image == TransversalImage occurrence value})
      -> {actionTransversalImage (composeAtlasMorphismActions second first) source datum
           == actionTransversalImage second (normalizedActionObject first source)
             (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction first) source) datum)} @-}
observedCompositeImage
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> TransversalImage ts td) -> ()
observedCompositeImage = compositeActionTransversalImage
"""

ACTION_IMAGE_PUBLIC_GUARDS = {
    "evaluated action image requires a valid source": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedActionImage",
        "MorphismCellValid (atlasMorphismSource action) source", "True"),
    "evaluated action image requires accepted data": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedActionImage",
        "atlasAcceptsDatum (atlasMorphismSource action) source datum", "True"),
    "evaluated action image retains its actual payload": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedActionImage",
        "== TransversalImage", "/= TransversalImage"),
    "evaluated action image normalization requires a valid source": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedNormalizedInput",
        "MorphismCellValid (atlasMorphismSource action) source", "True"),
    "evaluated action image normalization requires accepted data": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedNormalizedInput",
        "atlasAcceptsDatum (atlasMorphismSource action) source datum", "True"),
    "evaluated action image normalization retains the complete image": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedNormalizedInput",
        "== actionTransversalImage action source datum", "/= actionTransversalImage action source datum"),
    "evaluated composite image requires the actual middle owner": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedCompositeImage",
        "atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)", "True"),
    "evaluated composite image requires a valid source": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedCompositeImage",
        "MorphismCellValid (atlasMorphismSource first) source", "True"),
    "evaluated composite image requires accepted data": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedCompositeImage",
        "atlasAcceptsDatum (atlasMorphismSource first) source datum", "True"),
    "evaluated composite image requires the exact observer": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedCompositeImage",
        "image == TransversalImage occurrence value", "True"),
    "evaluated composite image retains its sequential payload": public_observation_guard(
        ACTION_IMAGE_PUBLIC_SOURCE, "observedCompositeImage",
        "== actionTransversalImage second", "/= actionTransversalImage second"),
}


MATERIALIZED_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module MaterializedImagePublicGuard where
import Atlas (Atlas, atlasOwner, atlasAcceptsDatum, normalizeAtlasElement)
import Atlas.Materialization (morphismSourceOwner, morphismTargetOwner)
import Atlas.Morphism.Data (AtlasMorphism, mapAtlasMorphismData)
import AtlasTransversal.Image.Evaluation (acceptedTransversalImage)
import AtlasTransversal.Image.Materialized
  (materializedTransversalImageNormalizedInput, materializedTransversalImageNormalizedOutput)
import AtlasTransversal.Image.Payload (normalizeTransversalImage)
import PageElements.Structure (PageElement)

{-@ observedMaterializedImage :: owner:Atlas sa ss sd so sf
      -> morphism:{AtlasMorphism sa ta ss ts sd td |
           morphismOwnersCompatible morphism && morphismSourceOwner morphism == atlasOwner owner}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> {acceptedTransversalImage owner (normalizeAtlasElement owner source) datum
            (mapAtlasMorphismData morphism (normalizeAtlasElement owner source))
           == acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source)} @-}
observedMaterializedImage :: Atlas sa ss sd so sf -> AtlasMorphism sa ta ss ts sd td
  -> PageElement ss object -> sd object -> ()
observedMaterializedImage = materializedTransversalImageNormalizedInput

{-@ observedMaterializedOutput :: owner:Atlas sa ss sd so sf
      -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> {normalizeTransversalImage target (acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source))
           == acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source)} @-}
observedMaterializedOutput :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasMorphism sa ta ss ts sd td -> PageElement ss object -> sd object -> ()
observedMaterializedOutput = materializedTransversalImageNormalizedOutput
"""

MATERIALIZED_IMAGE_PUBLIC_GUARDS = {
    "materialized image normalization requires compatible owners": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedImage",
        "morphismOwnersCompatible morphism", "True"),
    "materialized image normalization requires the actual source owner": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedImage",
        "morphismSourceOwner morphism == atlasOwner owner", "True"),
    "materialized image normalization requires a valid occurrence": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedImage",
        "MorphismSourceValid morphism source", "True"),
    "materialized image normalization requires accepted data": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedImage",
        "atlasAcceptsDatum owner source datum", "True"),
    "materialized image normalization retains the complete image": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedImage",
        "== acceptedTransversalImage", "/= acceptedTransversalImage"),
    "materialized output normalization requires compatible owners": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedOutput",
        "morphismOwnersCompatible morphism", "True"),
    "materialized output normalization requires the actual source owner": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedOutput",
        "morphismSourceOwner morphism == atlasOwner owner", "True"),
    "materialized output normalization requires the actual target owner": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedOutput",
        "morphismTargetOwner morphism == atlasOwner target", "True"),
    "materialized output normalization requires a valid occurrence": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedOutput",
        "MorphismSourceValid morphism source", "True"),
    "materialized output normalization requires accepted data": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedOutput",
        "atlasAcceptsDatum owner source datum", "True"),
    "materialized output normalization retains the complete image": public_observation_guard(
        MATERIALIZED_IMAGE_PUBLIC_SOURCE, "observedMaterializedOutput",
        "== acceptedTransversalImage", "/= acceptedTransversalImage"),
}


ATLAS_MAP_INDEX_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module AtlasMapIndexPublicGuard where
import Atlas (AtlasObject, AtlasObjectEquality, atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)

{-@ observedMap :: AtlasObjectEquality object a s d -> value:AtlasMap object
      -> {indexed:AtlasMap (AtlasObject a s d) |
           atlasWitnessOwner (atlasMapAtlas indexed) == atlasWitnessOwner (atlasMapAtlas value)} @-}
observedMap :: AtlasObjectEquality object a s d -> AtlasMap object -> AtlasMap (AtlasObject a s d)
observedMap = atlasMapFor
"""

ATLAS_MAP_INDEX_PUBLIC_GUARDS = {
    "Atlas map index transport retains the complete owner": public_observation_guard(
        ATLAS_MAP_INDEX_PUBLIC_SOURCE, "observedMap",
        "atlasWitnessOwner (atlasMapAtlas indexed) ==", "atlasWitnessOwner (atlasMapAtlas indexed) /="),
}


CHARTER_MAP_INSERTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterMapInsertionPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedCellDataValue)
import Charter.Map.Insertion (chartMapInsertion, chartMapPreimage)
import DomanialInsertion.Core (DomanialInsertion (..), composePartialInverses)
import PageElements.Structure (PageElement)

{-@ observedInsertion
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> forward:(value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value} ->
           {result:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target result
             && chartedCellDataValue result == applyInsertion original (chartedCellDataValue value)})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> (value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}
           -> {backward (chartedCellDataValue value) == Just value})
      -> {mapping:DomanialInsertion
           ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value})
           ({value:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value}) |
           applyInsertion mapping == forward
           && preimage mapping == chartMapPreimage sourceAtlas source targetAtlas target original backward} @-}
observedInsertion
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (ChartedDatum sa ss sd sourceObject -> ChartedDatum ta ts td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> (ChartedDatum sa ss sd sourceObject -> ())
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
observedInsertion = chartMapInsertion

{-@ observedPreimage
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> value:{ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value}
      -> {result:Maybe ({cached:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source cached}) |
           result == composePartialInverses backward (preimage original) (chartedCellDataValue value)} @-}
observedPreimage
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> ChartedDatum ta ts td targetObject -> Maybe (ChartedDatum sa ss sd sourceObject)
observedPreimage = chartMapPreimage

{-@ observedMissing
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> value:{ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value && preimage original (chartedCellDataValue value) == Nothing}
      -> {result:Maybe ({cached:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source cached}) |
           result == Nothing} @-}
observedMissing
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> ChartedDatum ta ts td targetObject -> Maybe (ChartedDatum sa ss sd sourceObject)
observedMissing = chartMapPreimage

{-@ observedFound
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> candidate:{sd sourceObject | atlasAcceptsDatum sourceAtlas source candidate}
      -> value:{ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value && preimage original (chartedCellDataValue value) == Just candidate}
      -> {result:Maybe ({cached:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source cached}) |
           result == backward candidate} @-}
observedFound
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> sd sourceObject -> ChartedDatum ta ts td targetObject -> Maybe (ChartedDatum sa ss sd sourceObject)
observedFound sourceAtlas source targetAtlas target original backward _ value =
  chartMapPreimage sourceAtlas source targetAtlas target original backward value

"""

CHARTER_MAP_INSERTION_PUBLIC_GUARDS = {
    "charted components reject a source inverse that drops every covered value": """
{-@ proofGuard
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> forward:(value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value} ->
           {result:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target result
             && chartedCellDataValue result == applyInsertion original (chartedCellDataValue value)})
      -> DomanialInsertion
           ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value})
           ({value:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value}) @-}
proofGuard
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (ChartedDatum sa ss sd sourceObject -> ChartedDatum ta ts td targetObject)
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
proofGuard sourceAtlas source targetAtlas target original forward =
  chartMapInsertion sourceAtlas source targetAtlas target original forward (const Nothing) (const ())
""",
    "charted map insertion preserves original decoder failure": public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, "observedMissing", "result == Nothing", "result /= Nothing"),
    "charted map insertion preserves the source decoder result": public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, "observedFound", "result == backward candidate", "result /= backward candidate"),
    'charted map insertion retains its forward callback': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'applyInsertion mapping == forward', 'applyInsertion mapping /= forward'),
    'charted map insertion retains its partial inverse': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'preimage mapping == chartMapPreimage', 'preimage mapping /= chartMapPreimage'),
    'charted map insertion requires the forward datum equation': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', '&& chartedCellDataValue result == applyInsertion original (chartedCellDataValue value)', '&& True'),
    'charted map insertion requires a canonical forward result': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'chartedDatumValid targetAtlas target result', 'True'),
    'charted map insertion requires canonical inverse results': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value})', 'Maybe (ChartedDatum sa ss sd sourceObject)'),
    'charted map insertion requires inverse evidence': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'backward (chartedCellDataValue value) == Just value', 'True'),
    'charted map insertion requires a valid source occurrence': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'cellTraceValid sourceAtlas source', 'True'),
    'charted map insertion requires a valid target occurrence': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'cellTraceValid targetAtlas target', 'True'),
    'charted map insertion preimage retains complete inverse composition': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'result == composePartialInverses', 'result /= composePartialInverses'),
    'charted map insertion preimage requires an accepted target datum': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'chartedDatumValid targetAtlas target value', 'True'),
    'charted map insertion preimage requires canonical source candidates': public_observation_guard(
        CHARTER_MAP_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value})', 'Maybe (ChartedDatum sa ss sd sourceObject)'),
}


CHARTER_MAP_COMPONENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Canonical cached components inherit the underlying action's naturality.
module CharterMapComponentPublicGuard where
import Charter.Map.Component (chartMapComponents, chartMapNaturality)

import Atlas (atlasAcceptsDatum, normalizeAtlasElement, normalizeAtlasElementTraceValid, mapAtlasData)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, atlasMorphismActionNaturality )
import AtlasExtent (cellTraceValid)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized
  , chartedCellDataValue, chartedCellDataEqual, chartedDataMap )
import Charter.Map.Insertion (chartMapInsertion, chartMapPreimage)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage)
import PageElements.Structure (PageElement, PageElementArrow, arrowSource, arrowTarget, pageElementArrow)

{-@ observedComponents :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result
           && chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)})
      -> backward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {datum:sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> Maybe ({result:ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source result}))
      -> (forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {backward source (chartedCellDataValue datum) == Just datum})
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {mapping:DomanialInsertion
           ({datum:ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum})
           ({datum:ChartedDatum ta ts td (AtlasMappedObject m object) |
                chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) datum}) |
           applyInsertion mapping == forward source
           && preimage mapping == chartMapPreimage
                (atlasMorphismSource action) source (atlasMorphismTarget action)
                (mapAtlasMorphismActionObject action source) (mapAtlasMorphismActionComponent action source) (backward source)} @-}
observedComponents :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object
  -> DomanialInsertion (ChartedDatum sa ss sd object) (ChartedDatum ta ts td (AtlasMappedObject m object))
observedComponents = chartMapComponents

{-@ observedNaturality :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result
           && chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)})
      -> arrow:{PageElementArrow ss source target |
           cellTraceValid (atlasMorphismSource action) (arrowSource arrow)
           && cellTraceValid (atlasMorphismSource action) (arrowTarget arrow)}
      -> datum:{ChartedDatum sa ss sd source | chartedDatumValid (atlasMorphismSource action) (arrowSource arrow) datum}
      -> {forward (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget arrow))
            (chartedDataMap (atlasMorphismSource action) arrow datum)
           == chartedDataMap (atlasMorphismTarget action)
                (pageElementArrow
                  (normalizeAtlasElement (atlasMorphismTarget action)
                    (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) (arrowSource arrow))))
                  (normalizeAtlasElement (atlasMorphismTarget action)
                    (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget arrow)))))
                (forward (normalizeAtlasElement (atlasMorphismSource action) (arrowSource arrow)) datum)} @-}
observedNaturality :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> PageElementArrow ss source target -> ChartedDatum sa ss sd source -> ()
observedNaturality = chartMapNaturality

"""

CHARTER_MAP_COMPONENT_PUBLIC_GUARDS = {
    'charted map component retains the complete forward callback': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', 'applyInsertion mapping == forward source', 'applyInsertion mapping /= forward source'),
    'charted map component retains its complete partial inverse': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', 'preimage mapping == chartMapPreimage', 'preimage mapping /= chartMapPreimage'),
    'charted map component requires the selected owning occurrence': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', '-> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}\n      -> {mapping:', '-> source:PageElement ss object\n      -> {mapping:'),
    'charted map component requires canonical forward results': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', 'chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result', 'True'),
    'charted map component requires the underlying forward equation': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', '&& chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)', '&& True'),
    'charted map component requires canonical inverse results': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', 'chartedDatumValid (atlasMorphismSource action) source result', 'True'),
    'charted map component requires inverse evidence': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedComponents', 'backward source (chartedCellDataValue datum) == Just datum', 'True'),
    'charted map component naturality retains the complete cached value': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedNaturality', '== chartedDataMap (atlasMorphismTarget action)', '/= chartedDataMap (atlasMorphismTarget action)'),
    'charted map component naturality requires an owning source': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedNaturality', 'cellTraceValid (atlasMorphismSource action) (arrowSource arrow)', 'True'),
    'charted map component naturality requires an owning target': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedNaturality', 'cellTraceValid (atlasMorphismSource action) (arrowTarget arrow)', 'True'),
    'charted map component naturality requires canonical input': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedNaturality', 'chartedDatumValid (atlasMorphismSource action) (arrowSource arrow) datum', 'True'),
    'charted map component naturality requires canonical forward results': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedNaturality', 'chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result', 'True'),
    'charted map component naturality requires the underlying forward equation': public_observation_guard(
        CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, 'observedNaturality', '&& chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)', '&& True'),
}


CHARTER_MAP_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Assemble canonical cached components over their actual allocated owners.
module CharterMapActionPublicGuard where
import Charter.Map.Action (chartMapAllocatedComponents, chartMapAction)

import Atlas
  ( atlasAcceptsDatum, normalizeAtlasElement, normalizeAtlasElementTraceValid
  , atlasNormalizationAgrees, mapAtlasData )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismAction
  , atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , atlasMorphismActionPreservesArrow, atlasMorphismActionNaturality, mapPrimitiveElement )
import AtlasExtent (cellTraceValid)
import Charter.Allocation (chartAtlas, chartAtlasMembership, chartAtlasDataMap)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized, chartedDataMap
  , chartedCellDataValue )
import Charter.Insertion (allocateChartedInsertion, allocateChartedForward, allocateChartedPreimage)
import Charter.Map.Component (chartMapComponents, chartMapNaturality)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget
  , pageElementArrow, somePageElementPrecedes, somePageElementTransported )

{-@ observedComponents :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result
           && chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)})
      -> backward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {datum:sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> Maybe ({result:ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source result}))
      -> leftInverse:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {backward source (chartedCellDataValue datum) == Just datum})
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {component:DomanialInsertion
           ({datum:ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) source datum})
           ({datum:ChartedDatum ta ts td (AtlasMappedObject m object) |
                atlasAcceptsDatum (chartAtlas (atlasMorphismTarget action)) (mapAtlasMorphismActionObject action source) datum}) |
           applyInsertion component == allocateChartedForward
             (atlasMorphismSource action) source (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source)
             (chartMapComponents action forward backward leftInverse source)
           && preimage component == allocateChartedPreimage
             (atlasMorphismSource action) source (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source)
             (chartMapComponents action forward backward leftInverse source)} @-}
observedComponents :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object
  -> DomanialInsertion (ChartedDatum sa ss sd object) (ChartedDatum ta ts td (AtlasMappedObject m object))
observedComponents = chartMapAllocatedComponents

{-@ observedAction :: original:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource original) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource original) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget original) (mapAtlasMorphismActionObject original source) result
           && chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent original source) (chartedCellDataValue datum)})
      -> backward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource original) source}
      -> {datum:sd object | atlasAcceptsDatum (atlasMorphismSource original) source datum}
      -> Maybe ({result:ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource original) source result}))
      -> leftInverse:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource original) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource original) source datum}
      -> {backward source (chartedCellDataValue datum) == Just datum})
      -> {action:AtlasMorphismAction m
           (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
           ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so sf to tf |
           atlasMorphismSource action == chartAtlas (atlasMorphismSource original)
           && atlasMorphismTarget action == chartAtlas (atlasMorphismTarget original)
           && atlasMorphismObjectMapWitness action == atlasMorphismObjectMapWitness original
           && mapAtlasMorphismActionObject action == mapAtlasMorphismActionObject original
           && mapAtlasMorphismActionComponent action == chartMapAllocatedComponents original forward backward leftInverse} @-}
observedAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> AtlasMorphismAction m
       (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
       ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so sf to tf
observedAction = chartMapAction

{-@ observedNaturality :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result
           && chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)})
      -> backward:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {datum:sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> Maybe ({result:ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source result}))
      -> leftInverse:(forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {backward source (chartedCellDataValue datum) == Just datum})
      -> arrow:{PageElementArrow ss source target |
           cellTraceValid (atlasMorphismSource action) (arrowSource arrow)
           && cellTraceValid (atlasMorphismSource action) (arrowTarget arrow)}
      -> datum:{ChartedDatum sa ss sd source |
           atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) (arrowSource arrow) datum}
      -> {applyInsertion
            (chartMapAllocatedComponents action forward backward leftInverse
              (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (chartAtlas (atlasMorphismSource action)) arrow) datum)
           == applyInsertion
            (mapAtlasData (chartAtlas (atlasMorphismTarget action)) (pageElementArrow
              (normalizeAtlasElement (chartAtlas (atlasMorphismTarget action))
                (mapAtlasMorphismActionObject action (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowSource arrow))))
              (normalizeAtlasElement (chartAtlas (atlasMorphismTarget action))
                (mapAtlasMorphismActionObject action (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowTarget arrow))))))
            (applyInsertion
              (chartMapAllocatedComponents action forward backward leftInverse
                (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowSource arrow))) datum)} @-}
observedNaturality :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElementArrow ss source target -> ChartedDatum sa ss sd source -> ()
observedNaturality action forward backward leftInverse arrow datum =
  chartAtlas (atlasMorphismSource action) `seq`
  atlasMorphismActionNaturality (chartMapAction action forward backward leftInverse) arrow datum

"""

CHARTER_MAP_ACTION_PUBLIC_GUARDS = {
    'charted map action retains the source owner': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'atlasMorphismSource action == chartAtlas', 'atlasMorphismSource action /= chartAtlas'),
    'charted map action retains the target owner': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'atlasMorphismTarget action == chartAtlas', 'atlasMorphismTarget action /= chartAtlas'),
    'charted map action retains the object witness': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'atlasMorphismObjectMapWitness action == atlasMorphismObjectMapWitness', 'atlasMorphismObjectMapWitness action /= atlasMorphismObjectMapWitness'),
    'charted map action retains the object callback': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'mapAtlasMorphismActionObject action == mapAtlasMorphismActionObject', 'mapAtlasMorphismActionObject action /= mapAtlasMorphismActionObject'),
    'charted map action retains the component callback': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'mapAtlasMorphismActionComponent action == chartMapAllocatedComponents', 'mapAtlasMorphismActionComponent action /= chartMapAllocatedComponents'),
    'charted map action constructor requires canonical forward outputs': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'chartedDatumValid (atlasMorphismTarget original) (mapAtlasMorphismActionObject original source) result', 'True'),
    'charted map action constructor requires the underlying datum equation': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', '&& chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent original source) (chartedCellDataValue datum)', '&& True'),
    'charted map action constructor requires canonical inverse outputs': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'chartedDatumValid (atlasMorphismSource original) source result', 'True'),
    'charted map action constructor requires inverse evidence': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedAction', 'backward source (chartedCellDataValue datum) == Just datum', 'True'),
    'charted map action component requires canonical forward outputs': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', 'chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result', 'True'),
    'charted map action component requires the underlying datum equation': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', '&& chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent action source) (chartedCellDataValue datum)', '&& True'),
    'charted map action component requires canonical inverse outputs': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', 'chartedDatumValid (atlasMorphismSource action) source result', 'True'),
    'charted map action component requires inverse evidence': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', 'backward source (chartedCellDataValue datum) == Just datum', 'True'),
    'charted map action component retains its forward callback': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', 'applyInsertion component == allocateChartedForward', 'applyInsertion component /= allocateChartedForward'),
    'charted map action component retains its inverse callback': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', 'preimage component == allocateChartedPreimage', 'preimage component /= allocateChartedPreimage'),
    'charted map action component requires an owning occurrence': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedComponents', '-> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}\n      -> {component:', '-> source:PageElement ss object\n      -> {component:'),
    'charted map action naturality retains the full cached datum': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedNaturality', '== applyInsertion\n            (mapAtlasData', '/= applyInsertion\n            (mapAtlasData'),
    'charted map action naturality requires an owning source': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedNaturality', 'cellTraceValid (atlasMorphismSource action) (arrowSource arrow)', 'True'),
    'charted map action naturality requires an owning target': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedNaturality', 'cellTraceValid (atlasMorphismSource action) (arrowTarget arrow)', 'True'),
    'charted map action naturality requires an accepted input': public_observation_guard(
        CHARTER_MAP_ACTION_PUBLIC_SOURCE, 'observedNaturality', 'atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) (arrowSource arrow) datum', 'True'),
}


ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Change canonical cached insertion carriers to the actual allocated owners.
module AllocatedChartedInsertionPublicGuard where
import Charter.Insertion (allocateChartedForward, allocateChartedPreimage, allocateChartedInsertion)

import Atlas (Atlas, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedDatumValid)
import DomanialInsertion.Core (DomanialInsertion (..), insertionOn)
import PageElements.Structure (PageElement)

{-@ observedForward :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source datum})
           ({datum:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target datum})
      -> datum:{ChartedDatum sa ss sd sourceObject | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum}
      -> {result:ChartedDatum ta ts td targetObject |
           atlasAcceptsDatum (chartAtlas targetAtlas) target result
           && result == applyInsertion original datum} @-}
observedForward :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
  -> ChartedDatum sa ss sd sourceObject -> ChartedDatum ta ts td targetObject
observedForward = allocateChartedForward

{-@ observedPreimage :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source datum})
           ({datum:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target datum})
      -> datum:{ChartedDatum ta ts td targetObject | atlasAcceptsDatum (chartAtlas targetAtlas) target datum}
      -> {result:Maybe ({cached:ChartedDatum sa ss sd sourceObject |
                atlasAcceptsDatum (chartAtlas sourceAtlas) source cached}) |
           result == preimage original datum} @-}
observedPreimage :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
  -> ChartedDatum ta ts td targetObject -> Maybe (ChartedDatum sa ss sd sourceObject)
observedPreimage = allocateChartedPreimage

{-@ observedInsertion :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source datum})
           ({datum:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target datum})
      -> {result:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum})
           ({datum:ChartedDatum ta ts td targetObject | atlasAcceptsDatum (chartAtlas targetAtlas) target datum}) |
           applyInsertion result == allocateChartedForward sourceAtlas source targetAtlas target original
           && preimage result == allocateChartedPreimage sourceAtlas source targetAtlas target original} @-}
observedInsertion :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
observedInsertion = allocateChartedInsertion

"""

ALLOCATED_CHARTED_INSERTION_PUBLIC_GUARDS = {
    'allocated charted insertion forward retains the complete cached value': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedForward', 'result == applyInsertion original datum', 'result /= applyInsertion original datum'),
    'allocated charted insertion forward retains allocated membership': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedForward', 'atlasAcceptsDatum (chartAtlas targetAtlas) target result', 'not (atlasAcceptsDatum (chartAtlas targetAtlas) target result)'),
    'allocated charted insertion forward requires accepted input': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedForward', 'atlasAcceptsDatum (chartAtlas sourceAtlas) source datum', 'True'),
    'allocated charted insertion forward requires a valid source': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedForward', 'cellTraceValid sourceAtlas source', 'True'),
    'allocated charted insertion forward requires a valid target': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedForward', 'cellTraceValid targetAtlas target', 'True'),
    'allocated charted insertion preimage retains every original result': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'result == preimage original datum', 'result /= preimage original datum'),
    'allocated charted insertion preimage requires accepted input': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'atlasAcceptsDatum (chartAtlas targetAtlas) target datum', 'True'),
    'allocated charted insertion preimage requires a valid source': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'cellTraceValid sourceAtlas source', 'True'),
    'allocated charted insertion preimage requires a valid target': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedPreimage', 'cellTraceValid targetAtlas target', 'True'),
    'allocated charted insertion constructor retains its forward callback': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'applyInsertion result == allocateChartedForward', 'applyInsertion result /= allocateChartedForward'),
    'allocated charted insertion constructor retains its inverse callback': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'preimage result == allocateChartedPreimage', 'preimage result /= allocateChartedPreimage'),
    'allocated charted insertion constructor requires a valid source': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'cellTraceValid sourceAtlas source', 'True'),
    'allocated charted insertion constructor requires a valid target': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'cellTraceValid targetAtlas target', 'True'),
    'allocated charted insertion constructor requires canonical forward outputs': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'chartedDatumValid targetAtlas target datum', 'True'),
    'allocated charted insertion constructor requires canonical inverse outputs': public_observation_guard(
        ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, 'observedInsertion', 'chartedDatumValid sourceAtlas source datum', 'True'),
}


CHARTER_UNIT_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
module CharterUnitImagePublicGuard where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum, atlasAcceptsDatumNormalized
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMappedObject, IdentityAtlasObjectMap, identityAtlasMorphismObject, identityAtlasMorphismComponent
  , identityAtlasMorphismObserve, ownedAtlasInsertion, applyOwnedInsertion
  , normalizeAtlasMorphismAction, normalizeAtlasMorphismActionRetains, normalizedActionObject
  , mapAtlasMorphismActionComponent )
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import AtlasCoveredPageElement (CoverageWitness)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal.Image
  ( TransversalImage (..)
  , normalizeTransversalImage, transversalImageWitnessCovers )
import AtlasTransversal.Image.Evaluation (acceptedTransversalPayload, acceptedTransversalImage)
import Charter.Allocation (chartAtlas)
import Charter.Coverage (chartCoverageWitness)
import Charter.Data (ChartedDatum)
import Charter.Unit.Component (chartUnitValue, chartUnitComponent)
import Charter.Unit.Action (chartUnitValueNormalized, chartUnitComponents, chartUnitAction)
import DomanialInsertion.Core (applyInsertion, composeInsertionsApply)
import PageElements.Structure (PageElement)

import Charter.Unit.Image

{-@ observedComponent :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {image:TransversalImage s (ChartedDatum a s d) |
           image == TransversalImage source (chartUnitValue value owner source datum)
           && image == acceptedTransversalPayload owner source datum
                (ownedAtlasInsertion owner (chartAtlas owner) source
                  (identityAtlasMorphismObject (chartAtlas owner) source)
                  (chartUnitComponents value owner source))
           && image == TransversalImage (identityAtlasMorphismObject (chartAtlas owner) source)
                (applyInsertion (chartUnitComponents value owner source) datum)} @-}
observedComponent :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> TransversalImage s (ChartedDatum a s d)
observedComponent = chartUnitComponentImage

{-@ observedImage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {image:TransversalImage s (ChartedDatum a s d) |
           image == TransversalImage (normalizeAtlasElement owner source) (chartUnitValue value owner source datum)
           && image == acceptedTransversalImage owner source datum
                (mapAtlasMorphismActionData (chartUnitAction value owner) source)} @-}
observedImage :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> TransversalImage s (ChartedDatum a s d)
observedImage = chartUnitImage

{-@ observedCoverage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           witness == chartCoverageWitness owner (normalizeAtlasElement owner source) (chartUnitValue value owner source datum)
           && transversalImageWitnessCovers (chartAtlas owner)
                (acceptedTransversalImage owner source datum
                  (mapAtlasMorphismActionData (chartUnitAction value owner) source)) witness} @-}
observedCoverage :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
observedCoverage = chartUnitImageCoverage

"""

CHARTER_UNIT_IMAGE_PUBLIC_GUARDS = {
    "unit component image requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedComponent", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit component image requires a valid occurrence": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedComponent", "cellTraceValid owner source", "True"),
    "unit component image requires an accepted datum": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedComponent", "atlasAcceptsDatum owner source datum", "True"),
    "unit component image retains the complete cached payload": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedComponent", "image == TransversalImage", "image /= TransversalImage"),
    "unit component image matches the actual data evaluator": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedComponent", "image == acceptedTransversalPayload", "image /= acceptedTransversalPayload"),
    "unit component image retains the raw action payload": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedComponent",
        "image == TransversalImage (identityAtlasMorphismObject", "image /= TransversalImage (identityAtlasMorphismObject"),
    "unit normalized image requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedImage", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit normalized image requires a valid occurrence": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedImage", "cellTraceValid owner source", "True"),
    "unit normalized image requires an accepted datum": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedImage", "atlasAcceptsDatum owner source datum", "True"),
    "unit normalized image retains the complete cached payload": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedImage", "image == TransversalImage", "image /= TransversalImage"),
    "unit normalized image matches the actual data evaluator": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedImage", "image == acceptedTransversalImage", "image /= acceptedTransversalImage"),
    "unit image coverage requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedCoverage", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit image coverage requires a valid occurrence": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedCoverage", "cellTraceValid owner source", "True"),
    "unit image coverage requires an accepted datum": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedCoverage", "atlasAcceptsDatum owner source datum", "True"),
    "unit image coverage retains the allocated witness": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedCoverage", "witness == chartCoverageWitness", "witness /= chartCoverageWitness"),
    "unit image coverage covers the actual data evaluator": public_observation_guard(
        CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, "observedCoverage", "&& transversalImageWitnessCovers (chartAtlas owner)\n                (acceptedTransversalImage owner source datum\n                  (mapAtlasMorphismActionData (chartUnitAction value owner) source)) witness} ", "&& not (transversalImageWitnessCovers (chartAtlas owner)\n                (acceptedTransversalImage owner source datum\n                  (mapAtlasMorphismActionData (chartUnitAction value owner) source)) witness)} "),
}


CHARTER_UNIT_COVERED_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
module CharterUnitCoveragePublicGuard where

import Atlas (Atlas, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism (IdentityAtlasObjectMap)
import Atlas.Morphism.Index (atlasObjectEquality)
import Atlas.Witness
  ( AtlasObject, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, atlasWitnessOwnerAgrees )
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , atlasCoveredByWitness, withAtlasCoveredPageElementOf, coveredObservationAt )
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal.Image.Application
  ( coveredMorphismApplication, applicationImage, applicationImageAt
  , transportCoveredMorphismApplication, orderedApplicationImageAgrees )
import AtlasTransversal.Image
  ( transportCoverageOwner, transportCoverageInput, coverageSourceWitness
  , transversalImage, transversalImageFor
  , transversalImageIdentityAgrees, transversalImageWitnessCovers, transversalImageCovered )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Unit.Action (chartUnitAction)
import Charter.Unit.Ordered (chartUnitOrdered, chartUnitOrderedDataFor)
import Charter.Unit.Image (chartUnitImageCoverage)
import PageElements.Structure (PageElement)

import Charter.Unit.Coverage

{-@ observedImage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> {transversalImageFor atlasObjectEquality atlasObjectEquality owner
            (chartUnitOrdered value owner) input
           == applicationImage (coveredMorphismApplication (chartUnitAction value owner) input)} @-}
observedImage :: forall a s d o f. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> CoveredPageElement a s d -> ()
observedImage = chartUnitCoveredImageAgrees

{-@ observedCoverage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           witness == chartUnitCoveredWitness value owner input
           && transversalImageCovered owner (chartAtlas owner) (chartUnitOrdered value owner) input witness} @-}
observedCoverage :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> CoveredPageElement a s d
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
observedCoverage = chartUnitCoveredCoverage

"""

CHARTER_UNIT_COVERED_PUBLIC_GUARDS = {
    "unit covered image requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedImage", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit covered image requires a valid covered input": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedImage", "coveredPageElementValid owner input", "True"),
    "unit covered coverage requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedCoverage", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit covered coverage requires a valid covered input": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedCoverage", "coveredPageElementValid owner input", "True"),
    "unit covered image retains the whole dependent result": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedImage", "== applicationImage", "/= applicationImage"),
    "unit covered coverage retains the exact witness": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedCoverage", "witness == chartUnitCoveredWitness", "witness /= chartUnitCoveredWitness"),
    "unit covered coverage certifies the actual ordered output": public_observation_guard(
        CHARTER_UNIT_COVERED_PUBLIC_SOURCE, "observedCoverage", "&& transversalImageCovered owner (chartAtlas owner) (chartUnitOrdered value owner) input witness", "&& not (transversalImageCovered owner (chartAtlas owner) (chartUnitOrdered value owner) input witness)"),
}


CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
module CharterUnitTransversalPublicGuard where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..), atlasOwner, atlasWitnessOwner, withAtlasWitness
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Construction (ConstructedAtlasScope)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversal, atlasTransversalOrderedTransposal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, ChartedCellData)
import Charter.Unit.Ordered (chartUnitOrdered)
import Charter.Unit.Coverage (chartUnitCoveredCoverage)

import Charter.Unit.Transversal

{-@ observedAssembly :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:AtlasTransversal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           result == atlasTransversal owner (chartAtlas owner) (chartUnitOrdered value owner) (chartUnitCoveredCoverage value owner)
           && atlasTransversalOrderedTransposal result == chartUnitOrdered value owner
           && atlasTransversalCoverageSourceOwner result == Just (atlasOwner owner)
           && atlasTransversalCoverageTargetOwner result == Just (atlasOwner (chartAtlas owner))
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner (chartAtlas owner))} @-}
observedAssembly :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasTransversal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
observedAssembly = chartUnitFor

{-@ observedUnit :: value:AtlasMap source
      -> {result:AtlasTransversal source (ChartedAtlasObject source) |
           atlasTransversalCoverageSourceOwner result == Just (atlasWitnessOwner (atlasMapAtlas value))
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasWitnessOwner (atlasMapAtlas value))
           && atlasTransversalCoverageTargetOwner result == atlasTransposalTargetOwner (atlasTransversalTransposal result)
           && atlasTransversalCoverageTargetOwner result /= Nothing} @-}
observedUnit :: AtlasMap source -> AtlasTransversal source (ChartedAtlasObject source)
observedUnit = chartUnit

"""

CHARTER_UNIT_ASSEMBLY_PUBLIC_GUARDS = {
    "unit assembly retains the complete coverage constructor": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "result == atlasTransversal", "result /= atlasTransversal"),
    "unit assembly requires its Atlas map owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)", "True"),
    "unit assembly retains the complete ordered action": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "atlasTransversalOrderedTransposal result ==", "atlasTransversalOrderedTransposal result /="),
    "unit assembly retains its coverage source owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "atlasTransversalCoverageSourceOwner result ==", "atlasTransversalCoverageSourceOwner result /="),
    "unit assembly retains its coverage target owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "atlasTransversalCoverageTargetOwner result ==", "atlasTransversalCoverageTargetOwner result /="),
    "unit assembly retains its native source owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "atlasTransposalSourceOwner (atlasTransversalTransposal result) ==", "atlasTransposalSourceOwner (atlasTransversalTransposal result) /="),
    "unit assembly retains its native target owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "atlasTransposalTargetOwner (atlasTransversalTransposal result) ==", "atlasTransposalTargetOwner (atlasTransversalTransposal result) /="),
    "unit assembly retains coverage compatibility": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "&& atlasTransversalCoverageCompatible result", "&& not (atlasTransversalCoverageCompatible result)"),
    "unit assembly retains native compatibility": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedAssembly", "&& TransposalCompatible (atlasTransversalTransposal result)", "&& not (TransposalCompatible (atlasTransversalTransposal result))"),
    "unit owner elimination retains coverage compatibility": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedUnit", "&& atlasTransversalCoverageCompatible result", "&& not (atlasTransversalCoverageCompatible result)"),
    "unit owner elimination retains native compatibility": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedUnit", "&& TransposalCompatible (atlasTransversalTransposal result)", "&& not (TransposalCompatible (atlasTransversalTransposal result))"),
    "unit owner elimination retains its coverage source owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedUnit", "atlasTransversalCoverageSourceOwner result ==", "atlasTransversalCoverageSourceOwner result /="),
    "unit owner elimination retains its native source owner": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedUnit", "atlasTransposalSourceOwner (atlasTransversalTransposal result) ==", "atlasTransposalSourceOwner (atlasTransversalTransposal result) /="),
    "unit owner elimination keeps the same target for data and coverage": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedUnit", "atlasTransversalCoverageTargetOwner result ==", "atlasTransversalCoverageTargetOwner result /="),
    "unit owner elimination retains an allocated target": public_observation_guard(
        CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, "observedUnit", "atlasTransversalCoverageTargetOwner result /= Nothing", "atlasTransversalCoverageTargetOwner result == Nothing"),
}


CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCounitImagePublicGuard where
import Atlas (Atlas, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import Atlas.Morphism (ownedAtlasInsertion, identityAtlasMorphismObject)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Evaluation (acceptedTransversalPayload)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, chartedCellDataValue)
import Charter.Counit (chartCounitComponentImage, chartCounitComponents)
import DomanialInsertion.Core (applyInsertion)
import PageElements.Structure (PageElement)

{-@ observedComponentImage :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) occurrence datum}
      -> {image:TransversalImage s d | image == TransversalImage occurrence (chartedCellDataValue datum)
           && image == acceptedTransversalPayload (chartAtlas owner) occurrence datum
                (ownedAtlasInsertion (chartAtlas owner) owner occurrence (identityAtlasMorphismObject owner occurrence)
                  (chartCounitComponents owner backward leftInverse occurrence))
           && image == TransversalImage (identityAtlasMorphismObject owner occurrence)
                (applyInsertion (chartCounitComponents owner backward leftInverse occurrence) datum)} @-}
observedComponentImage :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> TransversalImage s d
observedComponentImage = chartCounitComponentImage
"""

CHARTER_COUNIT_IMAGE_PUBLIC_GUARDS = {
    "counit component image retains the projected pair": public_observation_guard(
        CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE, "observedComponentImage",
        "image == TransversalImage", "image /= TransversalImage"),
    "counit component image retains actual insertion evaluation": public_observation_guard(
        CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE, "observedComponentImage",
        "image == acceptedTransversalPayload", "image /= acceptedTransversalPayload"),
    "counit component image retains the raw action payload": public_observation_guard(
        CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE, "observedComponentImage",
        "image == TransversalImage (identityAtlasMorphismObject", "image /= TransversalImage (identityAtlasMorphismObject"),
    "counit component image requires inverse evidence": public_observation_guard(
        CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE, "observedComponentImage",
        "backward source (chartedCellDataValue datum) == Just datum", "True"),
    "counit component image requires accepted charted data": public_observation_guard(
        CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE, "observedComponentImage",
        "atlasAcceptsDatum (chartAtlas owner) occurrence datum", "True"),
}

COVERED_OBSERVATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CoveredObservationPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement
import PageElements.Structure (PageElement)

{-@ observedBeta :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
      -> observe:(forall cell. occurrence:{PageElement s cell | cellTraceValid owner occurrence}
           -> value:{d cell | atlasAcceptsDatum owner occurrence value}
           -> evidence:{CoverageWitness a s d | coverageWitnessCovers owner occurrence value evidence}
           -> result)
      -> {withAtlasCoveredPageElementOf owner (atlasCoveredByWitness owner source datum witness) observe
           == observe source datum witness} @-}
observedBeta :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
  -> (forall cell. PageElement s cell -> d cell -> CoverageWitness a s d -> result) -> ()
observedBeta = coveredObservationAt

{-@ observedProof :: owner:Atlas a s d o f
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> claim:Bool
      -> (forall cell. source:{PageElement s cell | cellTraceValid owner source}
           -> datum:{d cell | atlasAcceptsDatum owner source datum}
           -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
           -> {claim})
      -> {claim} @-}
observedProof :: Atlas a s d o f -> CoveredPageElement a s d -> Bool
  -> (forall cell. PageElement s cell -> d cell -> CoverageWitness a s d -> ()) -> ()
observedProof owner input _ prove = withAtlasCoveredPageElementOf owner input prove

{-@ observedReconstruction :: owner:Atlas a s d o f
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> {result:CoveredPageElement a s d | result == input} @-}
observedReconstruction :: Atlas a s d o f -> CoveredPageElement a s d -> CoveredPageElement a s d
observedReconstruction owner input = withAtlasCoveredPageElementOf owner input $ \source datum witness ->
  atlasCoveredByWitness owner source datum witness
"""

COVERED_OBSERVATION_PUBLIC_GUARDS = {
    "covered observation evaluates the original dependent payload": public_observation_guard(
        COVERED_OBSERVATION_PUBLIC_SOURCE, "observedBeta", "== observe source datum witness", "/= observe source datum witness"),
    "covered observation requires checked coverage": public_observation_guard(
        COVERED_OBSERVATION_PUBLIC_SOURCE, "observedBeta", "coverageWitnessCovers owner source datum witness", "True"),
    "covered observation preserves the callback proof": public_observation_guard(
        COVERED_OBSERVATION_PUBLIC_SOURCE, "observedProof", "-> {claim} @-}", "-> {not claim} @-}"),
    "covered observation requires the callback proof": public_observation_guard(
        COVERED_OBSERVATION_PUBLIC_SOURCE, "observedProof", "-> {claim})", "-> ())"),
    "covered observation retains the whole reconstruction": public_observation_guard(
        COVERED_OBSERVATION_PUBLIC_SOURCE, "observedReconstruction", "result == input", "result /= input"),
}

COVERED_IMAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module CoveredImagePublicGuard where
import Atlas (Atlas)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, atlasCoveredPageElementWitness )
import AtlasTransversal.Image.Payload
  ( TransversalImage, coveredTransversalImage, coverTransversalImage
  , coveredTransversalImageWitness, transversalImageWitnessCovers, normalizeTransversalImage )

{-@ observedPackage :: owner:Atlas a s d o f -> image:TransversalImage s d
      -> witness:{CoverageWitness a s d | transversalImageWitnessCovers owner image witness}
      -> {result:CoveredPageElement a s d | coveredPageElementValid owner result
           && coveredTransversalImage result == image
           && atlasCoveredPageElementWitness result == witness} @-}
observedPackage :: Atlas a s d o f -> TransversalImage s d
  -> CoverageWitness a s d -> CoveredPageElement a s d
observedPackage = coverTransversalImage

{-@ observedWitness :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {transversalImageWitnessCovers owner (coveredTransversalImage covered)
           (atlasCoveredPageElementWitness covered)} @-}
observedWitness :: Atlas a s d o f -> CoveredPageElement a s d -> ()
observedWitness = coveredTransversalImageWitness

{-@ observedNormalizedWitness :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {transversalImageWitnessCovers owner
           (normalizeTransversalImage owner (coveredTransversalImage covered))
           (atlasCoveredPageElementWitness covered)} @-}
observedNormalizedWitness :: Atlas a s d o f -> CoveredPageElement a s d -> ()
observedNormalizedWitness = coveredTransversalImageWitness

{-@ observedRepackage :: owner:Atlas a s d o f
      -> original:{CoveredPageElement a s d | coveredPageElementValid owner original}
      -> {result:CoveredPageElement a s d | coveredPageElementValid owner result
           && coveredTransversalImage result == coveredTransversalImage original
           && atlasCoveredPageElementWitness result == atlasCoveredPageElementWitness original} @-}
observedRepackage :: Atlas a s d o f -> CoveredPageElement a s d -> CoveredPageElement a s d
observedRepackage owner original =
  coveredTransversalImageWitness owner original `seq`
  coverTransversalImage owner (coveredTransversalImage original) (atlasCoveredPageElementWitness original)
"""

COVERED_IMAGE_PUBLIC_GUARDS = {
    "covered image package retains complete payload": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedPackage", "coveredTransversalImage result == image", "coveredTransversalImage result /= image"),
    "covered image package retains the supplied witness": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedPackage", "atlasCoveredPageElementWitness result == witness", "atlasCoveredPageElementWitness result /= witness"),
    "covered image package is valid for its owner": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedPackage", "coveredPageElementValid owner result", "not (coveredPageElementValid owner result)"),
    "covered image package requires exact image coverage": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedPackage", "transversalImageWitnessCovers owner image witness}", "True}"),
    "covered image witness certifies the complete payload": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedWitness", "transversalImageWitnessCovers owner (coveredTransversalImage covered)\n           (atlasCoveredPageElementWitness covered)", "not (transversalImageWitnessCovers owner (coveredTransversalImage covered) (atlasCoveredPageElementWitness covered))"),
    "covered image witness requires valid owning input": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedWitness", "coveredPageElementValid owner covered", "True"),
    "covered image witness certifies the normalized payload": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedNormalizedWitness", "transversalImageWitnessCovers owner\n           (normalizeTransversalImage owner (coveredTransversalImage covered))\n           (atlasCoveredPageElementWitness covered)", "not (transversalImageWitnessCovers owner (normalizeTransversalImage owner (coveredTransversalImage covered)) (atlasCoveredPageElementWitness covered))"),
    "covered image normalized witness requires valid owning input": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedNormalizedWitness", "coveredPageElementValid owner covered", "True"),
    "covered image repackage retains complete payload": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedRepackage", "coveredTransversalImage result == coveredTransversalImage original", "coveredTransversalImage result /= coveredTransversalImage original"),
    "covered image repackage retains original witness": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedRepackage", "atlasCoveredPageElementWitness result == atlasCoveredPageElementWitness original", "atlasCoveredPageElementWitness result /= atlasCoveredPageElementWitness original"),
    "covered image repackage requires valid owning input": public_observation_guard(
        COVERED_IMAGE_PUBLIC_SOURCE, "observedRepackage", "coveredPageElementValid owner original", "True"),
}

COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CoveredMorphismApplicationPublicGuard where
import Atlas (AtlasObjectEquality, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData,
  AtlasWitness, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource)
import Atlas.Morphism.Index (atlasMorphismActionIdentity, atlasMorphismActionFor)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import AtlasCoveredPageElement (CoveredPageElement, CoverageWitness, coveredPageElementValid, coveredPageElementIdentity, coverageWitnessCovers, atlasCoveredByWitness)
import AtlasExtent (cellTraceValid)
import AtlasTransversal.Image
import AtlasTransversal.Image.Application
import AtlasTransversal.Image.Evaluation (acceptedTransversalImage)
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposalTransposal, mapOrderedAtlasTransposalData)
import PageElements.Structure (PageElement)

{-@ observedApplication :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid (atlasMorphismSource action) input}
      -> {result:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf |
           applicationAction result == action && applicationInput result == input} @-}
observedApplication :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> CoveredPageElement sa ss sd -> CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
observedApplication = coveredMorphismApplication

{-@ observedTransport :: sourceEquality:AtlasObjectEquality source sa ss sd -> targetEquality:AtlasObjectEquality target ta ts td
      -> application:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
      -> {native:CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           coveredMorphismApplicationIdentity native == coveredMorphismApplicationIdentity application
           && atlasMorphismActionIdentity (applicationAction native) == atlasMorphismActionIdentity (applicationAction application)
           && coveredPageElementIdentity (applicationInput native) == coveredPageElementIdentity (applicationInput application)
           && transversalImageIdentity (applicationImage native) == transversalImageIdentity (applicationImage application)
           && applicationAction native == atlasMorphismActionFor sourceEquality targetEquality (applicationAction application)
           && atlasMorphismSource (applicationAction native) == transportCoverageOwner sourceEquality
                (atlasMorphismSource (applicationAction application))
           && applicationInput native == transportCoverageInput sourceEquality
                (atlasMorphismSource (applicationAction application)) (applicationInput application)} @-}
observedTransport :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
  -> CoveredMorphismApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
observedTransport = transportCoveredMorphismApplication

{-@ observedEvaluation :: application:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
      -> {image:TransversalImage ts td | transversalImageIdentity image
           == applicationIdentityImage (coveredMorphismApplicationIdentity application)} @-}
observedEvaluation :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf -> TransversalImage ts td
observedEvaluation = applicationImage

{-@ observedOrdered :: witness:AtlasWitness source
      -> application:{CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource (applicationAction application)) == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> (forall object. occurrence:{PageElement (AtlasObjectPaginationScope source) object |
           cellTraceValid (atlasMorphismSource (applicationAction application)) occurrence}
           -> {mapOrderedAtlasTransposalData witness ordered occurrence
                == mapAtlasMorphismActionData (applicationAction application) occurrence})
      -> {transversalImage witness (atlasMorphismSource (applicationAction application)) ordered (applicationInput application)
           == applicationImage application} @-}
observedOrdered :: AtlasWitness source
  -> CoveredMorphismApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object -> ()) -> ()
observedOrdered = orderedApplicationImageAgrees

{-@ observedAt :: application:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource (applicationAction application)) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource (applicationAction application)) source datum}
      -> witness:{CoverageWitness sa ss sd |
           coverageWitnessCovers (atlasMorphismSource (applicationAction application)) source datum witness
           && atlasCoveredByWitness (atlasMorphismSource (applicationAction application)) source datum witness
                == applicationInput application}
      -> {applicationImage application == acceptedTransversalImage
           (atlasMorphismSource (applicationAction application)) source datum
           (mapAtlasMorphismActionData (applicationAction application) source)} @-}
observedAt :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> CoverageWitness sa ss sd -> ()
observedAt = applicationImageAt
"""

COVERED_MORPHISM_APPLICATION_PUBLIC_GUARDS = {
    "covered application transport retains the indexed action": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "applicationAction native == atlasMorphismActionFor", "applicationAction native /= atlasMorphismActionFor"),
    "covered application transport retains the complete source": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "atlasMorphismSource (applicationAction native) == transportCoverageOwner", "atlasMorphismSource (applicationAction native) /= transportCoverageOwner"),
    "covered application transport retains the indexed input": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "applicationInput native == transportCoverageInput", "applicationInput native /= transportCoverageInput"),
    "covered application observation retains the exact primitive image": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedAt",
        "applicationImage application == acceptedTransversalImage", "applicationImage application /= acceptedTransversalImage"),
    "covered application observation requires the original input": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedAt",
        "atlasCoveredByWitness (atlasMorphismSource (applicationAction application)) source datum witness\n                == applicationInput application", "True"),
    "covered application observation requires source coverage": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedAt",
        "coverageWitnessCovers (atlasMorphismSource (applicationAction application)) source datum witness", "True"),
    "covered application requires a valid owned input": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedApplication",
        "coveredPageElementValid (atlasMorphismSource action) input", "True"),
    "covered application retains the action": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedApplication",
        "applicationAction result == action", "applicationAction result /= action"),
    "covered application retains the input": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedApplication",
        "applicationInput result == input", "applicationInput result /= input"),
    "covered application transport retains the complete application": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "coveredMorphismApplicationIdentity native ==", "coveredMorphismApplicationIdentity native /="),
    "covered application transport retains the action": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "atlasMorphismActionIdentity (applicationAction native) ==", "atlasMorphismActionIdentity (applicationAction native) /="),
    "covered application transport retains the input": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "coveredPageElementIdentity (applicationInput native) ==", "coveredPageElementIdentity (applicationInput native) /="),
    "covered application transport retains the evaluated image": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedTransport",
        "transversalImageIdentity (applicationImage native) ==", "transversalImageIdentity (applicationImage native) /="),
    "covered application observation retains the evaluated image": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedEvaluation",
        "== applicationIdentityImage", "/= applicationIdentityImage"),
    "covered application ordered evaluation retains its complete image": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedOrdered",
        "== applicationImage application", "/= applicationImage application"),
    "covered application ordered evaluation requires pointwise agreement": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedOrdered",
        "mapOrderedAtlasTransposalData witness ordered occurrence\n                == mapAtlasMorphismActionData (applicationAction application) occurrence", "True"),
    "covered application ordered evaluation requires the witness owner": public_observation_guard(
        COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, "observedOrdered",
        "atlasOwner (atlasMorphismSource (applicationAction application)) == atlasWitnessOwner witness", "True"),
}

TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module TransversalImageNormalizationPublicGuard where
import Atlas (Atlas, normalizeAtlasElement)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers)
import AtlasTransversal.Image (TransversalImage (..), normalizeTransversalImage, transversalImageWitnessCovers)
import PageElements.Structure (PageElement)

{-@ observedNormalization :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:d object -> other:d object
      -> {image:TransversalImage s d | image == TransversalImage (normalizeAtlasElement owner source) datum} @-}
observedNormalization :: Atlas a s d o f -> PageElement s object -> d object -> d object -> TransversalImage s d
observedNormalization owner source datum _ = normalizeTransversalImage owner (TransversalImage source datum)

{-@ observedWitness :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:d object -> witness:CoverageWitness a s d
      -> {result:Bool | result == coverageWitnessCovers owner source datum witness} @-}
observedWitness :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> Bool
observedWitness owner source datum witness = transversalImageWitnessCovers owner (TransversalImage source datum) witness
"""

TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_GUARDS = {
    "image normalization retains the normalized occurrence": public_observation_guard(
        TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_SOURCE, "observedNormalization",
        "image == TransversalImage (normalizeAtlasElement owner source) datum", "image == TransversalImage source datum"),
    "image normalization retains the original datum": public_observation_guard(
        TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_SOURCE, "observedNormalization",
        "image == TransversalImage (normalizeAtlasElement owner source) datum", "image == TransversalImage (normalizeAtlasElement owner source) other"),
    "image witness observation retains coverage truth": public_observation_guard(
        TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_SOURCE, "observedWitness",
        "result == coverageWitnessCovers", "result /= coverageWitnessCovers"),
}

CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCounitAssemblyPublicGuard where
import Atlas (Atlas, AtlasObject, AtlasObjectEquality (..), atlasOwner, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasCoveredPageElement (CoveredPageElement, CoverageWitness, coveredPageElementValid)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal (AtlasTransversal, atlasTransversalOrderedTransposal, atlasTransversalTransposal,
  atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner)
import AtlasTransversal.Image (transversalImageFor, transversalImageCovered)
import AtlasTransversal.Image.Application (applicationImage, coveredMorphismApplication)
import Charter.Allocation (chartAtlas)
import Charter.Counit (chartCounitAction, chartCounitOrdered)
import Charter.Counit.Coverage
import Charter.Counit.Transversal
import Charter.Data (ChartedDatum, chartedCellDataValue)
import PageElements.Structure (PageElement)

{-@ observedImage :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> input:{CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coveredPageElementValid (chartAtlas owner) input}
      -> {transversalImageFor atlasObjectEquality atlasObjectEquality (chartAtlas owner)
            (chartCounitOrdered owner backward leftInverse) input
           == applicationImage (coveredMorphismApplication (chartCounitAction owner backward leftInverse) input)} @-}
observedImage :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> ()
observedImage = chartCounitCoveredImageAgrees

{-@ observedCoverage :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> input:{CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coveredPageElementValid (chartAtlas owner) input}
      -> {witness:CoverageWitness a s d | witness == chartCounitCachedWitness owner input
           && transversalImageCovered (chartAtlas owner) owner
                (chartCounitOrdered owner backward leftInverse) input witness} @-}
observedCoverage :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> CoverageWitness a s d
observedCoverage = chartCounitCoveredCoverage

{-@ observedCounit :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {result:AtlasTransversal
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d) |
           atlasTransversalOrderedTransposal result == chartCounitOrdered owner backward leftInverse
           && atlasTransversalCoverageSourceOwner result == Just (atlasOwner (chartAtlas owner))
           && atlasTransversalCoverageTargetOwner result == Just (atlasOwner owner)
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasOwner (chartAtlas owner))
           && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)} @-}
observedCounit :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasTransversal
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d)
observedCounit = chartCounit

"""

CHARTER_COUNIT_ASSEMBLY_PUBLIC_GUARDS = {
    "counit assembly image retains the complete dependent output": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedImage',
        '== applicationImage', '/= applicationImage'),
    "counit assembly image requires owned covered input": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedImage',
        'coveredPageElementValid (chartAtlas owner) input', 'True'),
    "counit assembly coverage retains the cached witness": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCoverage',
        'witness == chartCounitCachedWitness owner input', 'witness /= chartCounitCachedWitness owner input'),
    "counit assembly coverage proves its exact image": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCoverage',
        '&& transversalImageCovered (chartAtlas owner) owner\n                (chartCounitOrdered owner backward leftInverse) input witness', '&& not (transversalImageCovered (chartAtlas owner) owner\n                (chartCounitOrdered owner backward leftInverse) input witness)'),
    "counit assembly coverage requires owned covered input": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCoverage',
        'coveredPageElementValid (chartAtlas owner) input', 'True'),
    "counit assembly constructor retains the ordered arrow": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        'atlasTransversalOrderedTransposal result ==', 'atlasTransversalOrderedTransposal result /='),
    "counit assembly constructor retains the allocated source": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        'atlasTransversalCoverageSourceOwner result ==', 'atlasTransversalCoverageSourceOwner result /='),
    "counit assembly constructor retains the original target": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        'atlasTransversalCoverageTargetOwner result ==', 'atlasTransversalCoverageTargetOwner result /='),
    "counit assembly constructor certifies coverage compatibility": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        '&& atlasTransversalCoverageCompatible result', '&& not (atlasTransversalCoverageCompatible result)'),
    "counit assembly constructor certifies native compatibility": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        '&& TransposalCompatible (atlasTransversalTransposal result)', '&& not (TransposalCompatible (atlasTransversalTransposal result))'),
    "counit assembly constructor retains the native allocated source": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        'atlasTransposalSourceOwner (atlasTransversalTransposal result) ==', 'atlasTransposalSourceOwner (atlasTransversalTransposal result) /='),
    "counit assembly constructor retains the native original target": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        'atlasTransposalTargetOwner (atlasTransversalTransposal result) ==', 'atlasTransposalTargetOwner (atlasTransversalTransposal result) /='),
    "counit assembly constructor requires the inverse law": public_observation_guard(
        CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, 'observedCounit',
        'leftInverse:CounitLeftInverse a s d owner backward', 'leftInverse:(forall object. PageElement s object -> ChartedDatum a s d object -> ())'),
}

CHARTER_LOWER_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterLowerPublicGuard where
import Atlas (Atlas, AtlasObject, atlasOwner)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal (AtlasTransversal, composeAtlasTransversals, atlasTransversalTransposal,
  atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import Charter.Allocation (chartAtlas)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedDatum, chartedCellDataValue)
import Charter.Lower (chartLower, chartHomEquivFrom)
import PageElements.Structure (PageElement)

{-@ observedLower :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> arrow:{AtlasTransversalMap source
          (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
        atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)
        && (atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Nothing
          || atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Just (atlasOwner (chartAtlas owner)))
        && TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))
        && (atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
          || atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (atlasOwner (chartAtlas owner)))}
      -> {result:AtlasTransversal source (AtlasObject a s d) |
        result == composeAtlasTransversals (chartCounit owner backward leftInverse) (atlasTransversalMapTransversal arrow)
        && atlasTransversalCoverageCompatible result
        && atlasTransversalCoverageTargetOwner result == Just (atlasOwner owner)
        && atlasTransversalCoverageSourceOwner result ==
          (if atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow))
        && TransposalCompatible (atlasTransversalTransposal result)
        && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
        && atlasTransposalSourceOwner (atlasTransversalTransposal result) ==
          (if atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)))} @-}
observedLower :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasTransversalMap source
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> AtlasTransversal source (AtlasObject a s d)
observedLower = chartLower

{-@ observedFrom :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> arrow:{AtlasTransversalMap source
          (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
        atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)
        && (atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Nothing
          || atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Just (atlasOwner (chartAtlas owner)))
        && TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))
        && (atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
          || atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (atlasOwner (chartAtlas owner)))}
      -> {result:AtlasTransversal source (AtlasObject a s d) |
        result == composeAtlasTransversals (chartCounit owner backward leftInverse) (atlasTransversalMapTransversal arrow)
        && atlasTransversalCoverageCompatible result
        && atlasTransversalCoverageTargetOwner result == Just (atlasOwner owner)
        && atlasTransversalCoverageSourceOwner result ==
          (if atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow))
        && TransposalCompatible (atlasTransversalTransposal result)
        && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
        && atlasTransposalSourceOwner (atlasTransversalTransposal result) ==
          (if atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)))} @-}
observedFrom :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasTransversalMap source
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> AtlasTransversal source (AtlasObject a s d)
observedFrom = chartHomEquivFrom

"""

CHARTER_LOWER_PUBLIC_GUARDS = {
    'charter lower retains the entire executable composite': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        'result == composeAtlasTransversals', 'result /= composeAtlasTransversals'),
    'charter lower retains coverage compatibility': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '&& atlasTransversalCoverageCompatible result', '&& not (atlasTransversalCoverageCompatible result)'),
    'charter lower retains the coverage target': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '&& atlasTransversalCoverageTargetOwner result ==', '&& atlasTransversalCoverageTargetOwner result /='),
    'charter lower retains the coverage source including identity fallback': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '&& atlasTransversalCoverageSourceOwner result ==', '&& atlasTransversalCoverageSourceOwner result /='),
    'charter lower retains native compatibility': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '&& TransposalCompatible (atlasTransversalTransposal result)', '&& not (TransposalCompatible (atlasTransversalTransposal result))'),
    'charter lower retains the native target': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '&& atlasTransposalTargetOwner (atlasTransversalTransposal result) ==', '&& atlasTransposalTargetOwner (atlasTransversalTransposal result) /='),
    'charter lower retains the native source including identity fallback': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '&& atlasTransposalSourceOwner (atlasTransversalTransposal result) ==', '&& atlasTransposalSourceOwner (atlasTransversalTransposal result) /='),
    'charter lower requires input coverage compatibility': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        'atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)', 'True'),
    'charter lower requires input native compatibility': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        'TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))', 'True'),
    'charter lower requires the allocated coverage target': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '(atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Nothing\n          || atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Just (atlasOwner (chartAtlas owner)))', 'True'),
    'charter lower requires the allocated native target': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        '(atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing\n          || atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (atlasOwner (chartAtlas owner)))', 'True'),
    'charter lower requires inverse evidence': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedLower",
        'leftInverse:CounitLeftInverse a s d owner backward', 'leftInverse:(forall object. PageElement s object -> ChartedDatum a s d object -> ())'),
    'charter hom inverse retains the entire executable composite': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedFrom",
        'result == composeAtlasTransversals', 'result /= composeAtlasTransversals'),
    'charter hom inverse requires the allocated coverage target': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedFrom",
        '(atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Nothing\n          || atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Just (atlasOwner (chartAtlas owner)))', 'True'),
    'charter hom inverse requires the allocated native target': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedFrom",
        '(atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing\n          || atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (atlasOwner (chartAtlas owner)))', 'True'),
    'charter hom inverse requires inverse evidence': public_observation_guard(
        CHARTER_LOWER_PUBLIC_SOURCE, "observedFrom",
        'leftInverse:CounitLeftInverse a s d owner backward', 'leftInverse:(forall object. PageElement s object -> ChartedDatum a s d object -> ())'),
}

CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCounitNormalizedPublicGuard where
import Atlas (Atlas, atlasAcceptsDatum, normalizeAtlasElement)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageWitnessCovers)
import AtlasTransversal.Image.Evaluation (acceptedTransversalImage)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedCellCoverage)
import Charter.Counit (chartCounitAction, chartCounitImage, chartCounitImageCoverage)
import PageElements.Structure (PageElement)

{-@ observedNormalizedImage :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> occurrence:PageElement s object
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) occurrence datum}
      -> {image:TransversalImage s d |
           image == TransversalImage (normalizeAtlasElement owner occurrence) (chartedCellDataValue datum)
           && image == acceptedTransversalImage (chartAtlas owner) occurrence datum
                (mapAtlasMorphismActionData (chartCounitAction owner backward leftInverse) occurrence)} @-}
observedNormalizedImage :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> TransversalImage s d
observedNormalizedImage = chartCounitImage

{-@ observedNormalizedCoverage :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) occurrence datum}
      -> {witness:CoverageWitness a s d |
           witness == chartedCellCoverage owner occurrence datum
           && transversalImageWitnessCovers owner
                (acceptedTransversalImage (chartAtlas owner) occurrence datum
                  (mapAtlasMorphismActionData (chartCounitAction owner backward leftInverse) occurrence)) witness} @-}
observedNormalizedCoverage :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> CoverageWitness a s d
observedNormalizedCoverage = chartCounitImageCoverage
"""

CHARTER_COUNIT_NORMALIZED_PUBLIC_GUARDS = {
    "normalized counit image requires normalization": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedImage",
        "image == TransversalImage (normalizeAtlasElement owner occurrence)", "image == TransversalImage occurrence"),
    "normalized counit image retains the projected pair": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedImage",
        "image == TransversalImage", "image /= TransversalImage"),
    "normalized counit image retains actual primitive evaluation": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedImage",
        "image == acceptedTransversalImage", "image /= acceptedTransversalImage"),
    "normalized counit image requires inverse evidence": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedImage",
        "backward source (chartedCellDataValue datum) == Just datum", "True"),
    "normalized counit image requires accepted charted data": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedImage",
        "atlasAcceptsDatum (chartAtlas owner) occurrence datum", "True"),
    "normalized counit coverage retains its cached witness": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedCoverage",
        "witness == chartedCellCoverage", "witness /= chartedCellCoverage"),
    "normalized counit coverage covers actual primitive evaluation": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedCoverage",
        "&& transversalImageWitnessCovers owner\n                (acceptedTransversalImage (chartAtlas owner) occurrence datum\n                  (mapAtlasMorphismActionData (chartCounitAction owner backward leftInverse) occurrence)) witness",
        "&& not (transversalImageWitnessCovers owner\n                (acceptedTransversalImage (chartAtlas owner) occurrence datum\n                  (mapAtlasMorphismActionData (chartCounitAction owner backward leftInverse) occurrence)) witness)"),
    "normalized counit coverage requires an owning occurrence": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedCoverage",
        "cellTraceValid owner occurrence", "True"),
    "normalized counit coverage requires accepted charted data": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedCoverage",
        "atlasAcceptsDatum (chartAtlas owner) occurrence datum", "True"),
    "normalized counit coverage requires inverse evidence": public_observation_guard(
        CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, "observedNormalizedCoverage",
        "backward source (chartedCellDataValue datum) == Just datum", "True"),
}

CHARTER_COUNIT_ORDERED_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCounitOrderedDataPublicGuard where
import Atlas (Atlas, AtlasWitness, atlasOwner, atlasWitnessOwner, AtlasObject, atlasAcceptsDatum, atlasWitness)
import Atlas.Witness (AtlasObjectPaginationScope, atlasWitnessElementValid)
import AtlasExtent (cellTraceValid)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import OrderedAtlasTransposal (mapOrderedAtlasTransposalData)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, chartedCellDataValue)
import Charter.Counit (chartCounitAction, chartCounitOrdered, chartCounitOrderedDataAgrees, chartCounitOrderedDataFor)
import PageElements.Structure (PageElement)

{-@ observedOrderedData :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> occurrence:{PageElement (AtlasObjectPaginationScope
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object | atlasWitnessElementValid (atlasWitness (chartAtlas owner)) occurrence}
      -> {mapOrderedAtlasTransposalData (atlasWitness (chartAtlas owner))
            (chartCounitOrdered owner backward leftInverse) occurrence
           == mapAtlasMorphismActionData
                (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                  (chartCounitAction owner backward leftInverse)) occurrence} @-}
observedOrderedData :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement (AtlasObjectPaginationScope
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object -> ()
observedOrderedData = chartCounitOrderedDataAgrees

{-@ observedOwnedData :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> witness:{AtlasWitness (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           atlasWitnessOwner witness == atlasOwner (chartAtlas owner)}
      -> source:{PageElement (AtlasObjectPaginationScope
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object | atlasWitnessElementValid witness source}
      -> {mapOrderedAtlasTransposalData witness (chartCounitOrdered owner backward leftInverse) source
           == mapAtlasMorphismActionData
                (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                  (chartCounitAction owner backward leftInverse)) source} @-}
observedOwnedData :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasWitness (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> PageElement (AtlasObjectPaginationScope
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object -> ()
observedOwnedData = chartCounitOrderedDataFor
"""

CHARTER_COUNIT_ORDERED_DATA_PUBLIC_GUARDS = {
    "counit ordered data requires the complete witness owner": public_observation_guard(
        CHARTER_COUNIT_ORDERED_DATA_PUBLIC_SOURCE, "observedOwnedData",
        "atlasWitnessOwner witness == atlasOwner (chartAtlas owner)", "True"),
    "counit ordered data retains its image with an owning witness": public_observation_guard(
        CHARTER_COUNIT_ORDERED_DATA_PUBLIC_SOURCE, "observedOwnedData",
        "== mapAtlasMorphismActionData", "/= mapAtlasMorphismActionData"),
    "counit ordered data retains its actual indexed primitive": public_observation_guard(
        CHARTER_COUNIT_ORDERED_DATA_PUBLIC_SOURCE, "observedOrderedData",
        "== mapAtlasMorphismActionData", "/= mapAtlasMorphismActionData"),
    "counit ordered data requires inverse evidence": public_observation_guard(
        CHARTER_COUNIT_ORDERED_DATA_PUBLIC_SOURCE, "observedOrderedData",
        "backward source (chartedCellDataValue datum) == Just datum", "True"),
}

CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCounitCoveragePublicGuard where
import Atlas (Atlas, atlasAcceptsDatum, normalizeAtlasElement)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers, coverageWitnessNormalized)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedCellCoverage)
import Charter.Counit (chartCounitCoverage)
import PageElements.Structure (PageElement)

{-@ observedWitnessNormalization :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:CoverageWitness a s d
      -> {coverageWitnessCovers owner source datum witness
           == coverageWitnessCovers owner (normalizeAtlasElement owner source) datum witness} @-}
observedWitnessNormalization :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> ()
observedWitnessNormalization = coverageWitnessNormalized

{-@ observedProjectedCoverage :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {witness:CoverageWitness a s d |
           witness == chartedCellCoverage owner source datum
           && coverageWitnessCovers owner source (chartedCellDataValue datum) witness
           && coverageWitnessCovers owner (normalizeAtlasElement owner source) (chartedCellDataValue datum) witness} @-}
observedProjectedCoverage :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> CoverageWitness a s d
observedProjectedCoverage = chartCounitCoverage
"""

CHARTER_COUNIT_COVERAGE_PUBLIC_GUARDS = {
    "counit projected coverage retains its cached witness": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedProjectedCoverage",
        "witness == chartedCellCoverage", "witness /= chartedCellCoverage"),
    "counit projected coverage covers its source projection": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedProjectedCoverage",
        "&& coverageWitnessCovers owner source (chartedCellDataValue datum) witness",
        "&& not (coverageWitnessCovers owner source (chartedCellDataValue datum) witness)"),
    "counit projected coverage covers its normalized projection": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedProjectedCoverage",
        "&& coverageWitnessCovers owner (normalizeAtlasElement owner source) (chartedCellDataValue datum) witness",
        "&& not (coverageWitnessCovers owner (normalizeAtlasElement owner source) (chartedCellDataValue datum) witness)"),
    "counit projected coverage requires an owning occurrence": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedProjectedCoverage",
        "cellTraceValid owner source", "True"),
    "counit projected coverage requires accepted charted data": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedProjectedCoverage",
        "atlasAcceptsDatum (chartAtlas owner) source datum", "True"),
    "coverage witness normalization retains coverage truth": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedWitnessNormalization",
        "== coverageWitnessCovers", "/= coverageWitnessCovers"),
    "coverage witness normalization requires an owning occurrence": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedWitnessNormalization",
        "cellTraceValid owner source", "True"),
    "coverage witness normalization requires accepted data": public_observation_guard(
        CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, "observedWitnessNormalization",
        "atlasAcceptsDatum owner source datum", "True"),
}

CHARTER_COUNIT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module CharterCounitPublicGuard where
import Atlas
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
import Charter.Allocation (chartAtlas, chartAtlasNormalizedMembership)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedCellDataValue)
import Charter.Counit (chartCounitValue, chartCounitComponent, chartCounitComponents, chartCounitAction, chartCounitElements, chartCounitPreimage, chartCounitObjectLeftInverse, chartCounitObjectSource, chartCounitPreservesOrder, chartCounitOrderedAction, chartCounitOrdered)
import DomanialInsertion (DomanialInsertion, applyInsertion, preimage)
import PageElements.Structure (PageElement, SomePageElement)
import AtlasTransposal.Element (TransposalElementData, transposalElementValid, transposalElementSource)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal
import OrderedAtlasTransposal
import OrderedAtlasTransposal.Action
import Atlas.Morphism.Index
{-@ opaque-reflect preimage @-}

{-@ observedNormalizedMembership :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:ChartedDatum a s d object
      -> {result:Bool | result == chartedDatumValid owner (normalizeAtlasElement owner source) datum} @-}
observedNormalizedMembership :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> Bool
observedNormalizedMembership owner source datum =
  chartAtlasNormalizedMembership owner source datum `seq` atlasAcceptsDatum (chartAtlas owner) source datum

{-@ observedProjection :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {value:d object | value == chartedCellDataValue datum && atlasAcceptsDatum owner source value} @-}
observedProjection :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> d object
observedProjection = chartCounitValue

{-@ observedComponent :: owner:Atlas a s d o f -> source:PageElement s object
      -> backward:({value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> (datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward (chartedCellDataValue datum) == Just datum})
      -> {component:DomanialInsertion
           ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum})
           ({value:d object | atlasAcceptsDatum owner source value}) |
           applyInsertion component == chartCounitValue owner source && preimage component == backward} @-}
observedComponent :: Atlas a s d o f -> PageElement s object
  -> (d object -> Maybe (ChartedDatum a s d object)) -> (ChartedDatum a s d object -> ())
  -> DomanialInsertion (ChartedDatum a s d object) (d object)
observedComponent = chartCounitComponent

{-@ observedAction :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> {action:AtlasMorphismAction IdentityAtlasObjectMap
           (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f |
           atlasMorphismSource action == chartAtlas owner && atlasMorphismTarget action == owner
           && atlasMorphismObjectMapWitness action == identityAtlasObjectMap
           && mapAtlasMorphismActionObject action == identityAtlasMorphismObject owner
           && mapAtlasMorphismActionComponent action == chartCounitComponents owner backward leftInverse} @-}
observedAction :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasMorphismAction IdentityAtlasObjectMap
       (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f
observedAction = chartCounitAction

{-@ observedElements :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> source:SomePageElement s
      -> {result:SomePageElement s | result == normalizeSomeAtlasElement owner source} @-}
observedElements :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> SomePageElement s -> SomePageElement s
observedElements owner backward leftInverse source =
  chartCounitElements owner backward leftInverse source `seq`
  mapAtlasMorphismActionElement (chartCounitAction owner backward leftInverse) source

{-@ observedPreimage :: owner:Atlas a s d o f -> target:TransposalElementData a s d
      -> {result:Maybe ({source:TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source
           && transposalElementSource source == transposalElementSource target}) |
           (result == Nothing <=> not (transposalElementValid owner target))} @-}
observedPreimage :: Atlas a s d o f -> TransposalElementData a s d
  -> Maybe (TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
observedPreimage = chartCounitPreimage

{-@ observedObjectRoundTrip :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source}
      -> {result:Maybe (TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           result == Just source} @-}
observedObjectRoundTrip :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> Maybe (TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
observedObjectRoundTrip owner backward leftInverse source =
  chartCounitObjectLeftInverse owner backward leftInverse source `seq`
  chartCounitPreimage owner (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source)
{-@ observedObjectSource :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source}
      -> {result:SomePageElement s | result == transposalElementSource source} @-}
observedObjectSource :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> SomePageElement s
observedObjectSource owner backward leftInverse source =
  chartCounitObjectSource owner backward leftInverse source `seq`
  transposalElementSource (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source)

{-@ observedCounitOrder :: owner:Atlas a s d o f
      -> backward:(forall object. source:PageElement s object
           -> {value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> leftInverse:(forall object. source:PageElement s object
           -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward source (chartedCellDataValue datum) == Just datum})
      -> left:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) left}
      -> right:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) right}
      -> {result:Bool | result == atlasTransposalElementLT left right} @-}
observedCounitOrder :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> Bool
observedCounitOrder owner backward leftInverse left right =
  chartCounitPreservesOrder owner backward leftInverse left right `seq`
  let action = chartCounitAction owner backward leftInverse
  in atlasTransposalElementLT (mapTransposalMorphismElement action left) (mapTransposalMorphismElement action right)

{-@ observedOrderOccurrences :: left:TransposalElementData a s d -> right:TransposalElementData a s d
      -> mappedLeft:{TransposalElementData b s e | transposalElementSource mappedLeft == transposalElementSource left}
      -> mappedRight:{TransposalElementData b s e | transposalElementSource mappedRight == transposalElementSource right}
      -> {result:Bool | result == atlasTransposalElementLT left right} @-}
observedOrderOccurrences :: TransposalElementData a s d -> TransposalElementData a s d
  -> TransposalElementData b s e -> TransposalElementData b s e -> Bool
observedOrderOccurrences left right mappedLeft mappedRight =
  atlasTransposalOrderAgrees left right mappedLeft mappedRight `seq`
  atlasTransposalElementLT mappedLeft mappedRight
{-@ type CounitBackward a s d O = forall object. source:PageElement s object
      -> {value:d object | atlasAcceptsDatum O source value}
      -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas O) source datum}) @-}
{-@ type CounitLeftInverse a s d O B = forall object. source:PageElement s object
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas O) source datum}
      -> {B source (chartedCellDataValue datum) == Just datum} @-}
{-@ observedCounitPacket :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {result:OrderedMorphismAction IdentityAtlasObjectMap
           (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f |
           orderedMorphism result == chartCounitAction owner backward leftInverse
           && orderedObjectPreimage result == chartCounitPreimage owner} @-}
observedCounitPacket :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> OrderedMorphismAction IdentityAtlasObjectMap
       (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f
observedCounitPacket = chartCounitOrderedAction

{-@ observedCounitNative :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {result:OrderedAtlasTransposal
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d) |
           result == orderedAtlasTransposalFromAction (atlasWitness (chartAtlas owner)) (atlasWitness owner)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality (chartCounitOrderedAction owner backward leftInverse))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner (chartAtlas owner))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)} @-}
observedCounitNative :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> OrderedAtlasTransposal
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d)
observedCounitNative = chartCounitOrdered
"""

CHARTER_COUNIT_PUBLIC_GUARDS = {
    "Charter counit packet morphism": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, 'observedCounitPacket', 'orderedMorphism result ==', 'orderedMorphism result /='),
    "Charter counit packet inverse": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, 'observedCounitPacket', 'orderedObjectPreimage result ==', 'orderedObjectPreimage result /='),
    "Charter counit native exact assembly": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, 'observedCounitNative', 'result == orderedAtlasTransposalFromAction', 'result /= orderedAtlasTransposalFromAction'),
    "Charter counit native source owner": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, 'observedCounitNative', '== Just (atlasOwner (chartAtlas owner))', '/= Just (atlasOwner (chartAtlas owner))'),
    "Charter counit native target owner": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, 'observedCounitNative', '== Just (atlasOwner owner)', '/= Just (atlasOwner owner)'),

    "Charter counit object source retains its complete occurrence": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedObjectSource", "result ==", "result /="),
    "Charter counit object source requires its allocated domain": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedObjectSource", "transposalElementValid (chartAtlas owner) source", "True"),
    "Charter counit order retains the exact comparison": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedCounitOrder", "result ==", "result /="),
    "Charter counit order requires the left allocated domain": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedCounitOrder", "transposalElementValid (chartAtlas owner) left", "True"),
    "Charter counit order requires the right allocated domain": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedCounitOrder", "transposalElementValid (chartAtlas owner) right", "True"),
    "Charter counit occurrence comparison retains its result": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedOrderOccurrences", "result ==", "result /="),
    "Charter counit occurrence comparison requires the left occurrence": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedOrderOccurrences", "transposalElementSource mappedLeft == transposalElementSource left", "True"),
    "Charter counit occurrence comparison requires the right occurrence": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedOrderOccurrences", "transposalElementSource mappedRight == transposalElementSource right", "True"),
    "Charter counit action retains its object-map witness": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedAction", "atlasMorphismObjectMapWitness action ==", "atlasMorphismObjectMapWitness action /="),
    "Charter counit object action retains the normalized occurrence": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedElements", "result == normalizeSomeAtlasElement", "result /= normalizeSomeAtlasElement"),
    "Charter counit object preimage requires genuine target elements": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedPreimage", "not (transposalElementValid owner target)", "transposalElementValid owner target"),
    "Charter counit object preimage returns genuine allocated elements": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedPreimage", "transposalElementValid (chartAtlas owner) source", "not (transposalElementValid (chartAtlas owner) source)"),
    "Charter counit object preimage retains the whole occurrence": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedPreimage", "transposalElementSource source ==", "transposalElementSource source /="),
    "Charter counit object inverse returns the original element": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedObjectRoundTrip", "result == Just source", "result /= Just source"),
    "Charter counit object inverse requires its allocated domain": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedObjectRoundTrip", "transposalElementValid (chartAtlas owner) source", "True"),
    "Charter counit membership uses the normalized carrier": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedNormalizedMembership", "result ==", "result /="),
    "Charter counit membership does not accept arbitrary cached data": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedNormalizedMembership",
        "result == chartedDatumValid owner (normalizeAtlasElement owner source) datum", "result"),
    "Charter counit projection retains the original value": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedProjection", "value ==", "value /="),
    "Charter counit projection requires allocated membership": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedProjection",
        "atlasAcceptsDatum (chartAtlas owner) source datum", "True"),
    "Charter counit component retains its projection": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedComponent", "applyInsertion component ==", "applyInsertion component /="),
    "Charter counit component retains its complete inverse": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedComponent", "preimage component ==", "preimage component /="),
    "Charter counit inverse returns accepted allocated data": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedComponent",
        "Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum})",
        "Maybe (ChartedDatum a s d object)"),
    "Charter counit action retains its allocated source": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedAction", "atlasMorphismSource action ==", "atlasMorphismSource action /="),
    "Charter counit action retains its original target": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedAction", "atlasMorphismTarget action ==", "atlasMorphismTarget action /="),
    "Charter counit action retains its object callback": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedAction", "mapAtlasMorphismActionObject action ==", "mapAtlasMorphismActionObject action /="),
    "Charter counit action retains its complete components": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedAction", "mapAtlasMorphismActionComponent action ==", "mapAtlasMorphismActionComponent action /="),
    "Charter counit action requires checked inverse evidence": public_observation_guard(
        CHARTER_COUNIT_PUBLIC_SOURCE, "observedAction", "backward source (chartedCellDataValue datum) == Just datum", "True"),
}


CHARTER_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Cartography/Charter/Data.hs"
CHARTER_GUARDS = {
    "charted action lookup rejects a noncanonical carrier": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> value:{ChartedDatum a s d object | not (chartedDatumValid owner source value)} -> Natural @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> Natural
proofGuard owner source value = rank (atlasActionDataAt (chartedAction owner) source) value
""",
    "normalized charter composition requires matching intermediate cells": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> second:{PageElementArrow s middle target |
           cellTraceValid owner (arrowSource second) && cellTraceValid owner (arrowTarget second)}
      -> first:{PageElementArrow s source middle |
           cellTraceValid owner (arrowSource first) && cellTraceValid owner (arrowTarget first)
           && arrowTarget first /= arrowSource second}
      -> value:{ChartedDatum a s d source |
           chartedDatumValid owner (Elements.normalizePageElement (atlasPageElements owner) (arrowSource first)) value}
      -> () @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s middle target -> PageElementArrow s source middle
  -> ChartedDatum a s d source -> ()
proofGuard owner second first value = chartedNormalizedCompositionLaw owner second first () value
""",

    "charted normalization cannot admit an invalid cached datum": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> value:{ChartedDatum a s d object | not (chartedDatumValid owner source value)}
      -> {chartedDatumValid owner (normalizeAtlasElement owner source) value} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
proofGuard = chartedDatumValidNormalized
""",

    "charted identity rejects a noncanonical carrier": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> value:{ChartedDatum a s d object |
           atlasAcceptsDatum owner occurrence (chartedCellDataValue value)
           && not (coverageRankCanonical owner occurrence (chartedCellDataValue value) (chartedCellDataRank value))}
      -> {chartedDataMap owner (identityPageElementArrow occurrence) value == value} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
proofGuard = chartedIdentityLaw
""",
    "charted composition requires matching intermediate cells": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> second:{PageElementArrow s middle target |
           cellTraceValid owner (arrowSource second) && cellTraceValid owner (arrowTarget second)}
      -> first:{PageElementArrow s source middle |
           cellTraceValid owner (arrowSource first) && cellTraceValid owner (arrowTarget first)
           && arrowTarget first /= arrowSource second}
      -> value:{ChartedDatum a s d source | chartedDatumValid owner (arrowSource first) value}
      -> () @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s middle target -> PageElementArrow s source middle
  -> ChartedDatum a s d source -> ()
proofGuard = chartedCompositionLaw
""",

    "charted inverse soundness requires a returned candidate": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> value:{ChartedDatum a s d target | chartedDatumValid owner (arrowTarget arrow) value}
      -> candidate:{ChartedDatum a s d source | chartedDatumValid owner (arrowSource arrow) candidate}
      -> {chartedDataMap owner arrow candidate == value} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target
  -> ChartedDatum a s d target -> ChartedDatum a s d source -> ()
proofGuard = chartedDataPreimageSound
""",
    "charted data inverse rejects a noncanonical target": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> value:{ChartedDatum a s d target |
           atlasAcceptsDatum owner (arrowTarget arrow) (chartedCellDataValue value)
           && not (coverageRankCanonical owner (arrowTarget arrow) (chartedCellDataValue value) (chartedCellDataRank value))}
      -> Maybe (ChartedDatum a s d source) @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target
  -> ChartedDatum a s d target -> Maybe (ChartedDatum a s d source)
proofGuard = chartedDataPreimage
""",
    "opaque reflection still checks function bodies": """
{-@ opaque-reflect proofGuard @-}
{-@ proofGuard :: value:Natural -> {result:Natural | result == value} @-}
proofGuard :: Natural -> Natural
proofGuard value = value + 1
""",
    "charted rank round trip rejects a noncanonical cache": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> value:{ChartedDatum a s d object |
           atlasAcceptsDatum owner occurrence (chartedCellDataValue value)
           && not (coverageRankCanonical owner occurrence (chartedCellDataValue value) (chartedCellDataRank value))}
      -> {chartedUnrank owner occurrence (chartedCellDataRank value) == Just value} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
proofGuard = chartedRankRoundTrip
""",
    "charted unranking cannot fabricate a result for a failed code": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> code:{Natural | atlasCoverageAt owner occurrence code == Nothing}
      -> {result:Maybe (ChartedDatum a s d object) | result /= Nothing} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> Natural -> Maybe (ChartedDatum a s d object)
proofGuard = chartedUnrank
""",
    "charted data transport cannot shift its certified code": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> value:{ChartedDatum a s d source | chartedDatumValid owner (arrowSource arrow) value}
      -> {result:ChartedDatum a s d target |
           chartedCellDataRank result == chartedCellDataRank value + 1} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target
  -> ChartedDatum a s d source -> ChartedDatum a s d target
proofGuard = chartedDataMap
""",
    "charted coverage rejects an unsuccessful cached code": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> value:{ChartedDatum a s d object |
           atlasAcceptsDatum owner occurrence (chartedCellDataValue value)
           && not (coverageRankCandidate owner occurrence (chartedCellDataValue value) (chartedCellDataRank value))}
      -> CoverageWitness a s d @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> CoverageWitness a s d
proofGuard = chartedCellCoverage
""",
    "charted equality rejects a noncanonical cached code": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> left:{ChartedDatum a s d object |
           atlasAcceptsDatum owner occurrence (chartedCellDataValue left)
           && coverageRankCanonical owner occurrence (chartedCellDataValue left) (chartedCellDataRank left)}
      -> right:{ChartedDatum a s d object |
           chartedCellDataValue right == chartedCellDataValue left
           && not (coverageRankCanonical owner occurrence (chartedCellDataValue right) (chartedCellDataRank right))}
      -> {left == right} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ChartedDatum a s d object -> ()
proofGuard = chartedCellDataEqual
""",
    "chart counits reject an inverse that drops every covered value": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> DomanialInsertion
           ({value:ChartedDatum a s d object | chartedDatumValid owner occurrence value})
           ({datum:d object | atlasAcceptsDatum owner occurrence datum}) @-}
proofGuard :: Atlas a s d o f -> PageElement s object
  -> DomanialInsertion (ChartedDatum a s d object) (d object)
proofGuard owner occurrence = chartCounitInsertion owner occurrence (const Nothing) (const ())
""",
    "charted membership rejects a noncanonical cached code": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence}
      -> datum:{d object | atlasAcceptsDatum owner occurrence datum}
      -> code:{Natural | not (coverageRankCanonical owner occurrence datum code)}
      -> {result:ChartedDatum a s d object | chartedDatumValid owner occurrence result} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> d object -> Natural -> ChartedDatum a s d object
proofGuard _ _ datum code = chartedCellData datum code
""",
    "charted data rejects a witness that does not cover the datum": """
{-@
proofGuard
  :: valueAtlas:Atlas atlasScope scope cellData origin final
  -> occurrence:PageElement scope object
  -> datum:cellData object
  -> witness:{w:CoverageWitness atlasScope scope cellData |
       not (coverageWitnessCovers valueAtlas occurrence datum w)}
  -> ChartedDatum atlasScope scope cellData object
@-}
proofGuard
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> cellData object
  -> CoverageWitness atlasScope scope cellData
  -> ChartedDatum atlasScope scope cellData object
proofGuard valueAtlas occurrence datum witness =
  chartCellData valueAtlas occurrence datum witness ()
""",
}


RANK_IMAGE_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/DomanialInsertion/Core.hs"
COALITION_OWNER_TRANSFER_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
module CoalitionOwnerTransferGuard where
import Atlas (Atlas, atlasPageElements)
import Atlas.Witness (atlasOwner)
import Coalition.Element (CoalitionData, coalitionElementValid, coalitionElementSource, coalitionOwnersAgree)
import PageElements (originPageElement)

{-@ observedOwnerTransfer :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> source:{CoalitionData a s d | coalitionElementValid first source
           && coalitionElementSource source == originPageElement (atlasPageElements first)}
      -> {result:CoalitionData a s d | result == source && coalitionElementValid second result
           && coalitionElementSource result == originPageElement (atlasPageElements second)} @-}
observedOwnerTransfer :: Atlas a s d o f -> Atlas a s d o2 f2
  -> CoalitionData a s d -> CoalitionData a s d
observedOwnerTransfer first second source = coalitionOwnersAgree first second source `seq` source
"""


def coalition_owner_transfer_guard(original):
    declaration = COALITION_OWNER_TRANSFER_SOURCE.split("{-@ observedOwnerTransfer", 1)[1].split(
        "\nobservedOwnerTransfer first second source =", 1)[0]
    assert original in declaration
    return ("{-@ observedOwnerTransfer" + declaration).replace(
        "observedOwnerTransfer", "proofGuard").replace(original, "True", 1) + "\nproofGuard = observedOwnerTransfer\n"


COALITION_OWNER_TRANSFER_GUARDS = {
    "coalition owner transfer requires complete owner equality": coalition_owner_transfer_guard(
        "atlasOwner second == atlasOwner first"),
    "coalition owner transfer requires valid cached data": coalition_owner_transfer_guard(
        "coalitionElementValid first source"),
    "coalition owner transfer requires the canonical origin": coalition_owner_transfer_guard(
        "coalitionElementSource source == originPageElement (atlasPageElements first)"),
}


STABLE_PREIMAGE_PUBLIC_SOURCE = """
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module PublicStablePreimageGuard where
import Atlas (Atlas, AtlasObject, atlasPageElements)
import Coalition.Element (CoalitionData, coalitionElementValid, coalitionElementSource)
import PageElements (originPageElement)
import StableAtlasTransversal (StableAtlasTransversal, withStableAtlasTransversalCoalitionPreimage)
{-@ predicate PublicCanonical A E = coalitionElementValid A E
      && coalitionElementSource E == originPageElement (atlasPageElements A) @-}
"""
STABLE_PREIMAGE_PUBLIC_GUARDS = {
    "owned stable inverse cannot substitute another source owner": """
{-@ chosenOwnerCallback :: chosen:Atlas a s d co cf -> Atlas a s d o f
      -> {value:CoalitionData a s d | PublicCanonical chosen value} -> Bool @-}
chosenOwnerCallback :: Atlas a s d co cf -> Atlas a s d o f -> CoalitionData a s d -> Bool
chosenOwnerCallback _ _ _ = True
{-@ proofGuard :: Atlas sa ss sd co cf -> owner:Atlas ta ts td to tf
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {value:CoalitionData ta ts td | PublicCanonical owner value} -> Maybe Bool @-}
proofGuard :: Atlas sa ss sd co cf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td -> Maybe Bool
proofGuard chosen owner arrow value =
  withStableAtlasTransversalCoalitionPreimage owner arrow value (chosenOwnerCallback chosen)
""",
    "owned stable inverse requires target owning validity": """
{-@ proofGuard :: owner:Atlas ta ts td to tf
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> CoalitionData ta ts td -> Maybe Bool @-}
proofGuard :: Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td -> Maybe Bool
proofGuard owner arrow value = withStableAtlasTransversalCoalitionPreimage owner arrow value (\\_ _ -> True)
""",
    "owned stable inverse requires the canonical target origin": """
{-@ proofGuard :: owner:Atlas ta ts td to tf
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {value:CoalitionData ta ts td | coalitionElementValid owner value} -> Maybe Bool @-}
proofGuard :: Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td -> Maybe Bool
proofGuard owner arrow value = withStableAtlasTransversalCoalitionPreimage owner arrow value (\\_ _ -> True)
""",
    "owned stable inverse cannot supply an invalid source to its callback": """
{-@ invalidSource :: owner:Atlas a s d o f
      -> {value:CoalitionData a s d | not (coalitionElementValid owner value)} -> Bool @-}
invalidSource :: Atlas a s d o f -> CoalitionData a s d -> Bool
invalidSource _ _ = True
{-@ proofGuard :: owner:Atlas ta ts td to tf
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {value:CoalitionData ta ts td | PublicCanonical owner value} -> Maybe Bool @-}
proofGuard :: Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td -> Maybe Bool
proofGuard owner arrow value = withStableAtlasTransversalCoalitionPreimage owner arrow value invalidSource
""",
    "owned stable inverse cannot change the recovered source origin": """
{-@ changedOrigin :: owner:Atlas a s d o f
      -> {value:CoalitionData a s d | coalitionElementSource value /= originPageElement (atlasPageElements owner)}
      -> Bool @-}
changedOrigin :: Atlas a s d o f -> CoalitionData a s d -> Bool
changedOrigin _ _ = True
{-@ proofGuard :: owner:Atlas ta ts td to tf
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {value:CoalitionData ta ts td | PublicCanonical owner value} -> Maybe Bool @-}
proofGuard :: Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td -> Maybe Bool
proofGuard owner arrow value = withStableAtlasTransversalCoalitionPreimage owner arrow value changedOrigin
""",
}

INSERTION_COMPOSITION_PUBLIC_SOURCE = """
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module PublicInsertionCompositionGuard where
import DomanialInsertion.Core
{-@ qualif Positive(v:Int) { v > 0 } @-}
"""
INSERTION_COMPOSITION_PUBLIC_GUARDS = {
    "insertion composition cannot discard the second forward action": """
{-@ proofGuard :: second:DomanialInsertion Int Int
      -> first:DomanialInsertion Int Int -> value:Int
      -> {applyInsertion (composeInsertions second first) value == applyInsertion first value} @-}
proofGuard :: DomanialInsertion Int Int -> DomanialInsertion Int Int -> Int -> ()
proofGuard = composeInsertionsApply
""",
    "insertion composition retains a failed second inverse": """
{-@ proofGuard :: second:DomanialInsertion b c -> first:DomanialInsertion a b
      -> value:{c | preimage second value == Nothing}
      -> {preimage (composeInsertions second first) value /= Nothing} @-}
proofGuard :: DomanialInsertion b c -> DomanialInsertion a b -> c -> ()
proofGuard = composeInsertionsPreimageNothing
""",
    "insertion composition requires the actual inverse intermediate": """
{-@ proofGuard :: second:DomanialInsertion b c -> first:DomanialInsertion a b
      -> value:c -> middle:b
      -> {preimage (composeInsertions second first) value == preimage first middle} @-}
proofGuard :: DomanialInsertion b c -> DomanialInsertion a b -> c -> b -> ()
proofGuard = composeInsertionsPreimageJust
""",
    "insertion composition retains its restricted source domain": """
{-@ proofGuard :: DomanialInsertion Int Int
      -> DomanialInsertion {value:Int | value > 0} Int -> Int -> Int @-}
proofGuard :: DomanialInsertion Int Int -> DomanialInsertion Int Int -> Int -> Int
proofGuard second first value = applyInsertion (composeInsertions second first) value
""",
}

RANK_IMAGE_GUARDS = {
    "unranking does not certify a rank outside the Dominion image": """
{-@
proofGuard
  :: valueDominion:Dominion a
  -> valueRank:Natural
  -> {value:a | unrank valueDominion valueRank == Just value}
  -> {proof:() | rank valueDominion value == valueRank}
@-}
proofGuard :: Dominion a -> Natural -> a -> ()
proofGuard _ _ _ = ()
""",
    "a partial inverse does not certify a candidate outside the insertion image": """
{-@
proofGuard
  :: valueDominion:Dominion b
  -> insertion:DomanialInsertion a b
  -> root:b
  -> {value:a | preimage insertion root == Just value}
  -> {proof:() | rankImage valueDominion insertion value == rank valueDominion root}
@-}
proofGuard :: Dominion b -> DomanialInsertion a b -> b -> a -> ()
proofGuard _ _ _ _ = ()
""",
}


MERGE_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Data.hs"
MERGE_GUARDS = {
    "merge unranking requires the datum's cell membership": """
{-@
proofGuard
  :: contains:(AtlasMergeDatum object -> Bool)
  -> datum:AtlasMergeDatum object
  -> { mergeDatumLookup contains (atlasMergeDatumRank datum) == Just datum }
@-}
proofGuard :: (AtlasMergeDatum object -> Bool) -> AtlasMergeDatum object -> ()
proofGuard contains datum = mergeDatumLookupRoundTrip contains datum
""",
    "merge insertions require target membership preservation": """
proofGuard :: AtlasMergeDatum source -> AtlasMergeDatum target
proofGuard = mergeDatumMap (const True) (const False) (const ())
""",
}

SEQUENCE_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Data.hs"
SEQUENCE_GUARDS = {
    "sequence decoding requires a positive member count": """
proofGuard :: Natural -> AtlasSequenceDatum object
proofGuard = decodeSequenceDatum 0
""",
    "sequence roundtrips require a bounded member index": """
proofGuard :: Natural -> ()
proofGuard valueRank = decodeSequenceDatumRank 3 (AtlasSequenceDatum 3 valueRank)
""",
    "sequence unranking requires cell membership": """
proofGuard :: Natural -> ()
proofGuard valueRank = sequenceDatumLookupRoundTrip 3 (const False) (AtlasSequenceDatum 0 valueRank)
""",
    "sequence insertions require target membership preservation": """
proofGuard :: AtlasSequenceDatum source -> AtlasSequenceDatum target
proofGuard = sequenceDatumMap (const True) (const False) (const ())
""",
}


EXTENT_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/Internal.hs"
EXTENT_GUARDS = {
    "explicit Atlas lookup cannot discard its trace result": """
{-@ proofGuard :: owner:Atlas a s d o f -> page:Natural
      -> positions:{[Ordinal] | pageTraceContains (Elements.pageElementsFolio (atlasPageElements owner)) page positions}
      -> {resolved:Maybe (SomePageElement s) | cellLookupTrace resolved == Nothing} @-}
proofGuard :: Atlas a s d o f -> Natural -> [Ordinal] -> Maybe (SomePageElement s)
proofGuard owner page positions = atlasCellAt owner page (traceHead positions)
""",
    "explicit Atlas lookup cannot shift its returned page": """
{-@ proofGuard :: owner:Atlas a s d o f -> page:Natural -> Ordinal
      -> Maybe ({source:SomePageElement s | Trace.somePageElementPage source == page + 1}) @-}
proofGuard :: Atlas a s d o f -> Natural -> Ordinal -> Maybe (SomePageElement s)
proofGuard = atlasCellAt
""",
    "native Atlas trace lookup requires an accepted trace": """
proofGuard :: Atlas atlasScope scope cellData origin final -> Natural -> [Ordinal] -> Maybe ()
proofGuard valueAtlas page positions = withAtlasCellTrace valueAtlas page positions (\\_ -> ())
""",
    "native Atlas trace lookup cannot substitute another trace": """
{-@ proofGuard :: valueAtlas:Atlas atlasScope scope cellData origin final
      -> page:Natural
      -> positions:{[Ordinal] | pageTraceContains (Elements.pageElementsFolio (atlasPageElements valueAtlas)) page positions}
      -> [Ordinal] -> Natural -> Maybe Bool @-}
proofGuard :: Atlas atlasScope scope cellData origin final -> Natural -> [Ordinal] -> [Ordinal] -> Natural -> Maybe Bool
proofGuard valueAtlas page positions other rankValue =
  withAtlasCellTrace valueAtlas page positions (\\source -> cellContainsRank valueAtlas (source {pageElementTrace = other}) rankValue)
""",
    "cell lookup cannot claim another Atlas transport trace": """
{-@ proofGuard :: Atlas a s d o f -> Atlas a s d o f -> Natural -> Ordinal
      -> Maybe ({answer:Bool | answer}) @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o f -> Natural -> Ordinal -> Maybe Bool
proofGuard owner other page position =
  withAtlasCellAt owner page position (\\source -> cellTraceValid other source)
""",
    "cell membership disjointness requires distinct positions": """
{-@ proofGuard :: valueAtlas:Atlas a s d o f
      -> cell:{PageElement s object | cellHasOrigin valueAtlas cell && cellTraceValid valueAtlas cell}
      -> valueRank:{Natural | cellContainsRank valueAtlas cell valueRank}
      -> {not (cellContainsRank valueAtlas cell valueRank)} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> Natural -> ()
proofGuard valueAtlas cell valueRank = cellContainsRankDisjoint valueAtlas cell cell valueRank
""",
    "extent membership requires an accepted cell rank": """
{-@ proofGuard :: valueAtlas:Atlas a s d o f
      -> cell:{PageElement s object | cellHasOrigin valueAtlas cell && cellTraceValid valueAtlas cell}
      -> valueRank:Natural
      -> {extentContainsRank valueAtlas valueRank} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> Natural -> ()
proofGuard = cellContainsRankInExtent
""",
    "transport membership requires an accepted source rank": """
{-@ proofGuard :: valueAtlas:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellHasOrigin valueAtlas (arrowSource arrow)
           && cellTraceValid valueAtlas (arrowSource arrow)
           && cellHasOrigin valueAtlas (arrowTarget arrow)
           && cellTraceValid valueAtlas (arrowTarget arrow)}
      -> valueRank:Natural
      -> {cellContainsRank valueAtlas (arrowTarget arrow) valueRank} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> Natural -> ()
proofGuard = cellContainsRankPreserved
""",
    "cell lookup cannot switch to an unrelated Atlas origin": """
{-@ proofGuard :: Atlas atlasScope scope cellData origin final
      -> Atlas atlasScope scope cellData origin final
      -> Natural -> Ordinal -> Natural -> Maybe Bool @-}
proofGuard :: Atlas atlasScope scope cellData origin final
  -> Atlas atlasScope scope cellData origin final
  -> Natural -> Ordinal -> Natural -> Maybe Bool
proofGuard owner other page position valueRank =
  withAtlasCellAt owner page position (\\source -> cellContainsRank other source valueRank)
""",
    "extent origin insertions require a valid origin arrow": """
{-@ proofGuard
      :: valueAtlas:Atlas atlasScope scope cellData origin final
      -> source:PageElement scope object
      -> DomanialInsertion ({datum:cellData object | atlasAcceptsDatum valueAtlas source datum}) Natural @-}
proofGuard
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object -> DomanialInsertion (cellData object) Natural
proofGuard = atlasCellOriginRankInsertion
""",
    "extent inverse soundness requires a successful lookup": """
{-@ proofGuard
      :: valueAtlas:Atlas atlasScope scope cellData origin final
      -> source:{PageElement scope object | cellHasOrigin valueAtlas source && cellTraceValid valueAtlas source}
      -> valueRank:Natural
      -> datum:{cellData object | atlasAcceptsDatum valueAtlas source datum}
      -> {applyInsertion (atlasCellOriginRankInsertion valueAtlas source) datum == valueRank} @-}
proofGuard
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object -> Natural -> cellData object -> ()
proofGuard = cellOriginRankPreimageSound
""",
}


FOLIO_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Folio/Presentation.hs"
FOLIO_GUARDS = {
    "opaque folio accessors cannot equate different endpoints": """
{-@ proofGuard :: step:FolioStep origin page page
      -> {stepSource step == orderedTarget (stepTransition step)} @-}
proofGuard :: FolioStep origin page page -> ()
proofGuard step = stepSource step `seq` ()
""",
    "folio steps require the actual preceding chain": """
{-@ proofGuard :: pages:FolioData origin previous
      -> OrderedConsolidation next previous -> FolioData origin next @-}
proofGuard :: FolioData origin previous -> OrderedConsolidation next previous -> FolioData origin next
proofGuard pages transition = SnocPage (FolioStep (folioLengthData pages + 1) pages transition)
""",
    "folio origins reject a zero cached length": """
proofGuard :: Chain origin -> SingletonOrigin origin -> FolioData origin origin
proofGuard = OriginFolio 0
""",
    "folio origins reject a cached length greater than one": """
proofGuard :: Chain origin -> SingletonOrigin origin -> FolioData origin origin
proofGuard = OriginFolio 2
""",
    "folio append rejects an unchanged cached length": """
proofGuard :: FolioStep origin previous next -> FolioData origin next
proofGuard (FolioStep _ pages transition) =
  SnocPage (FolioStep (folioLengthData pages) pages transition)
""",
}

FOLIO_API_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Folio/Internal.hs"
FOLIO_API_GUARDS = {
    "folio append requires page-order evidence": """
{-@ proofGuard :: Folio origin previous -> Chain next
      -> Coconsolidation previous next -> Folio origin next @-}
proofGuard :: Folio origin previous -> Chain next -> Coconsolidation previous next -> Folio origin next
proofGuard pages next transition = appendPage pages next transition
""",
}

PAGE_ARROW_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/PageElements/Structure.hs"
PAGE_ARROW_GUARDS = {
    "arrow position requires the source trace shape": """
{-@ proofGuard :: arrow:{PageElementArrow scope source target |
      PageElementTraceShape (arrowTarget arrow)}
      -> {positionAtPage (pageElementPage (arrowTarget arrow)) (arrowSource arrow)
           == Just (pageElementPosition (arrowTarget arrow))} @-}
proofGuard :: PageElementArrow scope source target -> ()
proofGuard arrow = pageElementArrowPosition arrow
""",
    "arrow position requires the target trace shape": """
{-@ proofGuard :: arrow:{PageElementArrow scope source target |
      PageElementTraceShape (arrowSource arrow)}
      -> {positionAtPage (pageElementPage (arrowTarget arrow)) (arrowSource arrow)
           == Just (pageElementPosition (arrowTarget arrow))} @-}
proofGuard :: PageElementArrow scope source target -> ()
proofGuard arrow = pageElementArrowPosition arrow
""",
}

TERRITORY_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasDerived/AtlasTerritory/AtlasTerritory.hs"
TERRITORY_GUARDS = {
    "territory reconstruction cannot drop a valid final occurrence": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source
           && pageElementPage source == folioLength (atlasFolio owner) - 1}
      -> {result:Maybe () | not (Elements.traceLookupPresent result)} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> Maybe ()
proofGuard owner source = withAtlasTerritoryOf owner source (const (const ()))
""",
    "territory reconstruction preserves the selected position": r"""
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source
           && pageElementPage source == folioLength (atlasFolio owner) - 1}
      -> Maybe {different:Bool | different} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> Maybe Bool
proofGuard owner source = withAtlasTerritoryOf owner source $ \_index arrow ->
  pageElementPosition (arrowTarget arrow) /= pageElementPosition source
""",
}

PAGE_API_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/PageElements/PageElements.hs"
PAGE_API_GUARDS = {
    "public page allocation retains the supplied folio": """
{-@ proofGuard :: pages:Folio origin final
      -> {result:Folio origin final | result /= pages} @-}
proofGuard :: Folio origin final -> Folio origin final
proofGuard pages = pageElements pages pageElementsFolio
""",
    "public normalization retains the final-page bound": """
{-@ proofGuard :: category:PageElements scope origin final
      -> occurrence:PageElement scope object
      -> {result:PageElement scope object |
           pageElementPage result > folioLength (pageElementsFolio category) - 1} @-}
proofGuard :: PageElements scope origin final -> PageElement scope object -> PageElement scope object
proofGuard = normalizePageElement
""",
    "final region indexing requires a final-page occurrence": """
{-@ proofGuard :: category:PageElements scope origin final
      -> occurrence:{PageElement scope object | pageElementTraceValid category occurrence}
      -> Maybe (ChainIndex final) @-}
proofGuard :: PageElements scope origin final -> PageElement scope object -> Maybe (ChainIndex final)
proofGuard = finalPageElementIndex
""",
    "public final page lookup retains the requested chain position": """
{-@ proofGuard :: category:PageElements scope origin final
      -> index:{ChainIndex final |
           chainPosition (lastChain (pageElementsFolio category)) (chainObjectAt index)
             == chainIndexPosition index}
      -> {result:SomePageElement scope |
           Trace.somePageElementPosition result /= chainIndexPosition index} @-}
proofGuard :: PageElements scope origin final -> ChainIndex final -> SomePageElement scope
proofGuard = lastPageElement
""",
}

DOMINION_LOOKUP_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Dominion/Dominion.hs"
DOMINION_LOOKUP_GUARDS = {
    "Dominion rank lookup rejects a candidate with a different forward rank": """
{-@ proofGuard :: owner:Dominion a -> index:Natural -> Maybe {value:a | rank owner value /= index} @-}
proofGuard :: Dominion a -> Natural -> Maybe a
proofGuard = lookupRank
""",
    "Dominion rank lookup retains the round trip": """
{-@ proofGuard :: owner:Dominion a -> value:a -> {lookupRank owner (rank owner value) /= Just value} @-}
proofGuard :: Dominion a -> a -> ()
proofGuard = lookupRankRoundTrip
""",
}
RANKED_DOMINION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/Cartography/RankedDominionAtlas.hs"

PAGE_CONSTRUCTION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/PageElements/Construction.hs"
PAGE_CONSTRUCTION_GUARDS = {
    "fixed page construction retains its recipe folio": """
{-@ proofGuard :: PageElementsConstruction recipe origin final
      => recipe:Proxy recipe
      -> {result:Folio origin final | result /= pageElementsRecipe recipe} @-}
proofGuard :: PageElementsConstruction recipe origin final
  => Proxy recipe -> Folio origin final
proofGuard recipe = pageElementsFolio (constructPageElements recipe)
""",
}
PAGINATION_API_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Pagination/Pagination.hs"
PAGINATION_API_GUARDS = {
    "pagination assembly retains the supplied occurrence category": """
{-@ proofGuard :: elements:PageElements scope origin final
      -> {value:Pagination scope origin final | paginationPageElements value /= elements} @-}
proofGuard :: PageElements scope origin final -> Pagination scope origin final
proofGuard = paginationFromPageElements
""",
}

PAGE_INDEX_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/PageElements/Internal.hs"
PAGE_INDEX_GUARDS = {
    "final page lookup retains the requested chain position": """
{-@ proofGuard :: category:PageElements scope origin final
      -> index:{ChainIndex final |
           chainPosition (lastChain (pageElementsFolio category)) (chainObjectAt index)
             == chainIndexPosition index}
      -> {result:SomePageElement scope |
           Trace.somePageElementPosition result /= chainIndexPosition index} @-}
proofGuard :: PageElements scope origin final -> ChainIndex final -> SomePageElement scope
proofGuard = lastPageElement
""",
    "final cell lookup cannot substitute another trace": """
{-@ proofGuard :: pages:{Folio origin current | folioLength pages > 1} -> value:current -> other:current
      -> {folioTraceLookup pages (folioLength pages - 1) (chainPosition (lastChain pages) value)
           == Just (genuinePageElementTrace pages other)} @-}
proofGuard :: Folio origin current -> current -> current -> ()
proofGuard pages value _ = finalPageTraceLookup pages value
""",

    "appended lookup cannot treat the new page as an earlier page": """
{-@ proofGuard :: previous:Folio origin earlier -> pageChain:Chain current
      -> transition:{OrderedConsolidation current earlier |
           orderedSource transition == pageChain && orderedTarget transition == lastPageData previous}
      -> position:Ordinal -> () @-}
proofGuard :: Folio origin earlier -> Chain current -> OrderedConsolidation current earlier -> Ordinal -> ()
proofGuard previous pageChain transition position =
  appendedEarlierLookup previous pageChain transition (folioLength previous) position
""",
    "appended lookup cannot drop the new trace head": """
{-@ proofGuard :: previous:Folio origin earlier -> pageChain:Chain current
      -> transition:{OrderedConsolidation current earlier |
           orderedSource transition == pageChain && orderedTarget transition == lastPageData previous}
      -> value:current
      -> {folioTraceLookup (appendPageData previous pageChain transition) (folioLength previous)
           (chainPosition pageChain value) == Just (genuinePageElementTrace previous (orderedApply transition value))} @-}
proofGuard :: Folio origin earlier -> Chain current -> OrderedConsolidation current earlier -> current -> ()
proofGuard previous pageChain transition value = appendedFinalLookup previous pageChain transition value
""",

    "normalization cannot discard the owning trace": """
{-@ proofGuard :: category:PageElements scope origin final
      -> occurrence:{PageElement scope object | pageElementTraceValid category occurrence}
      -> {pageElementTraceValid category
           (normalizePageElementAt (folioLength (pageElementsFolio category) - 1) 0 occurrence)} @-}
proofGuard :: PageElements scope origin final -> PageElement scope object -> ()
proofGuard category occurrence = pageElementTraceValidNormalize category occurrence
""",
    "normalization evidence cannot prove False": """
{-@ proofGuard :: category:PageElements scope origin final
      -> occurrence:{PageElement scope object | pageElementTraceValid category occurrence}
      -> {proof:() | False} @-}
proofGuard :: PageElements scope origin final -> PageElement scope object -> ()
proofGuard category occurrence = pageElementTraceValidNormalize category occurrence
""",
    "page lookup cannot discard a successful owning trace": """
{-@ proofGuard :: category:PageElements scope origin final -> page:Natural -> position:Ordinal
      -> {result:Maybe (PageElementIndex scope) |
           pageElementIndexTraceResult result == folioTraceLookup (pageElementsFolio category) page position} @-}
proofGuard :: PageElements scope origin final -> Natural -> Ordinal -> Maybe (PageElementIndex scope)
proofGuard _ _ _ = Nothing
""",
    "trace shape requires the owning folio certificate": """
{-@ proofGuard :: category:PageElements scope origin final -> occurrence:PageElement scope object
      -> {len (Trace.pageElementTrace occurrence) == pageElementPage occurrence + 1
           && Trace.traceStartsWith (pageElementPosition occurrence) (Trace.pageElementTrace occurrence)} @-}
proofGuard :: PageElements scope origin final -> PageElement scope object -> ()
proofGuard category occurrence = pageElementTraceValidShape category occurrence
""",
    "page lookup cannot claim another owning folio": """
{-@ proofGuard :: PageElements scope origin final -> other:PageElements scope origin final
      -> page:Natural -> position:Ordinal
      -> Maybe ({index:PageElementIndex scope |
           folioTraceLookup (pageElementsFolio other) page position == Just (pageElementIndexTrace index)}) @-}
proofGuard :: PageElements scope origin final -> PageElements scope origin final
  -> Natural -> Ordinal -> Maybe (PageElementIndex scope)
proofGuard owner _ page position = pageElementIndex owner page position
""",
    "page indices reject a missing padding step": """
{-@ proofGuard :: pages:Folio origin page
      -> {index:ChainIndex page |
           chainPosition (lastChain pages) (chainObjectAt index) == chainIndexPosition index}
      -> PageElementIndex scope @-}
proofGuard :: Folio origin page -> ChainIndex page -> PageElementIndex scope
proofGuard pages index = PageElementIndex (PageElementIndexData (folioLength pages) pages 0
  (chainIndexPosition index) (chainObjectAt index) (pageElementTraceAt pages 0 (chainObjectAt index)))
""",
    "page indices require the selected chain position": """
{-@ proofGuard :: Folio origin page -> Ordinal -> page -> PageElementIndex scope @-}
proofGuard :: Folio origin page -> Ordinal -> page -> PageElementIndex scope
proofGuard pages position value = PageElementIndex
  (PageElementIndexData (folioLength pages - 1) pages 0 position value (pageElementTraceAt pages 0 value))
""",
    "page indices reject a forged cached transport trace": """
{-@ proofGuard :: index:PageElementIndexData origin current
      -> {positions:[Ordinal] | len positions == indexedPage index + 1
           && Trace.traceStartsWith (indexedPosition index) positions
           && Trace.traceSuffix positions (folioOriginTrace (indexedPrefix index))}
      -> PageElementIndex scope @-}
proofGuard :: PageElementIndexData origin current -> [Ordinal] -> PageElementIndex scope
proofGuard index positions = PageElementIndex (index {indexedTrace = positions})
""",
    "constructed page traces cannot start at a different position": """
{-@ proofGuard :: index:PageElementIndex scope
      -> {positions:[Ordinal] | not (Trace.traceStartsWith (pageElementIndexPosition index) positions)} @-}
proofGuard :: PageElementIndex scope -> [Ordinal]
proofGuard index = Trace.somePageElementTrace (pageElement index)
""",
    "last-page lookup requires the selected chain position": """
{-@ proofGuard :: PageElements scope origin final -> ChainIndex final -> SomePageElement scope @-}
proofGuard :: PageElements scope origin final -> ChainIndex final -> SomePageElement scope
proofGuard = lastPageElement
""",
    "page lookup cannot shift the requested page": """
{-@ proofGuard :: PageElements scope origin final -> page:Natural -> Ordinal
      -> Maybe ({index:PageElementIndex scope | pageElementIndexPage index == page}) @-}
proofGuard :: PageElements scope origin final -> Natural -> Ordinal -> Maybe (PageElementIndex scope)
proofGuard category page position = pageElementIndex category (page + 1) position
""",
    "page traces cannot discard the current occurrence": """
{-@ proofGuard :: pages:Folio origin page -> padding:Natural -> page
      -> {positions:[Ordinal] | len positions == padding + folioLength pages} @-}
proofGuard :: Folio origin page -> Natural -> page -> [Ordinal]
proofGuard pages padding value = Trace.traceTail (pageElementTraceAt pages padding value)
""",
    "page traces cannot discard the folio origin": """
{-@ proofGuard :: pages:Folio origin page -> page
      -> {positions:[Ordinal] | Trace.traceSuffix positions (folioOriginTrace pages)} @-}
proofGuard :: Folio origin page -> page -> [Ordinal]
proofGuard _ _ = []
""",
}


ATLAS_CONSTRUCTION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Atlas/Construction.hs"
ATLAS_CONSTRUCTION_GUARDS = {
    "stable construction retains its complete presentation": """
{-@ proofGuard :: AtlasDataConstruction construction => owner:Atlas a s d o f
      -> {value:Atlas (ConstructedAtlasScope construction a s d) s (construction a s d) o f |
           atlasDescription value /= atlasDataPresentation owner} @-}
proofGuard :: AtlasDataConstruction construction => Atlas a s d o f
  -> Atlas (ConstructedAtlasScope construction a s d) s (construction a s d) o f
proofGuard = constructAtlasData
""",
    "fixed Atlas construction retains its complete presentation": """
{-@ proofGuard :: AtlasConstruction recipe scope cellData origin final
      => recipe:Proxy recipe
      -> {value:Atlas (FixedAtlasScope recipe scope cellData origin final) scope cellData origin final |
           atlasDescription value /= atlasConstructionPresentation recipe} @-}
proofGuard :: AtlasConstruction recipe scope cellData origin final
  => Proxy recipe
  -> Atlas (FixedAtlasScope recipe scope cellData origin final) scope cellData origin final
proofGuard = constructAtlas
""",
    "fixed Atlas construction retains its recipe pagination": """
{-@ proofGuard :: AtlasConstruction recipe scope cellData origin final
      => recipe:Proxy recipe
      -> {value:Atlas (FixedAtlasScope recipe scope cellData origin final) scope cellData origin final |
           atlasPagination value /= atlasPresentationPagination (atlasConstructionPresentation recipe)} @-}
proofGuard :: AtlasConstruction recipe scope cellData origin final
  => Proxy recipe
  -> Atlas (FixedAtlasScope recipe scope cellData origin final) scope cellData origin final
proofGuard = constructAtlas
""",
    "construction instances must satisfy their declared method contracts": """
data ProofGuardConstruction a s (d :: Type -> Type) object

{-@ class ProofGuardClass construction where
      proofGuardMethod :: forall a s d object.
        Maybe (construction a s d object) -> {proof:() | False}
  @-}
class ProofGuardClass (construction :: Type -> Type -> (Type -> Type) -> Type -> Type) where
  proofGuardMethod :: forall a s d object. Maybe (construction a s d object) -> ()

instance ProofGuardClass ProofGuardConstruction where
  proofGuardMethod _ = ()
""",
    "stable construction retains the original pagination": """
{-@ proofGuard :: AtlasDataConstruction construction => owner:Atlas a s d o f
      -> other:{Atlas a s d o f | atlasPagination other /= atlasPagination owner}
      -> {value:Atlas (ConstructedAtlasScope construction a s d) s (construction a s d) o f |
           atlasPagination value == atlasPagination other} @-}
proofGuard :: AtlasDataConstruction construction => Atlas a s d o f -> Atlas a s d o f
  -> Atlas (ConstructedAtlasScope construction a s d) s (construction a s d) o f
proofGuard owner _ = constructAtlasData owner
""",
}

ATLAS_PRESENTATION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Atlas/Atlas.hs"
ATLAS_PRESENTATION_GUARDS = {
    "public Atlas allocation retains its complete presentation": """
-- Check the rank-polymorphic callback from its explicit contracts.
{-@ LIQUID "--fast" @-}
{-@ proofGuard :: presentation:AtlasPresentation scope cellData origin final
      -> {result:AtlasPresentation scope cellData origin final | result /= presentation} @-}
proofGuard :: AtlasPresentation scope cellData origin final
  -> AtlasPresentation scope cellData origin final
proofGuard presentation = withAtlasPresentation presentation (\\value -> atlasDescription value)
""",
    "Atlas presentation construction requires normalized action laws": """
{-@ proofGuard :: pages:Pagination scope origin final
      -> accepts:(forall object. PageElement scope object -> cellData object -> Bool)
      -> action:{AtlasDataAction scope cellData |
           atlasActionDomain action == Elements.pageElementDomain (paginationPageElements pages)
           && atlasActionMembership action == atlasMembership accepts}
      -> AtlasPresentation scope cellData origin final @-}
proofGuard :: Pagination scope origin final
  -> (forall object. PageElement scope object -> cellData object -> Bool)
  -> AtlasDataAction scope cellData -> AtlasPresentation scope cellData origin final
proofGuard pages accepts action = atlasPresentationForPredicate pages accepts action
  (\\_ _ -> ()) (\\_ _ _ _ -> ()) (\\_ _ _ _ -> ()) (\\_ _ _ _ _ _ _ -> ())
""",
    "Atlas presentation allocation cannot change its pagination": """
{-@ proofGuard :: presentation:AtlasPresentation s d o f
      -> other:{Pagination s o f | other /= atlasPresentationPagination presentation}
      -> {result:Pagination s o f | result == other} @-}
proofGuard :: AtlasPresentation s d o f -> Pagination s o f -> Pagination s o f
proofGuard presentation _ = withAtlasPresentation presentation atlasPagination
""",
}

ATLAS_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Atlas/Internal.hs"
ATLAS_GUARDS = {
    "Atlas normalization arrow requires the owning trace": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> source:{PageElement s object | not (Elements.pageElementTraceValid (atlasPageElements owner) source)}
      -> PageElementArrow s object object @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> PageElementArrow s object object
proofGuard = atlasNormalizationArrow
""",
    "Atlas normalized insertion cannot change owners": """
{-@ proofGuard :: owner:Atlas a s d o f -> other:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           Elements.pageElementTraceValid (atlasPageElements owner) (arrowSource arrow)
           && Elements.pageElementTraceValid (atlasPageElements owner) (arrowTarget arrow)
           && Elements.pageElementTraceValid (atlasPageElements other) (arrowSource arrow)
           && Elements.pageElementTraceValid (atlasPageElements other) (arrowTarget arrow)}
      -> {mapAtlasData owner (normalizeAtlasArrow owner arrow) == mapAtlasData other arrow} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o f -> PageElementArrow s source target -> ()
proofGuard owner _ arrow = mapAtlasDataNormalized owner arrow
""",

    "Atlas predicate packaging requires membership-preserving callbacks": """
{-@ proofGuard :: category:PageElements scope origin final
      -> accepts:(forall object. PageElement scope object -> cellData object -> Bool)
      -> dataAt:(forall object. occurrence:{PageElement scope object | Elements.pageElementTraceValid category occurrence}
           -> Dominion ({datum:cellData object | accepts occurrence datum}))
      -> mapData:(forall source target. arrow:{PageElementArrow scope source target |
           Elements.pageElementTraceValid category (arrowSource arrow)
           && Elements.pageElementTraceValid category (arrowTarget arrow)}
           -> DomanialInsertion (cellData source) (cellData target))
      -> AtlasDataAction scope cellData @-}
proofGuard :: PageElements scope origin final
  -> (forall object. PageElement scope object -> cellData object -> Bool)
  -> (forall object. PageElement scope object -> Dominion (cellData object))
  -> (forall source target. PageElementArrow scope source target
        -> DomanialInsertion (cellData source) (cellData target))
  -> AtlasDataAction scope cellData
proofGuard = atlasPredicateDataAction
""",
    "Atlas normalization cannot switch the owning folio": """
{-@ proofGuard :: owner:Atlas a s d o f -> other:Atlas a s d o f
      -> occurrence:{PageElement s object |
           Elements.pageElementTraceValid (atlasPageElements other) occurrence}
      -> {Elements.pageElementTraceValid (atlasPageElements owner) (normalizeAtlasElement owner occurrence)} @-}
proofGuard :: Atlas a s d o f -> Atlas a s d o f -> PageElement s object -> ()
proofGuard owner _ occurrence = normalizeAtlasElementTraceValid owner occurrence
""",
    "Atlas arrow normalization requires both endpoint certificates": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           Elements.pageElementTraceValid (atlasPageElements owner) (arrowSource arrow)}
      -> {Elements.pageElementTraceValid (atlasPageElements owner)
           (arrowTarget (normalizeAtlasArrow owner arrow))} @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> ()
proofGuard owner arrow = normalizeAtlasArrowTraceValid owner arrow
""",
    "Atlas lookup requires its owning folio trace": """
{-@ proofGuard :: owner:Atlas atlasScope scope cellData origin final
      -> {index:PageElementIndex scope | Elements.pageElementIndexOrigin index
           == Elements.originPageElement (atlasPageElements owner)}
      -> SomePageElement scope @-}
proofGuard :: Atlas atlasScope scope cellData origin final
  -> PageElementIndex scope -> SomePageElement scope
proofGuard = atlasPageCell
""",
    "Atlas data transport requires source membership": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target | AtlasValidArrow owner arrow}
      -> d source -> d target @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s source target -> d source -> d target
proofGuard owner arrow datum = applyInsertion (mapAtlasData owner arrow) datum
""",
    "Atlas cannot store data for an unrelated folio": """
{-@ proofGuard :: paginationValue:Pagination scope origin final
      -> stored:{AtlasData scope cellData |
           atlasDataFinalPage stored == atlasFinalPage paginationValue
           && atlasDataTraceLimit stored == atlasTraceLimit paginationValue}
      -> Atlas atlasScope scope cellData origin final @-}
proofGuard :: Pagination scope origin final -> AtlasData scope cellData
  -> Atlas atlasScope scope cellData origin final
proofGuard = Atlas
""",
    "Atlas composition witnesses require matching arrow endpoints": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> second:{PageElementArrow s middle target | AtlasValidArrow owner second}
      -> first:{PageElementArrow s source middle | AtlasValidArrow owner first}
      -> {datum:d source | atlasAcceptsDatum owner (arrowSource first) datum} -> () @-}
proofGuard :: Atlas a s d o f -> PageElementArrow s middle target
  -> PageElementArrow s source middle -> d source -> ()
proofGuard = atlasCompositionWitness
""",
    "Atlas coherence witnesses require the normalization arrow": """
{-@ proofGuard :: owner:Atlas a s d o f -> cell:{PageElement s object | AtlasValidCell owner cell}
      -> arrow:{PageElementArrow s object object | AtlasValidArrow owner arrow}
      -> {datum:d object | atlasAcceptsDatum owner cell datum} -> () @-}
proofGuard :: Atlas a s d o f -> PageElement s object
  -> PageElementArrow s object object -> d object -> ()
proofGuard = atlasCoherenceWitness
""",
    "Atlas disjointness witnesses require distinct cells on one page": """
{-@ proofGuard :: owner:Atlas a s d o f
      -> left:{PageElement s left | AtlasValidCell owner left}
      -> right:{PageElement s right | AtlasValidCell owner right}
      -> leftArrow:{PageElementArrow s left origin | AtlasValidArrow owner leftArrow}
      -> rightArrow:{PageElementArrow s right origin | AtlasValidArrow owner rightArrow}
      -> {datum:d left | atlasAcceptsDatum owner left datum}
      -> {datum:d right | atlasAcceptsDatum owner right datum} -> () @-}
proofGuard :: Atlas a s d o f -> PageElement s left -> PageElement s right
  -> PageElementArrow s left origin -> PageElementArrow s right origin
  -> d left -> d right -> ()
proofGuard = atlasDisjointWitness
""",
    "Atlas lookup requires the index's origin to match": """
{-@ proofGuard :: Atlas atlasScope scope cellData origin final
      -> PageElementIndex scope -> SomePageElement scope @-}
proofGuard :: Atlas atlasScope scope cellData origin final
  -> PageElementIndex scope -> SomePageElement scope
proofGuard = atlasPageCell
""",
}


ATLAS_DATA_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Atlas/LiquidInternal.hs"
ATLAS_DATA_GUARDS = {
    "Atlas action lookup requires its declared domain": """
{-@ proofGuard :: action:AtlasAction scope cellData -> occurrence:PageElement scope object
      -> Dominion ({datum:cellData object | atlasActionAccepts action occurrence datum}) @-}
proofGuard :: AtlasAction scope cellData -> PageElement scope object -> Dominion (cellData object)
proofGuard action occurrence = atlasActionDataAt action occurrence
""",
    "Atlas action transport requires the target domain": """
{-@ proofGuard :: action:AtlasAction scope cellData
      -> arrow:{PageElementArrow scope source target | atlasActionElementValid action (arrowSource arrow)}
      -> DomanialInsertion
           ({datum:cellData source | atlasActionAccepts action (arrowSource arrow) datum})
           ({datum:cellData target | atlasActionAccepts action (arrowTarget arrow) datum}) @-}
proofGuard :: AtlasAction scope cellData -> PageElementArrow scope source target
  -> DomanialInsertion (cellData source) (cellData target)
proofGuard action arrow = atlasActionMap action arrow
""",
    "Atlas action lookup cannot discard cell membership": """
{-@ proofGuard :: action:AtlasAction scope cellData
      -> occurrence:{PageElement scope object | atlasActionElementValid action occurrence}
      -> Dominion (cellData object) @-}
proofGuard :: AtlasAction scope cellData -> PageElement scope object -> Dominion (cellData object)
proofGuard action occurrence = atlasActionDataAt action occurrence
""",
    "Atlas data cannot manufacture laws for an arbitrary action": """
{-@ proofGuard :: finalPage:Natural -> traceLimit:Int
      -> action:{AtlasAction scope cellData |
           pageElementDomainFinalPage (atlasActionDomain action) == finalPage
           && pageElementDomainTraceLimit (atlasActionDomain action) == traceLimit}
      -> AtlasData scope cellData @-}
proofGuard :: Natural -> Int -> AtlasAction scope cellData -> AtlasData scope cellData
proofGuard finalPage traceLimit action = AtlasData finalPage traceLimit action
  (\\_ _ -> ()) (\\_ _ _ -> ()) (\\_ _ _ -> ()) (\\_ _ _ _ _ _ -> ())
""",
}

MEMBERSHIP_DOMINION_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Dominion/Internal.hs"
MEMBERSHIP_DOMINION_GUARDS = {
    "existential Dominion packaging cannot discard membership": """
{-@ proofGuard :: MembershipDominion a -> Dominion a @-}
proofGuard :: MembershipDominion a -> Dominion a
proofGuard = memberDominion
""",
}


MERGE_RESOLUTION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Resolution.hs"
MERGE_RESOLUTION_GUARDS = {
    "merge cell disjointness requires distinct positions": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> cell:{PageElement ms a | pageElementPage cell > 0}
      -> datum:{AtlasMergeDatum c | mergeCellContains left right cell datum}
      -> {not (mergeCellContains left right cell datum)} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ms a -> AtlasMergeDatum c -> ()
proofGuard left right cell datum = mergeCellContainsDisjoint left right cell cell datum
""",
    "merge cell disjointness requires one page": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> first:{PageElement ms a | pageElementPage first > 0}
      -> second:{PageElement ms b | pageElementPosition second /= pageElementPosition first}
      -> datum:{AtlasMergeDatum c | mergeCellContains left right first datum}
      -> {not (mergeCellContains left right second datum)} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ms a -> PageElement ms b -> AtlasMergeDatum c -> ()
proofGuard = mergeCellContainsDisjoint
""",
    "merge cell disjointness requires a positive raw page": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> first:PageElement ms a
      -> second:{PageElement ms b | pageElementPage second == pageElementPage first
           && pageElementPosition second /= pageElementPosition first}
      -> datum:{AtlasMergeDatum c | mergeCellContains left right first datum}
      -> {not (mergeCellContains left right second datum)} @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ms a -> PageElement ms b -> AtlasMergeDatum c -> ()
proofGuard = mergeCellContainsDisjoint
""",
    "native merge resolution requires an accepted cell": """
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> Maybe ()
proofGuard left right page cell = withMergeNativeCell left right page cell (\\_ -> ()) (\\_ -> ())
""",
    "native merge resolution cannot shift the component page": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:Natural -> cell:{AtlasMergePageCell | mergePageContains (atlasFolio left) (atlasFolio right) page cell}
      -> Natural -> Maybe Bool @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergePageCell -> Natural -> Maybe Bool
proofGuard left right page cell rankValue = withMergeNativeCell left right page cell
  (\\source -> Extent.cellContainsRank left (source {pageElementPage = page + 1}) rankValue)
  (\\source -> Extent.cellContainsRank right (source {pageElementPage = page + 1}) rankValue)
""",
    "merge resolution cannot switch the left cell's owner": """
{-@ proofGuard :: Atlas la ls ld lo lf -> Atlas la ls ld lo lf
      -> Atlas ra rs rd ro rf -> PageElement ms object -> Maybe Bool @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas la ls ld lo lf
  -> Atlas ra rs rd ro rf -> PageElement ms object -> Maybe Bool
proofGuard left other right occurrence =
  mergeSourceCell left right occurrence False
    (\\source -> Extent.cellContainsRank other source 0) (\\_ -> False)
""",
}

MERGE_CELL_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Source.hs"
MERGE_CELL_GUARDS = {
    "resolved merge membership requires component transport": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{AtlasMergeSource ls rs | mergeSourceValid left right source}
      -> target:{AtlasMergeSource ls rs | mergeSourceValid left right target}
      -> datum:{AtlasMergeDatum object | mergeSourceContains left right source datum} -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> AtlasMergeSource ls rs -> AtlasMergeSource ls rs -> AtlasMergeDatum object -> ()
proofGuard = mergeSourceContainsPreserved
""",
    "resolved merge membership cannot cross components": """
{-@ proofGuard :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement ls a | Extent.cellHasOrigin left source && Extent.cellTraceValid left source}
      -> target:{PageElement rs b | Extent.cellHasOrigin right target && Extent.cellTraceValid right target}
      -> datum:{AtlasMergeDatum object | mergeSourceContains left right (leftMergeSource left right source) datum} -> () @-}
proofGuard :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ls a -> PageElement rs b -> AtlasMergeDatum object -> ()
proofGuard left right source target datum = mergeSourceContainsPreserved left right
  (leftMergeSource left right source) (rightMergeSource left right target) datum
""",
}

SEQUENCE_RESOLUTION_SOURCE = HASKELL / "src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Resolution.hs"
SEQUENCE_RESOLUTION_GUARDS = {
    "native sequence resolution requires an accepted cell": """
proofGuard :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> Maybe ()
proofGuard members page cell = withSequenceNativeCell members page cell (\\_ _ _ -> ())
""",
    "native sequence resolution cannot shift the component page": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:Natural
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell} -> Maybe Bool @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> Maybe Bool
proofGuard members page cell = withSequenceNativeCell members page cell
  (\\_ owner source -> Extent.cellContainsRank owner (source {pageElementPage = page + 1}) 0)
""",
    "sequence member resolution cannot return an out-of-range index": """
{-@ proofGuard :: members:[AtlasSequenceMember] -> page:Natural
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell}
      -> Maybe ({index:Natural | index >= len members}) @-}
proofGuard :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> Maybe Natural
proofGuard members page cell =
  withSequenceNativeCell members page cell (\\index _ _ -> index)
""",
    "sequence resolution cannot discard the selected cell's trace": """
{-@ proofGuard :: NonEmpty AtlasSequenceMember -> PageElement scope object -> Maybe Bool @-}
proofGuard :: NonEmpty AtlasSequenceMember -> PageElement scope object -> Maybe Bool
proofGuard members occurrence =
  sequenceSourceCell members occurrence False proofGuardCallback

{-@ proofGuardCallback :: Natural -> owner:Atlas a s d o f
      -> source:{PageElement s object | Extent.cellHasOrigin owner source} -> Bool @-}
proofGuardCallback :: Natural -> Atlas a s d o f -> PageElement s object -> Bool
proofGuardCallback _ owner source =
  Extent.cellContainsRank owner (source {pageElementTrace = []}) 0
""",
}


PRIMITIVE_MORPHISM_SOURCE = HASKELL / "src/DatraCore/Atlases/Core/Atlas/Morphism/LiquidInternal.hs"
PRIMITIVE_MORPHISM_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module PrimitiveMorphismPublicGuard where
import Atlas
import Atlas.Morphism (normalizedActionObject)
import qualified PageElements as Elements (pageElementTraceValid)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage)
import PageElements.Structure
  ( PageElement (..), PageElementArrow, SomePageElement (..), arrowSource, arrowTarget
  , pageElementArrow, somePageElementPrecedes, somePageElementTransported )

{-@ observedNaturality :: action:AtlasMorphismAction objectMap sa ta ss ts sd td so sf to tf
      -> sourceArrow:{PageElementArrow ss source target |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) (arrowSource sourceArrow)
           && Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) (arrowTarget sourceArrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource action) (arrowSource sourceArrow) datum}
      -> {applyInsertion
          ((mapAtlasMorphismActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow)))
          (applyInsertion (mapAtlasData (atlasMorphismSource action) sourceArrow) datum)
        == applyInsertion
          (mapAtlasData (atlasMorphismTarget action)
            (pageElementArrow
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((mapAtlasMorphismActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))))
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((mapAtlasMorphismActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow))))))
          (applyInsertion
            ((mapAtlasMorphismActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))) datum)} @-}
observedNaturality :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElementArrow ss source target -> sd source -> ()
observedNaturality = atlasMorphismActionNaturality

{-@ observedRelated :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> target:{SomePageElement ss | somePageElementPrecedes source target
           && somePageElementTransported source target}
      -> {result:Bool | result} @-}
observedRelated :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> SomePageElement ss -> SomePageElement ss -> Bool
observedRelated action source target =
  atlasMorphismActionPreservesArrow action source target `seq`
    (somePageElementPrecedes (mapAtlasMorphismActionElement action source)
       (mapAtlasMorphismActionElement action target)
      && somePageElementTransported (mapAtlasMorphismActionElement action source)
         (mapAtlasMorphismActionElement action target))

{-@ opaque-reflect rebuildAction @-}
{-@ rebuildAction :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {result:AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismSource result == atlasMorphismSource action
           && atlasMorphismTarget result == atlasMorphismTarget action
           && atlasMorphismObjectMapWitness result == atlasMorphismObjectMapWitness action
           && mapAtlasMorphismActionObject result == mapAtlasMorphismActionObject action
           && mapAtlasMorphismActionComponent result == mapAtlasMorphismActionComponent action} @-}
rebuildAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
rebuildAction action = atlasMorphismAction
  (atlasMorphismObjectMapWitness action) (atlasMorphismSource action) (atlasMorphismTarget action)
  (mapAtlasMorphismActionObject action) (mapAtlasMorphismActionComponent action)
  (atlasMorphismActionPreservesArrow action) (atlasMorphismActionNaturality action)

{-@ observedNormalizedAction :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {result:AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismSource result == atlasMorphismSource action
           && atlasMorphismTarget result == atlasMorphismTarget action} @-}
observedNormalizedAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
observedNormalizedAction = normalizeAtlasMorphismAction

{-@ observedNormalizedObject :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject m object) |
           target == normalizeAtlasElement (atlasMorphismTarget action)
             (mapAtlasMorphismActionObject action
               (normalizeAtlasElement (atlasMorphismSource action) source))} @-}
observedNormalizedObject :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
observedNormalizedObject action source =
  normalizedActionObject action source `seq`
    mapAtlasMorphismActionObject (normalizeAtlasMorphismAction action) source

{-@ opaque-reflect observedNormalizedComponent @-}
{-@ observedNormalizedComponent :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {insertion:DomanialInsertion
           ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum})
           ({datum:td (AtlasMappedObject m object) |
                atlasAcceptsDatum (atlasMorphismTarget action)
                  (mapAtlasMorphismActionObject (normalizeAtlasMorphismAction action) source) datum}) |
           insertion == mapAtlasMorphismActionComponent action
             (normalizeAtlasElement (atlasMorphismSource action) source)} @-}
observedNormalizedComponent :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> DomanialInsertion (sd object) (td (AtlasMappedObject m object))
observedNormalizedComponent action source =
  normalizeAtlasMorphismActionRetains action source `seq`
    mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source


{-@ observedAcceptedForward :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {result:td (AtlasMappedObject m object) |
           atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result} @-}
observedAcceptedForward :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> td (AtlasMappedObject m object)
observedAcceptedForward action source datum =
  applyInsertion (mapAtlasMorphismActionComponent action source) datum

{-@ observedAcceptedInverse :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{td (AtlasMappedObject m object) |
           atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) datum}
      -> Maybe ({result:sd object | atlasAcceptsDatum (atlasMorphismSource action) source result}) @-}
observedAcceptedInverse :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> td (AtlasMappedObject m object) -> Maybe (sd object)
observedAcceptedInverse action source datum =
  preimage (mapAtlasMorphismActionComponent action source) datum


{-@ observedNormalizationIdempotent :: owner:Atlas a s d o f
      -> source:PageElement s object
      -> {normalizeAtlasElement owner (normalizeAtlasElement owner source)
           == normalizeAtlasElement owner source} @-}
observedNormalizationIdempotent :: Atlas a s d o f -> PageElement s object -> ()
observedNormalizationIdempotent = atlasCoherenceIdempotent


{-@ observedValidObject :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) source}
      -> {target:PageElement ts (AtlasMappedObject m object) |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismTarget action)) target} @-}
observedValidObject :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
observedValidObject action source = mapAtlasMorphismActionObject action source

{-@ observedValidNormalizedObject :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) source}
      -> {target:PageElement ts (AtlasMappedObject m object) |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismTarget action)) target} @-}
observedValidNormalizedObject :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
observedValidNormalizedObject action source =
  mapAtlasMorphismActionObject (normalizeAtlasMorphismAction action) source


{-@ observedIdentityObject :: owner:Atlas a s d o f -> source:PageElement s object
      -> {target:PageElement s (AtlasMappedObject IdentityAtlasObjectMap object) |
           pageElementPage target == pageElementPage source
           && pageElementPosition target == pageElementPosition source
           && pageElementTrace target == pageElementTrace source
           && pageElementCell target == pageElementCell source} @-}
observedIdentityObject :: Atlas a s d o f -> PageElement s object
  -> PageElement s (AtlasMappedObject IdentityAtlasObjectMap object)
observedIdentityObject = identityAtlasMorphismObject

{-@ reflect observedIdentityElement @-}
observedIdentityElement :: Atlas a s d o f -> SomePageElement s -> SomePageElement s
observedIdentityElement owner =
  mapPrimitiveElement identityAtlasObjectMap owner owner (identityAtlasMorphismObject owner)

{-@ observedIdentityRelated :: owner:Atlas a s d o f -> source:SomePageElement s
      -> target:{SomePageElement s | somePageElementPrecedes source target
           && somePageElementTransported source target}
      -> {result:Bool | result} @-}
observedIdentityRelated :: Atlas a s d o f -> SomePageElement s -> SomePageElement s -> Bool
observedIdentityRelated owner source target =
  identityAtlasMorphismPreservesArrow identityAtlasObjectMap owner source target `seq`
    (somePageElementPrecedes (observedIdentityElement owner source)
       (observedIdentityElement owner target)
      && somePageElementTransported (observedIdentityElement owner source)
         (observedIdentityElement owner target))

"""
PRIMITIVE_MORPHISM_PUBLIC_GUARDS = {
    'primitive identity preserves every occurrence field': r"""
{-@ proofGuard :: owner:Atlas a s d o f -> source:PageElement s object
      -> {target:PageElement s (AtlasMappedObject IdentityAtlasObjectMap object) |
           pageElementPage target /= pageElementPage source
           || pageElementPosition target /= pageElementPosition source
           || pageElementTrace target /= pageElementTrace source
           || pageElementCell target /= pageElementCell source} @-}
proofGuard :: Atlas a s d o f -> PageElement s object
  -> PageElement s (AtlasMappedObject IdentityAtlasObjectMap object)
proofGuard = observedIdentityObject
""",
    'primitive identity preserves normalized page arrows': r"""
{-@ proofGuard :: owner:Atlas a s d o f -> source:SomePageElement s
      -> target:{SomePageElement s | somePageElementPrecedes source target
           && somePageElementTransported source target}
      -> {result:Bool | not result} @-}
proofGuard :: Atlas a s d o f -> SomePageElement s -> SomePageElement s -> Bool
proofGuard = observedIdentityRelated
""",
    'primitive morphism observation retains stored naturality': r"""
{-@ proofGuard :: action:AtlasMorphismAction objectMap sa ta ss ts sd td so sf to tf
      -> sourceArrow:{PageElementArrow ss source target |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) (arrowSource sourceArrow)
           && Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) (arrowTarget sourceArrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource action) (arrowSource sourceArrow) datum}
      -> {applyInsertion
          ((mapAtlasMorphismActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow)))
          (applyInsertion (mapAtlasData (atlasMorphismSource action) sourceArrow) datum)
        /= applyInsertion
          (mapAtlasData (atlasMorphismTarget action)
            (pageElementArrow
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((mapAtlasMorphismActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))))
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((mapAtlasMorphismActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow))))))
          (applyInsertion
            ((mapAtlasMorphismActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))) datum)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElementArrow ss source target -> sd source -> ()
proofGuard = observedNaturality
""",
    'primitive morphism observation retains the normalized page law': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> target:{SomePageElement ss | somePageElementPrecedes source target
           && somePageElementTransported source target}
      -> {result:Bool | result} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> SomePageElement ss -> SomePageElement ss -> Bool
proofGuard action source target = not (observedRelated action source target)
""",
    'primitive morphism assembly retains its source owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {owner:Atlas sa ss sd so sf | owner /= atlasMorphismSource action} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> Atlas sa ss sd so sf
proofGuard action = atlasMorphismSource (rebuildAction action)
""",
    'primitive morphism assembly retains its target owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {owner:Atlas ta ts td to tf | owner /= atlasMorphismTarget action} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> Atlas ta ts td to tf
proofGuard action = atlasMorphismTarget (rebuildAction action)
""",
    'primitive morphism assembly retains its object callback': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject m object) |
           target /= mapAtlasMorphismActionObject action source} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
proofGuard action source = mapAtlasMorphismActionObject (rebuildAction action) source
""",
    'primitive morphism assembly retains its forward component': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {applyInsertion (mapAtlasMorphismActionComponent (rebuildAction action) source) /= applyInsertion (mapAtlasMorphismActionComponent action source)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
proofGuard action source = mapAtlasMorphismActionComponent (rebuildAction action) source `seq` ()
""",
    'primitive morphism assembly retains its entire partial inverse': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {preimage (mapAtlasMorphismActionComponent (rebuildAction action) source) /= preimage (mapAtlasMorphismActionComponent action source)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
proofGuard action source = mapAtlasMorphismActionComponent (rebuildAction action) source `seq` ()
""",
    'primitive morphism normalization retains its source owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {owner:Atlas sa ss sd so sf | owner /= atlasMorphismSource action} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> Atlas sa ss sd so sf
proofGuard action = atlasMorphismSource (observedNormalizedAction action)
""",
    'primitive morphism normalization retains its target owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {owner:Atlas ta ts td to tf | owner /= atlasMorphismTarget action} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> Atlas ta ts td to tf
proofGuard action = atlasMorphismTarget (observedNormalizedAction action)
""",
    'primitive morphism normalization retains its object callback': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject m object) |
           target /= normalizeAtlasElement (atlasMorphismTarget action)
             (mapAtlasMorphismActionObject action
               (normalizeAtlasElement (atlasMorphismSource action) source))} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
proofGuard = observedNormalizedObject
""",
    'primitive morphism normalization retains its forward component': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {applyInsertion (observedNormalizedComponent action source) /= applyInsertion (mapAtlasMorphismActionComponent action (normalizeAtlasElement (atlasMorphismSource action) source))} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
proofGuard action source = observedNormalizedComponent action source `seq` ()
""",
    'primitive morphism normalization retains its entire partial inverse': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {preimage (observedNormalizedComponent action source) /= preimage (mapAtlasMorphismActionComponent action (normalizeAtlasElement (atlasMorphismSource action) source))} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
proofGuard action source = observedNormalizedComponent action source `seq` ()
""",

    'primitive morphism normalization uses idempotent Atlas coherence': r"""
{-@ proofGuard :: owner:Atlas a s d o f -> source:PageElement s object
      -> {normalizeAtlasElement owner (normalizeAtlasElement owner source)
           /= normalizeAtlasElement owner source} @-}
proofGuard :: Atlas a s d o f -> PageElement s object -> ()
proofGuard = observedNormalizationIdempotent
""",

    'primitive morphism validity retains its target owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) source}
      -> {target:PageElement ts (AtlasMappedObject m object) |
           not (Elements.pageElementTraceValid (atlasPageElements (atlasMorphismTarget action)) target)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
proofGuard = observedValidObject
""",
    'primitive morphism validity survives normalization': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) source}
      -> {target:PageElement ts (AtlasMappedObject m object) |
           not (Elements.pageElementTraceValid (atlasPageElements (atlasMorphismTarget action)) target)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
proofGuard = observedValidNormalizedObject
""",

    'primitive morphism validity requires an accepted source': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject m object) |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismTarget action)) target} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
proofGuard = observedValidObject
""",
    'primitive morphism validity rejects an unrelated target owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> otherOwner:Atlas ta ts td to tf
      -> source:{PageElement ss object |
           Elements.pageElementTraceValid (atlasPageElements (atlasMorphismSource action)) source}
      -> {target:PageElement ts (AtlasMappedObject m object) |
           Elements.pageElementTraceValid (atlasPageElements otherOwner) target} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> Atlas ta ts td to tf -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
proofGuard action _ source = observedValidObject action source
""",

    'primitive morphism components reject unaccepted source data': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source} -> datum:sd object
      -> {result:td (AtlasMappedObject m object) |
           atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> td (AtlasMappedObject m object)
proofGuard = observedAcceptedForward
""",
    'primitive morphism components retain target membership': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {result:td (AtlasMappedObject m object) |
           not (atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) result)} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> td (AtlasMappedObject m object)
proofGuard = observedAcceptedForward
""",
    'primitive morphism inverse requires target membership': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source} -> datum:td (AtlasMappedObject m object)
      -> Maybe ({result:sd object | atlasAcceptsDatum (atlasMorphismSource action) source result}) @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> td (AtlasMappedObject m object) -> Maybe (sd object)
proofGuard = observedAcceptedInverse
""",
    'primitive morphism inverse retains source membership': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{td (AtlasMappedObject m object) |
           atlasAcceptsDatum (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) datum}
      -> {result:Bool | result} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> td (AtlasMappedObject m object) -> Bool
proofGuard action source datum = case observedAcceptedInverse action source datum of
  Nothing -> True
  Just result -> not (atlasAcceptsDatum (atlasMorphismSource action) source result)
""",
    'primitive morphism components cannot use an unrelated target owner': r"""
{-@ proofGuard :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> other:Atlas ta ts td to tf -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {result:td (AtlasMappedObject m object) |
           atlasAcceptsDatum other (mapAtlasMorphismActionObject action source) result} @-}
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> Atlas ta ts td to tf -> PageElement ss object -> sd object -> td (AtlasMappedObject m object)
proofGuard action _ = observedAcceptedForward action
""",

}
PRIMITIVE_MORPHISM_PUBLIC_GUARDS.update({
    "primitive morphism components require a valid source occurrence": public_observation_guard(
        PRIMITIVE_MORPHISM_PUBLIC_SOURCE, "observedAcceptedForward",
        "MorphismCellValid (atlasMorphismSource action) source", "True"),
    "primitive morphism inverse requires a valid source occurrence": public_observation_guard(
        PRIMITIVE_MORPHISM_PUBLIC_SOURCE, "observedAcceptedInverse",
        "MorphismCellValid (atlasMorphismSource action) source", "True"),
    "primitive morphism normalization requires a valid component occurrence": public_observation_guard(
        PRIMITIVE_MORPHISM_PUBLIC_SOURCE, "observedNormalizedComponent",
        "MorphismCellValid (atlasMorphismSource action) source", "True"),
})

def primitive_naturality_domain_guard(drop_validity=False):
    """Keep the naturality conclusion; remove exactly one owning-domain premise."""
    source = PRIMITIVE_MORPHISM_PUBLIC_SOURCE
    start = source.index("{-@ observedNaturality ::")
    end = source.index("\n\n{-@ observedRelated", start)
    guard = source[start:end].replace("observedNaturality", "proofGuard")
    guard = guard.replace("proofGuard = atlasMorphismActionNaturality", "proofGuard = observedNaturality")
    if drop_validity:
        guard = re.sub(r"sourceArrow:\{PageElementArrow ss source target \|.*?\}",
                       "sourceArrow:PageElementArrow ss source target", guard, count=1, flags=re.S)
    else:
        guard = guard.replace(
            "datum:{sd source | atlasAcceptsDatum (atlasMorphismSource action) (arrowSource sourceArrow) datum}",
            "datum:sd source")
    return guard

PRIMITIVE_MORPHISM_PUBLIC_GUARDS.update({
    "primitive morphism naturality requires valid owning arrows": primitive_naturality_domain_guard(True),
    "primitive morphism naturality requires accepted source data": primitive_naturality_domain_guard(),
})

PRIMITIVE_MORPHISM_STORAGE_GUARDS = {
    'primitive morphism storage rejects an uncertified replacement component': r"""
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> DomanialInsertion (sd object) (td (AtlasMappedObject m object)))
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
proofGuard action component = action { actionComponent = component }
""",
    'primitive morphism storage rejects an uncertified replacement object map': r"""
proofGuard :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> PageElement ts (AtlasMappedObject m object))
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
proofGuard action mapObject = action { actionObject = mapObject }
""",
}

def primitive_morphism_without_validity_guard():
    """Drop only owning validity; retain every other constructor certificate."""
    source = PRIMITIVE_MORPHISM_SOURCE.read_text()
    match = re.search(r"\{-@\natlasMorphismAction\b.*?@-\}", source, re.S)
    if match is None:
        raise ValueError("Primitive morphism constructor contract is missing")
    annotation = match.group()
    target_contract = (
        "{target:PageElement targetScope (AtlasMappedObject objectMap sourceObject) |\n"
        "            MorphismCellValid sourceAtlas source => MorphismCellValid targetAtlas target}"
    )
    if annotation.count(target_contract) != 1:
        raise ValueError("Primitive object-validity contract changed; update its rejection check")
    annotation = annotation.replace(target_contract,
        "PageElement targetScope (AtlasMappedObject objectMap sourceObject)")
    annotation = annotation.replace("atlasMorphismAction", "proofGuard", 1)
    signature_start = source.index("\natlasMorphismAction\n  ::", match.end())
    signature_end = source.index("\natlasMorphismAction\n  objectMapWitness", signature_start)
    signature = source[signature_start:signature_end].replace("atlasMorphismAction", "proofGuard", 1)
    return annotation + signature + "\nproofGuard = atlasMorphismAction\n"

PRIMITIVE_MORPHISM_STORAGE_GUARDS[
    'primitive morphism validity is required at construction'
] = primitive_morphism_without_validity_guard()


def primitive_morphism_without_component_membership_guard(drop_source=False):
    """Keep both morphism laws; omit one component carrier's membership."""
    source = PRIMITIVE_MORPHISM_SOURCE.read_text()
    match = re.search(r"\{-@\natlasMorphismAction\b.*?@-\}", source, re.S)
    if match is None:
        raise ValueError("Primitive morphism constructor contract is missing")
    annotation = match.group()
    if drop_source:
        before = "({datum:sourceCellData sourceObject | atlasAcceptsDatum sourceAtlas source datum})"
        after = "(sourceCellData sourceObject)"
    else:
        before = ("({datum:targetCellData (AtlasMappedObject objectMap sourceObject) |\n"
                  "                 atlasAcceptsDatum targetAtlas (mapObject source) datum})")
        after = "(targetCellData (AtlasMappedObject objectMap sourceObject))"
    if annotation.count(before) != 1:
        raise ValueError("Primitive component membership changed; update its rejection check")
    annotation = annotation.replace(before, after).replace("atlasMorphismAction", "proofGuard", 1)
    start = source.index("\natlasMorphismAction\n  ::", match.end())
    end = source.index("\natlasMorphismAction\n  objectMapWitness", start)
    signature = source[start:end].replace("atlasMorphismAction", "proofGuard", 1)
    return annotation + signature + "\nproofGuard = atlasMorphismAction\n"

PRIMITIVE_MORPHISM_STORAGE_GUARDS.update({
    "primitive morphism construction requires component target membership":
        primitive_morphism_without_component_membership_guard(),
    "primitive morphism construction requires inverse source membership":
        primitive_morphism_without_component_membership_guard(True),
})


TOTAL_MAP_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module TotalMapPublicGuard where
import Atlas (AtlasObject)
import AtlasMap (AtlasMap, atlasMapRegionValid, atlasMapAcceptsDatum)
import PageElements.Structure (PageElement)
import TotalAtlasMap

{-@ selectedAt :: owner:AtlasMap (AtlasObject a s d)
      -> (forall cell. region:{PageElement s cell | atlasMapRegionValid owner region}
            -> SingletonDominion ({datum:d cell | atlasMapAcceptsDatum owner region datum}))
      -> PageElement s object -> {result:Bool | result} @-}
selectedAt :: AtlasMap (AtlasObject a s d)
  -> (forall cell. PageElement s cell -> SingletonDominion (d cell))
  -> PageElement s object -> Bool
selectedAt owner singleton region =
  if atlasMapRegionValid owner region
    then atlasMapAcceptsDatum owner region (singletonDominionValue (singleton region))
    else True

{-@ selectedAccepted :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object
      -> {result:Bool | result} @-}
selectedAccepted :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object -> Bool
selectedAccepted value = withTotalAtlasMap value selectedAt

{-@ uniqueAt :: owner:AtlasMap (AtlasObject a s d)
      -> (forall cell. region:{PageElement s cell | atlasMapRegionValid owner region}
            -> SingletonDominion ({datum:d cell | atlasMapAcceptsDatum owner region datum}))
      -> PageElement s object -> d object -> () @-}
uniqueAt :: AtlasMap (AtlasObject a s d)
  -> (forall cell. PageElement s cell -> SingletonDominion (d cell))
  -> PageElement s object -> d object -> ()
uniqueAt owner singleton region candidate =
  if atlasMapRegionValid owner region && atlasMapAcceptsDatum owner region candidate
    then singletonDominionUnique (singleton region) candidate else ()

acceptedUnique :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object -> d object -> ()
acceptedUnique value = withTotalAtlasMap value uniqueAt

{-@ exactSingleton :: selected:value
      -> (candidate:value -> {candidate == selected})
      -> {result:SingletonDominion value | singletonDominionValue result == selected} @-}
exactSingleton :: value -> (value -> ()) -> SingletonDominion value
exactSingleton = singletonDominion

{-@ restrictedSingleton :: SingletonDominion {value:Int | value == 7} @-}
restrictedSingleton :: SingletonDominion Int
restrictedSingleton = singletonDominion 7 (\_ -> ())

rebuildTotal :: TotalAtlasMap (AtlasObject a s d) -> TotalAtlasMap (AtlasObject a s d)
rebuildTotal value = withTotalAtlasMap value totalAtlasMap
"""
TOTAL_MAP_PUBLIC_GUARDS = {
    "total map singleton construction rejects a dummy uniqueness proof": r"""
proofGuard :: Int -> SingletonDominion Int
proofGuard selected = singletonDominion selected (\_ -> ())
""",
    "total map singleton construction retains its selected value": r"""
{-@ proofGuard :: selected:value
      -> (candidate:value -> {candidate == selected})
      -> {result:SingletonDominion value | singletonDominionValue result /= selected} @-}
proofGuard :: value -> (value -> ()) -> SingletonDominion value
proofGuard = singletonDominion
""",
    "total map singleton lookup requires an owning final region": r"""
proofGuard :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object -> d object
proofGuard value region = withTotalAtlasMap value $ \_ singleton ->
  singletonDominionValue (singleton region)
""",
    "total map singleton lookup cannot substitute another owner": r"""
proofGuard :: TotalAtlasMap (AtlasObject a s d) -> AtlasMap (AtlasObject a s d)
  -> PageElement s object -> Maybe (d object)
proofGuard value other region = withTotalAtlasMap value $ \_ singleton ->
  if atlasMapRegionValid other region
    then Just (singletonDominionValue (singleton region)) else Nothing
""",
    "total map singleton lookup cannot return rejected data": r"""
{-@ proofGuard :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object
      -> {result:Bool | result} @-}
proofGuard :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object -> Bool
proofGuard value region = withTotalAtlasMap value $ \owner singleton ->
  if atlasMapRegionValid owner region
    then not (atlasMapAcceptsDatum owner region (singletonDominionValue (singleton region)))
    else True
""",
    "total map singleton uniqueness requires an accepted candidate": r"""
proofGuard :: TotalAtlasMap (AtlasObject a s d) -> PageElement s object -> d object -> ()
proofGuard value region candidate = withTotalAtlasMap value $ \owner singleton ->
  if atlasMapRegionValid owner region
    then singletonDominionUnique (singleton region) candidate else ()
""",
    "total map construction requires accepted singleton witnesses": r"""
proofGuard :: AtlasMap (AtlasObject a s d)
  -> (forall object. PageElement s object -> SingletonDominion (d object))
  -> TotalAtlasMap (AtlasObject a s d)
proofGuard = totalAtlasMap
""",
}


RANKED_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module RankedDataPublicGuard where
import RankedDominionAtlas.Data
import Dominion (Dominion, dominionCoherence, unrank)
import Numeric.Natural (Natural)

{-@ observedRegionRoundTrip :: owner:Dominion value -> selected:Natural
      -> datum:{RankedDominionCellData value object | regionAccepts owner selected datum}
      -> {regionUnrank owner selected (regionRank datum) == Just datum} @-}
observedRegionRoundTrip :: Dominion value -> Natural -> RankedDominionCellData value object -> ()
observedRegionRoundTrip owner selected datum =
  dominionCoherence (regionDominion owner selected) datum

{-@ observedExtentRoundTrip :: owner:Dominion value
      -> datum:{RankedDominionCellData value object | extentAccepts datum}
      -> {extentUnrank owner (extentRank owner datum) == Just datum} @-}
observedExtentRoundTrip :: Dominion value -> RankedDominionCellData value object -> ()
observedExtentRoundTrip owner datum = dominionCoherence (extentDominion owner) datum

{-@ regionDecoder :: owner:Dominion value -> selected:Natural -> index:Natural
      -> {result:Maybe (RankedDominionCellData value object) | result == regionUnrank owner selected index} @-}
regionDecoder :: Dominion value -> Natural -> Natural -> Maybe (RankedDominionCellData value object)
regionDecoder owner selected index = unrank (regionDominion owner selected) index

{-@ extentDecoder :: owner:Dominion value -> index:Natural
      -> {result:Maybe (RankedDominionCellData value object) | result == extentUnrank owner index} @-}
extentDecoder :: Dominion value -> Natural -> Maybe (RankedDominionCellData value object)
extentDecoder owner index = unrank (extentDominion owner) index

{-@ decodedAccepted :: owner:Dominion value -> selected:Natural -> Natural -> {result:Bool | result} @-}
decodedAccepted :: Dominion value -> Natural -> Natural -> Bool
decodedAccepted owner selected index =
  case unrank (regionDominion owner selected) index of
    Nothing -> True
    Just datum -> regionAccepts owner selected datum
"""
RANKED_DATA_PUBLIC_GUARDS = {
    "ranked region Dominion rejects extent-tagged data": r"""
proofGuard :: Dominion value -> Natural -> value -> ()
proofGuard owner selected value =
  observedRegionRoundTrip owner selected (RankedDominionExtentDatum value)
""",
    "ranked region Dominion requires the selected rank": r"""
proofGuard :: Dominion value -> Natural -> value -> ()
proofGuard owner selected value =
  observedRegionRoundTrip owner selected (RankedDominionRegionDatum value)
""",
    "ranked extent Dominion rejects region-tagged data": r"""
proofGuard :: Dominion value -> value -> ()
proofGuard owner value = observedExtentRoundTrip owner (RankedDominionRegionDatum value)
""",
    "ranked region decoding cannot return rejected data": r"""
{-@ proofGuard :: owner:Dominion value -> selected:Natural -> Natural -> {result:Bool | result} @-}
proofGuard :: Dominion value -> Natural -> Natural -> Bool
proofGuard owner selected index =
  case unrank (regionDominion owner selected) index of
    Nothing -> True
    Just datum -> not (regionAccepts owner selected datum)
""",
    "ranked region Dominion preserves its exact decoder": r"""
{-@ proofGuard :: owner:Dominion value -> selected:Natural -> index:Natural
      -> {result:Maybe (RankedDominionCellData value object) | result /= regionUnrank owner selected index} @-}
proofGuard :: Dominion value -> Natural -> Natural -> Maybe (RankedDominionCellData value object)
proofGuard owner selected index = regionDecoder owner selected index
""",
    "ranked extent Dominion preserves its raw off-image decoder": r"""
{-@ proofGuard :: owner:Dominion value -> index:Natural
      -> {result:Maybe (RankedDominionCellData value object) | result /= extentUnrank owner index} @-}
proofGuard :: Dominion value -> Natural -> Maybe (RankedDominionCellData value object)
proofGuard owner index = extentDecoder owner index
""",
}


CHAINED_DATA_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedDataPublicGuard where
import Chain (Chain)
import ChainedDominionAtlas.Data
import Dominion (Dominion, dominionCoherence, unrank)
import Numeric.Natural (Natural)

{-@ observedRegionRoundTrip :: owner:Chain value -> selected:value
      -> datum:{ChainedDominionCellData value object | regionAccepts owner selected datum} -> () @-}
observedRegionRoundTrip :: Chain value -> value -> ChainedDominionCellData value object -> ()
observedRegionRoundTrip owner selected datum =
  dominionCoherence (regionDominion owner selected) datum

{-@ observedExtentRoundTrip :: owner:Dominion value
      -> datum:{ChainedDominionCellData value object | extentAccepts datum} -> () @-}
observedExtentRoundTrip :: Dominion value -> ChainedDominionCellData value object -> ()
observedExtentRoundTrip owner datum = dominionCoherence (extentDominion owner) datum

{-@ regionDecoder :: owner:Chain value -> selected:value -> index:Natural
      -> {result:Maybe (ChainedDominionCellData value object) | result == regionUnrank owner selected index} @-}
regionDecoder :: Chain value -> value -> Natural -> Maybe (ChainedDominionCellData value object)
regionDecoder owner selected index = unrank (regionDominion owner selected) index

{-@ extentDecoder :: owner:Dominion value -> index:Natural
      -> {result:Maybe (ChainedDominionCellData value object) | result == extentUnrank owner index} @-}
extentDecoder :: Dominion value -> Natural -> Maybe (ChainedDominionCellData value object)
extentDecoder owner index = unrank (extentDominion owner) index

{-@ decodedAccepted :: owner:Chain value -> selected:value -> Natural -> {result:Bool | result} @-}
decodedAccepted :: Chain value -> value -> Natural -> Bool
decodedAccepted owner selected index =
  case unrank (regionDominion owner selected) index of
    Nothing -> True
    Just datum -> regionAccepts owner selected datum

{-@ inverseAccepted :: owner:Chain value -> selected:value
      -> ChainedDominionCellData value target -> {result:Bool | result} @-}
inverseAccepted :: Chain value -> value -> ChainedDominionCellData value target -> Bool
inverseAccepted owner selected target =
  case extentToRegion owner selected target of
    Nothing -> True
    Just source -> regionAccepts owner selected source
"""
CHAINED_DATA_PUBLIC_GUARDS = {
    "chained region Dominion rejects extent-tagged data": r"""
proofGuard :: Chain value -> value -> ()
proofGuard owner selected =
  observedRegionRoundTrip owner selected (ChainedDominionExtentDatum selected)
""",
    "chained region Dominion requires the selected chain value": r"""
proofGuard :: Chain value -> value -> value -> ()
proofGuard owner selected other =
  observedRegionRoundTrip owner selected (ChainedDominionRegionDatum other)
""",
    "chained extent Dominion rejects region-tagged data": r"""
proofGuard :: Dominion value -> value -> ()
proofGuard owner value =
  observedExtentRoundTrip owner (ChainedDominionRegionDatum value)
""",
    "chained region inverse cannot return rejected data": r"""
{-@ proofGuard :: owner:Chain value -> selected:value
      -> ChainedDominionCellData value target -> {result:Bool | result} @-}
proofGuard :: Chain value -> value -> ChainedDominionCellData value target -> Bool
proofGuard owner selected target =
  case extentToRegion owner selected target of
    Nothing -> True
    Just source -> not (regionAccepts owner selected source)
""",
}


RANKED_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module RankedActionPublicGuard where
import Dominion (Dominion)
import Numeric.Natural (Natural)
import RankedDominionAtlas.Data (RankedDominionCellData)
import RankedDominionAtlas.Action
import DomanialInsertion (applyInsertion, preimage)
import PageElements.Structure (PageElement, normalizePageElementAt)

{-@ observedCellForward :: owner:Dominion value -> source:RankedDominionCell
      -> target:{RankedDominionCell | cellPrecedes source target}
      -> datum:{RankedDominionCellData value s | cellAccepts owner source datum}
      -> {result:RankedDominionCellData value t |
           cellAccepts owner target result && result == cellMap owner source target datum} @-}
observedCellForward :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCellData value source -> RankedDominionCellData value target
observedCellForward owner source target datum =
  applyInsertion (cellInsertion owner source target) datum

{-@ observedCellInverse :: owner:Dominion value -> source:RankedDominionCell
      -> target:{RankedDominionCell | cellPrecedes source target}
      -> datum:{RankedDominionCellData value t | cellAccepts owner target datum}
      -> {result:Maybe ({candidate:RankedDominionCellData value s | cellAccepts owner source candidate}) |
           result == cellPreimage owner source target datum} @-}
observedCellInverse :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCellData value target -> Maybe (RankedDominionCellData value source)
observedCellInverse owner source target datum =
  preimage (cellInsertion owner source target) datum

{-@ observedRawIdentity :: owner:Dominion value -> cell:RankedDominionCell
      -> datum:RankedDominionCellData value object
      -> {cellMap owner cell cell datum == datum && cellPreimage owner cell cell datum == Just datum} @-}
observedRawIdentity :: Dominion value -> RankedDominionCell -> RankedDominionCellData value object -> ()
observedRawIdentity = cellIdentity

{-@ observedRawComposition :: owner:Dominion value -> source:RankedDominionCell
      -> middle:{RankedDominionCell | cellPrecedes source middle}
      -> target:{RankedDominionCell | cellPrecedes middle target}
      -> datum:RankedDominionCellData value object
      -> {cellMap owner middle target (cellMap owner source middle datum) == cellMap owner source target datum} @-}
observedRawComposition :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCell -> RankedDominionCellData value object -> ()
observedRawComposition = cellComposition

{-@ observedRawInverseComposition :: owner:Dominion value -> source:RankedDominionCell
      -> middle:{RankedDominionCell | cellPrecedes source middle}
      -> target:{RankedDominionCell | cellPrecedes middle target}
      -> datum:RankedDominionCellData value object
      -> {composedCellPreimage owner source middle target datum == cellPreimage owner source target datum} @-}
observedRawInverseComposition :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCell -> RankedDominionCellData value object -> ()
observedRawInverseComposition = cellInverseComposition
"""
RANKED_ACTION_PUBLIC_GUARDS = {
    "ranked action cannot map the extent into a region": r"""
{-@ proofGuard :: owner:Dominion value -> selected:Natural
      -> datum:{RankedDominionCellData value s | cellAccepts owner ExtentCell datum}
      -> RankedDominionCellData value t @-}
proofGuard :: Dominion value -> Natural -> RankedDominionCellData value source -> RankedDominionCellData value target
proofGuard owner selected = observedCellForward owner ExtentCell (RegionCell selected)
""",
    "ranked action cannot connect unrelated regions": r"""
{-@ proofGuard :: owner:Dominion value -> first:Natural -> second:Natural
      -> datum:{RankedDominionCellData value s | cellAccepts owner (RegionCell first) datum}
      -> RankedDominionCellData value t @-}
proofGuard :: Dominion value -> Natural -> Natural -> RankedDominionCellData value source -> RankedDominionCellData value target
proofGuard owner first second = observedCellForward owner (RegionCell first) (RegionCell second)
""",
    "ranked action requires an accepted source datum": r"""
{-@ proofGuard :: owner:Dominion value -> source:RankedDominionCell
      -> target:{RankedDominionCell | cellPrecedes source target}
      -> RankedDominionCellData value s -> RankedDominionCellData value t @-}
proofGuard :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCellData value source -> RankedDominionCellData value target
proofGuard = observedCellForward
""",
    "ranked action inverse cannot return rejected source data": r"""
{-@ proofGuard :: owner:Dominion value -> source:RankedDominionCell
      -> target:{RankedDominionCell | cellPrecedes source target}
      -> datum:{RankedDominionCellData value t | cellAccepts owner target datum}
      -> {result:Bool | result} @-}
proofGuard :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCellData value target -> Bool
proofGuard owner source target datum =
  case observedCellInverse owner source target datum of
    Nothing -> True
    Just result -> not (cellAccepts owner source result)
""",
    "ranked action identity retains the exact datum": r"""
{-@ proofGuard :: owner:Dominion value -> cell:RankedDominionCell
      -> datum:RankedDominionCellData value object
      -> {cellMap owner cell cell datum /= datum} @-}
proofGuard :: Dominion value -> RankedDominionCell -> RankedDominionCellData value object -> ()
proofGuard = cellIdentity
""",
    "ranked action composition retains the exact forward map": r"""
{-@ proofGuard :: owner:Dominion value -> source:RankedDominionCell
      -> middle:{RankedDominionCell | cellPrecedes source middle}
      -> target:{RankedDominionCell | cellPrecedes middle target}
      -> datum:RankedDominionCellData value object
      -> {cellMap owner middle target (cellMap owner source middle datum) /= cellMap owner source target datum} @-}
proofGuard :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCell -> RankedDominionCellData value object -> ()
proofGuard = cellComposition
""",
    "ranked action composition retains failed and successful inverses": r"""
{-@ proofGuard :: owner:Dominion value -> source:RankedDominionCell
      -> middle:{RankedDominionCell | cellPrecedes source middle}
      -> target:{RankedDominionCell | cellPrecedes middle target}
      -> datum:RankedDominionCellData value object
      -> {composedCellPreimage owner source middle target datum /= cellPreimage owner source target datum} @-}
proofGuard :: Dominion value -> RankedDominionCell -> RankedDominionCell
  -> RankedDominionCell -> RankedDominionCellData value object -> ()
proofGuard = cellInverseComposition
""",
    "ranked action normalization retains the selected cell": r"""
{-@ proofGuard :: occurrence:PageElement scope object
      -> {cellAt (normalizePageElementAt 1 2 occurrence) /= cellAt occurrence} @-}
proofGuard :: PageElement scope object -> ()
proofGuard = cellNormalization
""",
}


CHAINED_ACTION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedActionPublicGuard where
import Chain (Chain, chainPosition)
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import ChainedDominionAtlas.Action
import DomanialInsertion (applyInsertion, preimage)
import PageElements.Structure (PageElement, normalizePageElementAt)

{-@ observedCellForward :: owner:Chain value -> source:ChainedDominionCell value
      -> target:{ChainedDominionCell value | cellPrecedes owner source target}
      -> datum:{ChainedDominionCellData value s | cellAccepts owner source datum}
      -> {result:ChainedDominionCellData value t |
           cellAccepts owner target result && result == cellMap owner source target datum} @-}
observedCellForward :: Chain value -> ChainedDominionCell value -> ChainedDominionCell value
  -> ChainedDominionCellData value source -> ChainedDominionCellData value target
observedCellForward owner source target datum =
  applyInsertion (cellInsertion owner source target) datum

{-@ observedCellInverse :: owner:Chain value -> source:ChainedDominionCell value
      -> target:{ChainedDominionCell value | cellPrecedes owner source target}
      -> datum:{ChainedDominionCellData value t | cellAccepts owner target datum}
      -> {result:Maybe ({candidate:ChainedDominionCellData value s | cellAccepts owner source candidate}) |
           result == cellPreimage owner source target datum} @-}
observedCellInverse :: Chain value -> ChainedDominionCell value -> ChainedDominionCell value
  -> ChainedDominionCellData value target -> Maybe (ChainedDominionCellData value source)
observedCellInverse owner source target datum =
  preimage (cellInsertion owner source target) datum
"""
CHAINED_ACTION_PUBLIC_GUARDS = {
    "chained action cannot map the extent into a region": r"""
{-@ proofGuard :: owner:Chain value -> selected:value
      -> datum:{ChainedDominionCellData value s | cellAccepts owner ExtentCell datum}
      -> ChainedDominionCellData value t @-}
proofGuard :: Chain value -> value -> ChainedDominionCellData value source -> ChainedDominionCellData value target
proofGuard owner selected = observedCellForward owner ExtentCell (RegionCell selected)
""",
    "chained action cannot connect unrelated regions": r"""
{-@ proofGuard :: owner:Chain value -> first:value -> second:value
      -> datum:{ChainedDominionCellData value s | cellAccepts owner (RegionCell first) datum}
      -> ChainedDominionCellData value t @-}
proofGuard :: Chain value -> value -> value -> ChainedDominionCellData value source -> ChainedDominionCellData value target
proofGuard owner first second = observedCellForward owner (RegionCell first) (RegionCell second)
""",
    "chained action requires an accepted source datum": r"""
{-@ proofGuard :: owner:Chain value -> source:ChainedDominionCell value
      -> target:{ChainedDominionCell value | cellPrecedes owner source target}
      -> ChainedDominionCellData value s -> ChainedDominionCellData value t @-}
proofGuard :: Chain value -> ChainedDominionCell value -> ChainedDominionCell value
  -> ChainedDominionCellData value source -> ChainedDominionCellData value target
proofGuard = observedCellForward
""",
    "chained action inverse cannot return rejected source data": r"""
{-@ proofGuard :: owner:Chain value -> source:ChainedDominionCell value
      -> target:{ChainedDominionCell value | cellPrecedes owner source target}
      -> datum:{ChainedDominionCellData value t | cellAccepts owner target datum}
      -> {result:Bool | result} @-}
proofGuard :: Chain value -> ChainedDominionCell value -> ChainedDominionCell value
  -> ChainedDominionCellData value target -> Bool
proofGuard owner source target datum =
  case observedCellInverse owner source target datum of
    Nothing -> True
    Just result -> not (cellAccepts owner source result)
""",
    "chained action identity retains the exact datum": r"""
{-@ proofGuard :: owner:Chain value -> cell:ChainedDominionCell value
      -> datum:{ChainedDominionCellData value object | cellAccepts owner cell datum}
      -> {cellMap owner cell cell datum /= datum} @-}
proofGuard :: Chain value -> ChainedDominionCell value -> ChainedDominionCellData value object -> ()
proofGuard = cellIdentity
""",
    "chained action composition retains the exact forward map": r"""
{-@ proofGuard :: owner:Chain value -> source:ChainedDominionCell value
      -> middle:{ChainedDominionCell value | cellPrecedes owner source middle}
      -> target:{ChainedDominionCell value | cellPrecedes owner middle target}
      -> datum:{ChainedDominionCellData value object | cellAccepts owner source datum}
      -> {cellMap owner middle target (cellMap owner source middle datum) /= cellMap owner source target datum} @-}
proofGuard :: Chain value -> ChainedDominionCell value -> ChainedDominionCell value
  -> ChainedDominionCell value -> ChainedDominionCellData value object -> ()
proofGuard = cellComposition
""",
    "chained action composition retains failed and successful inverses": r"""
{-@ proofGuard :: owner:Chain value -> source:ChainedDominionCell value
      -> middle:{ChainedDominionCell value | cellPrecedes owner source middle}
      -> target:{ChainedDominionCell value | cellPrecedes owner middle target}
      -> datum:{ChainedDominionCellData value object | cellAccepts owner target datum}
      -> {composedCellPreimage owner source middle target datum /= cellPreimage owner source target datum} @-}
proofGuard :: Chain value -> ChainedDominionCell value -> ChainedDominionCell value
  -> ChainedDominionCell value -> ChainedDominionCellData value object -> ()
proofGuard = cellInverseComposition
""",
    "chained action normalization retains the selected cell": r"""
{-@ proofGuard :: first:value -> owner:Chain value -> occurrence:PageElement scope object
      -> {chainedDominionCell first owner (normalizePageElementAt 1 2 occurrence)
           /= chainedDominionCell first owner occurrence} @-}
proofGuard :: value -> Chain value -> PageElement scope object -> ()
proofGuard = cellNormalization
""",
}

RANKED_PRESENTATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module RankedPresentationPublicGuard where
import Chain (spine, spinePosition, chainPosition)
import Dominion (Dominion)
import Numeric.Natural (Natural)
import DatraOrdinal (finiteOrdinal)
import RankedDominionAtlas.Action (cellAt, spineRank, cellPrecedes, cellMap, cellPreimage)
import RankedDominionAtlas.Data (RankedDominionCellData)
import RankedDominionAtlas.Presentation
import DomanialInsertion (applyInsertion, preimage)
import Atlas (AtlasPresentation, atlasPresentationPagination, atlasPresentationAction, atlasActionDataAt)
import RankedDominionAtlas.Pagination (RankedDominionPaginationScope, rankedDominionPagination)
import Data.Proxy (Proxy)
import Pagination (Pagination, paginationPageElements)

{-@ opaque-reflect spine @-}
import Folio (folioLength, lastChain)
import PageElements (PageElements, pageElementsFolio, pageElementTraceValid)
import PageElements.Structure (PageElement, PageElementArrow, pageElementPage, pageElementPosition, arrowSource, arrowTarget)

{-@ observedPageForward :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2}
      -> owner:Dominion value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> datum:{RankedDominionCellData value source |
           rankedDominionAccepts owner (arrowSource arrow) datum}
      -> {result:RankedDominionCellData value target |
           rankedDominionAccepts owner (arrowTarget arrow) result
           && result == cellMap owner (cellAt (arrowSource arrow))
                (cellAt (arrowTarget arrow)) datum} @-}
observedPageForward :: PageElements scope origin final -> Dominion value
  -> PageElementArrow scope source target -> RankedDominionCellData value source
  -> RankedDominionCellData value target
observedPageForward category owner arrow datum =
  applyInsertion (rankedDominionDataMap category owner arrow) datum

{-@ observedPageInverse :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2}
      -> owner:Dominion value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> datum:{RankedDominionCellData value target |
           rankedDominionAccepts owner (arrowTarget arrow) datum}
      -> {result:Maybe ({candidate:RankedDominionCellData value source |
           rankedDominionAccepts owner (arrowSource arrow) candidate}) |
           result == cellPreimage owner (cellAt (arrowSource arrow))
                (cellAt (arrowTarget arrow)) datum} @-}
observedPageInverse :: PageElements scope origin final -> Dominion value
  -> PageElementArrow scope source target -> RankedDominionCellData value target
  -> Maybe (RankedDominionCellData value source)
observedPageInverse category owner arrow datum =
  preimage (rankedDominionDataMap category owner arrow) datum

{-@ observedPresentation :: pages:{Pagination scope origin Natural |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2
           && lastChain (pageElementsFolio (paginationPageElements pages)) == spine}
      -> owner:Dominion value
      -> {result:AtlasPresentation scope (RankedDominionCellData value) origin Natural |
           atlasPresentationPagination result == pages
           && atlasPresentationAction result == rankedDominionAction (paginationPageElements pages) owner
           && atlasActionDataAt (atlasPresentationAction result) == rankedDominionAt owner} @-}
observedPresentation :: Pagination scope origin Natural -> Dominion value
  -> AtlasPresentation scope (RankedDominionCellData value) origin Natural
observedPresentation = rankedDominionPresentation

{-@ observedPagination :: Proxy value
      -> {pages:Pagination (RankedDominionPaginationScope value) () Natural |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2
           && lastChain (pageElementsFolio (paginationPageElements pages)) == spine} @-}
observedPagination :: Proxy value -> Pagination (RankedDominionPaginationScope value) () Natural
observedPagination = rankedDominionPagination

{-@ observedSpinePosition :: value:Natural -> {chainPosition spine value == finiteOrdinal value} @-}
observedSpinePosition :: Natural -> ()
observedSpinePosition = spinePosition
"""
RANKED_PRESENTATION_PUBLIC_GUARDS = {
    "ranked presentation requires a two-page owning folio": r"""
{-@ proofGuard :: category:PageElements scope origin final
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> {cellPrecedes (cellAt (arrowSource arrow))
           (cellAt (arrowTarget arrow))} @-}
proofGuard :: PageElements scope origin final
  -> PageElementArrow scope source target -> ()
proofGuard = rankedArrowCompatible
""",
    "ranked presentation requires source owning validity": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2}
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowTarget arrow)}
      -> {cellPrecedes (cellAt (arrowSource arrow))
           (cellAt (arrowTarget arrow))} @-}
proofGuard :: PageElements scope origin final
  -> PageElementArrow scope source target -> ()
proofGuard = rankedArrowCompatible
""",
    "ranked presentation requires target owning validity": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2}
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)}
      -> {cellPrecedes (cellAt (arrowSource arrow))
           (cellAt (arrowTarget arrow))} @-}
proofGuard :: PageElements scope origin final
  -> PageElementArrow scope source target -> ()
proofGuard = rankedArrowCompatible
""",
    "ranked presentation forward requires accepted source data": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2} -> owner:Dominion value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> RankedDominionCellData value source -> RankedDominionCellData value target @-}
proofGuard :: PageElements scope origin final -> Dominion value
  -> PageElementArrow scope source target -> RankedDominionCellData value source
  -> RankedDominionCellData value target
proofGuard = observedPageForward
""",
    "ranked presentation inverse requires accepted target data": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2} -> owner:Dominion value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> RankedDominionCellData value target -> Maybe (RankedDominionCellData value source) @-}
proofGuard :: PageElements scope origin final -> Dominion value
  -> PageElementArrow scope source target -> RankedDominionCellData value target
  -> Maybe (RankedDominionCellData value source)
proofGuard = observedPageInverse
""",
    "ranked presentation region selection requires the natural spine": r"""
{-@ proofGuard :: category:{PageElements scope origin Natural | folioLength (pageElementsFolio category) == 2}
      -> occurrence:{PageElement scope object | pageElementTraceValid category occurrence && pageElementPage occurrence > 0}
      -> {finiteOrdinal (spineRank (pageElementPosition occurrence)) == pageElementPosition occurrence} @-}
proofGuard :: PageElements scope origin Natural -> PageElement scope object -> ()
proofGuard = rankedRegionPosition
""",
    "ranked presentation region selection requires owning validity": r"""
{-@ proofGuard :: category:{PageElements scope origin Natural | folioLength (pageElementsFolio category) == 2 && lastChain (pageElementsFolio category) == spine}
      -> occurrence:{PageElement scope object | pageElementPage occurrence > 0}
      -> {finiteOrdinal (spineRank (pageElementPosition occurrence)) == pageElementPosition occurrence} @-}
proofGuard :: PageElements scope origin Natural -> PageElement scope object -> ()
proofGuard = rankedRegionPosition
""",
    "ranked presentation assembly requires two pages": r"""
{-@ proofGuard :: pages:{Pagination scope origin Natural | lastChain (pageElementsFolio (paginationPageElements pages)) == spine}
      -> Dominion value -> AtlasPresentation scope (RankedDominionCellData value) origin Natural @-}
proofGuard :: Pagination scope origin Natural -> Dominion value
  -> AtlasPresentation scope (RankedDominionCellData value) origin Natural
proofGuard = observedPresentation
""",
    "ranked presentation assembly requires the natural spine": r"""
{-@ proofGuard :: pages:{Pagination scope origin Natural | folioLength (pageElementsFolio (paginationPageElements pages)) == 2}
      -> Dominion value -> AtlasPresentation scope (RankedDominionCellData value) origin Natural @-}
proofGuard :: Pagination scope origin Natural -> Dominion value
  -> AtlasPresentation scope (RankedDominionCellData value) origin Natural
proofGuard = observedPresentation
""",
    "ranked presentation retains its exact action": r"""
{-@ proofGuard :: pages:{Pagination scope origin Natural |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2
           && lastChain (pageElementsFolio (paginationPageElements pages)) == spine}
      -> owner:Dominion value
      -> {result:AtlasPresentation scope (RankedDominionCellData value) origin Natural |
           atlasPresentationAction result /= rankedDominionAction (paginationPageElements pages) owner} @-}
proofGuard :: Pagination scope origin Natural -> Dominion value
  -> AtlasPresentation scope (RankedDominionCellData value) origin Natural
proofGuard = observedPresentation
""",
    "ranked presentation fixed pagination retains the natural spine": r"""
{-@ proofGuard :: Proxy value
      -> {pages:Pagination (RankedDominionPaginationScope value) () Natural |
           lastChain (pageElementsFolio (paginationPageElements pages)) /= spine} @-}
proofGuard :: Proxy value -> Pagination (RankedDominionPaginationScope value) () Natural
proofGuard = observedPagination
""",
    "ranked presentation spine positions are finite ordinals": r"""
{-@ proofGuard :: value:Natural -> {chainPosition spine value /= finiteOrdinal value} @-}
proofGuard :: Natural -> ()
proofGuard = observedSpinePosition
""",
}


CHAINED_PRESENTATION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedPresentationPublicGuard where
import Chain (Chain, chainPosition)
import ChainedDominionAtlas.Action (chainedDominionCell, chainValueAt, cellPrecedes, cellMap, cellPreimage)
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import ChainedDominionAtlas.Presentation
import DomanialInsertion (applyInsertion, preimage)
import Folio (folioLength, lastChain)
import PageElements (PageElements, pageElementsFolio, pageElementTraceValid)
import PageElements.Structure (PageElement, PageElementArrow, pageElementPage, pageElementPosition, arrowSource, arrowTarget)

{-@ observedPageForward :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2}
      -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> datum:{ChainedDominionCellData value source |
           chainedDominionAccepts first owner (arrowSource arrow) datum}
      -> {result:ChainedDominionCellData value target |
           chainedDominionAccepts first owner (arrowTarget arrow) result
           && result == cellMap owner (chainedDominionCell first owner (arrowSource arrow))
                (chainedDominionCell first owner (arrowTarget arrow)) datum} @-}
observedPageForward :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ChainedDominionCellData value source
  -> ChainedDominionCellData value target
observedPageForward category first owner arrow datum =
  applyInsertion (chainedDominionDataMap category first owner arrow) datum

{-@ observedPageInverse :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2}
      -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> datum:{ChainedDominionCellData value target |
           chainedDominionAccepts first owner (arrowTarget arrow) datum}
      -> {result:Maybe ({candidate:ChainedDominionCellData value source |
           chainedDominionAccepts first owner (arrowSource arrow) candidate}) |
           result == cellPreimage owner (chainedDominionCell first owner (arrowSource arrow))
                (chainedDominionCell first owner (arrowTarget arrow)) datum} @-}
observedPageInverse :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ChainedDominionCellData value target
  -> Maybe (ChainedDominionCellData value source)
observedPageInverse category first owner arrow datum =
  preimage (chainedDominionDataMap category first owner arrow) datum
"""
CHAINED_PRESENTATION_PUBLIC_GUARDS = {
    "chained region selection requires the owning final chain": r"""
{-@ proofGuard :: category:{PageElements scope origin value |
           folioLength (pageElementsFolio category) == 2} -> first:value -> owner:Chain value
      -> occurrence:{PageElement scope object | pageElementTraceValid category occurrence
           && pageElementPage occurrence > 0}
      -> {chainPosition owner (chainValueAt first owner occurrence) == pageElementPosition occurrence} @-}
proofGuard :: PageElements scope origin value -> value -> Chain value -> PageElement scope object -> ()
proofGuard = chainedRegionPosition
""",
    "chained region selection requires owning validity": r"""
{-@ proofGuard :: category:{PageElements scope origin value |
           folioLength (pageElementsFolio category) == 2} -> first:value
      -> owner:{Chain value | owner == lastChain (pageElementsFolio category)}
      -> occurrence:{PageElement scope object | pageElementPage occurrence > 0}
      -> {chainPosition owner (chainValueAt first owner occurrence) == pageElementPosition occurrence} @-}
proofGuard :: PageElements scope origin value -> value -> Chain value -> PageElement scope object -> ()
proofGuard = chainedRegionPosition
""",
    "chained presentation requires a two-page owning folio": r"""
{-@ proofGuard :: category:PageElements scope origin final -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> {cellPrecedes owner (chainedDominionCell first owner (arrowSource arrow))
           (chainedDominionCell first owner (arrowTarget arrow))} @-}
proofGuard :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ()
proofGuard = chainedArrowCompatible
""",
    "chained presentation requires source owning validity": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2} -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowTarget arrow)}
      -> {cellPrecedes owner (chainedDominionCell first owner (arrowSource arrow))
           (chainedDominionCell first owner (arrowTarget arrow))} @-}
proofGuard :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ()
proofGuard = chainedArrowCompatible
""",
    "chained presentation requires target owning validity": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2} -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)}
      -> {cellPrecedes owner (chainedDominionCell first owner (arrowSource arrow))
           (chainedDominionCell first owner (arrowTarget arrow))} @-}
proofGuard :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ()
proofGuard = chainedArrowCompatible
""",
    "chained presentation forward requires accepted source data": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2} -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> ChainedDominionCellData value source -> ChainedDominionCellData value target @-}
proofGuard :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ChainedDominionCellData value source
  -> ChainedDominionCellData value target
proofGuard = observedPageForward
""",
    "chained presentation inverse requires accepted target data": r"""
{-@ proofGuard :: category:{PageElements scope origin final |
           folioLength (pageElementsFolio category) == 2} -> first:value -> owner:Chain value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid category (arrowSource arrow)
           && pageElementTraceValid category (arrowTarget arrow)}
      -> ChainedDominionCellData value target -> Maybe (ChainedDominionCellData value source) @-}
proofGuard :: PageElements scope origin final -> value -> Chain value
  -> PageElementArrow scope source target -> ChainedDominionCellData value target
  -> Maybe (ChainedDominionCellData value source)
proofGuard = observedPageInverse
""",
}

CHAINED_ASSEMBLY_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedAssemblyPublicGuard where
import Atlas (AtlasPresentation, atlasPresentationPagination, atlasPresentationAction, atlasActionDataAt)
import Chain (Chain)
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import ChainedDominionAtlas.Presentation
import Dominion (Dominion)
import Folio (Folio, folioLength, lastChain)
import PageElements (pageElementsFolio)
import Pagination (Pagination, paginationPageElements)

{-@ observedPresentation :: pages:{Pagination scope origin value |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2}
      -> first:value -> owner:{Chain value | owner == lastChain (pageElementsFolio (paginationPageElements pages))}
      -> valueDominion:Dominion value
      -> {result:AtlasPresentation scope (ChainedDominionCellData value) origin value |
           atlasPresentationPagination result == pages
           && atlasPresentationAction result == chainedDominionAction (paginationPageElements pages) first owner valueDominion
           && atlasActionDataAt (atlasPresentationAction result) == chainedDominionAt first owner valueDominion} @-}
observedPresentation :: Pagination scope origin value -> value -> Chain value -> Dominion value
  -> AtlasPresentation scope (ChainedDominionCellData value) origin value
observedPresentation = chainedDominionPresentation

{-@ observedFolio :: first:value -> owner:Chain value
      -> {pages:Folio () value | folioLength pages == 2 && lastChain pages == owner} @-}
observedFolio :: value -> Chain value -> Folio () value
observedFolio = chainedDominionFolio
"""
CHAINED_ASSEMBLY_PUBLIC_GUARDS = {
    "chained assembly requires a two-page folio": r"""
{-@ proofGuard :: pages:Pagination scope origin value -> first:value
      -> owner:{Chain value | owner == lastChain (pageElementsFolio (paginationPageElements pages))}
      -> Dominion value -> AtlasPresentation scope (ChainedDominionCellData value) origin value @-}
proofGuard :: Pagination scope origin value -> value -> Chain value -> Dominion value
  -> AtlasPresentation scope (ChainedDominionCellData value) origin value
proofGuard = observedPresentation
""",
    "chained assembly requires the owning final chain": r"""
{-@ proofGuard :: pages:{Pagination scope origin value |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2}
      -> value -> Chain value -> Dominion value
      -> AtlasPresentation scope (ChainedDominionCellData value) origin value @-}
proofGuard :: Pagination scope origin value -> value -> Chain value -> Dominion value
  -> AtlasPresentation scope (ChainedDominionCellData value) origin value
proofGuard = observedPresentation
""",
    "chained assembly retains the supplied pagination": r"""
{-@ proofGuard :: pages:{Pagination scope origin value |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2}
      -> first:value -> owner:{Chain value | owner == lastChain (pageElementsFolio (paginationPageElements pages))}
      -> Dominion value
      -> {result:AtlasPresentation scope (ChainedDominionCellData value) origin value |
           atlasPresentationPagination result /= pages} @-}
proofGuard :: Pagination scope origin value -> value -> Chain value -> Dominion value
  -> AtlasPresentation scope (ChainedDominionCellData value) origin value
proofGuard = observedPresentation
""",
    "chained assembly retains the supplied data action": r"""
{-@ proofGuard :: pages:{Pagination scope origin value |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2}
      -> first:value -> owner:{Chain value | owner == lastChain (pageElementsFolio (paginationPageElements pages))}
      -> valueDominion:Dominion value
      -> {result:AtlasPresentation scope (ChainedDominionCellData value) origin value |
           atlasPresentationAction result /= chainedDominionAction (paginationPageElements pages) first owner valueDominion} @-}
proofGuard :: Pagination scope origin value -> value -> Chain value -> Dominion value
  -> AtlasPresentation scope (ChainedDominionCellData value) origin value
proofGuard = observedPresentation
""",
    "chained assembly folio has exactly two pages": r"""
{-@ proofGuard :: value -> Chain value -> {pages:Folio () value | folioLength pages == 1} @-}
proofGuard :: value -> Chain value -> Folio () value
proofGuard = observedFolio
""",
    "chained assembly retains the supplied cell Dominions": r"""
{-@ proofGuard :: pages:{Pagination scope origin value |
           folioLength (pageElementsFolio (paginationPageElements pages)) == 2}
      -> first:value -> owner:{Chain value | owner == lastChain (pageElementsFolio (paginationPageElements pages))}
      -> valueDominion:Dominion value
      -> {result:AtlasPresentation scope (ChainedDominionCellData value) origin value |
           atlasActionDataAt (atlasPresentationAction result) /= chainedDominionAt first owner valueDominion} @-}
proofGuard :: Pagination scope origin value -> value -> Chain value -> Dominion value
  -> AtlasPresentation scope (ChainedDominionCellData value) origin value
proofGuard = observedPresentation
""",
}

RANKED_OWNER_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module RankedOwnerPublicGuard where
import Atlas (Atlas, atlasDescription, atlasPageElements, atlasAcceptsDatum, atlasDataAt, mapAtlasData)
import Dominion (Dominion, rank, unrank)
import DomanialInsertion.Core (DomanialInsertion (..))
import Numeric.Natural (Natural)
import PageElements (PageElement, pageElementTraceValid)
import PageElements.Structure (PageElementArrow, arrowSource, arrowTarget)
import RankedDominionAtlas.Action (cellAt, cellMap, cellPreimage, cellRank, cellUnrank)
import RankedDominionAtlas.Data (RankedDominionCellData)
import RankedDominionAtlas.Owner
import RankedDominionAtlas.Pagination (RankedDominionPaginationScope, rankedPresentation)
import RankedDominionAtlas.Presentation (rankedDominionAccepts)

{-@ observedPresentation :: owner:RankedDominionAtlas ownerScope value
      -> {atlasDescription (rankedDominionAtlas owner) == rankedPresentation (rankedDominionValueDominion owner)} @-}
observedPresentation :: RankedDominionAtlas ownerScope value -> ()
observedPresentation owner = rankedDominionAtlas owner `seq` ()

{-@ observedDominion :: dominion:Dominion value -> {result:Dominion value | result == dominion} @-}
observedDominion :: Dominion value -> Dominion value
observedDominion dominion = withRankedDominionAtlas dominion rankedDominionValueDominion

{-@ observedAcceptance :: owner:RankedDominionAtlas ownerScope value
      -> occurrence:PageElement (RankedDominionPaginationScope value) object -> datum:RankedDominionCellData value object
      -> {result:Bool | result == rankedDominionAccepts (rankedDominionValueDominion owner) occurrence datum} @-}
observedAcceptance :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object -> Bool
observedAcceptance owner occurrence datum =
  rankedDominionMembership owner occurrence datum `seq`
    atlasAcceptsDatum (rankedDominionAtlas owner) occurrence datum

{-@ observedForward :: owner:RankedDominionAtlas ownerScope value
      -> arrow:{PageElementArrow (RankedDominionPaginationScope value) source target |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) (arrowTarget arrow)}
      -> datum:{RankedDominionCellData value source | atlasAcceptsDatum (rankedDominionAtlas owner) (arrowSource arrow) datum}
      -> {result:RankedDominionCellData value target |
           result == cellMap (rankedDominionValueDominion owner) (cellAt (arrowSource arrow)) (cellAt (arrowTarget arrow)) datum} @-}
observedForward :: RankedDominionAtlas ownerScope value
  -> PageElementArrow (RankedDominionPaginationScope value) source target
  -> RankedDominionCellData value source -> RankedDominionCellData value target
observedForward owner arrow datum = rankedDominionTransport owner arrow datum `seq`
  case mapAtlasData (rankedDominionAtlas owner) arrow of
    DomanialInsertion forward _ _ -> forward datum

{-@ observedInverse :: owner:RankedDominionAtlas ownerScope value
      -> arrow:{PageElementArrow (RankedDominionPaginationScope value) source target |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) (arrowTarget arrow)}
      -> datum:{RankedDominionCellData value target | atlasAcceptsDatum (rankedDominionAtlas owner) (arrowTarget arrow) datum}
      -> {result:Maybe (RankedDominionCellData value source) |
           result == cellPreimage (rankedDominionValueDominion owner) (cellAt (arrowSource arrow)) (cellAt (arrowTarget arrow)) datum} @-}
observedInverse :: RankedDominionAtlas ownerScope value
  -> PageElementArrow (RankedDominionPaginationScope value) source target
  -> RankedDominionCellData value target -> Maybe (RankedDominionCellData value source)
observedInverse owner arrow datum = rankedDominionInverseTransport owner arrow datum `seq`
  case mapAtlasData (rankedDominionAtlas owner) arrow of
    DomanialInsertion _ backward _ -> backward datum

{-@ observedRank :: owner:RankedDominionAtlas ownerScope value
      -> occurrence:{PageElement (RankedDominionPaginationScope value) object |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) occurrence}
      -> datum:{RankedDominionCellData value object | atlasAcceptsDatum (rankedDominionAtlas owner) occurrence datum}
      -> {result:Natural | result == cellRank (rankedDominionValueDominion owner) (cellAt occurrence) datum} @-}
observedRank :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object -> Natural
observedRank owner occurrence datum = rankedDominionDataAt owner occurrence `seq`
  rank (atlasDataAt (rankedDominionAtlas owner) occurrence) datum

{-@ observedUnrank :: owner:RankedDominionAtlas ownerScope value
      -> occurrence:{PageElement (RankedDominionPaginationScope value) object |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) occurrence}
      -> index:Natural
      -> {result:Maybe (RankedDominionCellData value object) |
           result == cellUnrank (rankedDominionValueDominion owner) (cellAt occurrence) index} @-}
observedUnrank :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> Natural -> Maybe (RankedDominionCellData value object)
observedUnrank owner occurrence index = rankedDominionDataAt owner occurrence `seq`
  unrank (atlasDataAt (rankedDominionAtlas owner) occurrence) index
"""
RANKED_OWNER_PUBLIC_GUARDS = {
    "ranked owner retains its exact presentation": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> {atlasDescription (rankedDominionAtlas owner) /= rankedPresentation (rankedDominionValueDominion owner)} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> ()
proofGuard = observedPresentation
""",
    "ranked owner allocation retains the supplied Dominion": r"""
{-@ proofGuard :: dominion:Dominion value -> {result:Dominion value | result /= dominion} @-}
proofGuard :: Dominion value -> Dominion value
proofGuard = observedDominion
""",
    "ranked owner cannot retain an uncertified Atlas": r"""
proofGuard :: Dominion value
  -> Atlas owner (RankedDominionPaginationScope value) (RankedDominionCellData value) () Natural
  -> RankedDominionAtlas owner value
proofGuard = retainRankedDominionAtlas
""",
    "ranked owner cannot substitute its value Dominion": r"""
proofGuard :: RankedDominionAtlas owner value -> Dominion value -> RankedDominionAtlas owner value
proofGuard owner replacement = retainRankedDominionAtlas replacement (rankedDominionAtlas owner)
""",
    "ranked owner membership retains the restricted cell predicate": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> occurrence:PageElement (RankedDominionPaginationScope value) object -> datum:RankedDominionCellData value object
      -> {result:Bool | result /= rankedDominionAccepts (rankedDominionValueDominion owner) occurrence datum} @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object -> Bool
proofGuard = observedAcceptance
""",
    "ranked owner inverse agrees with its checked cell inverse": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> arrow:{PageElementArrow (RankedDominionPaginationScope value) source target |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) (arrowTarget arrow)}
      -> datum:{RankedDominionCellData value target | atlasAcceptsDatum (rankedDominionAtlas owner) (arrowTarget arrow) datum}
      -> {result:Maybe (RankedDominionCellData value source) |
           result /= cellPreimage (rankedDominionValueDominion owner) (cellAt (arrowSource arrow)) (cellAt (arrowTarget arrow)) datum} @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElementArrow (RankedDominionPaginationScope value) source target
  -> RankedDominionCellData value target -> Maybe (RankedDominionCellData value source)
proofGuard = observedInverse
""",
    "ranked owner lookup retains its exact rank": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> occurrence:{PageElement (RankedDominionPaginationScope value) object |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) occurrence}
      -> datum:{RankedDominionCellData value object | atlasAcceptsDatum (rankedDominionAtlas owner) occurrence datum}
      -> {result:Natural | result /= cellRank (rankedDominionValueDominion owner) (cellAt occurrence) datum} @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object -> Natural
proofGuard = observedRank
""",
    "ranked owner lookup retains its exact decoder": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> occurrence:{PageElement (RankedDominionPaginationScope value) object |
           pageElementTraceValid (atlasPageElements (rankedDominionAtlas owner)) occurrence}
      -> index:Natural
      -> {result:Maybe (RankedDominionCellData value object) |
           result /= cellUnrank (rankedDominionValueDominion owner) (cellAt occurrence) index} @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> Natural -> Maybe (RankedDominionCellData value object)
proofGuard = observedUnrank
""",
}

CHAINED_OWNER_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedOwnerPublicGuard where
import Atlas
  ( Atlas, AtlasDataAction, atlasFolio, atlasPageElements, atlasDescription, atlasPresentationAction, atlasAcceptsDatum, mapAtlasData )
import Chain (Chain)
import ChainedDominionAtlas.Action (chainedDominionCell, cellMap)
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import ChainedDominionAtlas.Owner
import ChainedDominionAtlas.Presentation (chainedDominionAction, chainedDominionAccepts)
import Dominion (Dominion)
import DomanialInsertion.Core (DomanialInsertion (..))
import Folio (folioLength, lastChain)
import PageElements (PageElement, pageElementTraceValid)
import PageElements.Structure (PageElementArrow, arrowSource, arrowTarget)

{-@ observedTransport :: owner:ChainedDominionAtlas ownerScope scope value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid (atlasPageElements (chainedDominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (chainedDominionAtlas owner)) (arrowTarget arrow)}
      -> datum:{ChainedDominionCellData value source |
           atlasAcceptsDatum (chainedDominionAtlas owner) (arrowSource arrow) datum}
      -> {result:ChainedDominionCellData value target |
           atlasAcceptsDatum (chainedDominionAtlas owner) (arrowTarget arrow) result
           && result == cellMap (chainedDominionChain owner)
             (chainedDominionCell (chainedDominionFirst owner) (chainedDominionChain owner) (arrowSource arrow))
             (chainedDominionCell (chainedDominionFirst owner) (chainedDominionChain owner) (arrowTarget arrow)) datum} @-}
observedTransport :: ChainedDominionAtlas ownerScope scope value
  -> PageElementArrow scope source target -> ChainedDominionCellData value source -> ChainedDominionCellData value target
observedTransport owner arrow datum =
  chainedDominionTransport owner arrow datum `seq`
    case mapAtlasData (chainedDominionAtlas owner) arrow of
      DomanialInsertion forward _ _ -> forward datum

{-@ observedFinalChain :: owner:ChainedDominionAtlas ownerScope scope value
      -> {result:Chain value | result == chainedDominionChain owner} @-}
observedFinalChain :: ChainedDominionAtlas ownerScope scope value -> Chain value
observedFinalChain owner = lastChain (atlasFolio (chainedDominionAtlas owner))

{-@ observedStoredAction :: owner:ChainedDominionAtlas ownerScope scope value
      -> {action:AtlasDataAction scope (ChainedDominionCellData value) |
           action == chainedDominionAction (atlasPageElements (chainedDominionAtlas owner))
             (chainedDominionFirst owner) (chainedDominionChain owner) (chainedDominionValueDominion owner)} @-}
observedStoredAction :: ChainedDominionAtlas ownerScope scope value
  -> AtlasDataAction scope (ChainedDominionCellData value)
observedStoredAction owner = atlasPresentationAction (atlasDescription (chainedDominionAtlas owner))

{-@ observedAcceptance :: owner:ChainedDominionAtlas ownerScope scope value
      -> occurrence:PageElement scope object -> datum:ChainedDominionCellData value object
      -> {result:Bool | result == chainedDominionAccepts (chainedDominionFirst owner)
           (chainedDominionChain owner) occurrence datum} @-}
observedAcceptance :: ChainedDominionAtlas ownerScope scope value
  -> PageElement scope object -> ChainedDominionCellData value object -> Bool
observedAcceptance owner occurrence datum =
  chainedDominionMembership owner occurrence datum `seq`
    atlasAcceptsDatum (chainedDominionAtlas owner) occurrence datum

{-@ measure observedFirst @-}
{-@ measure observedChain @-}
{-@ measure observedDominion @-}
data OwnerObservation value = OwnerObservation
  { observedFirst :: value
  , observedChain :: Chain value
  , observedDominion :: Dominion value
  }

{-@ observedInputs :: first:value -> chain:Chain value -> dominion:Dominion value
      -> {result:OwnerObservation value | observedFirst result == first
           && observedChain result == chain && observedDominion result == dominion} @-}
observedInputs :: value -> Chain value -> Dominion value -> OwnerObservation value
observedInputs first chain dominion =
  withChainedDominionAtlas first chain dominion (\owner ->
    OwnerObservation (chainedDominionFirst owner) (observedFinalChain owner) (chainedDominionValueDominion owner))
"""
CHAINED_OWNER_PUBLIC_GUARDS = {
    "chained owner transport agrees with its checked cell map": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> arrow:{PageElementArrow scope source target |
           pageElementTraceValid (atlasPageElements (chainedDominionAtlas owner)) (arrowSource arrow)
           && pageElementTraceValid (atlasPageElements (chainedDominionAtlas owner)) (arrowTarget arrow)}
      -> datum:{ChainedDominionCellData value source |
           atlasAcceptsDatum (chainedDominionAtlas owner) (arrowSource arrow) datum}
      -> {result:ChainedDominionCellData value target |
           result /= cellMap (chainedDominionChain owner)
             (chainedDominionCell (chainedDominionFirst owner) (chainedDominionChain owner) (arrowSource arrow))
             (chainedDominionCell (chainedDominionFirst owner) (chainedDominionChain owner) (arrowTarget arrow)) datum} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> PageElementArrow scope source target -> ChainedDominionCellData value source -> ChainedDominionCellData value target
proofGuard = observedTransport
""",
    "chained owner membership retains the restricted cell predicate": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> occurrence:PageElement scope object -> datum:ChainedDominionCellData value object
      -> {result:Bool | result /= chainedDominionAccepts (chainedDominionFirst owner)
           (chainedDominionChain owner) occurrence datum} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> PageElement scope object -> ChainedDominionCellData value object -> Bool
proofGuard = observedAcceptance
""",
    "chained owner cannot retain an uncertified Atlas": r"""
proofGuard :: value -> Chain value -> Dominion value
  -> Atlas owner scope (ChainedDominionCellData value) () value -> ChainedDominionAtlas owner scope value
proofGuard = retainChainedDominionAtlas
""",
    "chained owner allocation retains the supplied first value": r"""
{-@ proofGuard :: first:value -> Chain value -> Dominion value
      -> {result:OwnerObservation value | observedFirst result /= first} @-}
proofGuard :: value -> Chain value -> Dominion value -> OwnerObservation value
proofGuard = observedInputs
""",
    "chained owner allocation retains the supplied chain": r"""
{-@ proofGuard :: value -> chain:Chain value -> Dominion value
      -> {result:OwnerObservation value | observedChain result /= chain} @-}
proofGuard :: value -> Chain value -> Dominion value -> OwnerObservation value
proofGuard = observedInputs
""",
    "chained owner allocation retains the supplied Dominion": r"""
{-@ proofGuard :: value -> Chain value -> dominion:Dominion value
      -> {result:OwnerObservation value | observedDominion result /= dominion} @-}
proofGuard :: value -> Chain value -> Dominion value -> OwnerObservation value
proofGuard = observedInputs
""",
    "chained owner final chain matches the stored chain": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> {result:Chain value | result /= chainedDominionChain owner} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value -> Chain value
proofGuard = observedFinalChain
""",
    "chained owner retains the complete stored action": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> {action:AtlasDataAction scope (ChainedDominionCellData value) |
           action /= chainedDominionAction (atlasPageElements (chainedDominionAtlas owner))
             (chainedDominionFirst owner) (chainedDominionChain owner) (chainedDominionValueDominion owner)} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> AtlasDataAction scope (ChainedDominionCellData value)
proofGuard = observedStoredAction
""",
    "chained owner cannot substitute its value Dominion": r"""
proofGuard :: ChainedDominionAtlas owner scope value -> Dominion value -> ChainedDominionAtlas owner scope value
proofGuard owner replacement =
  retainChainedDominionAtlas (chainedDominionFirst owner) (chainedDominionChain owner)
    replacement (chainedDominionAtlas owner)
""",
}

TWO_PAGE_COVERAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module TwoPageCoveragePublicGuard where
import Atlas (Atlas, atlasFolio, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers)
import Folio (folioLength)
import PageElements (PageElement)
import PageElements.Structure (pageElementPage)
import TwoPageCoverage (twoPageRegionCoverage)

{-@ observedCoverage :: owner:{Atlas ownerScope scope cellData origin final | folioLength (atlasFolio owner) == 2}
      -> region:{PageElement scope object | cellTraceValid owner region && pageElementPage region == 1}
      -> datum:{cellData object | atlasAcceptsDatum owner region datum}
      -> {witness:CoverageWitness ownerScope scope cellData | coverageWitnessCovers owner region datum witness} @-}
observedCoverage :: Atlas ownerScope scope cellData origin final
  -> PageElement scope object -> cellData object -> CoverageWitness ownerScope scope cellData
observedCoverage = twoPageRegionCoverage
"""
TWO_PAGE_COVERAGE_PUBLIC_GUARDS = {
    "two-page coverage requires a two-page owning folio": r"""
{-@ proofGuard :: owner:Atlas ownerScope scope cellData origin final
      -> region:{PageElement scope object | cellTraceValid owner region && pageElementPage region == 1}
      -> datum:{cellData object | atlasAcceptsDatum owner region datum}
      -> CoverageWitness ownerScope scope cellData @-}
proofGuard :: Atlas ownerScope scope cellData origin final
  -> PageElement scope object -> cellData object -> CoverageWitness ownerScope scope cellData
proofGuard = observedCoverage
""",
    "two-page coverage requires the final region": r"""
{-@ proofGuard :: owner:{Atlas ownerScope scope cellData origin final | folioLength (atlasFolio owner) == 2}
      -> region:{PageElement scope object | cellTraceValid owner region}
      -> datum:{cellData object | atlasAcceptsDatum owner region datum}
      -> CoverageWitness ownerScope scope cellData @-}
proofGuard :: Atlas ownerScope scope cellData origin final
  -> PageElement scope object -> cellData object -> CoverageWitness ownerScope scope cellData
proofGuard = observedCoverage
""",
    "two-page coverage requires the owning trace": r"""
{-@ proofGuard :: owner:{Atlas ownerScope scope cellData origin final | folioLength (atlasFolio owner) == 2}
      -> region:{PageElement scope object | pageElementPage region == 1}
      -> datum:{cellData object | atlasAcceptsDatum owner region datum}
      -> CoverageWitness ownerScope scope cellData @-}
proofGuard :: Atlas ownerScope scope cellData origin final
  -> PageElement scope object -> cellData object -> CoverageWitness ownerScope scope cellData
proofGuard = observedCoverage
""",
    "two-page coverage requires accepted data": r"""
{-@ proofGuard :: owner:{Atlas ownerScope scope cellData origin final | folioLength (atlasFolio owner) == 2}
      -> region:{PageElement scope object | cellTraceValid owner region && pageElementPage region == 1}
      -> cellData object -> CoverageWitness ownerScope scope cellData @-}
proofGuard :: Atlas ownerScope scope cellData origin final
  -> PageElement scope object -> cellData object -> CoverageWitness ownerScope scope cellData
proofGuard = observedCoverage
""",
}

CHAINED_COVERAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedCoveragePublicGuard where
import Atlas (atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers)
import AtlasMap (AtlasMap)
import ChainedDominionAtlas (chainedDominionAtlasMap)
import ChainedDominionAtlas.Coverage (chainedDominionCoverage)
import ChainedDominionAtlas.Owner (ChainedDominionAtlas, ChainedDominionAtlasObject, chainedDominionAtlas)
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import PageElements (PageElement)

{-@ observedCoverage :: owner:ChainedDominionAtlas ownerScope scope value
      -> source:{PageElement scope object | cellTraceValid (chainedDominionAtlas owner) source}
      -> datum:{ChainedDominionCellData value object | atlasAcceptsDatum (chainedDominionAtlas owner) source datum}
      -> {witness:CoverageWitness ownerScope scope (ChainedDominionCellData value) |
           coverageWitnessCovers (chainedDominionAtlas owner) source datum witness} @-}
observedCoverage :: ChainedDominionAtlas ownerScope scope value
  -> PageElement scope object -> ChainedDominionCellData value object
  -> CoverageWitness ownerScope scope (ChainedDominionCellData value)
observedCoverage = chainedDominionCoverage

{-@ observedMap :: ChainedDominionAtlas owner scope value -> AtlasMap (ChainedDominionAtlasObject owner scope value) @-}
observedMap :: ChainedDominionAtlas owner scope value -> AtlasMap (ChainedDominionAtlasObject owner scope value)
observedMap = chainedDominionAtlasMap
"""
CHAINED_COVERAGE_PUBLIC_GUARDS = {
    "chained coverage certifies its exact source datum": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> source:{PageElement scope object | cellTraceValid (chainedDominionAtlas owner) source}
      -> datum:{ChainedDominionCellData value object | atlasAcceptsDatum (chainedDominionAtlas owner) source datum}
      -> {witness:CoverageWitness ownerScope scope (ChainedDominionCellData value) |
           not (coverageWitnessCovers (chainedDominionAtlas owner) source datum witness)} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> PageElement scope object -> ChainedDominionCellData value object
  -> CoverageWitness ownerScope scope (ChainedDominionCellData value)
proofGuard = observedCoverage
""",
    "chained coverage requires the owning source trace": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> source:PageElement scope object
      -> datum:{ChainedDominionCellData value object | atlasAcceptsDatum (chainedDominionAtlas owner) source datum}
      -> CoverageWitness ownerScope scope (ChainedDominionCellData value) @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> PageElement scope object -> ChainedDominionCellData value object
  -> CoverageWitness ownerScope scope (ChainedDominionCellData value)
proofGuard = observedCoverage
""",
    "chained coverage requires accepted data": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> source:{PageElement scope object | cellTraceValid (chainedDominionAtlas owner) source}
      -> ChainedDominionCellData value object
      -> CoverageWitness ownerScope scope (ChainedDominionCellData value) @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> PageElement scope object -> ChainedDominionCellData value object
  -> CoverageWitness ownerScope scope (ChainedDominionCellData value)
proofGuard = observedCoverage
""",
}

RANKED_COVERAGE_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module RankedCoveragePublicGuard where
import Atlas (atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers)
import AtlasMap (AtlasMap)
import RankedDominionAtlas (rankedDominionAtlasMap)
import RankedDominionAtlas.Coverage (rankedDominionCoverage)
import RankedDominionAtlas.Owner (RankedDominionAtlas, RankedDominionAtlasObject, rankedDominionAtlas)
import RankedDominionAtlas.Data (RankedDominionCellData)
import RankedDominionAtlas.Pagination (RankedDominionPaginationScope)
import PageElements (PageElement)

{-@ observedCoverage :: owner:RankedDominionAtlas ownerScope value
      -> source:{PageElement (RankedDominionPaginationScope value) object | cellTraceValid (rankedDominionAtlas owner) source}
      -> datum:{RankedDominionCellData value object | atlasAcceptsDatum (rankedDominionAtlas owner) source datum}
      -> {witness:CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           coverageWitnessCovers (rankedDominionAtlas owner) source datum witness} @-}
observedCoverage :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object
  -> CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
observedCoverage = rankedDominionCoverage

{-@ observedMap :: RankedDominionAtlas owner value -> AtlasMap (RankedDominionAtlasObject owner value) @-}
observedMap :: RankedDominionAtlas owner value -> AtlasMap (RankedDominionAtlasObject owner value)
observedMap = rankedDominionAtlasMap
"""
RANKED_COVERAGE_PUBLIC_GUARDS = {
    "ranked coverage certifies its exact source datum": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> source:{PageElement (RankedDominionPaginationScope value) object | cellTraceValid (rankedDominionAtlas owner) source}
      -> datum:{RankedDominionCellData value object | atlasAcceptsDatum (rankedDominionAtlas owner) source datum}
      -> {witness:CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           not (coverageWitnessCovers (rankedDominionAtlas owner) source datum witness)} @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object
  -> CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
proofGuard = observedCoverage
""",
    "ranked coverage requires the owning source trace": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> source:PageElement (RankedDominionPaginationScope value) object
      -> datum:{RankedDominionCellData value object | atlasAcceptsDatum (rankedDominionAtlas owner) source datum}
      -> CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object
  -> CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
proofGuard = observedCoverage
""",
    "ranked coverage requires accepted data": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> source:{PageElement (RankedDominionPaginationScope value) object | cellTraceValid (rankedDominionAtlas owner) source}
      -> RankedDominionCellData value object
      -> CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) @-}
proofGuard :: RankedDominionAtlas ownerScope value
  -> PageElement (RankedDominionPaginationScope value) object -> RankedDominionCellData value object
  -> CoverageWitness ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
proofGuard = observedCoverage
""",
}


RANKED_COMPONENT_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module RankedComponentPublicGuard where
import Atlas (atlasPageElements)
import AtlasExtent (cellTraceValid)
import Coalition.Element (coalitionElementAt)
import DomanialInsertion.Core (DomanialInsertion (..))
import PageElements (PageElement, originPageElement)
import PageElements.Structure (SomePageElement (..))
import RankedDominionAtlas.Coalition
import RankedDominionAtlas.Owner
import RankedDominionAtlas.Data (RankedDominionCellData, cellValue)
import RankedDominionAtlas.Pagination (RankedDominionPaginationScope)

{-@ observedComponentDecoded :: insertion:DomanialInsertion source value
      -> datum:RankedDominionCellData value object
      -> {result:Maybe source | result == preimage insertion (cellValue datum)} @-}
observedComponentDecoded :: DomanialInsertion source value -> RankedDominionCellData value object -> Maybe source
observedComponentDecoded = rankedComponentBackward

{-@ observedComponentRoundTrip :: owner:RankedDominionAtlas ownerScope value
      -> insertion:DomanialInsertion source value
      -> target:{PageElement (RankedDominionPaginationScope value) object |
           cellTraceValid (rankedDominionAtlas owner) target
           && SomePageElement target == originPageElement (atlasPageElements (rankedDominionAtlas owner))}
      -> value:source
      -> {rankedComponentBackward insertion
           (coalitionElementAt (rankedDominionAtlas owner) target (rankedCoalitionForward owner insertion value))
           == Just value} @-}
observedComponentRoundTrip :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> PageElement (RankedDominionPaginationScope value) object -> source -> ()
observedComponentRoundTrip = rankedComponentLeftInverse
"""
RANKED_COMPONENT_PUBLIC_GUARDS = {
    "ranked component inverse retains raw datum decoding": r"""
{-@ proofGuard :: insertion:DomanialInsertion source value
      -> datum:RankedDominionCellData value object
      -> {result:Maybe source | result /= preimage insertion (cellValue datum)} @-}
proofGuard :: DomanialInsertion source value -> RankedDominionCellData value object -> Maybe source
proofGuard = observedComponentDecoded
""",
    "ranked component inverse retains its transported round trip": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> insertion:DomanialInsertion source value
      -> target:{PageElement (RankedDominionPaginationScope value) object |
           cellTraceValid (rankedDominionAtlas owner) target
           && SomePageElement target == originPageElement (atlasPageElements (rankedDominionAtlas owner))}
      -> value:source
      -> {rankedComponentBackward insertion
           (coalitionElementAt (rankedDominionAtlas owner) target (rankedCoalitionForward owner insertion value))
           /= Just value} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> PageElement (RankedDominionPaginationScope value) object -> source -> ()
proofGuard = observedComponentRoundTrip
""",
    "ranked component inverse requires the owning origin": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> DomanialInsertion source value
      -> target:{PageElement (RankedDominionPaginationScope value) object |
           cellTraceValid (rankedDominionAtlas owner) target}
      -> source -> () @-}
proofGuard :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> PageElement (RankedDominionPaginationScope value) object -> source -> ()
proofGuard = rankedComponentLeftInverse
""",
}

RANKED_COALITION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
module RankedCoalitionPublicGuard where
import Atlas (atlasPageElements)
import Coalition.Element (CoalitionData, coalitionElementValid, coalitionElementSource, coalitionElementRank)
import Dominion (rank, unrank)
import DomanialInsertion.Core (DomanialInsertion (..))
import PageElements (originPageElement)
import RankedDominionAtlas.Coalition
import RankedDominionAtlas.Owner
import RankedDominionAtlas.Data (RankedDominionCellData)
import RankedDominionAtlas.Pagination (RankedDominionPaginationScope)

{-@ observedElement :: owner:RankedDominionAtlas ownerScope value -> value:value
      -> {element:CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           coalitionElementValid (rankedDominionAtlas owner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (rankedDominionAtlas owner))
           && coalitionElementRank element == rank (rankedDominionValueDominion owner) value} @-}
observedElement :: RankedDominionAtlas ownerScope value -> value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
observedElement = rankedDominionCoalitionElement

{-@ observedDecoded :: owner:RankedDominionAtlas ownerScope value -> insertion:DomanialInsertion source value
      -> element:CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
      -> decoded:{value | unrank (rankedDominionValueDominion owner) (coalitionElementRank element) == Just decoded}
      -> {result:Maybe source | result == preimage insertion decoded} @-}
observedDecoded :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
  -> value -> Maybe source
observedDecoded owner insertion element _ = rankedCoalitionBackward owner insertion element

{-@ observedMissing :: owner:RankedDominionAtlas ownerScope value -> DomanialInsertion source value
      -> element:{CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           unrank (rankedDominionValueDominion owner) (coalitionElementRank element) == Nothing}
      -> {result:Maybe source | result == Nothing} @-}
observedMissing :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) -> Maybe source
observedMissing = rankedCoalitionBackward

{-@ observedRoundTrip :: owner:RankedDominionAtlas ownerScope value
      -> insertion:DomanialInsertion source value -> value:source
      -> {rankedCoalitionBackward owner insertion (rankedCoalitionForward owner insertion value) == Just value} @-}
observedRoundTrip :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value -> source -> ()
observedRoundTrip owner insertion value = insertionLeftInverse (rankedCoalitionInsertion owner insertion) value
"""
RANKED_COALITION_PUBLIC_GUARDS = {
    "ranked coalition caches the original Dominion rank": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value -> value:value
      -> {element:CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           coalitionElementRank element /= rank (rankedDominionValueDominion owner) value} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
proofGuard = observedElement
""",
    "ranked coalition constructor retains validity": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value -> value
      -> {element:CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           not (coalitionElementValid (rankedDominionAtlas owner) element)} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
proofGuard = observedElement
""",
    "ranked coalition constructor retains the owning origin": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value -> value
      -> {element:CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           coalitionElementSource element /= originPageElement (atlasPageElements (rankedDominionAtlas owner))} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
proofGuard = observedElement
""",
    "ranked coalition raw inverse uses the cached-rank decoder": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value -> insertion:DomanialInsertion source value
      -> element:CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
      -> decoded:{value | unrank (rankedDominionValueDominion owner) (coalitionElementRank element) == Just decoded}
      -> {result:Maybe source | result /= preimage insertion decoded} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value)
  -> value -> Maybe source
proofGuard = observedDecoded
""",
    "ranked coalition raw inverse preserves failed decoding": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value -> DomanialInsertion source value
      -> element:{CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) |
           unrank (rankedDominionValueDominion owner) (coalitionElementRank element) == Nothing}
      -> {result:Maybe source | result /= Nothing} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value
  -> CoalitionData ownerScope (RankedDominionPaginationScope value) (RankedDominionCellData value) -> Maybe source
proofGuard = observedMissing
""",
    "ranked coalition insertion retains its left inverse": r"""
{-@ proofGuard :: owner:RankedDominionAtlas ownerScope value
      -> insertion:DomanialInsertion source value -> value:source
      -> {rankedCoalitionBackward owner insertion (rankedCoalitionForward owner insertion value) /= Just value} @-}
proofGuard :: RankedDominionAtlas ownerScope value -> DomanialInsertion source value -> source -> ()
proofGuard = observedRoundTrip
""",
}

CHAINED_COALITION_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedCoalitionPublicGuard where
import Atlas (atlasPageElements)
import ChainedDominionAtlas (ChainedDominionAtlas, chainedDominionAtlas, chainedDominionCoalitionElement)
import ChainedDominionAtlas.Coalition
  ( chainedCoalitionValue, chainedCoalitionReconstruct, chainedCoalitionInsertion, chainedCoalitionForward, chainedCoalitionBackward )
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import Coalition.Element (CoalitionData, coalitionElementValid, coalitionElementSource)
import DomanialInsertion.Core (DomanialInsertion (..))
import PageElements (originPageElement)

{-@ observedCoalition :: owner:ChainedDominionAtlas ownerScope scope value -> value:value
      -> {element:CoalitionData ownerScope scope (ChainedDominionCellData value) |
           chainedCoalitionValue element == value
           && coalitionElementValid (chainedDominionAtlas owner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (chainedDominionAtlas owner))} @-}
observedCoalition :: ChainedDominionAtlas ownerScope scope value -> value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value)
observedCoalition = chainedDominionCoalitionElement

{-@ observedReconstruction :: owner:ChainedDominionAtlas ownerScope scope value
      -> element:{CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementValid (chainedDominionAtlas owner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (chainedDominionAtlas owner))}
      -> {result:CoalitionData ownerScope scope (ChainedDominionCellData value) | result == element} @-}
observedReconstruction :: ChainedDominionAtlas ownerScope scope value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value)
  -> CoalitionData ownerScope scope (ChainedDominionCellData value)
observedReconstruction owner element =
  chainedCoalitionReconstruct owner element `seq`
    chainedDominionCoalitionElement owner (chainedCoalitionValue element)

{-@ observedInverse :: owner:ChainedDominionAtlas ownerScope scope value
      -> insertion:DomanialInsertion source value
      -> element:{CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementValid (chainedDominionAtlas owner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (chainedDominionAtlas owner))}
      -> {result:Maybe source | result == chainedCoalitionBackward insertion element} @-}
observedInverse :: ChainedDominionAtlas ownerScope scope value -> DomanialInsertion source value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value) -> Maybe source
observedInverse owner insertion element =
  case chainedCoalitionInsertion owner insertion of
    DomanialInsertion _ backward _ -> backward element

{-@ observedRoundTrip :: owner:ChainedDominionAtlas ownerScope scope value
      -> insertion:DomanialInsertion source value -> value:source
      -> {result:Maybe source | result == Just value} @-}
observedRoundTrip :: ChainedDominionAtlas ownerScope scope value -> DomanialInsertion source value -> source -> Maybe source
observedRoundTrip owner insertion value =
  case chainedCoalitionInsertion owner insertion of
    DomanialInsertion forward backward leftInverse -> leftInverse value `seq` backward (forward value)
"""
CHAINED_COALITION_PUBLIC_GUARDS = {
    "chained coalition reconstruction retains the entire canonical element": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> element:{CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementValid (chainedDominionAtlas owner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (chainedDominionAtlas owner))}
      -> {result:CoalitionData ownerScope scope (ChainedDominionCellData value) | result /= element} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value) -> CoalitionData ownerScope scope (ChainedDominionCellData value)
proofGuard = observedReconstruction
""",
    "chained coalition reconstruction requires a valid element": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> element:{CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementSource element == originPageElement (atlasPageElements (chainedDominionAtlas owner))}
      -> CoalitionData ownerScope scope (ChainedDominionCellData value) @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value) -> CoalitionData ownerScope scope (ChainedDominionCellData value)
proofGuard = observedReconstruction
""",
    "chained coalition reconstruction requires the canonical origin": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> element:{CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementValid (chainedDominionAtlas owner) element}
      -> CoalitionData ownerScope scope (ChainedDominionCellData value) @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value) -> CoalitionData ownerScope scope (ChainedDominionCellData value)
proofGuard = observedReconstruction
""",
    "chained coalition insertion preserves its partial inverse": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> insertion:DomanialInsertion source value
      -> element:{CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementValid (chainedDominionAtlas owner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (chainedDominionAtlas owner))}
      -> {result:Maybe source | result /= chainedCoalitionBackward insertion element} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value -> DomanialInsertion source value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value) -> Maybe source
proofGuard = observedInverse
""",
    "chained coalition insertion preserves its left inverse": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value
      -> DomanialInsertion source value -> value:source -> {result:Maybe source | result /= Just value} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value -> DomanialInsertion source value -> source -> Maybe source
proofGuard = observedRoundTrip
""",
    "chained coalition retains its input value": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value -> value:value
      -> {element:CoalitionData ownerScope scope (ChainedDominionCellData value) | chainedCoalitionValue element /= value} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value -> value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value)
proofGuard = observedCoalition
""",
    "chained coalition retains checked validity": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value -> value
      -> {element:CoalitionData ownerScope scope (ChainedDominionCellData value) |
           not (coalitionElementValid (chainedDominionAtlas owner) element)} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value -> value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value)
proofGuard = observedCoalition
""",
    "chained coalition retains the actual origin": r"""
{-@ proofGuard :: owner:ChainedDominionAtlas ownerScope scope value -> value
      -> {element:CoalitionData ownerScope scope (ChainedDominionCellData value) |
           coalitionElementSource element /= originPageElement (atlasPageElements (chainedDominionAtlas owner))} @-}
proofGuard :: ChainedDominionAtlas ownerScope scope value -> value
  -> CoalitionData ownerScope scope (ChainedDominionCellData value)
proofGuard = observedCoalition
""",
}

CHAINED_CANONICAL_PUBLIC_SOURCE = r"""
{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
module ChainedCanonicalPublicGuard where
import Atlas (Atlas, AtlasPresentation, atlasDescription, atlasPagination, atlasFolio)
import Chain (Chain)
import ChainedDominionAtlas
  ( ChainedDominionAtlas, CanonicalChainedDominion, CanonicalChainedAtlasScope
  , CanonicalChainedPaginationScope, canonicalChainedDominionAtlas, chainedDominionAtlas )
import ChainedDominionAtlas.Canonical
  ( canonicalChainedFirst, canonicalChainedChain, canonicalChainedValueDominion
  , canonicalPresentation, canonicalPagination )
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import ChainedDominionAtlas.Owner (chainedDominionFirst, chainedDominionChain, chainedDominionValueDominion)
import Data.Proxy (Proxy (..))
import Folio (lastChain)
import Pagination (Pagination)

{-@ observedOwner :: CanonicalChainedDominion value => proxy:Proxy value
      -> {owner:ChainedDominionAtlas (CanonicalChainedAtlasScope value) (CanonicalChainedPaginationScope value) value |
           chainedDominionFirst owner == canonicalChainedFirst proxy
           && chainedDominionChain owner == canonicalChainedChain proxy
           && chainedDominionValueDominion owner == canonicalChainedValueDominion proxy
           && atlasDescription (chainedDominionAtlas owner) == canonicalPresentation proxy
           && atlasPagination (chainedDominionAtlas owner) == canonicalPagination proxy} @-}
observedOwner :: forall value. CanonicalChainedDominion value => Proxy value
  -> ChainedDominionAtlas (CanonicalChainedAtlasScope value) (CanonicalChainedPaginationScope value) value
observedOwner Proxy = canonicalChainedDominionAtlas

{-@ observedChain :: CanonicalChainedDominion value => proxy:Proxy value
      -> {chain:Chain value | chain == canonicalChainedChain proxy} @-}
observedChain :: CanonicalChainedDominion value => Proxy value -> Chain value
observedChain proxy = lastChain (atlasFolio (chainedDominionAtlas (observedOwner proxy)))

{-@ observedPresentation :: CanonicalChainedDominion value => proxy:Proxy value
      -> {presentation:AtlasPresentation (CanonicalChainedPaginationScope value) (ChainedDominionCellData value) () value |
           presentation == canonicalPresentation proxy} @-}
observedPresentation :: CanonicalChainedDominion value => Proxy value
  -> AtlasPresentation (CanonicalChainedPaginationScope value) (ChainedDominionCellData value) () value
observedPresentation proxy = readDescription (chainedDominionAtlas (observedOwner proxy))

-- Keep the newtype observation polymorphic before specializing the fixed scope.
{-@ readDescription :: value:Atlas owner scope datum origin final
      -> {presentation:AtlasPresentation scope datum origin final | presentation == atlasDescription value} @-}
readDescription :: Atlas owner scope datum origin final -> AtlasPresentation scope datum origin final
readDescription = atlasDescription

{-@ observedPagination :: CanonicalChainedDominion value => proxy:Proxy value
      -> {pages:Pagination (CanonicalChainedPaginationScope value) () value | pages == canonicalPagination proxy} @-}
observedPagination :: CanonicalChainedDominion value => Proxy value
  -> Pagination (CanonicalChainedPaginationScope value) () value
observedPagination proxy = atlasPagination (chainedDominionAtlas (observedOwner proxy))
"""
CHAINED_CANONICAL_PUBLIC_GUARDS = {
    "chained canonical allocation retains its first value": r"""
{-@ proofGuard :: CanonicalChainedDominion value => proxy:Proxy value
      -> {owner:ChainedDominionAtlas (CanonicalChainedAtlasScope value) (CanonicalChainedPaginationScope value) value |
           chainedDominionFirst owner /= canonicalChainedFirst proxy} @-}
proofGuard :: CanonicalChainedDominion value => Proxy value
  -> ChainedDominionAtlas (CanonicalChainedAtlasScope value) (CanonicalChainedPaginationScope value) value
proofGuard = observedOwner
""",
    "chained canonical allocation retains its final chain": r"""
{-@ proofGuard :: CanonicalChainedDominion value => proxy:Proxy value
      -> {chain:Chain value | chain /= canonicalChainedChain proxy} @-}
proofGuard :: CanonicalChainedDominion value => Proxy value -> Chain value
proofGuard = observedChain
""",
    "chained canonical allocation retains its Dominion": r"""
{-@ proofGuard :: CanonicalChainedDominion value => proxy:Proxy value
      -> {owner:ChainedDominionAtlas (CanonicalChainedAtlasScope value) (CanonicalChainedPaginationScope value) value |
           chainedDominionValueDominion owner /= canonicalChainedValueDominion proxy} @-}
proofGuard :: CanonicalChainedDominion value => Proxy value
  -> ChainedDominionAtlas (CanonicalChainedAtlasScope value) (CanonicalChainedPaginationScope value) value
proofGuard = observedOwner
""",
    "chained canonical allocation retains its exact presentation": r"""
{-@ proofGuard :: CanonicalChainedDominion value => proxy:Proxy value
      -> {presentation:AtlasPresentation (CanonicalChainedPaginationScope value) (ChainedDominionCellData value) () value |
           presentation /= canonicalPresentation proxy} @-}
proofGuard :: CanonicalChainedDominion value => Proxy value
  -> AtlasPresentation (CanonicalChainedPaginationScope value) (ChainedDominionCellData value) () value
proofGuard = observedPresentation
""",
    "chained canonical allocation retains its exact pagination": r"""
{-@ proofGuard :: CanonicalChainedDominion value => proxy:Proxy value
      -> {pages:Pagination (CanonicalChainedPaginationScope value) () value | pages /= canonicalPagination proxy} @-}
proofGuard :: CanonicalChainedDominion value => Proxy value
  -> Pagination (CanonicalChainedPaginationScope value) () value
proofGuard = observedPagination
""",
}

def run(pattern=None, interface_dir=None, batch_size=8, dry_run=False):
    if batch_size < 1:
        raise SystemExit("Batch size must be positive")
    if interface_dir is not None and not Path(interface_dir).is_dir():
        raise SystemExit(f"Focused interface directory does not exist: {interface_dir}")
    plan = json.loads((HASKELL / "dist-newstyle/cache/plan.json").read_text())
    library = next(unit for unit in plan["install-plan"]
                   if unit.get("pkg-name") == "datra-haskell"
                   and unit.get("component-name") == "lib")
    if not any(dep.startswith("liquidhaskell-") for dep in library["depends"]):
        raise SystemExit("Build the library with -fliquid before checking proof guards")
    project = os.environ.get("CABAL_PROJECT", "cabal.project")
    checked = 0
    compiler_calls = 0
    with tempfile.TemporaryDirectory(prefix="datra-proof-guards-") as directory:
        temporary = Path(directory)
        target = temporary / "LiquidInternal.hs"
        command = ["cabal", f"--project-file={project}", "exec", "-fliquid", "--", "ghc",
                   "-v0", "-c", "-fno-code", "-fforce-recomp", "-DDATRA_LIQUID",
                   "-hide-all-packages",
                   "-this-unit-id", library["id"],
                   "-i" + str(Path(library["dist-dir"]) / "build")]
        if interface_dir is not None:
            # Prefer freshly checked public refinements over Cabal's interfaces.
            command.insert(-1, "-i" + str(Path(interface_dir).resolve()))
        for dependency in library["depends"]:
            command.extend(["-package-id", dependency])
        def check_group(source, guards):
            nonlocal checked, compiler_calls
            source = re.sub(r'#include "[^"]*LiquidPlugin.h"',
                            f'#include "{HASKELL / "src/DatraCore/LiquidPlugin.h"}"',
                            source)
            selected = [(description, guard) for description, guard in guards.items()
                        if not pattern or re.search(pattern, description)]
            batches = guard_batches(source, selected, batch_size)
            baseline_required = any(batched for batched, _ in batches)
            compiler_calls += len(batches) + baseline_required
            if dry_run:
                if selected:
                    module = re.search(r"^module\s+([\w.]+)", source, re.M)
                    print(f"Would check {module[1] if module else 'fixture'}: {len(selected)} cases, "
                          f"{len(batches) + baseline_required} compiler calls "
                          f"({int(baseline_required)} separate positive baseline)")
                    checked += len(selected)
                return
            # Production mutations and cases with extra declarations stay
            # isolated. Every batched group first checks the unmodified fixture.
            if baseline_required:
                target.write_text(source)
                start = time.monotonic()
                baseline = subprocess.run(command + [str(target)], cwd=HASKELL,
                                          text=True, capture_output=True)
                output = baseline.stdout + baseline.stderr
                if baseline.returncode != 0 or "LIQUID: SAFE" not in output:
                    raise SystemExit(f"Public proof-guard baseline failed:\n{output}")
                print(f"Passed public proof-guard baseline in {time.monotonic() - start:.1f}s", flush=True)
            for batched, cases in batches:
                start = time.monotonic()
                if batched:
                    text, spans = guard_batch(source, cases)
                    target.write_text(text)
                    result = subprocess.run(command + [str(target)], cwd=HASKELL,
                                            text=True, capture_output=True)
                    output = result.stdout + result.stderr
                    if not batch_rejected(result.returncode, output, target, spans):
                        names = ", ".join(description for description, _ in cases)
                        raise SystemExit(f"Proof batch did not reject every case: {names}\n{output}")
                    for description, _ in cases:
                        print(f"Rejected false law: {description}", flush=True)
                        checked += 1
                    print(f"Batch completed in {time.monotonic() - start:.1f}s", flush=True)
                    continue
                description, guard = cases[0]
                target.write_text(source + "\n" + guard)
                result = subprocess.run(command + [str(target)], cwd=HASKELL,
                                        text=True, capture_output=True)
                output = result.stdout + result.stderr
                guard_start_line = source.count("\n") + 2
                guard_end_line = guard_start_line + guard.count("\n")
                if not batch_rejected(result.returncode, output, target,
                                      [(description, guard_start_line, guard_end_line)]):
                    raise SystemExit(f"Proof guard did not produce the required rejection: {description}\n{output}")
                print(f"Rejected false law: {description} ({time.monotonic() - start:.1f}s)", flush=True)
                checked += 1

        for source_path, guards in [(SOURCE, GUARDS), (CHAIN_SOURCE, CHAIN_GUARDS),
                                    (DATA_TRANSFORMATION_SOURCE, DATA_TRANSFORMATION_GUARDS),
                                    (DATA_TRANSFORMATION_CORE_SOURCE, DATA_TRANSFORMATION_CORE_GUARDS),
                                    (NATURAL_SEARCH_SOURCE, NATURAL_SEARCH_GUARDS),
                                    (CHAIN_SINGLETON_SOURCE, CHAIN_SINGLETON_GUARDS),
                                    (CONSOLIDATION_SOURCE, CONSOLIDATION_GUARDS),
                                    (ORDERED_CONSOLIDATION_SOURCE, ORDERED_CONSOLIDATION_GUARDS),
                                    (SUM_CONSOLIDATION_SOURCE, SUM_CONSOLIDATION_GUARDS),
                                    (REINDEX_CONSOLIDATION_SOURCE, REINDEX_CONSOLIDATION_GUARDS),
                                    (POSITION_SOURCE, POSITION_GUARDS),
                                    (ENDPOINTS_SOURCE, ENDPOINTS_GUARDS),
                                    (MERGE_ASSEMBLY_SOURCE, MERGE_ASSEMBLY_GUARDS),
                                    (MERGE_TRANSPORT_SOURCE, MERGE_TRANSPORT_GUARDS),
                                    (MERGE_ACTION_SOURCE, MERGE_ACTION_GUARDS),
                                    (SEQUENCE_MEMBER_SOURCE, SEQUENCE_MEMBER_GUARDS),
                                    (SEQUENCE_PAGE_SOURCE, SEQUENCE_PAGE_GUARDS),
                                    (SEQUENCE_ASSEMBLY_SOURCE, SEQUENCE_ASSEMBLY_GUARDS),
                                    (PAGE_TRACE_SOURCE, PAGE_TRACE_GUARDS),
                                    (MERGE_PAGE_SOURCE, MERGE_PAGE_GUARDS),
                                    (STABLE_SOURCE, STABLE_GUARDS),
                                    (DOMINC_SOURCE, DOMINC_GUARDS),
                                    (DOMINC_DATA_SOURCE, DOMINC_DATA_GUARDS),
                                    (DOMINC_PRESENTATION_SOURCE, DOMINC_PRESENTATION_GUARDS),
                                    (COALITION_ELEMENT_SOURCE, COALITION_ELEMENT_GUARDS),
                                    (TRANSVERSAL_SOURCE, TRANSVERSAL_GUARDS),
                                    (COVERED_API_SOURCE, COVERED_API_GUARDS),
                                    (COVERAGE_REPRESENTATION_SOURCE, COVERAGE_REPRESENTATION_GUARDS),
                                    (COVERAGE_PUBLIC_SOURCE, COVERAGE_PUBLIC_GUARDS),
                                    (ATLAS_MAP_SOURCE, ATLAS_MAP_GUARDS),
                                    (ATLAS_MAP_API_SOURCE, ATLAS_MAP_API_GUARDS),
                                    (CHARTER_SOURCE, CHARTER_GUARDS),
                                    (CHARTER_PRESENTATION_SOURCE, CHARTER_PRESENTATION_GUARDS),
                                    (RANK_IMAGE_SOURCE, RANK_IMAGE_GUARDS),
                                    (MERGE_SOURCE, MERGE_GUARDS),
                                    (SEQUENCE_SOURCE, SEQUENCE_GUARDS),
                                    (EXTENT_SOURCE, EXTENT_GUARDS),
                                    (FOLIO_SOURCE, FOLIO_GUARDS),
                                    (FOLIO_API_SOURCE, FOLIO_API_GUARDS),
                                    (PAGE_ARROW_SOURCE, PAGE_ARROW_GUARDS),
                                    (TERRITORY_SOURCE, TERRITORY_GUARDS),
                                    (PAGE_API_SOURCE, PAGE_API_GUARDS),
                                    (PAGE_CONSTRUCTION_SOURCE, PAGE_CONSTRUCTION_GUARDS),
                                    (DOMINION_LOOKUP_SOURCE, DOMINION_LOOKUP_GUARDS),
                                    (PAGINATION_API_SOURCE, PAGINATION_API_GUARDS),
                                    (PAGE_INDEX_SOURCE, PAGE_INDEX_GUARDS),
                                    (ATLAS_SOURCE, ATLAS_GUARDS),
                                    (ATLAS_PRESENTATION_SOURCE, ATLAS_PRESENTATION_GUARDS),
                                    (ATLAS_CONSTRUCTION_SOURCE, ATLAS_CONSTRUCTION_GUARDS),
                                    (ATLAS_DATA_SOURCE, ATLAS_DATA_GUARDS),
                                    (MEMBERSHIP_DOMINION_SOURCE, MEMBERSHIP_DOMINION_GUARDS),
                                    (MERGE_RESOLUTION_SOURCE, MERGE_RESOLUTION_GUARDS),
                                    (MERGE_CELL_SOURCE, MERGE_CELL_GUARDS),
                                    (SEQUENCE_RESOLUTION_SOURCE, SEQUENCE_RESOLUTION_GUARDS)]:
            check_group(source_path.read_text(), guards)

        check_group(COALITION_PUBLIC_SOURCE, COALITION_CANONICAL_GUARDS)
        check_group(COALITION_ACTION_PUBLIC_SOURCE, COALITION_ACTION_PUBLIC_GUARDS)
        check_group(COALITION_TRANSPORT_PUBLIC_SOURCE, COALITION_TRANSPORT_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_PUBLIC_SOURCE, TRANSVERSAL_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_COVERAGE_COMPOSITION_SOURCE, TRANSVERSAL_COVERAGE_COMPOSITION_GUARDS)
        check_group(TRANSVERSAL_COALITION_PUBLIC_SOURCE, TRANSVERSAL_COALITION_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_OWNERS_PUBLIC_SOURCE, TRANSVERSAL_OWNERS_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_COMPOSITION_PUBLIC_SOURCE, TRANSVERSAL_COMPOSITION_PUBLIC_GUARDS)
        check_group(STABLE_NATIVE_COMPOSITION_PUBLIC_SOURCE, STABLE_NATIVE_COMPOSITION_PUBLIC_GUARDS)
        check_group(STABLE_NATIVE_ACTION_PUBLIC_SOURCE, STABLE_NATIVE_ACTION_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_ACTION_PUBLIC_SOURCE, TRANSVERSAL_ACTION_PUBLIC_GUARDS)
        check_group(INSERTION_COMPOSITION_PUBLIC_SOURCE, INSERTION_COMPOSITION_PUBLIC_GUARDS)
        check_group(COALITION_OWNER_TRANSFER_SOURCE, COALITION_OWNER_TRANSFER_GUARDS)
        check_group(STABLE_PREIMAGE_PUBLIC_SOURCE, STABLE_PREIMAGE_PUBLIC_GUARDS)
        check_group(STABLE_OWNERS_PUBLIC_SOURCE, STABLE_OWNERS_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_MAP_PUBLIC_SOURCE, TRANSVERSAL_MAP_PUBLIC_GUARDS)
        check_group(ATLAS_MAP_HOM_PUBLIC_SOURCE, ATLAS_MAP_HOM_PUBLIC_GUARDS)
        check_group(ATLAS_MAP_OWNER_PUBLIC_SOURCE, ATLAS_MAP_OWNER_PUBLIC_GUARDS)
        check_group(ATLAS_MAP_EXTENT_PUBLIC_SOURCE, ATLAS_MAP_EXTENT_PUBLIC_GUARDS)
        check_group(CHARTER_ALLOCATION_PUBLIC_SOURCE, CHARTER_ALLOCATION_PUBLIC_GUARDS)
        check_group(CHARTER_EXECUTION_PUBLIC_SOURCE, CHARTER_EXECUTION_PUBLIC_GUARDS)
        check_group(CHARTER_COVERAGE_PUBLIC_SOURCE, CHARTER_COVERAGE_PUBLIC_GUARDS)
        check_group(CHARTER_MAP_INSERTION_PUBLIC_SOURCE, CHARTER_MAP_INSERTION_PUBLIC_GUARDS)
        check_group(CHARTER_MAP_COMPONENT_PUBLIC_SOURCE, CHARTER_MAP_COMPONENT_PUBLIC_GUARDS)
        check_group(CHARTER_MAP_ACTION_PUBLIC_SOURCE, CHARTER_MAP_ACTION_PUBLIC_GUARDS)
        check_group(ALLOCATED_CHARTED_INSERTION_PUBLIC_SOURCE, ALLOCATED_CHARTED_INSERTION_PUBLIC_GUARDS)
        check_group(COVERED_PAYLOAD_PUBLIC_SOURCE, COVERED_PAYLOAD_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_IMAGE_INDEX_PUBLIC_SOURCE, TRANSVERSAL_IMAGE_INDEX_PUBLIC_GUARDS)
        check_group(NATIVE_DATA_IMAGE_EXACT_PUBLIC_SOURCE, NATIVE_DATA_IMAGE_EXACT_PUBLIC_GUARDS)
        check_group(ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, ORDERED_PRIMITIVE_DATA_IMAGE_PUBLIC_GUARDS)
        check_group(PRIMITIVE_DATA_IMAGE_PUBLIC_SOURCE, PRIMITIVE_DATA_IMAGE_PUBLIC_GUARDS)
        check_group(INDEXED_ORDERED_PUBLIC_SOURCE, INDEXED_ORDERED_PUBLIC_GUARDS)
        check_group(IDENTITY_OBSERVATION_PUBLIC_SOURCE, IDENTITY_OBSERVATION_PUBLIC_GUARDS)
        check_group(ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_SOURCE, ATLAS_MAP_OWNER_AGREEMENT_PUBLIC_GUARDS)
        check_group(CHARTER_UNIT_COMPONENT_PUBLIC_SOURCE, CHARTER_UNIT_COMPONENT_PUBLIC_GUARDS)
        check_group(CHARTER_UNIT_ACTION_PUBLIC_SOURCE, CHARTER_UNIT_ACTION_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_RELABEL_PUBLIC_SOURCE, TRANSPOSAL_RELABEL_PUBLIC_GUARDS)
        check_group(CHARTER_UNIT_ORDERED_PUBLIC_SOURCE, CHARTER_UNIT_ORDERED_PUBLIC_GUARDS)
        check_group(ACCEPTED_INSERTION_PUBLIC_SOURCE, ACCEPTED_INSERTION_PUBLIC_GUARDS)
        check_group(IDENTITY_PAYLOAD_PUBLIC_SOURCE, IDENTITY_PAYLOAD_PUBLIC_GUARDS)
        check_group(COMPOSITE_PAYLOAD_PUBLIC_SOURCE, COMPOSITE_PAYLOAD_PUBLIC_GUARDS)
        check_group(NORMALIZED_PAYLOAD_PUBLIC_SOURCE, NORMALIZED_PAYLOAD_PUBLIC_GUARDS)
        check_group(ACTION_IMAGE_PUBLIC_SOURCE, ACTION_IMAGE_PUBLIC_GUARDS)
        check_group(MATERIALIZED_IMAGE_PUBLIC_SOURCE, MATERIALIZED_IMAGE_PUBLIC_GUARDS)
        check_group(ATLAS_MAP_INDEX_PUBLIC_SOURCE, ATLAS_MAP_INDEX_PUBLIC_GUARDS)
        check_group(CHARTER_UNIT_IMAGE_PUBLIC_SOURCE, CHARTER_UNIT_IMAGE_PUBLIC_GUARDS)
        check_group(CHARTER_UNIT_COVERED_PUBLIC_SOURCE, CHARTER_UNIT_COVERED_PUBLIC_GUARDS)
        check_group(CHARTER_UNIT_ASSEMBLY_PUBLIC_SOURCE, CHARTER_UNIT_ASSEMBLY_PUBLIC_GUARDS)
        check_group(CHARTER_COUNIT_IMAGE_PUBLIC_SOURCE, CHARTER_COUNIT_IMAGE_PUBLIC_GUARDS)
        check_group(COVERED_OBSERVATION_PUBLIC_SOURCE, COVERED_OBSERVATION_PUBLIC_GUARDS)
        check_group(COVERED_IMAGE_PUBLIC_SOURCE, COVERED_IMAGE_PUBLIC_GUARDS)
        check_group(COVERED_MORPHISM_APPLICATION_PUBLIC_SOURCE, COVERED_MORPHISM_APPLICATION_PUBLIC_GUARDS)
        check_group(TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_SOURCE, TRANSVERSAL_IMAGE_NORMALIZATION_PUBLIC_GUARDS)
        check_group(CHARTER_COUNIT_ASSEMBLY_PUBLIC_SOURCE, CHARTER_COUNIT_ASSEMBLY_PUBLIC_GUARDS)
        check_group(CHARTER_LOWER_PUBLIC_SOURCE, CHARTER_LOWER_PUBLIC_GUARDS)
        check_group(CHARTER_COUNIT_NORMALIZED_PUBLIC_SOURCE, CHARTER_COUNIT_NORMALIZED_PUBLIC_GUARDS)
        check_group(CHARTER_COUNIT_ORDERED_DATA_PUBLIC_SOURCE, CHARTER_COUNIT_ORDERED_DATA_PUBLIC_GUARDS)
        check_group(CHARTER_COUNIT_COVERAGE_PUBLIC_SOURCE, CHARTER_COUNIT_COVERAGE_PUBLIC_GUARDS)
        check_group(CHARTER_COUNIT_PUBLIC_SOURCE, CHARTER_COUNIT_PUBLIC_GUARDS)
        check_group(PRIMITIVE_MORPHISM_SOURCE.read_text(), PRIMITIVE_MORPHISM_STORAGE_GUARDS)
        check_group(PRIMITIVE_MORPHISM_PUBLIC_SOURCE, PRIMITIVE_MORPHISM_PUBLIC_GUARDS)
        check_group(TOTAL_MAP_PUBLIC_SOURCE, TOTAL_MAP_PUBLIC_GUARDS)
        check_group(RANKED_DATA_PUBLIC_SOURCE, RANKED_DATA_PUBLIC_GUARDS)
        check_group(CHAINED_DATA_PUBLIC_SOURCE, CHAINED_DATA_PUBLIC_GUARDS)
        check_group(RANKED_ACTION_PUBLIC_SOURCE, RANKED_ACTION_PUBLIC_GUARDS)
        check_group(CHAINED_ACTION_PUBLIC_SOURCE, CHAINED_ACTION_PUBLIC_GUARDS)
        check_group(RANKED_PRESENTATION_PUBLIC_SOURCE, RANKED_PRESENTATION_PUBLIC_GUARDS)
        check_group(CHAINED_PRESENTATION_PUBLIC_SOURCE, CHAINED_PRESENTATION_PUBLIC_GUARDS)
        check_group(CHAINED_ASSEMBLY_PUBLIC_SOURCE, CHAINED_ASSEMBLY_PUBLIC_GUARDS)
        check_group(CHAINED_OWNER_PUBLIC_SOURCE, CHAINED_OWNER_PUBLIC_GUARDS)
        check_group(RANKED_OWNER_PUBLIC_SOURCE, RANKED_OWNER_PUBLIC_GUARDS)
        check_group(CHAINED_COVERAGE_PUBLIC_SOURCE, CHAINED_COVERAGE_PUBLIC_GUARDS)
        check_group(RANKED_COVERAGE_PUBLIC_SOURCE, RANKED_COVERAGE_PUBLIC_GUARDS)
        check_group(TWO_PAGE_COVERAGE_PUBLIC_SOURCE, TWO_PAGE_COVERAGE_PUBLIC_GUARDS)
        check_group(CHAINED_COALITION_PUBLIC_SOURCE, CHAINED_COALITION_PUBLIC_GUARDS)
        check_group(RANKED_COALITION_PUBLIC_SOURCE, RANKED_COALITION_PUBLIC_GUARDS)
        check_group(RANKED_COMPONENT_PUBLIC_SOURCE, RANKED_COMPONENT_PUBLIC_GUARDS)
        check_group(DOMINC_COMPONENT_PUBLIC_SOURCE, DOMINC_COMPONENT_PUBLIC_GUARDS)
        check_group(DOMINC_TRANSPORT_PUBLIC_SOURCE, DOMINC_TRANSPORT_PUBLIC_GUARDS)
        check_group(DOMINC_ACTION_PUBLIC_SOURCE, DOMINC_ACTION_PUBLIC_GUARDS)
        check_group(DOMINC_MAPPED_COMPONENT_PUBLIC_SOURCE, DOMINC_MAPPED_COMPONENT_PUBLIC_GUARDS)
        check_group(DOMINC_MORPHISM_PUBLIC_SOURCE, DOMINC_MORPHISM_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_ELEMENT_PUBLIC_SOURCE, TRANSPOSAL_ELEMENT_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_ACTION_PUBLIC_SOURCE, TRANSPOSAL_ACTION_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_OBJECTS_PUBLIC_SOURCE, TRANSPOSAL_OBJECTS_PUBLIC_GUARDS)
        check_group(ATLAS_WITNESS_PUBLIC_SOURCE, ATLAS_WITNESS_PUBLIC_GUARDS)
        check_group(ATLAS_OWNER_DATA_PUBLIC_SOURCE, ATLAS_OWNER_DATA_PUBLIC_GUARDS)
        check_group(COMPLETE_ACTION_PUBLIC_SOURCE, COMPLETE_ACTION_PUBLIC_GUARDS)
        check_group(IMAGE_OBJECT_PUBLIC_SOURCE, IMAGE_OBJECT_PUBLIC_GUARDS)
        check_group(IMAGE_DATA_PUBLIC_SOURCE, IMAGE_DATA_PUBLIC_GUARDS)
        check_group(COMPLETE_IMAGE_PUBLIC_SOURCE, COMPLETE_IMAGE_PUBLIC_GUARDS)
        check_group(NORMALIZED_DATA_PUBLIC_SOURCE, NORMALIZED_DATA_PUBLIC_GUARDS)
        check_group(COVERED_OWNER_PUBLIC_SOURCE, COVERED_OWNER_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_DATA_PUBLIC_SOURCE, TRANSPOSAL_DATA_PUBLIC_GUARDS)
        check_group(ORDERED_DATA_PUBLIC_SOURCE, ORDERED_DATA_PUBLIC_GUARDS)
        check_group(IDENTITY_OBJECT_PUBLIC_SOURCE, IDENTITY_OBJECT_PUBLIC_GUARDS)
        check_group(IDENTITY_HOM_PUBLIC_SOURCE, IDENTITY_HOM_PUBLIC_GUARDS)
        check_group(PRIMITIVE_HOM_PUBLIC_SOURCE, PRIMITIVE_HOM_PUBLIC_GUARDS)
        check_group(SYMBOLIC_COMPOSITION_PUBLIC_SOURCE, SYMBOLIC_COMPOSITION_PUBLIC_GUARDS)
        check_group(EXECUTION_AGREEMENT_PUBLIC_SOURCE, EXECUTION_AGREEMENT_PUBLIC_GUARDS)
        check_group(WITNESS_EQUALITY_PUBLIC_SOURCE, WITNESS_EQUALITY_PUBLIC_GUARDS)
        check_group(COMPOSITE_ACTION_PUBLIC_SOURCE, COMPOSITE_ACTION_PUBLIC_GUARDS)
        check_group(COMPOSITE_COMPONENT_PUBLIC_SOURCE, COMPOSITE_COMPONENT_PUBLIC_GUARDS)
        check_group(COMPOSITE_NATURALITY_PUBLIC_SOURCE, COMPOSITE_NATURALITY_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_HOM_COMPATIBILITY_SOURCE, TRANSPOSAL_HOM_COMPATIBILITY_GUARDS)
        check_group(TRANSPOSAL_INCLUSION_PUBLIC_SOURCE, TRANSPOSAL_INCLUSION_PUBLIC_GUARDS)
        check_group(TRANSPOSAL_NATIVE_PUBLIC_SOURCE, TRANSPOSAL_NATIVE_PUBLIC_GUARDS)
        check_group(ORDERED_TRANSPOSAL_PUBLIC_SOURCE, ORDERED_TRANSPOSAL_PUBLIC_GUARDS)
        check_group(ORDERED_COMPOSITION_PUBLIC_SOURCE, ORDERED_COMPOSITION_PUBLIC_GUARDS)
        check_group(STABLE_NORMALIZATION_PUBLIC_SOURCE, STABLE_NORMALIZATION_PUBLIC_GUARDS)
        check_group(STABLE_CODE_NORMALIZATION_PUBLIC_SOURCE, STABLE_CODE_NORMALIZATION_PUBLIC_GUARDS)
        check_group(STABLE_SCOPED_PUBLIC_SOURCE, STABLE_SCOPED_PUBLIC_GUARDS)
        check_group(COALIZING_PUBLIC_SOURCE, COALIZING_PUBLIC_GUARDS)
        check_group(COALIZING_OBSERVATION_SOURCE, COALIZING_OBSERVATION_GUARDS)
        check_group(COALIZING_LAWS_PUBLIC_SOURCE, COALIZING_LAWS_PUBLIC_GUARDS)
        check_group(MATERIALIZATION_PUBLIC_SOURCE, MATERIALIZATION_PUBLIC_GUARDS)
        check_group(IDENTITY_MORPHISM_PUBLIC_SOURCE, IDENTITY_MORPHISM_PUBLIC_GUARDS)
        check_group(PRIMITIVE_MORPHISM_SOURCE.read_text(), IDENTITY_MORPHISM_STORAGE_GUARDS)
        check_group(TRANSPOSAL_ACTION_CONSTRUCTION_SOURCE, TRANSPOSAL_ACTION_CONSTRUCTION_GUARDS)
        check_group(CHAINED_CANONICAL_PUBLIC_SOURCE, CHAINED_CANONICAL_PUBLIC_GUARDS)

        typing_guards = [
            ("module PublicCoveredGuard where\nimport AtlasCoveredPageElement (CoveredPageElement)\n",
             "covered carriers retain their Atlas owner",
             "proofGuard :: CoveredPageElement first s d -> CoveredPageElement second s d\nproofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            ("module PublicCoveredGuard where\nimport AtlasCoveredPageElement (CoveredPageElement)\n",
             "covered carriers retain their page owner",
             "proofGuard :: CoveredPageElement a first d -> CoveredPageElement a second d\nproofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            ("module PublicCoalitionGuard where\nimport Coalition.Element (CoalitionData)\n",
             "coalition carriers retain their Atlas owner",
             "proofGuard :: CoalitionData first s d -> CoalitionData second s d\nproofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            ("module PublicCoalitionGuard where\nimport Coalition.Element (CoalitionData)\n",
             "coalition carriers retain their page owner",
             "proofGuard :: CoalitionData a first d -> CoalitionData a second d\nproofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            ("module PublicChainedGuard where\nimport ChainedDominionAtlas\nimport Chain (Chain)\nimport Dominion (Dominion)\n",
             "chained Dominion construction cannot escape its owners",
             "proofGuard :: value -> Chain value -> Dominion value -> ChainedDominionAtlas chosen pages value\n"
             "proofGuard first values ranks = withChainedDominionAtlas first values ranks (\\owner -> owner)\n",
             ("Couldn't match type", "withChainedDominionAtlas")),
            ("module PublicChainedGuard where\nimport ChainedDominionAtlas\nimport Chain (Chain)\nimport Dominion (Dominion)\n",
             "chained Dominion Atlas owners cannot be coerced together",
             "proofGuard :: ChainedDominionAtlas first pages value -> ChainedDominionAtlas second pages value\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            ("module PublicChainedGuard where\nimport ChainedDominionAtlas\nimport Chain (Chain)\nimport Dominion (Dominion)\n",
             "chained Dominion pagination owners cannot be coerced together",
             "proofGuard :: ChainedDominionAtlas owner first value -> ChainedDominionAtlas owner second value\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            ("module PublicChainedCanonicalGuard where\nimport ChainedDominionAtlas\nimport Data.Proxy (Proxy)\n",
             "chained canonical construction cannot choose its owner scopes",
             "proofGuard :: CanonicalChainedDominion value => Proxy value -> ChainedDominionAtlas chosen pages value\n"
             "proofGuard _ = canonicalChainedDominionAtlas\n",
             ("Couldn't match type", "canonicalChainedDominionAtlas")),
            ("module PublicIndexedGuard where\nimport MapOperators.IndexedAtlasMap\nimport ChainedDominionAtlas (ChainedDominionAtlas)\n",
             "indexed Atlas elimination cannot escape its owners",
             "proofGuard :: IndexedAtlasMap value -> ChainedDominionAtlas chosen pages value\n"
             "proofGuard valueMap = withIndexedAtlas valueMap (\\owner -> owner)\n",
             ("Couldn't match type", "withIndexedAtlas")),
            ("module PublicRangeGuard where\nimport SuperEllipsisRange\n",
             "range elements cannot be coerced across owning ranges",
             "proofGuard :: SuperEllipsisRange target first -> SuperEllipsisRange target second -> SuperEllipsisRangeMember target first -> SuperEllipsisRangeMember target second\n"
             "proofGuard _ _ = coerce\n",
             ("Couldn't match type", "coerce")),

            (HASKELL / "src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs",
             "Dominion inclusion cannot escape its owner scope",
             "proofGuard :: Dominion value -> DominionAtlas chosen value\n"
             "proofGuard source = withDominionAtlas source (\\owner -> owner)\n",
             ("Couldn't match type", "withDominionAtlas")),
            (HASKELL / "src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs",
             "Dominion inclusion owners cannot be coerced together",
             "proofGuard :: DominionAtlas first value -> DominionAtlas second value\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (ATLAS_CONSTRUCTION_SOURCE, "fixed Atlas construction cannot choose its output scope",
             "proofGuard :: AtlasConstruction recipe s d o f => Proxy recipe -> Atlas chosen s d o f\n"
             "proofGuard = constructAtlas\n",
             ("Couldn't match type", "FixedAtlasScope")),
            (ATLAS_CONSTRUCTION_SOURCE, "fixed Atlas construction retains its recipe identity",
             "proofGuard :: Atlas (FixedAtlasScope first s d o f) s d o f -> Atlas (FixedAtlasScope second s d o f) s d o f\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (RANKED_DOMINION_SOURCE, "ranked Dominion construction cannot escape its owner scope",
             "proofGuard :: Dominion value -> RankedDominionAtlas chosen value\n"
             "proofGuard source = withRankedDominionAtlas source (\\owner -> owner)\n",
             ("Couldn't match type", "withRankedDominionAtlas")),
            (RANKED_DOMINION_SOURCE, "ranked Dominion owners cannot be coerced together",
             "proofGuard :: RankedDominionAtlas first value -> RankedDominionAtlas second value\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (PAGINATION_API_SOURCE, "generative pagination cannot escape its owner scope",
             "proofGuard :: Folio o f -> Pagination s o f\n"
             "proofGuard pages = pagination pages (\\value -> value)\n",
             ("Couldn't match type", "pagination")),
            (PAGE_CONSTRUCTION_SOURCE, "fixed page construction cannot choose its output scope",
             "proofGuard :: PageElementsConstruction recipe o f => Proxy recipe -> PageElements chosen o f\n"
             "proofGuard = constructPageElements\n",
             ("Couldn't match type", "ConstructedPageElementsScope")),
            (PAGE_CONSTRUCTION_SOURCE, "fixed page construction retains its recipe identity",
             "proofGuard :: PageElements (ConstructedPageElementsScope first o f) o f -> PageElements (ConstructedPageElementsScope second o f) o f\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (PAGINATION_API_SOURCE, "pagination assembly cannot change the occurrence owner",
             "proofGuard :: PageElements source o f -> Pagination target o f\n"
             "proofGuard = paginationFromPageElements\n",
             ("Couldn't match type", "paginationFromPageElements")),
            (ATLAS_CONSTRUCTION_SOURCE, "stable construction cannot choose its output scope",
             "proofGuard :: AtlasDataConstruction construction => Atlas a s d o f -> Atlas chosen s (construction a s d) o f\n"
             "proofGuard = constructAtlasData\n",
             ("Couldn't match type", "ConstructedAtlasScope")),
            (ATLAS_CONSTRUCTION_SOURCE, "construction scope retains its recipe identity",
             "proofGuard :: Atlas (ConstructedAtlasScope first a s d) s payload o f -> Atlas (ConstructedAtlasScope second a s d) s payload o f\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (ATLAS_CONSTRUCTION_SOURCE, "construction scope retains its original owner",
             "proofGuard :: Atlas (ConstructedAtlasScope recipe first s d) s payload o f -> Atlas (ConstructedAtlasScope recipe second s d) s payload o f\n"
             "proofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (MERGE_SOURCE, "merge datums retain their cell identity",
             "proofGuard :: AtlasMergeDatum source -> AtlasMergeDatum target\nproofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (SEQUENCE_SOURCE, "sequence datums retain their cell identity",
             "proofGuard :: AtlasSequenceDatum source -> AtlasSequenceDatum target\nproofGuard = coerce\n",
             ("Couldn't match type", "coerce")),
            (ATLAS_PRESENTATION_SOURCE, "Atlas presentation allocation keeps its scope generative",
             "proofGuard :: AtlasPresentation s d o f -> Atlas a s d o f\n"
             "proofGuard presentation = withAtlasPresentation presentation (\\value -> value)\n",
             ("Couldn't match type", "withAtlasPresentation")),
        ]
        for source_path, description, guard, diagnostics in typing_guards:
            if pattern and not re.search(pattern, description):
                continue
            compiler_calls += 1
            if dry_run:
                print(f"Would check isolated type guard: {description}")
                checked += 1
                continue
            source = re.sub(r'#include "[^"]*LiquidPlugin.h"',
                            f'#include "{HASKELL / "src/DatraCore/LiquidPlugin.h"}"',
                            source_path.read_text() if isinstance(source_path, Path) else source_path)
            if "coerce" in guard:
                source = re.sub(r"^import ", "import Data.Coerce (coerce)\nimport ", source, count=1, flags=re.M)
            target.write_text(source + "\n" + guard)
            result = subprocess.run(command + [str(target)], cwd=HASKELL, text=True, capture_output=True)
            output = result.stdout + result.stderr
            error_lines = re.findall(re.escape(str(target)) + r":(\d+):\d+: error:", output)
            if (result.returncode == 0 or not all(message in output for message in diagnostics)
                    or not any(int(line) > source.count("\n") for line in error_lines)):
                raise SystemExit(f"Type guard did not produce the required rejection: {description}\n{output}")
            print(f"Rejected invalid type use: {description}")
            checked += 1
    if checked == 0:
        raise SystemExit(f"No proof guards matched filter: {pattern!r}")
    print(f"{'Planned' if dry_run else 'Checked'} {checked} proof guards in {compiler_calls} compiler calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--filter", help="Run only guard descriptions matching this regular expression")
    parser.add_argument("--interface-dir", type=Path,
                        help="Prefer interfaces from a focused LiquidHaskell check")
    parser.add_argument("--batch-size", type=int, default=8,
                        help="Batch independent public guards, requiring a mismatch for every case (default: 8; 1 isolates all cases)")
    parser.add_argument("--dry-run", action="store_true", help="Report selected cases and compiler calls without running checks")
    arguments = parser.parse_args()
    run(arguments.filter, arguments.interface_dir, arguments.batch_size, arguments.dry_run)
