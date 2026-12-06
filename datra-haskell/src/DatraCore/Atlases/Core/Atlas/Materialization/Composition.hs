{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ embed AtlasEquality * as TypeEquality @-}

-- | Structural materialization laws independent of dependent image evaluation.
module Atlas.Materialization.Composition
  ( materializedHomComposition, withAtlasHomComposition
  , identityHomWithEquality, homIdentityNode
  , symbolicIdentityLeft, symbolicIdentityRight, symbolicIdentityTarget
  , symbolicCompositeTarget, symbolicHomAssociativity
  , symbolicAtlasIdentityLeft, symbolicAtlasIdentityRight ) where

import Atlas.Morphism.Internal
  ( AtlasHom (..), AtlasEquality (..), atlasHomSize, composeAtlasHoms
  , materializeAtlasHom, targetAtlasWitness, composeAtlasMorphisms, symbolicHomTargetOwner
  , identityAtlasHom, symbolicHomSourceOwner )
import Atlas.Witness (AtlasWitness, atlasWitnessOwnersEqual)
import Data.Type.Equality ((:~:) (Refl))

-- | Expose the exact composite fold without exposing raw constructors to clients.
-- ALIGN: ATLASHOM-RAW-COMPOSITE-MATERIALIZATION.
{-@ materializedHomComposition :: witness:AtlasWitness source
      -> second:AtlasHom middle target -> first:AtlasHom source middle
      -> {materializeAtlasHom witness (CompositeAtlasHom second first)
           == composeAtlasMorphisms (materializeAtlasHom (targetAtlasWitness witness first) second)
                (materializeAtlasHom witness first)} @-}
materializedHomComposition :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
materializedHomComposition _ _ _ = ()

-- | Construct only the identity authorized by genuine type-equality evidence.
-- ALIGN: ATLASHOM-IDENTITY-WITH-EQUALITY.
{-@ reflect identityHomWithEquality @-}
{-@ identityHomWithEquality :: equality:AtlasEquality source target
      -> {hom:AtlasHom source target | hom == IdentityAtlasHom equality && homIdentityNode hom} @-}
identityHomWithEquality :: AtlasEquality source target -> AtlasHom source target
identityHomWithEquality = IdentityAtlasHom

-- | Inspect the normalizer's actual case, retaining the recursion measure and
-- the exact resulting syntax. Identity cases retain their type equality.
{-@ predicate RawHomComposition H S F = H == CompositeAtlasHom S F @-}
-- ALIGN: ATLASHOM-COMPOSITION-ELIMINATION.
{-@ withAtlasHomComposition :: forall <p :: result -> Bool>.
      first:AtlasHom source middle -> second:AtlasHom middle target
      -> (equality:{AtlasEquality source middle | first == identityHomWithEquality equality
           && not (homIdentityNode second)} -> result<p>)
      -> (equality:{AtlasEquality middle target | second == identityHomWithEquality equality} -> result<p>)
      -> (equation:{composeAtlasHoms second first == CompositeAtlasHom second first} -> result<p>)
      -> (forall inner.
           step:{AtlasHom inner middle | atlasHomSize step < atlasHomSize first}
           -> start:{AtlasHom source inner | atlasHomSize start < atlasHomSize first
                && first == CompositeAtlasHom step start
                && composeAtlasHoms second first == CompositeAtlasHom (composeAtlasHoms second step) start}
           -> result<p>)
      -> result<p> @-}
withAtlasHomComposition :: AtlasHom source middle -> AtlasHom middle target
  -> (AtlasEquality source middle -> result) -> (AtlasEquality middle target -> result)
  -> (() -> result)
  -> (forall inner. AtlasHom inner middle -> AtlasHom source inner -> result) -> result
withAtlasHomComposition _ (IdentityAtlasHom equality) _ useSecond _ _ = useSecond equality
withAtlasHomComposition (IdentityAtlasHom equality) _ useFirst _ _ _ = useFirst equality
withAtlasHomComposition (PrimitiveAtlasHom _ _ _) _ _ _ usePlain _ = usePlain ()
withAtlasHomComposition (CompositeAtlasHom step start) second _ _ _ useComposite =
  symbolicHomReassociate second step start `seq` useComposite step start

-- ALIGN: ATLASHOM-IDENTITY-NODE.
{-@ measure homIdentityNode @-}
homIdentityNode :: AtlasHom source target -> Bool
homIdentityNode (IdentityAtlasHom _) = True
homIdentityNode (PrimitiveAtlasHom _ _ _) = False
homIdentityNode (CompositeAtlasHom _ _) = False

{-@ symbolicHomReassociate :: second:{AtlasHom middle target | not (homIdentityNode second)}
      -> step:AtlasHom inner middle -> start:AtlasHom source inner
      -> {composeAtlasHoms second (CompositeAtlasHom step start)
           == CompositeAtlasHom (composeAtlasHoms second step) start} @-}
symbolicHomReassociate :: AtlasHom middle target -> AtlasHom inner middle -> AtlasHom source inner -> ()
symbolicHomReassociate (IdentityAtlasHom _) _ _ = ()
symbolicHomReassociate second@(PrimitiveAtlasHom _ _ _) step _ =
  case (symbolicHomTargetOwner second, symbolicHomTargetOwner step) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()
symbolicHomReassociate second@(CompositeAtlasHom _ _) step _ =
  case (symbolicHomTargetOwner second, symbolicHomTargetOwner step) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

-- ALIGN: ATLASHOM-IDENTITY-LEFT-SYNTAX.
{-@ symbolicIdentityLeft :: equality:AtlasEquality object object -> first:AtlasHom source object
      -> {composeAtlasHoms (IdentityAtlasHom equality) first == first} @-}
symbolicIdentityLeft :: AtlasEquality object object -> AtlasHom source object -> ()
symbolicIdentityLeft (AtlasEquality Refl) _ = ()

-- ALIGN: ATLASHOM-IDENTITY-RIGHT-SYNTAX.
{-@ symbolicIdentityRight :: equality:AtlasEquality object object
      -> second:AtlasHom object target
      -> {composeAtlasHoms second (IdentityAtlasHom equality) == second} @-}
symbolicIdentityRight :: AtlasEquality object object -> AtlasHom object target -> ()
symbolicIdentityRight equality second@(IdentityAtlasHom secondEquality) =
  rightIdentityEquality equality second secondEquality
symbolicIdentityRight (AtlasEquality Refl) (PrimitiveAtlasHom _ _ _) = ()
symbolicIdentityRight (AtlasEquality Refl) (CompositeAtlasHom _ _) = ()

{-@ symbolicIdentityEqualities :: first:AtlasEquality object object -> second:AtlasEquality object object
      -> {IdentityAtlasHom first == IdentityAtlasHom second} @-}
symbolicIdentityEqualities :: AtlasEquality object object -> AtlasEquality object object -> ()
symbolicIdentityEqualities (AtlasEquality Refl) (AtlasEquality Refl) = ()

{-@ type RightIdentityEqualityLaw object target = first:AtlasEquality object object
      -> second:AtlasHom object target
      -> equality:{AtlasEquality object target | second == identityHomWithEquality equality}
      -> {composeAtlasHoms second (IdentityAtlasHom first) == second} @-}
{-@ data RightIdentityEqualityProof object target = RightIdentityEqualityProof
      { rightIdentityEqualityLaw :: RightIdentityEqualityLaw object target } @-}
data RightIdentityEqualityProof object target = RightIdentityEqualityProof
  { rightIdentityEqualityLaw :: AtlasEquality object object -> AtlasHom object target -> AtlasEquality object target -> () }

rightIdentityEqualityProof :: forall object target. AtlasEquality object target -> RightIdentityEqualityProof object target
rightIdentityEqualityProof (AtlasEquality Refl) =
  (RightIdentityEqualityProof rawRightIdentityEquality :: RightIdentityEqualityProof object object)

{-@ rightIdentityEquality :: RightIdentityEqualityLaw object target @-}
rightIdentityEquality :: forall object target.
  AtlasEquality object object -> AtlasHom object target -> AtlasEquality object target -> ()
rightIdentityEquality first second equality =
  case rightIdentityEqualityProof @object @target equality of
    RightIdentityEqualityProof law -> law first second equality

{-@ rawRightIdentityEquality :: RightIdentityEqualityLaw object object @-}
rawRightIdentityEquality :: AtlasEquality object object -> AtlasHom object object -> AtlasEquality object object -> ()
rawRightIdentityEquality first _ equality =
  symbolicIdentityEqualities first equality `seq`
  symbolicIdentityLeft equality (IdentityAtlasHom first)

-- | The public identity constructor's existing owner/materialization facts
-- exclude primitive and composite nodes; no private constructor escapes.
{-@ predicate OwnerlessHomIdentity H = symbolicHomSourceOwner H == Nothing && symbolicHomMaterializesIdentity H @-}
{-@ ownerlessIdentityLeft :: identity:{AtlasHom object object | OwnerlessHomIdentity identity}
      -> first:AtlasHom source object -> {composeAtlasHoms identity first == first} @-}
ownerlessIdentityLeft :: AtlasHom object object -> AtlasHom source object -> ()
ownerlessIdentityLeft (PrimitiveAtlasHom _ _ _) _ = ()
ownerlessIdentityLeft (CompositeAtlasHom _ _) _ = ()
ownerlessIdentityLeft (IdentityAtlasHom equality) first = symbolicIdentityLeft equality first

{-@ ownerlessIdentityRight :: identity:{AtlasHom object object | OwnerlessHomIdentity identity}
      -> second:AtlasHom object target -> {composeAtlasHoms second identity == second} @-}
ownerlessIdentityRight :: AtlasHom object object -> AtlasHom object target -> ()
ownerlessIdentityRight (PrimitiveAtlasHom _ _ _) _ = ()
ownerlessIdentityRight (CompositeAtlasHom _ _) _ = ()
ownerlessIdentityRight (IdentityAtlasHom equality) second = symbolicIdentityRight equality second

-- ALIGN: ATLASHOM-CANONICAL-IDENTITY-LEFT.
{-@ opaque-reflect identityAtlasHom @-}
{-@ symbolicAtlasIdentityLeft :: first:AtlasHom source object
      -> {composeAtlasHoms identityAtlasHom first == first} @-}
symbolicAtlasIdentityLeft :: AtlasHom source object -> ()
symbolicAtlasIdentityLeft first = ownerlessIdentityLeft identityAtlasHom first

-- ALIGN: ATLASHOM-CANONICAL-IDENTITY-RIGHT.
{-@ symbolicAtlasIdentityRight :: second:AtlasHom object target
      -> {composeAtlasHoms second identityAtlasHom == second} @-}
symbolicAtlasIdentityRight :: AtlasHom object target -> ()
symbolicAtlasIdentityRight second = ownerlessIdentityRight identityAtlasHom second

-- | Nonidentity factors keep a composite node, including during reassociation.
{-@ symbolicNonidentityComposition :: second:{AtlasHom middle target | not (homIdentityNode second)}
      -> first:{AtlasHom source middle | not (homIdentityNode first)}
      -> {not (homIdentityNode (composeAtlasHoms second first))} @-}
symbolicNonidentityComposition :: AtlasHom middle target -> AtlasHom source middle -> ()
symbolicNonidentityComposition _ (IdentityAtlasHom _) = ()
symbolicNonidentityComposition (IdentityAtlasHom _) _ = ()
symbolicNonidentityComposition _ (PrimitiveAtlasHom _ _ _) = ()
symbolicNonidentityComposition second (CompositeAtlasHom step start) =
  symbolicHomReassociate second step start

{-@ predicate HomCompositionAssociative THIRD SECOND FIRST =
      composeAtlasHoms THIRD (composeAtlasHoms SECOND FIRST)
        == composeAtlasHoms (composeAtlasHoms THIRD SECOND) FIRST @-}

-- | The symbolic normalizer preserves reassociation as an exact syntax equation.
-- ALIGN: ATLASHOM-SYMBOLIC-ASSOCIATIVITY.
{-@ symbolicHomAssociativity :: third:AtlasHom next target -> second:AtlasHom middle next
      -> first:AtlasHom source middle -> {HomCompositionAssociative third second first} @-}
symbolicHomAssociativity :: AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> ()
symbolicHomAssociativity third@(IdentityAtlasHom equality) second first =
  associativeThirdIdentity third second first equality
symbolicHomAssociativity third second@(IdentityAtlasHom equality) first =
  associativeSecondIdentity third second first equality
symbolicHomAssociativity third second first = symbolicNonidentityAssociativity third second first

{-@ symbolicNonidentityAssociativity :: third:{AtlasHom next target | not (homIdentityNode third)}
      -> second:{AtlasHom middle next | not (homIdentityNode second)}
      -> first:AtlasHom source middle -> {HomCompositionAssociative third second first}
      / [atlasHomSize first] @-}
symbolicNonidentityAssociativity :: AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> ()
symbolicNonidentityAssociativity third second first@(IdentityAtlasHom equality) =
  associativeFirstIdentity third second first equality
symbolicNonidentityAssociativity third second first@(PrimitiveAtlasHom _ _ _) =
  symbolicNonidentityComposition third second `seq`
  symbolicPrimitiveComposition first second `seq`
  symbolicPrimitiveComposition first (composeAtlasHoms third second) `seq`
  symbolicHomReassociate third second first
symbolicNonidentityAssociativity third second (CompositeAtlasHom step start) =
  symbolicNonidentityComposition third second `seq`
  symbolicNonidentityAssociativity third second step `seq`
  symbolicHomReassociate second step start `seq`
  symbolicHomReassociate third (composeAtlasHoms second step) start `seq`
  symbolicHomReassociate (composeAtlasHoms third second) step start

-- | Expose the nonidentity/primitive case without opening an arbitrary arrow.
{-@ measure homPrimitiveNode @-}
homPrimitiveNode :: AtlasHom source target -> Bool
homPrimitiveNode (PrimitiveAtlasHom _ _ _) = True
homPrimitiveNode (IdentityAtlasHom _) = False
homPrimitiveNode (CompositeAtlasHom _ _) = False

{-@ symbolicPrimitiveComposition :: first:{AtlasHom source middle | homPrimitiveNode first}
      -> second:{AtlasHom middle target | not (homIdentityNode second)}
      -> {composeAtlasHoms second first == CompositeAtlasHom second first} @-}
symbolicPrimitiveComposition :: AtlasHom source middle -> AtlasHom middle target -> ()
symbolicPrimitiveComposition (IdentityAtlasHom _) _ = ()
symbolicPrimitiveComposition (CompositeAtlasHom _ _) _ = ()
symbolicPrimitiveComposition (PrimitiveAtlasHom _ _ _) (IdentityAtlasHom _) = ()
symbolicPrimitiveComposition (PrimitiveAtlasHom _ _ _) (PrimitiveAtlasHom _ _ _) = ()
symbolicPrimitiveComposition (PrimitiveAtlasHom _ _ _) (CompositeAtlasHom _ _) = ()

-- Transport the complete positional identity law before exposing its arguments.
{-@ type AssociativeThirdIdentityLaw source middle next target = third:AtlasHom next target
      -> second:AtlasHom middle next -> first:AtlasHom source middle
      -> equality:{AtlasEquality next target | third == identityHomWithEquality equality}
      -> {HomCompositionAssociative third second first} @-}
{-@ data AssociativeThirdIdentityProof source middle next target = AssociativeThirdIdentityProof
      { associativeThirdIdentityLaw :: AssociativeThirdIdentityLaw source middle next target } @-}
data AssociativeThirdIdentityProof source middle next target = AssociativeThirdIdentityProof
  { associativeThirdIdentityLaw :: AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality next target -> () }

associativeThirdIdentityProof :: forall source middle next target.
  AtlasEquality next target -> AssociativeThirdIdentityProof source middle next target
associativeThirdIdentityProof (AtlasEquality Refl) =
  (AssociativeThirdIdentityProof rawAssociativeThirdIdentity :: AssociativeThirdIdentityProof source middle next next)

{-@ associativeThirdIdentity :: AssociativeThirdIdentityLaw source middle next target @-}
associativeThirdIdentity :: forall source middle next target. AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality next target -> ()
associativeThirdIdentity third second first equality =
  case associativeThirdIdentityProof @source @middle @next @target equality of
    AssociativeThirdIdentityProof law -> law third second first equality

{-@ rawAssociativeThirdIdentity :: AssociativeThirdIdentityLaw source middle next next @-}
rawAssociativeThirdIdentity :: AtlasHom next next -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality next next -> ()
rawAssociativeThirdIdentity third second first equality =
  symbolicIdentityLeft equality (composeAtlasHoms second first) `seq`
  symbolicIdentityLeft equality second

-- Transport the complete positional identity law before exposing its arguments.
{-@ type AssociativeSecondIdentityLaw source middle next target = third:{AtlasHom next target | not (homIdentityNode third)}
      -> second:AtlasHom middle next -> first:AtlasHom source middle
      -> equality:{AtlasEquality middle next | second == identityHomWithEquality equality}
      -> {HomCompositionAssociative third second first} @-}
{-@ data AssociativeSecondIdentityProof source middle next target = AssociativeSecondIdentityProof
      { associativeSecondIdentityLaw :: AssociativeSecondIdentityLaw source middle next target } @-}
data AssociativeSecondIdentityProof source middle next target = AssociativeSecondIdentityProof
  { associativeSecondIdentityLaw :: AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality middle next -> () }

associativeSecondIdentityProof :: forall source middle next target.
  AtlasEquality middle next -> AssociativeSecondIdentityProof source middle next target
associativeSecondIdentityProof (AtlasEquality Refl) =
  (AssociativeSecondIdentityProof rawAssociativeSecondIdentity :: AssociativeSecondIdentityProof source middle middle target)

{-@ associativeSecondIdentity :: AssociativeSecondIdentityLaw source middle next target @-}
associativeSecondIdentity :: forall source middle next target. AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality middle next -> ()
associativeSecondIdentity third second first equality =
  case associativeSecondIdentityProof @source @middle @next @target equality of
    AssociativeSecondIdentityProof law -> law third second first equality

{-@ rawAssociativeSecondIdentity :: AssociativeSecondIdentityLaw source middle middle target @-}
rawAssociativeSecondIdentity :: AtlasHom middle target -> AtlasHom middle middle -> AtlasHom source middle -> AtlasEquality middle middle -> ()
rawAssociativeSecondIdentity third second first equality =
  symbolicIdentityLeft equality first `seq`
  symbolicIdentityRight equality third

-- Transport the complete positional identity law before exposing its arguments.
{-@ type AssociativeFirstIdentityLaw source middle next target = third:{AtlasHom next target | not (homIdentityNode third)}
      -> second:{AtlasHom middle next | not (homIdentityNode second)} -> first:AtlasHom source middle
      -> equality:{AtlasEquality source middle | first == identityHomWithEquality equality}
      -> {HomCompositionAssociative third second first} @-}
{-@ data AssociativeFirstIdentityProof source middle next target = AssociativeFirstIdentityProof
      { associativeFirstIdentityLaw :: AssociativeFirstIdentityLaw source middle next target } @-}
data AssociativeFirstIdentityProof source middle next target = AssociativeFirstIdentityProof
  { associativeFirstIdentityLaw :: AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality source middle -> () }

associativeFirstIdentityProof :: forall source middle next target.
  AtlasEquality source middle -> AssociativeFirstIdentityProof source middle next target
associativeFirstIdentityProof (AtlasEquality Refl) =
  (AssociativeFirstIdentityProof rawAssociativeFirstIdentity :: AssociativeFirstIdentityProof source source next target)

{-@ associativeFirstIdentity :: AssociativeFirstIdentityLaw source middle next target @-}
associativeFirstIdentity :: forall source middle next target. AtlasHom next target -> AtlasHom middle next -> AtlasHom source middle -> AtlasEquality source middle -> ()
associativeFirstIdentity third second first equality =
  case associativeFirstIdentityProof @source @middle @next @target equality of
    AssociativeFirstIdentityProof law -> law third second first equality

{-@ rawAssociativeFirstIdentity :: AssociativeFirstIdentityLaw source source next target @-}
rawAssociativeFirstIdentity :: AtlasHom next target -> AtlasHom source next -> AtlasHom source source -> AtlasEquality source source -> ()
rawAssociativeFirstIdentity third second first equality =
  symbolicNonidentityComposition third second `seq`
  symbolicIdentityRight equality second `seq`
  symbolicIdentityRight equality (composeAtlasHoms third second)

-- ALIGN: ATLASHOM-IDENTITY-TARGET-WITNESS.
{-@ symbolicIdentityTarget :: witness:AtlasWitness object -> equality:AtlasEquality object object
      -> {targetAtlasWitness witness (IdentityAtlasHom equality) == witness} @-}
symbolicIdentityTarget :: AtlasWitness object -> AtlasEquality object object -> ()
symbolicIdentityTarget witness equality =
  atlasWitnessOwnersEqual (targetAtlasWitness witness (IdentityAtlasHom equality)) witness

-- ALIGN: ATLASHOM-COMPOSITE-TARGET-WITNESS.
{-@ symbolicCompositeTarget :: witness:AtlasWitness source -> step:AtlasHom inner middle -> start:AtlasHom source inner
      -> {targetAtlasWitness witness (CompositeAtlasHom step start)
           == targetAtlasWitness (targetAtlasWitness witness start) step} @-}
symbolicCompositeTarget :: AtlasWitness source -> AtlasHom inner middle -> AtlasHom source inner -> ()
symbolicCompositeTarget witness step start =
  atlasWitnessOwnersEqual (targetAtlasWitness witness (CompositeAtlasHom step start))
    (targetAtlasWitness (targetAtlasWitness witness start) step)
