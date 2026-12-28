-- | Deterministic structural identities for evaluation occurrences.
--
-- Evaluation in Datra is pure and lazy, so child identities form a deterministic
-- tree of opaque 'SlotIndex' steps. Callers never construct raw integer offsets:
-- fixed sub-evaluations fork disjoint identities via 'forkIdentities' and
-- positional collections/telescopes branch via 'slotEvaluationIdentity' or
-- 'indexedEvaluationIdentities'.
module DatraTypes.EvaluationIdentity
  ( EvaluationOrigin (..)
  , EvaluationIdentity
  , IdentityFork ((:&))
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , forkIdentities
  , slotEvaluationIdentity
  , indexedEvaluationIdentities
  ) where

import DatraLanguage.SlotIndex
  ( SlotIndex
  , indexedSlots
  , nextSlot
  , retagSlot
  , zeroSlot
  )

data EvaluationOrigin
  = StandaloneEvaluation
  | HostEvaluation
  | ModuleEvaluation FilePath
  | RewriteEvaluation EvaluationIdentity
  deriving (Eq, Ord, Show)

data EvaluationSlotTag

data EvaluationIdentity =
  EvaluationIdentity EvaluationOrigin [SlotIndex EvaluationSlotTag]
  deriving (Eq, Ord, Show)

-- | A total, infinite stream of mutually disjoint child identities under one
-- parent identity. Pattern-matching @a :& b :& _ = forkIdentities identity@ is
-- exhaustive and requires no manual numbering.
data IdentityFork = !EvaluationIdentity :& IdentityFork
infixr 5 :&

rootEvaluationIdentity :: EvaluationIdentity
rootEvaluationIdentity = EvaluationIdentity StandaloneEvaluation []

hostEvaluationIdentity :: EvaluationIdentity
hostEvaluationIdentity = EvaluationIdentity HostEvaluation []

moduleEvaluationIdentity :: FilePath -> EvaluationIdentity
moduleEvaluationIdentity path = EvaluationIdentity (ModuleEvaluation path) []

rewriteEvaluationIdentity :: EvaluationIdentity -> EvaluationIdentity
rewriteEvaluationIdentity identity = EvaluationIdentity (RewriteEvaluation identity) []

slotEvaluationIdentity :: SlotIndex tag -> EvaluationIdentity -> EvaluationIdentity
slotEvaluationIdentity slot (EvaluationIdentity owner ancestry) =
  EvaluationIdentity owner (ancestry <> [retagSlot slot])

forkIdentities :: EvaluationIdentity -> IdentityFork
forkIdentities identity = go zeroSlot
  where
    go slot = slotEvaluationIdentity slot identity :& go (nextSlot slot)

indexedEvaluationIdentities :: EvaluationIdentity -> [a] -> [(EvaluationIdentity, a)]
indexedEvaluationIdentities identity items =
  [(slotEvaluationIdentity slot identity, item) | (slot, item) <- indexedSlots items]
