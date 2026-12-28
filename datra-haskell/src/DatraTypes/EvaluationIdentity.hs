-- | Deterministic structural identities for evaluation occurrences.
module DatraTypes.EvaluationIdentity
  ( EvaluationOrigin (..)
  , EvaluationIdentity (..)
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , childEvaluationIdentity
  , childIdentities
  ) where

import Numeric.Natural (Natural)

data EvaluationOrigin
  = StandaloneEvaluation
  | HostEvaluation
  | ModuleEvaluation FilePath
  | RewriteEvaluation EvaluationIdentity
  deriving (Eq, Ord, Show)

data EvaluationIdentity = EvaluationIdentity EvaluationOrigin [Natural]
  deriving (Eq, Ord, Show)

rootEvaluationIdentity :: EvaluationIdentity
rootEvaluationIdentity = EvaluationIdentity StandaloneEvaluation []

hostEvaluationIdentity :: EvaluationIdentity
hostEvaluationIdentity = EvaluationIdentity HostEvaluation []

moduleEvaluationIdentity :: FilePath -> EvaluationIdentity
moduleEvaluationIdentity path = EvaluationIdentity (ModuleEvaluation path) []

rewriteEvaluationIdentity :: EvaluationIdentity -> EvaluationIdentity
rewriteEvaluationIdentity identity = EvaluationIdentity (RewriteEvaluation identity) []

childEvaluationIdentity :: Natural -> EvaluationIdentity -> EvaluationIdentity
childEvaluationIdentity child (EvaluationIdentity owner ancestry) =
  EvaluationIdentity owner (ancestry <> [child])

childIdentities :: EvaluationIdentity -> [a] -> [(EvaluationIdentity, a)]
childIdentities identity =
  zipWith (\idx item -> (childEvaluationIdentity idx identity, item)) [0 ..]
