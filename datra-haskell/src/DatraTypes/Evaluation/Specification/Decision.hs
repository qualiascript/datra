-- | Internal decision type shared by specification procedures.
module Evaluation.Specification.Decision
  ( Decision (..)
  , decisionProved
  , decisionRefuted
  , decisionNotRefuted
  , decideAll
  , decideAny
  , mapDecision
  , prependDecision
  ) where

data Decision proof
  = DecisionProved proof
  | DecisionRefuted
  | DecisionUndecidable
  deriving (Eq, Show)

instance Functor Decision where
  fmap = mapDecision

instance Semigroup proof => Semigroup (Decision proof) where
  DecisionRefuted <> _ = DecisionRefuted
  _ <> DecisionRefuted = DecisionRefuted
  DecisionUndecidable <> _ = DecisionUndecidable
  _ <> DecisionUndecidable = DecisionUndecidable
  DecisionProved left <> DecisionProved right = DecisionProved (left <> right)

instance Monoid proof => Monoid (Decision proof) where
  mempty = DecisionProved mempty

decideAll :: [Decision proof] -> Decision [proof]
decideAll decisions
  | any isRefuted decisions = DecisionRefuted
  | any isUndecidable decisions = DecisionUndecidable
  | otherwise = DecisionProved [proof | DecisionProved proof <- decisions]

decideAny :: [Decision proof] -> Decision proof
decideAny decisions =
  case [proof | DecisionProved proof <- decisions] of
    proof : _ -> DecisionProved proof
    []
      | any isUndecidable decisions -> DecisionUndecidable
      | otherwise -> DecisionRefuted

mapDecision :: (left -> right) -> Decision left -> Decision right
mapDecision transform decision =
  case decision of
    DecisionProved proof -> DecisionProved (transform proof)
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable -> DecisionUndecidable

prependDecision
  :: Decision value
  -> Decision [value]
  -> Decision [value]
prependDecision (DecisionProved value) (DecisionProved values) =
  DecisionProved (value : values)
prependDecision DecisionRefuted _ = DecisionRefuted
prependDecision _ DecisionRefuted = DecisionRefuted
prependDecision _ _ = DecisionUndecidable

decisionProved :: Decision proof -> Bool
decisionProved (DecisionProved _) = True
decisionProved _ = False

decisionRefuted :: Decision proof -> Bool
decisionRefuted = isRefuted

decisionNotRefuted :: Decision proof -> Bool
decisionNotRefuted = not . isRefuted

isRefuted :: Decision proof -> Bool
isRefuted DecisionRefuted = True
isRefuted _ = False

isUndecidable :: Decision proof -> Bool
isUndecidable DecisionUndecidable = True
isUndecidable _ = False
