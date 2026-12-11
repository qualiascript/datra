-- | Internal decision type shared by specification procedures.
module Evaluation.Specification.Decision
  ( Decision (..)
  , StringImage (..)
  , mapStringImage
  , decideAll
  , decideAny
  , mapDecision
  , prependDecision
  ) where

data Decision proof
  = DecisionProved proof
  | DecisionRefuted
  | DecisionUndecidable
  deriving (Eq, Show, Functor)

-- | An image's decision procedure retains its own membership witness.
data StringImage witness = StringImage
  { finiteStringImageKeys :: Maybe [String]
  , stringImagePrefix :: String
  , stringImageSuffix :: String
  , stringImageRequiredLiterals :: [String]
  , stringImageAllowedCharacter :: Maybe (Char -> Bool)
  , selectStringImageMember :: String -> Decision witness
  }

mapStringImage :: (left -> right) -> StringImage left -> StringImage right
mapStringImage transform image = image
  { selectStringImageMember = mapDecision transform . selectStringImageMember image }

instance Functor StringImage where
  fmap = mapStringImage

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

isRefuted :: Decision proof -> Bool
isRefuted DecisionRefuted = True
isRefuted _ = False

isUndecidable :: Decision proof -> Bool
isUndecidable DecisionUndecidable = True
isUndecidable _ = False
