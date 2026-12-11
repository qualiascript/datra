-- | Internal decision type shared by specification procedures.
module Evaluation.Specification.Decision
  ( Decision (..)
  , StringImage (..)
  , mapStringImage
  , DomainWitness (..)
  , domainWitnessRepresentative
  , domainWitnessDistinctPair
  , domainWitnessMembers
  , domainWitnessFromList
  , unionDomainWitness
  , concatDomainWitness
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

-- | Cardinality-preserving witness evidence for a federation or domain without
-- enumerating open families. Distinguishes provably empty, provably singleton,
-- provably multi-member, inhabited-with-unknown-cardinality (e.g. a concrete
-- alternative unioned with an opaque federation), and unknown domains.
data DomainWitness value
  = DomainEmpty
  | DomainSingleton value
  | DomainMultiple value value
  | DomainInhabited value
  | DomainUnknown
  deriving (Eq, Show, Functor)

domainWitnessRepresentative :: DomainWitness value -> Maybe value
domainWitnessRepresentative witness = case witness of
  DomainSingleton value -> Just value
  DomainMultiple value _ -> Just value
  DomainInhabited value -> Just value
  DomainEmpty -> Nothing
  DomainUnknown -> Nothing

domainWitnessDistinctPair :: DomainWitness value -> Maybe (value, value)
domainWitnessDistinctPair (DomainMultiple first second) = Just (first, second)
domainWitnessDistinctPair _ = Nothing

domainWitnessMembers :: DomainWitness value -> [value]
domainWitnessMembers witness = case witness of
  DomainEmpty -> []
  DomainSingleton value -> [value]
  DomainMultiple first second -> [first, second]
  DomainInhabited value -> [value]
  DomainUnknown -> []

domainWitnessFromList :: (value -> value -> Bool) -> [value] -> DomainWitness value
domainWitnessFromList sameValue = go
  where
    go [] = DomainEmpty
    go (first : rest) = case filter (not . sameValue first) rest of
      [] -> DomainSingleton first
      second : _ -> DomainMultiple first second

unionDomainWitness
  :: (value -> value -> Bool)
  -> DomainWitness value
  -> DomainWitness value
  -> DomainWitness value
unionDomainWitness sameValue left right = case (left, right) of
  (DomainEmpty, other) -> other
  (other, DomainEmpty) -> other
  (DomainMultiple a b, _) -> DomainMultiple a b
  (_, DomainMultiple a b) -> DomainMultiple a b
  (DomainSingleton a, DomainSingleton b)
    | sameValue a b -> DomainSingleton a
    | otherwise -> DomainMultiple a b
  (DomainSingleton a, DomainInhabited b)
    | sameValue a b -> DomainInhabited a
    | otherwise -> DomainMultiple a b
  (DomainInhabited a, DomainSingleton b)
    | sameValue a b -> DomainInhabited a
    | otherwise -> DomainMultiple a b
  (DomainInhabited a, DomainInhabited b)
    | sameValue a b -> DomainInhabited a
    | otherwise -> DomainMultiple a b
  (DomainSingleton a, DomainUnknown) -> DomainInhabited a
  (DomainUnknown, DomainSingleton b) -> DomainInhabited b
  (DomainInhabited a, DomainUnknown) -> DomainInhabited a
  (DomainUnknown, DomainInhabited b) -> DomainInhabited b
  (DomainUnknown, DomainUnknown) -> DomainUnknown

concatDomainWitness
  :: (left -> right -> combined)
  -> (combined -> combined -> Bool)
  -> DomainWitness left
  -> DomainWitness right
  -> DomainWitness combined
concatDomainWitness combine sameCombined left right = case (left, right) of
  (DomainEmpty, _) -> DomainEmpty
  (_, DomainEmpty) -> DomainEmpty
  (DomainUnknown, _) -> DomainUnknown
  (_, DomainUnknown) -> DomainUnknown
  (DomainSingleton a, DomainSingleton b) -> DomainSingleton (combine a b)
  (DomainMultiple a1 a2, other)
    | Just b <- domainWitnessRepresentative other ->
        let c1 = combine a1 b
            c2 = combine a2 b
        in if sameCombined c1 c2
          then DomainInhabited c1
          else DomainMultiple c1 c2
  (other, DomainMultiple b1 b2)
    | Just a <- domainWitnessRepresentative other ->
        let c1 = combine a b1
            c2 = combine a b2
        in if sameCombined c1 c2
          then DomainInhabited c1
          else DomainMultiple c1 c2
  (leftWitness, rightWitness)
    | Just a <- domainWitnessRepresentative leftWitness
    , Just b <- domainWitnessRepresentative rightWitness ->
        DomainInhabited (combine a b)
  _ -> DomainUnknown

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
