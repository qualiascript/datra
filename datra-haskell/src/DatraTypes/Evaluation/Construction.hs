-- | Total constructors for primitive evaluated Datra values.
module Evaluation.Construction
  ( makeNothing
  , makeNatural
  , makeInteger
  , makeIntegerLimit
  , makeIdentifierExpression
  , makeExplicit
  , makeExplicitValue
  , makeFormulation
  , makeSkip
  , mapFromInsertion
  ) where

import DatraOrdinal (Ordinal, finiteOrdinal, isZeroOrdinal)
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import Evaluation.Value
import IntegerRange.Encoding (integerSingletonInsertion)
import Numeric.Natural (Natural)
import NumericalOperators.NumericalOperand (someSuperEllipsis)
import SuperEllipsisValue
  ( canonicalSuperEllipsisValue
  , minimumSuperEllipsisValueRank
  )
import SuperEllipsisInsertion
  ( eraseSuperEllipsisInsertion
  , fullSomeSuperEllipsisInsertion
  , someSuperEllipsisInsertionOrderType
  , someSuperEllipsisInsertionPositionAt
  )

makeNatural :: Natural -> InterpretedValue
makeNatural value = makeExplicit NaturalOrigin (finiteOrdinal value)

-- | Canonical finite signed value. Nonnegative results retain their existing
-- natural representation; negative results use the complemented @Nat x 2@
-- insertion.
makeInteger :: Integer -> InterpretedValue
makeInteger integer
  | integer >= 0 = makeNatural (fromInteger integer)
  | otherwise =
      integerSingletonInsertion integer $ \valueInsertion ->
        let semantics = IntegerSemantics integer
            value =
              makeTotalAtlasMapValue
                (IntegerForm integer)
                (ValidInsertion (eraseSuperEllipsisInsertion valueInsertion))
                (singletonMap semantics value)
                semantics
        in value

-- | Canonical signed integer-limit value (finite integer, @-Infinity@, or @+Infinity@).
makeIntegerLimit :: IntegerLimit -> InterpretedValue
makeIntegerLimit NegativeInfinity = makeNegativeInfinity
makeIntegerLimit PositiveInfinity = makePositiveInfinity
makeIntegerLimit (FiniteInteger integer) = makeInteger integer

makeNegativeInfinity :: InterpretedValue
makeNegativeInfinity = value
  where
    semantics = IntegerLimitSemantics NegativeInfinity
    value = makeTotalAtlasMapValue
      (IntegerLimitForm NegativeInfinity)
      NoInsertion
      (singletonMap semantics value)
      semantics

makePositiveInfinity :: InterpretedValue
makePositiveInfinity = value
  where
    underlying = FormulationSemantics naturalFormulationLevel
    semantics = IntegerLimitSemantics PositiveInfinity
    value =
      makeTotalAtlasMapValue
        (FormulationForm (someSuperEllipsis 1))
        (ValidInsertion (fullSomeSuperEllipsisInsertion 0))
        (singletonMap underlying value)
        semantics

makeIdentifierExpression :: NonEmptyDatraString -> InterpretedValue
makeIdentifierExpression text = value
  where
    semantics = IdentifierExpressionSemantics text
    value =
      makeTotalAtlasMapValue
        (IdentifierExpressionForm text)
        NoInsertion
        (singletonMap semantics value)
        semantics

makeExplicit :: ExplicitOrigin -> Ordinal -> InterpretedValue
makeExplicit origin = explicitInterpretedValue . makeExplicitValue origin

makeExplicitValue :: ExplicitOrigin -> Ordinal -> EvaluatedExplicit
makeExplicitValue origin ordinalValue =
  canonicalSuperEllipsisValue ordinalValue $ \value ->
    EvaluatedExplicit level origin value
  where
    level = formulationLevelFromNatural (minimumSuperEllipsisValueRank ordinalValue)

explicitInterpretedValue :: EvaluatedExplicit -> InterpretedValue
explicitInterpretedValue explicitValue = value
  where
    (level, ordinalValue) = explicitOrdinal explicitValue
    insertion = explicitInsertion explicitValue
    semantics = ExplicitSemantics level ordinalValue
    valueMap = singletonMap semantics value
    value =
      makeTotalAtlasMapValue
        (ExplicitForm explicitValue)
        (ValidInsertion insertion)
        valueMap
        semantics

makeFormulation :: FormulationLevel -> InterpretedValue
makeFormulation level = value
  where
    levelNum = formulationLevelNumber level
    formulation = someSuperEllipsis levelNum
    insertion = fullSomeSuperEllipsisInsertion levelNum
    values =
      OrdinalSequence
        (someSuperEllipsisInsertionOrderType insertion)
        (\position -> do
          absolute <- someSuperEllipsisInsertionPositionAt insertion position
          pure (makeExplicit ComputedOrigin absolute))
    valueMap = InterpretedMap singleAtlasPage values
      (Right . ordinalSequenceValueAt values)
      [semantics]
    value =
      makeTotalAtlasMapValue
        (FormulationForm formulation)
        (ValidInsertion insertion)
        valueMap
        semantics
    semantics = FormulationSemantics level

-- | The positional skip marker stores Datra's rank-zero formulation while
-- retaining a distinct tag. Typing can therefore require @*@ to match only
-- @*@, while overload resolution can interpret it as an omitted slot.
makeSkip :: InterpretedValue
makeSkip =
  makeTotalMapValue
    (SkipForm payload)
    (interpretedInsertionCapability payload)
    ((interpretedMap payload)
      { interpretedMapComponents = [semantics]
      })
    IndeterminateInterpretedMapLength
    NoOrderedView
    semantics
  where
    payload = makeFormulation dotFormulationLevel
    semantics = SkipSemantics (interpretedSemantics payload)

mapFromInsertion
  :: SomeSuperEllipsisInsertion
  -> [ValueSemantics]
  -> InterpretedMap
mapFromInsertion insertion components =
  InterpretedMap
    (if isEmpty then emptyAtlasPages else singleAtlasPage)
    values
    (Right . ordinalSequenceValueAt values)
    (if isEmpty then [] else components)
  where
    values = OrdinalSequence
      (someSuperEllipsisInsertionOrderType insertion)
      (\position -> do
        absolute <- someSuperEllipsisInsertionPositionAt insertion position
        pure (makeExplicit ComputedOrigin absolute))
    isEmpty =
      isZeroOrdinal (someSuperEllipsisInsertionOrderType insertion)

-- | The distinguished absent value, rendered canonically as @Nothing : ()@.
makeNothing :: InterpretedValue
makeNothing = value
  where
    semantics = NothingSemantics
    value =
      makeTotalAtlasMapValue
        NothingForm
        NoInsertion
        emptyInterpretedMap
        semantics
