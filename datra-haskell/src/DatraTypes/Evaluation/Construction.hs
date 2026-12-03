-- | Total constructors for primitive evaluated Datra values.
module Evaluation.Construction
  ( makeNothing
  , makeNatural
  , makeInteger
  , makeAsciiString
  , makeIdentifierExpression
  , makeExplicit
  , makeExplicitValue
  , makeFormulation
  , makeSkip
  , mapFromInsertion
  ) where

import Data.Char (ord)
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (..)
  )
import DatraOrdinal (Ordinal, finiteOrdinal)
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
makeNatural value =
  withValuePresentation (ASTPresentation (EllipsisNatural value))
    (makeExplicit NaturalOrigin (finiteOrdinal value))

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
              makeSingletonInterpretedValue
                structuralDatraType
                (IntegerForm integer)
                (ValidInsertion (eraseSuperEllipsisInsertion valueInsertion))
                (singletonMap semantics value)
                TotalInterpretedMap
                semantics
        in withValuePresentation
          (ASTPresentation (Minus (EllipsisNatural (fromInteger (negate integer)))))
          value

-- | Construct the semantic two-page presentation of a nonempty ASCII string,
-- or the canonical empty presentation for an empty string.
makeAsciiString :: String -> InterpretedValue
makeAsciiString characters = value
  where
    characterValues =
      map (makeNatural . fromIntegral . ord) characters
    finalValues =
      foldl'
        appendOrdinalOrderedValues
        emptyOrdinalOrderedValues
        (map singletonOrdinalOrderedValues characterValues)
    semantics = AsciiStringSemantics characters
    valueMap =
      InterpretedMap
        (if null characters then 0 else 2)
        finalValues
        (Right . ordinalOrderedValueAt finalValues)
        [semantics]
    value = withValuePresentation
      (ASTPresentation (AsciiStringLiteral characters))
      (makeSingletonInterpretedValue
        structuralDatraType
        (AsciiStringForm characters)
        NoInsertion
        valueMap
        TotalInterpretedMap
        semantics)

makeIdentifierExpression :: SimpleIdentifierString -> InterpretedValue
makeIdentifierExpression identifier@(SimpleIdentifierString name) = value
  where
    semantics = IdentifierExpressionSemantics name
    value = withValuePresentation
      (ASTPresentation
        (IdentifierExpression (IdentifierReference identifier)))
      (makeSingletonInterpretedValue
        structuralDatraType
        (IdentifierExpressionForm identifier)
        NoInsertion
        (singletonMap semantics value)
        TotalInterpretedMap
        semantics)

makeExplicit :: ExplicitOrigin -> Ordinal -> InterpretedValue
makeExplicit origin = explicitInterpretedValue . makeExplicitValue origin

makeExplicitValue :: ExplicitOrigin -> Ordinal -> EvaluatedExplicit
makeExplicitValue origin ordinalValue =
  canonicalSuperEllipsisValue ordinalValue $ \value ->
    EvaluatedExplicit level origin value
  where
    level = minimumSuperEllipsisValueRank ordinalValue

explicitInterpretedValue :: EvaluatedExplicit -> InterpretedValue
explicitInterpretedValue explicitValue = value
  where
    (level, ordinalValue) = explicitOrdinal explicitValue
    insertion = explicitInsertion explicitValue
    semantics = ExplicitSemantics level ordinalValue
    valueMap = singletonMap semantics value
    value =
      makeSingletonInterpretedValue
        structuralDatraType
        (ExplicitForm explicitValue)
        (ValidInsertion insertion)
        valueMap
        TotalInterpretedMap
        semantics

makeFormulation :: Natural -> InterpretedValue
makeFormulation level = value
  where
    formulation = someSuperEllipsis level
    insertion = fullSomeSuperEllipsisInsertion level
    values =
      OrdinalOrderedValues
        (someSuperEllipsisInsertionOrderType insertion)
        (\position -> do
          absolute <- someSuperEllipsisInsertionPositionAt insertion position
          pure (makeExplicit ComputedOrigin absolute))
    valueMap = InterpretedMap 1 values
      (Right . ordinalOrderedValueAt values)
      [semantics]
    value =
      makeSingletonInterpretedValue
        structuralDatraType
        (FormulationForm formulation)
        (ValidInsertion insertion)
        valueMap
        TotalInterpretedMap
        semantics
    semantics = FormulationSemantics level

-- | The positional skip marker stores Datra's rank-zero formulation while
-- retaining a distinct tag. Typing can therefore require @*@ to match only
-- @*@, while overload resolution can interpret it as an omitted slot.
makeSkip :: InterpretedValue
makeSkip = withValuePresentation (ASTPresentation Skip)
  (makeInterpretedValue
    (interpretedDatraType payload)
    (SkipForm payload)
    (interpretedInsertionCapability payload)
    ((interpretedMap payload)
      { interpretedMapComponents = [semantics]
      })
    (interpretedAtlasMapFederation payload)
    TotalInterpretedMap
    IndeterminateInterpretedMapLength
    semantics)
  where
    payload = makeFormulation 0
    semantics = SkipSemantics (interpretedSemantics payload)

mapFromInsertion
  :: SomeSuperEllipsisInsertion
  -> [ValueSemantics]
  -> InterpretedMap
mapFromInsertion insertion components =
  InterpretedMap
    (if isEmpty then 0 else 1)
    values
    (Right . ordinalOrderedValueAt values)
    (if isEmpty then [] else components)
  where
    values = OrdinalOrderedValues
      (someSuperEllipsisInsertionOrderType insertion)
      (\position -> do
        absolute <- someSuperEllipsisInsertionPositionAt insertion position
        pure (makeExplicit ComputedOrigin absolute))
    isEmpty =
      someSuperEllipsisInsertionOrderType insertion == finiteOrdinal 0

-- | The distinguished absent value, rendered canonically as @Nothing : ()@.
makeNothing :: InterpretedValue
makeNothing = value
  where
    semantics = OptionalAbsentSemantics
    value = withValuePresentation (ASTPresentation NothingLiteral)
      (makeSingletonInterpretedValue
        structuralDatraType
        NothingForm
        NoInsertion
        emptyInterpretedMap
        TotalInterpretedMap
        semantics)
