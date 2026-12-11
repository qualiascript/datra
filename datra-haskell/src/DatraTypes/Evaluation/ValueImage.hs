-- | Pure value-image inverse combinators, pushforward composition, and
-- pairwise disjointness proofs for canonical @val@ declarations.
module Evaluation.ValueImage
  ( projectDeclarationSourceName
  , presentCanonicalValue
  , makeDeclarationCanonicalEvidence
  , declarationCanonicalInverse
  , requireProvedValueImage
  , singletonValueImage
  , finiteExhaustiveValueImage
  , BranchSlotInverter (..)
  , constantSlotInverter
  , captureSlotInverter
  , contextualItSlotInverter
  , assignmentSlotInverter
  , dependentArgumentSlotInverter
  , specificationSlotInverter
  , coalizationSlotInverter
  , argumentativeProductSlotInverter
  , orderedProductSlotInverter
  , stringTemplateSlotInverter
  , numericalSlotInverter
  , composeInverseSlotInverter
  , finalizeBranchSlotInverter
  , finalizeFunctionSlotInverter
  , finiteExhaustiveFunctionInverse
  , functionInverseAsBranchProof
  , BranchImageCandidate (..)
  , sumValueImages
  , decideDescriptorDisjointness
  , descriptorCodomain
  -- Temporary primitive-insertion bridge for ad-hoc Haskell super-ellipsis
  -- range expressions prior to stdlib migration.
  , superEllipsisRangeInverse
  ) where

import Control.Monad (zipWithM)
import Data.List (nubBy)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import DatraLanguage.AST (Expression, SimpleIdentifierString (..))
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Arguments
  ( argumentativeMapMembers
  , makeArgumentativeMap
  , packPositionalArguments
  , unpackPositionalArguments
  , unpackPositionalArgumentsChecked
  )
import Evaluation.Coalization (coalizeValue)
import Evaluation.Construction
  ( makeAsciiString
  , makeExplicit
  , makeInteger
  , makeNatural
  )
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeEitherValue
  )
import Evaluation.Error
  ( DeclarationInjectivityFailure (..)
  , InterpretingError (..)
  , overloadFailureIsAmbiguous
  )
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Identifier (simpleIdentifierTypeValue)
import Evaluation.Numerical
  ( ConstantNumericalAnalysis (..)
  , ConstantNumericalOperation (..)
  , analyzeConstantNumericalOperation
  , integerLimitProjection
  , makeIntegerLimit
  , numericalOperationImpossibleError
  , requireFiniteInteger
  )
import Evaluation.OrdinalIndexedFamily
  ( OrdinalIndexedFamily (..)
  , OrdinalIndexedProductFamily (..)
  , ordinalIndexedValueFamily
  )
import Evaluation.Overload
  ( PreparedDependentSlotApplication (preparedDependentSlotValues)
  , argumentSchemaDomain
  , prepareDependentSlotApplication
  , prepareDependentSlotWitnesses
  , preparedDependentSlotsArgumentSchema
  , suppliedArgumentValue
  )
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Range
  ( boundedRangeValue
  , openMinusRangeValue
  , openPlusRangeValue
  , valuedIntegerRangeDownwardsValue
  , valuedIntegerRangeUpwardsValue
  , valuedIntegerRangeValue
  )
import Evaluation.Specification.Composition (selectFederationMember)
import Evaluation.Specification.Decision
  ( Decision (..)
  , DomainWitness (..)
  , StringImage (..)
  , domainWitnessFromList
  , domainWitnessRepresentative
  , unionDomainWitness
  )
import Evaluation.Specification.String (stringFederationWitness)
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.TemplateNames (canonicalTemplateText, templateOrdinalFamily)
import Evaluation.ToString (provedStringTemplateValue)
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange.Interval (NaturalRangeTarget (..))
import Numeric.Natural (Natural)
import SuperEllipsisRange.Description
  ( SuperEllipsisRangeDescription (..)
  , SuperEllipsisRangeTarget (..)
  )
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

projectDeclarationSourceName
  :: DeclarationSourceWitness
  -> Either InterpretingError String
projectDeclarationSourceName witness =
  canonicalTemplateText
    (preparedDeclarationTemplate (sourceWitnessBranch witness))
    (sourceWitnessValues witness)

presentCanonicalValue
  :: DeclarationCanonicalEvidence
  -> InterpretedValue
  -> Either InterpretingError (Decision String)
presentCanonicalValue canonical probe = do
  recovered <- recoverValueImageMember (canonicalValueImage canonical) probe
  case recovered of
    DecisionProved witness -> DecisionProved <$> projectDeclarationSourceName witness
    DecisionRefuted -> Right DecisionRefuted
    DecisionUndecidable -> Right DecisionUndecidable

makeDeclarationCanonicalEvidence
  :: DeclarationOccurrence
  -> DeclarationNameEvidence
  -> DeclarationValueImage
  -> (DeclarationSourceWitness -> Either InterpretingError InterpretedValue)
  -> DeclarationCanonicalEvidence
makeDeclarationCanonicalEvidence occurrence nameEvidence valueImage evaluateWitness =
  DeclarationCanonicalEvidence
    { canonicalNameEvidence = nameEvidence
    , canonicalValueImage = valueImage
    , canonicalRecoverValue = recoverValue
    }
  where
    recoverValue name = do
      selected <- declarationNameSelector nameEvidence name
      case selected of
        Nothing -> Right DecisionRefuted
        Just witness -> do
          payload <- evaluateWitness witness
          pure (DecisionProved
            (withCanonicalValueWitness
              (DeclarationCanonicalWitness occurrence witness (SimpleIdentifierString name))
              payload))

-- | Project a proved @val@ declaration's canonical evidence into the general
-- 'FunctionInverseEvidence' interface for composition inside other @val@s.
declarationCanonicalInverse
  :: DeclarationOccurrence
  -> DeclarationCanonicalEvidence
  -> (DeclarationSourceWitness -> Either InterpretingError InterpretedValue)
  -> FunctionInverseEvidence
declarationCanonicalInverse occurrence evidence evaluateWitness =
  FunctionInverseEvidence
    { inverseInsertionId = DeclarationInsertionId occurrence
    , inverseCodomain = codomain
    , inverseRecoverInput = \probe -> do
        recovered <- recoverValueImageMember image probe
        case recovered of
          DecisionRefuted -> Right DecisionRefuted
          DecisionUndecidable -> Right DecisionUndecidable
          DecisionProved witness ->
            Right (DecisionProved (packPositionalArguments (sourceWitnessValues witness)))
    , inverseApplyInput = \packed -> do
        branches <- declarationPreparedBranches (canonicalNameEvidence evidence)
        case branches of
          [single] ->
            case unpackFunctionArgForCaptures (preparedDeclarationCaptures single) packed of
              Just values -> evaluateWitness (DeclarationSourceWitness 0 single values)
              Nothing -> Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable Nothing))
          _ -> Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable Nothing))
    }
  where
    image = canonicalValueImage evidence
    codomain = case map descriptorCodomain (valueImageDescriptors image) of
      [] -> anyTypeValue
      first : rest ->
        foldl (\acc next -> either (const anyTypeValue) id (makeEitherValue acc next)) first rest

requireProvedValueImage
  :: Maybe (Expression, Expression)
  -> ValueImageProofDecision
  -> Either InterpretingError DeclarationValueImage
requireProvedValueImage providers decision = case decision of
  ValueImageProved image -> Right image
  ValueImageUndecided ->
    Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable providers))
  ValueImageRefutedCollision collision -> do
    names <- traverse
      (\(leftWitness, rightWitness) ->
        (,) <$> projectDeclarationSourceName leftWitness
            <*> projectDeclarationSourceName rightWitness)
      (collisionWitnesses collision)
    let renderedValue =
          collisionValue collision >>= either (const Nothing) Just . canonicalValueText
    Left (NonInjectiveDeclaration (DeclarationValueCollision names renderedValue providers))

-- | Capture-free (0-slot) or single-member value image.
singletonValueImage
  :: DeclarationSourceWitness
  -> InterpretedValue
  -> DeclarationValueImage
singletonValueImage witness value =
  DeclarationValueImage
    { recoverValueImageMember = \probe ->
        case decideValueEquality probe value of
          DecisionProved () -> Right (DecisionProved witness)
          DecisionRefuted -> Right DecisionRefuted
          DecisionUndecidable -> Right DecisionUndecidable
    , finiteValueImageEntries = Just [(witness, value)]
    , valueImageDescriptors = [FederationValueImage value]
    }

-- | Finite exhaustive proof fallback: evaluates every source tuple once,
-- refuting with a concrete collision if any two distinct tuples produce equal
-- values.
finiteExhaustiveValueImage
  :: Natural
  -> PreparedDependentDeclaration
  -> ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError ValueImageProofDecision
finiteExhaustiveValueImage branchOrdinal branch evaluateTuple =
  case templateOrdinalFamily (preparedDeclarationTemplate branch) of
    Left _ -> Right ValueImageUndecided
    Right family ->
      case naturalAtOrdinal (ordinalIndexedProductOrderType family) of
        Nothing -> Right ValueImageUndecided
        Just size -> collect family [] (naturalsBelow size)
  where
    collect _ entries [] =
      let ordered = reverse entries
          descriptors = map (FederationValueImage . snd) ordered
          recover probe = Right (matchFinite probe ordered)
      in Right (ValueImageProved DeclarationValueImage
        { recoverValueImageMember = recover
        , finiteValueImageEntries = Just ordered
        , valueImageDescriptors = descriptors
        })
    collect family entries (index : remaining) = do
      maybeValues <- ordinalIndexedProductValuesAt family (finiteOrdinal index)
      case maybeValues of
        Nothing -> Right ValueImageUndecided
        Just values -> do
          value <- evaluateTuple values
          let witness = DeclarationSourceWitness branchOrdinal branch values
          case findCollision witness value entries of
            DecisionProved collision -> Right (ValueImageRefutedCollision collision)
            DecisionUndecidable -> Right ValueImageUndecided
            DecisionRefuted -> collect family ((witness, value) : entries) remaining

    findCollision _ _ [] = DecisionRefuted
    findCollision witness value ((prevWitness, prevValue) : rest) =
      case decideValueEquality value prevValue of
        DecisionProved () ->
          case decideSourceWitnessEquality witness prevWitness of
            DecisionProved () -> findCollision witness value rest
            DecisionRefuted ->
              DecisionProved (ValueImageCollision (Just (prevWitness, witness)) (Just value))
            DecisionUndecidable -> DecisionUndecidable
        DecisionRefuted -> findCollision witness value rest
        DecisionUndecidable -> DecisionUndecidable

    matchFinite _ [] = DecisionRefuted
    matchFinite target ((witness, value) : rest) =
      case decideValueEquality target value of
        DecisionProved () -> DecisionProved witness
        DecisionRefuted -> matchFinite target rest
        DecisionUndecidable ->
          case matchFinite target rest of
            DecisionProved found -> DecisionProved found
            _ -> DecisionUndecidable

-- | Composable branch inverter over a declaration alternative's capture slots.
-- Each combinator propagates both a 'ValueImageDescriptor' and an executable
-- recovery map from concrete probe values back to slot assignments.
data BranchSlotInverter = BranchSlotInverter
  { branchSlotDescriptor :: ValueImageDescriptor
  , branchSlotInvert
      :: InterpretedValue
      -> Either InterpretingError (Decision (Map Natural InterpretedValue))
  , branchSlotUsed :: [Natural]
  }

constantSlotInverter :: InterpretedValue -> BranchSlotInverter
constantSlotInverter value =
  BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage value
    , branchSlotInvert = \probe ->
        case decideValueEquality probe value of
          DecisionProved () -> Right (DecisionProved Map.empty)
          DecisionRefuted -> Right DecisionRefuted
          DecisionUndecidable -> Right DecisionUndecidable
    , branchSlotUsed = []
    }

captureSlotInverter :: Natural -> InterpretedValue -> BranchSlotInverter
captureSlotInverter slotIndex domain =
  BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage domain
    , branchSlotInvert = \probe ->
        case decideFederationMembership probe domain of
          DecisionProved () -> Right (DecisionProved (Map.singleton slotIndex probe))
          DecisionRefuted -> Right DecisionRefuted
          DecisionUndecidable -> Right DecisionUndecidable
    , branchSlotUsed = [slotIndex]
    }

-- | Invert @it@ directly via 'prepareDependentSlotApplication' and
-- 'preparedDependentSlotsArgumentSchema', reusing the existing capture pipeline.
contextualItSlotInverter
  :: [PreparedDependentSlot]
  -> Either InterpretingError BranchSlotInverter
contextualItSlotInverter captures = do
  domain <- argumentSchemaDomain (preparedDependentSlotsArgumentSchema captures)
  pure BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage domain
    , branchSlotInvert = \probe ->
        case prepareDependentSlotApplication captures probe of
          Right prepared ->
            let values = unwrapSlotValues captures (preparedDependentSlotValues prepared)
            in Right (DecisionProved (Map.fromList (zip [0 ..] values)))
          Left err -> Right (classifyOverloadError err)
    , branchSlotUsed = take (length captures) [0 ..]
    }
  where
    classifyOverloadError err = case err of
      OverloadError failure | overloadFailureIsAmbiguous failure -> DecisionUndecidable
      OverloadError _ -> DecisionRefuted
      AtlasMapFederationOperationRefuted _ -> DecisionRefuted
      AtlasMapFederationOperationUndecidable _ -> DecisionUndecidable
      _ -> DecisionUndecidable

assignmentSlotInverter :: String -> BranchSlotInverter -> BranchSlotInverter
assignmentSlotInverter name inner =
  BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage (simpleIdentifierTypeValue name (descriptorCodomain (branchSlotDescriptor inner)))
    , branchSlotInvert = \probe ->
        case unwrapTaggedValue name probe of
          Just underlying -> branchSlotInvert inner underlying
          Nothing -> Right DecisionRefuted
    , branchSlotUsed = branchSlotUsed inner
    }

dependentArgumentSlotInverter :: String -> BranchSlotInverter -> BranchSlotInverter
dependentArgumentSlotInverter = assignmentSlotInverter

specificationSlotInverter :: BranchSlotInverter -> InterpretedValue -> BranchSlotInverter
specificationSlotInverter inner target =
  BranchSlotInverter
    { branchSlotDescriptor = branchSlotDescriptor inner
    , branchSlotInvert = \probe ->
        case interpretedForm probe of
          SpecificationForm specification ->
            invertWithTarget (evaluatedSpecificationTarget specification)
              (evaluatedSpecificationSourceValue specification)
          AssignmentForm specification ->
            invertWithTarget (evaluatedSpecificationTarget specification)
              (evaluatedSpecificationSourceValue specification)
          _ ->
            invertWithTarget probe probe
    , branchSlotUsed = branchSlotUsed inner
    }
  where
    invertWithTarget probeTarget probeSource =
      case decideValueEquality probeTarget target of
        DecisionRefuted -> Right DecisionRefuted
        DecisionUndecidable -> Right DecisionUndecidable
        DecisionProved () -> branchSlotInvert inner probeSource

coalizationSlotInverter :: BranchSlotInverter -> BranchSlotInverter
coalizationSlotInverter inner =
  BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage (coalizeValue (descriptorCodomain (branchSlotDescriptor inner)))
    , branchSlotInvert = \probe ->
        case interpretedForm probe of
          CoalizationForm underlying -> branchSlotInvert inner underlying
          _ -> Right DecisionRefuted
    , branchSlotUsed = branchSlotUsed inner
    }

argumentativeProductSlotInverter
  :: [BranchSlotInverter]
  -> Either InterpretingError BranchSlotInverter
argumentativeProductSlotInverter components = do
  productFed <- makeArgumentativeMap (map (descriptorCodomain . branchSlotDescriptor) components)
  pure BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage productFed
    , branchSlotInvert = \probe ->
        case argumentativeMapMembers probe of
          Just members | length members == length components ->
            invertComponentList components members
          _ -> case finiteMapValuesChecked probe of
            Right (Just members) | length members == length components ->
              invertComponentList components members
            _ -> Right DecisionRefuted
    , branchSlotUsed = concatMap branchSlotUsed components
    }

orderedProductSlotInverter :: [BranchSlotInverter] -> BranchSlotInverter
orderedProductSlotInverter [single] = single
orderedProductSlotInverter components =
  BranchSlotInverter
    { branchSlotDescriptor = ProductValueImage (map branchSlotDescriptor components)
    , branchSlotInvert = \probe ->
        case unpackPositionalArgumentsChecked (length components) probe of
          Right (Just members) -> invertComponentList components members
          Right Nothing -> Right DecisionRefuted
          Left _ -> Right DecisionUndecidable
    , branchSlotUsed = concatMap branchSlotUsed components
    }

-- | Invert a string template using the unified 'TemplateNames' matcher
-- (powered by 'StringInterpolation.Exact.matchExactSegments').
stringTemplateSlotInverter
  :: NonEmpty (Either String BranchSlotInverter)
  -> Either InterpretingError BranchSlotInverter
stringTemplateSlotInverter parts = do
  let (segments, inverters) = buildSegments 0 parts
      template = makeEvaluatedStringTemplate segments
  templateVal <- provedStringTemplateValue template
  image <- maybe (Left AmbiguousStringTemplate) (Right . preparedTemplateNameImage)
    (interpretedStringTemplate templateVal >>= evaluatedTemplateNames)
  pure BranchSlotInverter
    { branchSlotDescriptor = FederationValueImage templateVal
    , branchSlotInvert = \probe ->
        case interpretedSemanticResult probe of
          CanonicalAsciiString text ->
            case selectStringImageMember image text of
              DecisionRefuted -> Right DecisionRefuted
              DecisionUndecidable -> Right DecisionUndecidable
              DecisionProved capturedValues ->
                invertComponentList inverters capturedValues
          _ -> Right DecisionRefuted
    , branchSlotUsed = concatMap branchSlotUsed inverters
    }
  where
    buildSegments idx (firstPart :| []) = case firstPart of
      Left lit -> (EvaluatedStringTemplateLiteral lit :| [], [])
      Right inv ->
        let dom = descriptorCodomain (branchSlotDescriptor inv)
        in (EvaluatedStringTemplateCapture idx dom dom :| [], [inv])
    buildSegments idx (firstPart :| (next : rest)) = case firstPart of
      Left lit ->
        let (tailSegs, invs) = buildSegments idx (next :| rest)
        in (EvaluatedStringTemplateLiteral lit :| NonEmpty.toList tailSegs, invs)
      Right inv ->
        let dom = descriptorCodomain (branchSlotDescriptor inv)
            (tailSegs, invs) = buildSegments (idx + 1) (next :| rest)
        in (EvaluatedStringTemplateCapture idx dom dom :| NonEmpty.toList tailSegs, inv : invs)

-- | Invert or classify a unary/constant-operand numerical operation using the
-- single authority in 'Evaluation.Numerical.analyzeConstantNumericalOperation'.
numericalSlotInverter
  :: ConstantNumericalOperation
  -> BranchSlotInverter
  -> Either InterpretingError (Maybe BranchSlotInverter)
numericalSlotInverter op inner =
  let domain = descriptorCodomain (branchSlotDescriptor inner)
  in case analyzeConstantNumericalOperation op domain of
    NumericalOperationBijection forward inverse ->
      let transformed = transformNumericalLimitFederation forward domain
      in Right (Just BranchSlotInverter
        { branchSlotDescriptor = FederationValueImage transformed
        , branchSlotInvert = \probe ->
            case integerLimitProjection probe of
              Just limit -> case inverse limit of
                Just preimage -> branchSlotInvert inner (makeIntegerLimit preimage)
                Nothing -> Right DecisionRefuted
              Nothing -> Right DecisionRefuted
        , branchSlotUsed = branchSlotUsed inner
        })
    NumericalOperationConstant constant ->
      Right (Just (constantSlotInverter (makeIntegerLimit constant)))
    NumericalOperationImpossibleForDomain leftVal rightVal ->
      numericalOperationImpossibleError leftVal rightVal
    NumericalOperationUndecidable ->
      Right Nothing

transformNumericalLimitFederation
  :: (IntegerLimit -> Maybe IntegerLimit)
  -> InterpretedValue
  -> InterpretedValue
transformNumericalLimitFederation forward domain =
  case integerLimitProjection domain of
    Just limit -> maybe valuedRangeTypeValue makeIntegerLimit (forward limit)
    Nothing -> transformIntegerFederation forwardFinite domain
  where
    forwardFinite n = case forward (FiniteInteger n) of
      Just (FiniteInteger m) -> m
      _ -> n

-- | Compose any injective 'FunctionInverseEvidence' (host primitive, ad-hoc
-- range bridge, or another @val@ declaration) over an input 'BranchSlotInverter'.
composeInverseSlotInverter
  :: FunctionInverseEvidence
  -> BranchSlotInverter
  -> BranchSlotInverter
composeInverseSlotInverter inverse input =
  BranchSlotInverter
    { branchSlotDescriptor = PushforwardValueImage inverse (branchSlotDescriptor input)
    , branchSlotInvert = \probe -> do
        recovered <- inverseRecoverInput inverse probe
        case recovered of
          DecisionRefuted -> Right DecisionRefuted
          DecisionUndecidable -> Right DecisionUndecidable
          DecisionProved argument -> branchSlotInvert input argument
    , branchSlotUsed = branchSlotUsed input
    }

-- | Close a single branch inverter into a proved 'DeclarationValueImage',
-- checking that every capture slot is either recovered or singleton.
finalizeBranchSlotInverter
  :: Natural
  -> PreparedDependentDeclaration
  -> BranchSlotInverter
  -> ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError ValueImageProofDecision
finalizeBranchSlotInverter branchOrdinal branch inverter evaluateTuple =
  case checkUnrecoveredSlots captures (branchSlotUsed inverter) of
    UnrecoveredCollision slotIndex firstVal secondVal ->
      case buildCollisionWitnesses captures slotIndex firstVal secondVal of
        Nothing -> Right ValueImageUndecided
        Just (leftValues, rightValues) -> do
          leftOut <- evaluateTuple leftValues
          rightOut <- evaluateTuple rightValues
          case decideValueEquality leftOut rightOut of
            DecisionProved () ->
              let leftWitness = DeclarationSourceWitness branchOrdinal branch leftValues
                  rightWitness = DeclarationSourceWitness branchOrdinal branch rightValues
              in Right (ValueImageRefutedCollision
                (ValueImageCollision (Just (leftWitness, rightWitness))
                  (Just leftOut)))
            _ -> Right ValueImageUndecided
    UnrecoveredUndecidable -> Right ValueImageUndecided
    UnrecoveredSingletons singletons ->
      Right (ValueImageProved DeclarationValueImage
        { recoverValueImageMember = \probe -> do
            recovered <- branchSlotInvert inverter probe
            case recovered of
              DecisionRefuted -> Right DecisionRefuted
              DecisionUndecidable -> Right DecisionUndecidable
              DecisionProved slotMap ->
                let combined = Map.union slotMap singletons
                in case traverse (`Map.lookup` combined) slotIndices of
                  Nothing -> Right DecisionRefuted
                  Just values ->
                    case prepareDependentSlotWitnesses captures values of
                      Left _ -> Right DecisionRefuted
                      Right _ -> Right (DecisionProved (DeclarationSourceWitness branchOrdinal branch values))
        , finiteValueImageEntries = Nothing
        , valueImageDescriptors = [branchSlotDescriptor inverter]
        })
  where
    captures = preparedDeclarationCaptures branch
    slotIndices = take (length captures) [0 ..]

-- | Close a source function's 'BranchSlotInverter' into a 'FunctionInverseProof'
-- using the same unrecovered-slot and verified-collision check as declarations.
finalizeFunctionSlotInverter
  :: InsertionIdentity
  -> [PreparedDependentSlot]
  -> BranchSlotInverter
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError FunctionInverseProof
finalizeFunctionSlotInverter insertionId slots inverter applyInput =
  case checkUnrecoveredSlots slots (branchSlotUsed inverter) of
    UnrecoveredCollision slotIndex firstVal secondVal ->
      case buildCollisionWitnesses slots slotIndex firstVal secondVal of
        Nothing -> Right FunctionInverseUndecidable
        Just (leftValues, rightValues) -> do
          let leftArg = packPositionalArguments leftValues
              rightArg = packPositionalArguments rightValues
          leftOut <- applyInput leftArg
          rightOut <- applyInput rightArg
          case decideValueEquality leftOut rightOut of
            DecisionProved () ->
              Right (FunctionInverseRefuted
                (Just (leftArg, rightArg))
                (Just leftOut))
            _ -> Right FunctionInverseUndecidable
    UnrecoveredUndecidable -> Right FunctionInverseUndecidable
    UnrecoveredSingletons singletons ->
      Right (FunctionInverseProved FunctionInverseEvidence
        { inverseInsertionId = insertionId
        , inverseCodomain = descriptorCodomain (branchSlotDescriptor inverter)
        , inverseRecoverInput = \probe -> do
            recovered <- branchSlotInvert inverter probe
            case recovered of
              DecisionRefuted -> Right DecisionRefuted
              DecisionUndecidable -> Right DecisionUndecidable
              DecisionProved slotMap ->
                let combined = Map.union slotMap singletons
                in case traverse (`Map.lookup` combined) slotIndices of
                  Nothing -> Right DecisionRefuted
                  Just values ->
                    case prepareDependentSlotWitnesses slots values of
                      Left _ -> Right DecisionRefuted
                      Right _ -> Right (DecisionProved (packPositionalArguments values))
        , inverseApplyInput = applyInput
        })
  where
    slotIndices = take (length slots) [0 ..]

-- | Exhaustively check injectivity of a function over a finite input domain
-- without inspecting its body.
finiteExhaustiveFunctionInverse
  :: InsertionIdentity
  -> InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError FunctionInverseProof
finiteExhaustiveFunctionInverse insertionId inputDomain codomain applyInput =
  case ordinalIndexedValueFamily inputDomain of
    Nothing -> Right FunctionInverseUndecidable
    Just family -> case naturalAtOrdinal (ordinalIndexedFamilyOrderType family) of
      Nothing -> Right FunctionInverseUndecidable
      Just count -> collect [] (naturalsBelow count)
        where
          collect acc [] =
            let entries = reverse acc
                imageCodomain = case map snd entries of
                  [] -> codomain
                  first : rest ->
                    foldl (\a next -> either (const codomain) id (makeEitherValue a next)) first rest
            in Right (FunctionInverseProved FunctionInverseEvidence
              { inverseInsertionId = insertionId
              , inverseCodomain = imageCodomain
              , inverseRecoverInput = \probe ->
                  Right (matchFinite probe entries)
              , inverseApplyInput = applyInput
              })
          collect acc (idx : rest) = do
            member <- ordinalIndexedFamilyValueAt family (finiteOrdinal idx)
            case member of
              Nothing -> collect acc rest
              Just arg -> do
                out <- applyInput arg
                case findCollision arg out acc of
                  DecisionProved (prevArg, shared) ->
                    Right (FunctionInverseRefuted (Just (prevArg, arg)) (Just shared))
                  DecisionUndecidable -> Right FunctionInverseUndecidable
                  DecisionRefuted -> collect ((arg, out) : acc) rest

          findCollision _ _ [] = DecisionRefuted
          findCollision arg out ((prevArg, prevOut) : rest) =
            case decideValueEquality out prevOut of
              DecisionProved () ->
                case decideValueEquality arg prevArg of
                  DecisionProved () -> findCollision arg out rest
                  DecisionRefuted -> DecisionProved (prevArg, out)
                  DecisionUndecidable -> DecisionUndecidable
              DecisionRefuted -> findCollision arg out rest
              DecisionUndecidable -> DecisionUndecidable

          matchFinite _ [] = DecisionRefuted
          matchFinite target ((arg, out) : rest) =
            case decideValueEquality target out of
              DecisionProved () -> DecisionProved arg
              DecisionRefuted -> matchFinite target rest
              DecisionUndecidable ->
                case matchFinite target rest of
                  DecisionProved found -> DecisionProved found
                  _ -> DecisionUndecidable

-- | Lift a function's 'FunctionInverseProof' directly into a declaration
-- branch's 'ValueImageProofDecision', projecting any colliding function inputs
-- back to declaration source witnesses. Because 'evaluateDeclarationPayload'
-- supplies raw capture values positionally, both collision projection and
-- inverse recovery match function inputs positionally against the branch's
-- capture slots.
functionInverseAsBranchProof
  :: Natural
  -> PreparedDependentDeclaration
  -> FunctionInverseProof
  -> ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError ValueImageProofDecision
functionInverseAsBranchProof branchOrdinal branch proof evaluateTuple =
  case proof of
    FunctionInverseUndecidable -> Right ValueImageUndecided
    FunctionInverseRefuted inputs shared ->
      case do
            (leftArg, rightArg) <- inputs
            leftValues <- unpackFunctionArgForCaptures captures leftArg
            rightValues <- unpackFunctionArgForCaptures captures rightArg
            pure
              ( DeclarationSourceWitness branchOrdinal branch leftValues
              , DeclarationSourceWitness branchOrdinal branch rightValues
              ) of
        Just witnesses ->
          Right (ValueImageRefutedCollision (ValueImageCollision (Just witnesses) shared))
        Nothing ->
          -- The function's collision lies outside this branch's restricted
          -- capture domain (for example, a singleton domain); fall back.
          Right ValueImageUndecided
    FunctionInverseProved inv ->
      let capInv = positionalCapturesSlotInverter captures
      in finalizeBranchSlotInverter branchOrdinal branch (composeInverseSlotInverter inv capInv) evaluateTuple
  where
    captures = preparedDeclarationCaptures branch

positionalCapturesSlotInverter
  :: [PreparedDependentSlot]
  -> BranchSlotInverter
positionalCapturesSlotInverter captures =
  BranchSlotInverter
    { branchSlotDescriptor = case captures of
        [single] -> FederationValueImage (preparedDependentSlotPositionalDomain single)
        _ -> ProductValueImage
          (map (FederationValueImage . preparedDependentSlotPositionalDomain) captures)
    , branchSlotInvert = \probe ->
        case unpackFunctionArgForCaptures captures probe of
          Just values -> Right (DecisionProved (Map.fromList (zip [0 ..] values)))
          Nothing -> Right DecisionRefuted
    , branchSlotUsed = take (length captures) [0 ..]
    }

unpackFunctionArgForCaptures
  :: [PreparedDependentSlot]
  -> InterpretedValue
  -> Maybe [InterpretedValue]
unpackFunctionArgForCaptures captures arg =
  case prepareDependentSlotApplication captures arg of
    Right prepared ->
      Just (unwrapSlotValues captures (preparedDependentSlotValues prepared))
    Left _ -> do
      members <- unpackPositionalArguments (length captures) arg
      let rawValues = map (snd . suppliedArgumentValue) members
      either (const Nothing) (const (Just rawValues))
        (prepareDependentSlotWitnesses captures rawValues)

unwrapSlotValues :: [PreparedDependentSlot] -> [InterpretedValue] -> [InterpretedValue]
unwrapSlotValues = zipWith unwrapOne
  where
    unwrapOne slot value = case preparedDependentSlotName slot of
      Just _ -> unwrapSpecified (snd (suppliedArgumentValue value))
      Nothing -> unwrapSpecified value
    unwrapSpecified value = case interpretedForm value of
      SpecificationForm spec -> unwrapSpecified (evaluatedSpecificationSourceValue spec)
      FederationSpecificationForm src _ _ -> unwrapSpecified src
      ArgumentativeMapForm [single] _ -> unwrapSpecified single
      _ -> value

buildCollisionWitnesses
  :: [PreparedDependentSlot]
  -> Natural
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe ([InterpretedValue], [InterpretedValue])
buildCollisionWitnesses captures slotIndex firstVal secondVal = do
  base <- traverse (slotRepresentative . preparedDependentSlotPositionalDomain) captures
  let replaceAt i val xs = take (fromIntegral i) xs <> [val] <> drop (fromIntegral i + 1) xs
  pure (replaceAt slotIndex firstVal base, replaceAt slotIndex secondVal base)

data UnrecoveredCheck
  = UnrecoveredSingletons (Map Natural InterpretedValue)
  | UnrecoveredCollision Natural InterpretedValue InterpretedValue
  | UnrecoveredUndecidable

checkUnrecoveredSlots :: [PreparedDependentSlot] -> [Natural] -> UnrecoveredCheck
checkUnrecoveredSlots captures used = go Map.empty (zip [0 ..] captures)
  where
    go acc [] = UnrecoveredSingletons acc
    go acc ((idx, slot) : rest)
      | idx `elem` used = go acc rest
      | otherwise = case domainWitness (preparedDependentSlotPositionalDomain slot) of
          DomainSingleton only -> go (Map.insert idx only acc) rest
          DomainMultiple firstVal secondVal -> UnrecoveredCollision idx firstVal secondVal
          _ -> UnrecoveredUndecidable

data BranchImageCandidate = BranchImageCandidate
  { branchCandidateExpression :: Maybe Expression
  , branchCandidateImage :: DeclarationValueImage
  }

-- | Combine individually proved branches into a multi-alternative
-- 'DeclarationValueImage', proving pairwise image disjointness via
-- 'decideDescriptorDisjointness' (backed by 'Evaluation.Either').
sumValueImages
  :: [BranchImageCandidate]
  -> Either InterpretingError (Either (Maybe (Expression, Expression), ValueImageProofDecision) DeclarationValueImage)
sumValueImages [] = Right (Left (Nothing, ValueImageUndecided))
sumValueImages [single] = Right (Right (branchCandidateImage single))
sumValueImages candidates = do
  disjointCheck <- checkPairs candidates
  case disjointCheck of
    Left failure -> Right (Left failure)
    Right () ->
      let images = map branchCandidateImage candidates
          combinedEntries = fmap concat (traverse finiteValueImageEntries images)
          combinedDescriptors = concatMap valueImageDescriptors images
          recover probe = recoverFromImages images probe
      in Right (Right DeclarationValueImage
        { recoverValueImageMember = recover
        , finiteValueImageEntries = combinedEntries
        , valueImageDescriptors = combinedDescriptors
        })
  where
    checkPairs [] = Right (Right ())
    checkPairs (first : rest) = do
      step <- checkAgainst first rest
      case step of
        Left failure -> Right (Left failure)
        Right () -> checkPairs rest

    checkAgainst _ [] = Right (Right ())
    checkAgainst left (right : rest) = do
      overlap <- checkBranchPair left right
      case overlap of
        Left failure -> Right (Left failure)
        Right () -> checkAgainst left rest

    checkBranchPair left right = do
      let providers = (,) <$> branchCandidateExpression left <*> branchCandidateExpression right
          leftImg = branchCandidateImage left
          rightImg = branchCandidateImage right
      case (finiteValueImageEntries leftImg, finiteValueImageEntries rightImg) of
        (Just leftEntries, _) -> checkFiniteAgainst leftEntries rightImg providers
        (_, Just rightEntries) -> checkFiniteAgainst rightEntries leftImg providers
        _ -> checkDescriptors (valueImageDescriptors leftImg) (valueImageDescriptors rightImg) leftImg rightImg providers

    checkFiniteAgainst [] _ _ = Right (Right ())
    checkFiniteAgainst ((witness, value) : rest) otherImg providers = do
      found <- recoverValueImageMember otherImg value
      case found of
        DecisionProved otherWitness ->
          Right (Left (providers, ValueImageRefutedCollision
            (ValueImageCollision (Just (witness, otherWitness)) (Just value))))
        DecisionUndecidable -> Right (Left (providers, ValueImageUndecided))
        DecisionRefuted -> checkFiniteAgainst rest otherImg providers

    checkDescriptors [] _ _ _ _ = Right (Right ())
    checkDescriptors (d : ds) rightDs leftImg rightImg providers = do
      step <- checkOneDescriptor d rightDs leftImg rightImg providers
      case step of
        Left failure -> Right (Left failure)
        Right () -> checkDescriptors ds rightDs leftImg rightImg providers

    checkOneDescriptor _ [] _ _ _ = Right (Right ())
    checkOneDescriptor leftDesc (rightDesc : rest) leftImg rightImg providers = do
      decision <- decideDescriptorDisjointness leftDesc rightDesc
      case decision of
        DisjointnessProved -> checkOneDescriptor leftDesc rest leftImg rightImg providers
        DisjointnessUndecidable -> Right (Left (providers, ValueImageUndecided))
        DisjointnessOverlap Nothing ->
          Right (Left (providers, ValueImageRefutedCollision (ValueImageCollision Nothing Nothing)))
        DisjointnessOverlap (Just sharedValue) -> do
          leftRec <- recoverValueImageMember leftImg sharedValue
          rightRec <- recoverValueImageMember rightImg sharedValue
          case (leftRec, rightRec) of
            (DecisionProved leftWitness, DecisionProved rightWitness) ->
              Right (Left (providers, ValueImageRefutedCollision
                (ValueImageCollision (Just (leftWitness, rightWitness)) (Just sharedValue))))
            (DecisionRefuted, _) -> Right (Left (providers, ValueImageUndecided))
            (_, DecisionRefuted) -> Right (Left (providers, ValueImageUndecided))
            _ -> Right (Left (providers, ValueImageRefutedCollision (ValueImageCollision Nothing (Just sharedValue))))

    recoverFromImages [] _ = Right DecisionRefuted
    recoverFromImages (img : rest) probe = do
      first <- recoverValueImageMember img probe
      case first of
        DecisionProved witness -> Right (DecisionProved witness)
        DecisionRefuted -> recoverFromImages rest probe
        DecisionUndecidable -> do
          later <- recoverFromImages rest probe
          case later of
            DecisionProved witness -> Right (DecisionProved witness)
            _ -> Right DecisionUndecidable

-- | Pairwise disjointness over 'ValueImageDescriptor':
-- * Positional products: componentwise disjointness, preserving inner pushforwards
-- * Same injective 'InsertionIdentity': f(S1) ∩ f(S2) = f(S1 ∩ S2)
-- * Provably distinct primitive constructors: 'DisjointnessProved'
-- * Otherwise: delegate to 'Evaluation.Either.decideFederationDisjointness'
decideDescriptorDisjointness
  :: ValueImageDescriptor
  -> ValueImageDescriptor
  -> Either InterpretingError DisjointnessDecision
decideDescriptorDisjointness left right = case (left, right) of
  (ProductValueImage lefts, ProductValueImage rights) ->
    decideProductDisjointness lefts rights
  (PushforwardValueImage leftInv leftPre, PushforwardValueImage rightInv rightPre)
    | inverseInsertionId leftInv == inverseInsertionId rightInv -> do
        preDecision <- decideDescriptorDisjointness leftPre rightPre
        case preDecision of
          DisjointnessProved -> Right DisjointnessProved
          DisjointnessUndecidable -> Right DisjointnessUndecidable
          DisjointnessOverlap Nothing -> Right (DisjointnessOverlap Nothing)
          DisjointnessOverlap (Just sharedInput) -> do
            pushed <- inverseApplyInput leftInv sharedInput
            Right (DisjointnessOverlap (Just pushed))
    | insertionsProveDisjoint (inverseInsertionId leftInv) (inverseInsertionId rightInv) ->
        Right DisjointnessProved
  _ ->
    Right (decideFederationDisjointness (descriptorCodomain left) (descriptorCodomain right))

decideProductDisjointness
  :: [ValueImageDescriptor]
  -> [ValueImageDescriptor]
  -> Either InterpretingError DisjointnessDecision
decideProductDisjointness lefts rights
  | length lefts /= length rights = Right DisjointnessProved
  | otherwise = do
      decisions <- zipWithM decideDescriptorDisjointness lefts rights
      pure (combine decisions)
  where
    combine decisions
      | any isProved decisions = DisjointnessProved
      | any isUndecidable decisions = DisjointnessUndecidable
      | otherwise =
          case traverse overlapWitness decisions of
            Just witnesses -> DisjointnessOverlap (Just (packPositionalArguments witnesses))
            Nothing -> DisjointnessOverlap Nothing
    isProved DisjointnessProved = True
    isProved _ = False
    isUndecidable DisjointnessUndecidable = True
    isUndecidable _ = False
    overlapWitness (DisjointnessOverlap mVal) = mVal
    overlapWitness _ = Nothing

insertionsProveDisjoint :: InsertionIdentity -> InsertionIdentity -> Bool
insertionsProveDisjoint
    (PrimitiveInsertionId (SuperEllipsisRangeInsertionKey p1 k1))
    (PrimitiveInsertionId (SuperEllipsisRangeInsertionKey p2 k2)) =
  p1 /= p2 || k1 /= k2
insertionsProveDisjoint
    (PrimitiveInsertionId (IntegerRangeInsertionKey k1))
    (PrimitiveInsertionId (IntegerRangeInsertionKey k2)) =
  k1 /= k2
insertionsProveDisjoint _ _ = False

descriptorCodomain :: ValueImageDescriptor -> InterpretedValue
descriptorCodomain (FederationValueImage fed) = fed
descriptorCodomain (ProductValueImage members) =
  packPositionalArguments (map descriptorCodomain members)
descriptorCodomain (PushforwardValueImage inv _) = inverseCodomain inv

--------------------------------------------------------------------------------
-- Temporary primitive-insertion bridge (ready to move to stdlib host hooks)
--------------------------------------------------------------------------------

-- | Typed primitive insertion for @a..b@, @a..+@, and @a..-@ at one access
-- policy across all ordinal ranks. Uses positional inputs (@(start; end)@ for
-- bounded, @start@ for open) with no synthetic tag strings.
superEllipsisRangeInverse
  :: RangeAccessPolicy
  -> SuperEllipsisRangeKind
  -> FunctionInverseEvidence
superEllipsisRangeInverse policy kind =
  FunctionInverseEvidence
    { inverseInsertionId = PrimitiveInsertionId (SuperEllipsisRangeInsertionKey policy kind)
    , inverseCodomain = rangeTypeValue
    , inverseRecoverInput = \probe ->
        case interpretedForm probe of
          RangeForm range
            | evaluatedRangeAccessPolicy range == policy ->
                let SuperEllipsisRangeDescription _ start target = rangeDescription range
                    startVal = ordinalEndpointValue start
                in case (kind, target) of
                  (BoundedSuperEllipsisRange, GivenTarget end) ->
                    Right (DecisionProved (packPositionalArguments [startVal, ordinalEndpointValue end]))
                  (PlusSuperEllipsisRange, PlusSign) ->
                    Right (DecisionProved startVal)
                  (MinusSuperEllipsisRange, MinusSign) ->
                    Right (DecisionProved startVal)
                  _ -> Right DecisionRefuted
          _ -> Right DecisionRefuted
    , inverseApplyInput = \packed -> case kind of
        BoundedSuperEllipsisRange -> case unpackPositionalArguments 2 packed of
          Just [startVal, endVal] -> boundedRangeValue startVal endVal
          _ -> Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable Nothing))
        PlusSuperEllipsisRange -> openPlusRangeValue packed
        MinusSuperEllipsisRange -> openMinusRangeValue packed
    }
  where
    ordinalEndpointValue ord = case naturalAtOrdinal ord of
      Just n -> makeNatural n
      Nothing -> makeExplicit ComputedOrigin ord

--------------------------------------------------------------------------------
-- Internal helpers
--------------------------------------------------------------------------------

decideFederationMembership :: InterpretedValue -> InterpretedValue -> Decision ()
decideFederationMembership value domain =
  case selectFederationMember value domain of
    DecisionProved _ -> DecisionProved ()
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable -> decideValueSubfederation value domain

unwrapTaggedValue :: String -> InterpretedValue -> Maybe InterpretedValue
unwrapTaggedValue expected value = do
  (actual, underlying) <- extractTagged value
  if actual == expected then Just underlying else Nothing

extractTagged :: InterpretedValue -> Maybe (String, InterpretedValue)
extractTagged value = case interpretedForm value of
  AssignmentForm assignment -> do
    name <- interpretedSimpleIdentifierName (evaluatedSpecificationTarget assignment)
    let src = evaluatedSpecificationSourceValue assignment
        underlying = maybe src snd (extractTagged src)
    pure (name, underlying)
  DependentArgumentTypeForm identifier ->
    case evaluatedIdentifierDependency identifier of
      SimpleIdentifierDependency name -> Just (name, evaluatedIdentifierUnderlying identifier)
      _ -> Nothing
  _ -> Nothing

invertComponentList
  :: [BranchSlotInverter]
  -> [InterpretedValue]
  -> Either InterpretingError (Decision (Map Natural InterpretedValue))
invertComponentList [] [] = Right (DecisionProved Map.empty)
invertComponentList (inv : invs) (val : vals) = do
  first <- branchSlotInvert inv val
  case first of
    DecisionRefuted -> Right DecisionRefuted
    DecisionUndecidable -> Right DecisionUndecidable
    DecisionProved m1 -> do
      rest <- invertComponentList invs vals
      case rest of
        DecisionRefuted -> Right DecisionRefuted
        DecisionUndecidable -> Right DecisionUndecidable
        DecisionProved m2 -> Right (mergeSlotMaps m1 m2)
invertComponentList _ _ = Right DecisionRefuted

mergeSlotMaps
  :: Map Natural InterpretedValue
  -> Map Natural InterpretedValue
  -> Decision (Map Natural InterpretedValue)
mergeSlotMaps left right = go (Map.toList right) left
  where
    go [] acc = DecisionProved acc
    go ((idx, val) : rest) acc = case Map.lookup idx acc of
      Nothing -> go rest (Map.insert idx val acc)
      Just existing -> case decideValueEquality existing val of
        DecisionProved () -> go rest acc
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable

transformIntegerFederation :: (Integer -> Integer) -> InterpretedValue -> InterpretedValue
transformIntegerFederation f value = case interpretedForm value of
  EitherForm alternatives ->
    let left = transformIntegerFederation f (evaluatedEitherLeft alternatives)
        right = transformIntegerFederation f (evaluatedEitherRight alternatives)
    in either (const valuedRangeTypeValue) id (makeEitherValue left right)
  ValuedNaturalRangeForm (EvaluatedValuedNaturalRange r) ->
    transformInterval (toInteger (ValuedNaturalRange.valuedNaturalRangeStart r))
      (case ValuedNaturalRange.valuedNaturalRangeTarget r of
        UpwardsTarget -> UpwardsIntegerTarget
        FiniteNaturalTarget t -> FiniteIntegerTarget (toInteger t))
  ValuedIntegerRangeForm (EvaluatedValuedIntegerRange r) ->
    transformInterval (ValuedIntegerRange.valuedIntegerRangeStart r)
      (ValuedIntegerRange.valuedIntegerRangeTarget r)
  _ -> case requireFiniteInteger value of
    Right n -> makeInteger (f n)
    Left _ -> valuedRangeTypeValue
  where
    transformInterval start target = case target of
      FiniteIntegerTarget end ->
        let a = f start
            b = f end
        in either (const valuedRangeTypeValue) id
            (valuedIntegerRangeValue (min a b) (max a b))
      UpwardsIntegerTarget ->
        let a = f start
            increasing = f (start + 1) > a
        in either (const valuedRangeTypeValue) id
            (if increasing then valuedIntegerRangeUpwardsValue a else valuedIntegerRangeDownwardsValue a)
      DownwardsIntegerTarget ->
        let a = f start
            increasing = f (start - 1) > a
        in either (const valuedRangeTypeValue) id
            (if increasing then valuedIntegerRangeUpwardsValue a else valuedIntegerRangeDownwardsValue a)
      AllIntegersTarget -> valuedRangeTypeValue

slotRepresentative :: InterpretedValue -> Maybe InterpretedValue
slotRepresentative = domainWitnessRepresentative . domainWitness

-- | Extract cardinality-preserving operational witnesses of a capture domain
-- (used only to decide whether an unused capture is a singleton or yields a
-- concrete collision). Never invents unverified members.
domainWitness :: InterpretedValue -> DomainWitness InterpretedValue
domainWitness domain
  | interpretedValueHasTotalMap domain = DomainSingleton domain
  | stringWitness <- stringFederationWitness domain
  , stringWitness /= DomainUnknown = fmap makeAsciiString stringWitness
  | Just template <- interpretedStringTemplate domain =
      templateDomainWitness template
  | otherwise = case interpretedForm domain of
      NeverForm -> DomainEmpty
      EitherForm alternatives ->
        unionDomainWitness valuesProveEqual
          (domainWitness (evaluatedEitherLeft alternatives))
          (domainWitness (evaluatedEitherRight alternatives))
      ValuedNaturalRangeForm (EvaluatedValuedNaturalRange r) ->
        let start = ValuedNaturalRange.valuedNaturalRangeStart r
        in case ValuedNaturalRange.valuedNaturalRangeTarget r of
          UpwardsTarget -> DomainMultiple (makeNatural start) (makeNatural (start + 1))
          FiniteNaturalTarget end
            | start == end -> DomainSingleton (makeNatural start)
            | otherwise -> DomainMultiple (makeNatural start) (makeNatural end)
      ValuedIntegerRangeForm (EvaluatedValuedIntegerRange r) ->
        let start = ValuedIntegerRange.valuedIntegerRangeStart r
        in case ValuedIntegerRange.valuedIntegerRangeTarget r of
          UpwardsIntegerTarget -> DomainMultiple (makeInteger start) (makeInteger (start + 1))
          DownwardsIntegerTarget -> DomainMultiple (makeInteger start) (makeInteger (start - 1))
          AllIntegersTarget -> DomainMultiple (makeInteger start) (makeInteger (start + 1))
          FiniteIntegerTarget end
            | start == end -> DomainSingleton (makeInteger start)
            | otherwise -> DomainMultiple (makeInteger start) (makeInteger end)
      _
        | Just family <- ordinalIndexedValueFamily domain ->
            case naturalAtOrdinal (ordinalIndexedFamilyOrderType family) of
              Just 0 -> DomainEmpty
              Just 1 -> case ordinalIndexedFamilyValueAt family (finiteOrdinal 0) of
                Right (Just v0) -> DomainSingleton v0
                _ -> DomainUnknown
              _ -> case (ordinalIndexedFamilyValueAt family (finiteOrdinal 0)
                        , ordinalIndexedFamilyValueAt family (finiteOrdinal 1)) of
                (Right (Just v0), Right (Just v1)) ->
                  domainWitnessFromList valuesProveEqual [v0, v1]
                (Right (Just v0), _) -> DomainInhabited v0
                _ -> DomainUnknown
        | otherwise -> DomainUnknown

templateDomainWitness :: EvaluatedStringTemplate -> DomainWitness InterpretedValue
templateDomainWitness template =
  let bounds =
        [ bound
        | EvaluatedStringTemplateCapture _ _ bound <-
            NonEmpty.toList (evaluatedStringTemplateSegments template)
        ]
      slotWitnesses = map domainWitness bounds
      renderTuple tuple =
        either (const Nothing) (Just . makeAsciiString) (canonicalTemplateText template tuple)
  in if any isEmpty slotWitnesses
    then DomainEmpty
    else case traverse domainWitnessRepresentative slotWitnesses of
      Nothing -> DomainUnknown
      Just baseTuple -> case renderTuple baseTuple of
        Nothing -> DomainUnknown
        Just baseRendered
          | all isSingleton slotWitnesses -> DomainSingleton baseRendered
          | otherwise ->
              let secondCandidates =
                    [ rendered
                    | (index, DomainMultiple _ alt) <- zip [0 :: Int ..] slotWitnesses
                    , let altTuple = take index baseTuple <> [alt] <> drop (index + 1) baseTuple
                    , Just rendered <- [renderTuple altTuple]
                    , not (valuesProveEqual baseRendered rendered)
                    ]
              in case secondCandidates of
                secondRendered : _ -> DomainMultiple baseRendered secondRendered
                [] -> DomainInhabited baseRendered
  where
    isEmpty DomainEmpty = True
    isEmpty _ = False
    isSingleton (DomainSingleton _) = True
    isSingleton _ = False
