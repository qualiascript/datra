-- | Function values, role-specific constructors, refinement, primitive bodies,
-- and collection / existential dependent-sum views.
module Evaluation.Value.Function
  ( functionSyntax
  , functionPrepare
  , functionIsValue
  , functionInvoker
  , functionValidatesResult
  , functionBodyIdentity
  , functionPrimitiveBodyKind
  , functionClosedBlock
  , functionHasEqualityEvidence
  , functionSignatureAttach
  , functionInverse
  , functionExistentialView
  , functionSyntaxEquivalent
  , makeFunctionValue
  , makeFunctionSignatureValue
  , makeCallableFunctionValue
  , makeTemplateCallableValue
  , attachPrimitiveBodyToSignature
  , refineFunctionValue
  , withFunctionSyntax
  , makePrimitiveFunctionBody
  , makePrimitiveFunctionBodyWithIdentity
  , interpretedFunction
  , interpretedFunctionBody
  , interpretedFunctionBodyValue
  , interpretedFunctionInverse
  , functionAlternatives
  , isFunctionFamily
  , dependentSumSpecify
  , makeListDependentSumValue
  , makeStreamDependentSumValue
  , makeExistentialPackageView
  , collectionDependentSumView
  , dependentSumView
  , dependentSumElementType
  , hasDependentArgumentFamily
  , mapCollectionDependentSumAccess
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST (Expression, normalizeExpression)
import DatraLanguage.SlotIndex (zipExact)
import DatraTypes.EvaluationIdentity (EvaluationIdentity)
import DatraTypes.ExpressionBlock (ExpressionBlock)
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateResult
  , CompiledTemplateSegment (..)
  , compiledTemplateResultSegments
  )
import Evaluation.Error (CallPreparationFailure, InterpretingError)
import Evaluation.Inhabitation (FederationInhabitation (..))
import Evaluation.Value.Semantics
  ( FunctionBodyIdentity
  , PrimitiveFunctionBodyKind
  , ValueSemantics (..)
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , functionBodyPrimitiveKind
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  )
import Evaluation.Value.Types

functionSyntax :: EvaluatedFunction -> Maybe (CompiledTemplateResult InterpretedValue)
functionSyntax fn = case functionKind fn of
  DeclarationTemplateCallable syntax _ _ _ _ -> syntax
  CallableFunction syntax _ _ _ _ _ _ _ -> syntax
  FunctionSignature {} -> Nothing
  PrimitiveFunctionBody {} -> Nothing

functionPrepare
  :: EvaluatedFunction
  -> Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
functionPrepare fn = case functionKind fn of
  FunctionSignature _ prepare _ -> Just prepare
  DeclarationTemplateCallable _ prepare _ _ _ -> prepare
  CallableFunction _ prepare _ _ _ _ _ _ -> prepare
  PrimitiveFunctionBody {} -> Nothing

functionIsValue :: EvaluatedFunction -> Bool
functionIsValue fn = case functionKind fn of
  CallableFunction {} -> True
  PrimitiveFunctionBody {} -> True
  _ -> False

functionInvoker :: EvaluatedFunction -> Maybe FunctionInvoker
functionInvoker fn = case functionKind fn of
  FunctionSignature {} -> Nothing
  DeclarationTemplateCallable _ _ _ inv _ -> Just inv
  CallableFunction _ _ _ _ inv _ _ _ -> Just inv
  PrimitiveFunctionBody _ inv _ -> Just inv

functionValidatesResult :: EvaluatedFunction -> Bool
functionValidatesResult fn = case functionKind fn of
  CallableFunction _ _ _ _ _ EnforceStaticCodomain _ _ -> True
  _ -> False

functionBodyIdentity :: EvaluatedFunction -> Maybe FunctionBodyIdentity
functionBodyIdentity fn = case functionKind fn of
  CallableFunction _ _ bodyId _ _ _ _ _ -> Just bodyId
  PrimitiveFunctionBody bodyId _ _ -> Just bodyId
  _ -> Nothing

functionPrimitiveBodyKind :: InterpretedValue -> Maybe PrimitiveFunctionBodyKind
functionPrimitiveBodyKind value =
  interpretedFunction value >>= functionBodyIdentity >>= functionBodyPrimitiveKind

functionClosedBlock :: EvaluatedFunction -> Maybe (Expression, ExpressionBlock)
functionClosedBlock fn = functionBodyIdentity fn >>= functionBodyClosedBlock

functionHasEqualityEvidence :: EvaluatedFunction -> Bool
functionHasEqualityEvidence fn = case functionKind fn of
  FunctionSignature {} -> True
  DeclarationTemplateCallable _ _ (Just _) _ _ -> True
  DeclarationTemplateCallable _ _ Nothing _ _ -> False
  CallableFunction _ _ bodyId _ _ _ _ _ -> functionBodyHasEqualityEvidence bodyId
  PrimitiveFunctionBody bodyId _ _ -> functionBodyHasEqualityEvidence bodyId

functionSignatureAttach
  :: EvaluatedFunction
  -> Maybe (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
functionSignatureAttach fn = case functionKind fn of
  FunctionSignature _ _ attach -> attach
  _ -> Nothing

functionInverse
  :: EvaluatedFunction
  -> Maybe (Either InterpretingError FunctionInverseProof)
functionInverse fn = case functionKind fn of
  FunctionSignature {} -> Nothing
  DeclarationTemplateCallable _ _ _ _ inv -> inv
  CallableFunction _ _ _ _ _ _ _ inv -> inv
  PrimitiveFunctionBody _ _ inv -> inv

functionExistentialView :: EvaluatedFunction -> Maybe ExistentialPackageView
functionExistentialView fn = case functionKind fn of
  CallableFunction _ _ _ _ _ _ existential _ -> existential
  _ -> Nothing

-- | Role-specific smart constructors for opaque 'EvaluatedFunction' values.
makeFunctionSignatureValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> Expression
  -> Maybe (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeFunctionSignatureValue domain codomain prepare written attachBlock =
  makeFunctionValue (EvaluatedFunction domain codomain
    (FunctionSignature written prepare attachBlock))

makeCallableFunctionValue
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> FunctionBodyIdentity
  -> [ScopedDependentDeclaration]
  -> FunctionInvoker
  -> CodomainValidation
  -> Maybe ExistentialPackageView
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> InterpretedValue
makeCallableFunctionValue domain codomain prepare bodyId inputs invoke validation existential inv =
  makeFunctionValue (EvaluatedFunction domain codomain
    (CallableFunction Nothing prepare bodyId inputs invoke validation existential inv))

makeTemplateCallableValue
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (CompiledTemplateResult InterpretedValue)
  -> Maybe (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> Maybe Expression
  -> FunctionInvoker
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> InterpretedValue
makeTemplateCallableValue domain codomain syntax prepare written invoke inv =
  makeFunctionValue (EvaluatedFunction domain codomain
    (DeclarationTemplateCallable syntax prepare written invoke inv))

-- | Attach a primitive function body to a function signature without exposing
-- raw 'EvaluatedFunction' or 'FunctionKind' constructors outside 'DatraTypes'.
attachPrimitiveBodyToSignature
  :: EvaluatedFunction
  -> InterpretedValue
  -> Maybe InterpretedValue
attachPrimitiveBodyToSignature sig bodyValue = do
  FunctionSignature _ sigPrepare Nothing <- pure (functionKind sig)
  body <- interpretedFunctionBody bodyValue
  PrimitiveFunctionBody bodyId bodyInvoke bodyInverse <- pure (functionKind body)
  pure $ makeFunctionValue EvaluatedFunction
    { functionDomain = functionDomain sig
    , functionCodomain = functionCodomain sig
    , functionKind = CallableFunction
        Nothing
        (Just sigPrepare)
        bodyId
        []
        bodyInvoke
        EnforceStaticCodomain
        Nothing
        bodyInverse
    }

interpretedFunctionBodyValue :: InterpretedValue -> Maybe InterpretedValue
interpretedFunctionBodyValue = fmap makeFunctionValue . interpretedFunctionBody

functionSyntaxEquivalent
  :: CompiledTemplateResult InterpretedValue
  -> CompiledTemplateResult InterpretedValue
  -> Bool
functionSyntaxEquivalent left right =
  maybe False (all (uncurry equivalentSegment))
    (zipExact (compiledTemplateResultSegments left) (compiledTemplateResultSegments right))
  where
    equivalentSegment
        (CompiledTemplateLiteral leftLiteral)
        (CompiledTemplateLiteral rightLiteral) =
      leftLiteral == rightLiteral
    equivalentSegment
        (CompiledTemplateCapture leftIndex leftSchema leftBound)
        (CompiledTemplateCapture rightIndex rightSchema rightBound) =
      leftIndex == rightIndex
        && valuesProveEqual leftSchema rightSchema
        && valuesProveEqual leftBound rightBound
    equivalentSegment _ _ = False

makeFunctionValue :: EvaluatedFunction -> InterpretedValue
makeFunctionValue function = result
  where
    inhabitation
      | isJust (functionExistentialView function) = UnknownInhabitation
      | functionIsValue function = UniqueInhabitant result
      | otherwise = UnknownInhabitation
    result =
      makeOpaqueFederationValue
        (FunctionForm function)
        inhabitation
        (FunctionSemantics (interpretedSemantics (functionDomain function))
          (interpretedSemantics (functionCodomain function))
          semanticsIdentity
          (traverse evaluatedInputSemantics closedInputs))
    (semanticsIdentity, closedInputs) = case functionKind function of
      FunctionSignature written _ _ ->
        (Left (normalizeExpression written), [])
      DeclarationTemplateCallable _ _ (Just written) _ _ ->
        (Left (normalizeExpression written), [])
      DeclarationTemplateCallable _ _ Nothing _ _ ->
        (Right opaqueFunctionBodyIdentity, [])
      CallableFunction _ _ bodyId inputs _ _ _ _ ->
        (Right bodyId, inputs)
      PrimitiveFunctionBody bodyId _ _ ->
        (Right bodyId, [])

-- | Refine a function value against a compatible target signature. Existential,
-- coalized-map, declaration-family, and inverse views stay lazy and are
-- preserved only when the refined domain and codomain contracts remain equivalent.
refineFunctionValue
  :: InterpretedValue
  -> EvaluatedFunction
  -> EvaluatedFunction
  -> (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> InterpretedValue
refineFunctionValue source original signature refinedPrepare =
  modifyAnnotations
    (\anns -> anns
      { annotationScopeProtection = interpretedScopeProtection source
      , annotationCoalizedView =
          if equivalent
            then annotationCoalizedView (interpretedAnnotations source)
            else NoCoalizedView
      , annotationDeclarationFamily =
          if equivalent
            then annotationDeclarationFamily (interpretedAnnotations source)
            else Nothing
      })
    (makeFunctionValue EvaluatedFunction
      { functionDomain = functionDomain signature
      , functionCodomain = functionCodomain signature
      , functionKind = refinedKind
      })
  where
    equivalent =
      valuesProveEqual (functionDomain original) (functionDomain signature)
        && valuesProveEqual (functionCodomain original) (functionCodomain signature)
    retainedExistential
      | equivalent = functionExistentialView original
      | otherwise = Nothing
    retainedInverse
      | equivalent = functionInverse original
      | otherwise = Nothing
    refinedKind = case functionKind original of
      CallableFunction syntax _ bodyId inputs invoker _ _ _ ->
        CallableFunction syntax (Just refinedPrepare) bodyId inputs invoker
          EnforceStaticCodomain retainedExistential retainedInverse
      PrimitiveFunctionBody bodyId invoker _ ->
        CallableFunction Nothing (Just refinedPrepare) bodyId [] invoker
          EnforceStaticCodomain Nothing retainedInverse
      DeclarationTemplateCallable syntax _ written invoker _ ->
        DeclarationTemplateCallable syntax (Just refinedPrepare) written invoker retainedInverse
      FunctionSignature _ _ _ -> case functionKind signature of
        FunctionSignature sigExpr _ _ -> FunctionSignature sigExpr refinedPrepare Nothing
        other -> other

updateFunctionForm
  :: (EvaluatedFunction -> EvaluatedFunction)
  -> InterpretedValue
  -> InterpretedValue
updateFunctionForm update value = case exactValueForm value of
  Just (FunctionForm function) ->
    updateValueForm (FunctionForm (update function)) value
  _ -> value

-- | Add a declaration's callable syntax without rebuilding the function.
-- Reconstructing through 'makeFunctionValue' would discard auxiliary runtime
-- capabilities such as derived views and specification evidence.
withFunctionSyntax
  :: CompiledTemplateResult InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
withFunctionSyntax evaluated =
  updateFunctionForm $ \function -> function
    { functionKind = case functionKind function of
        DeclarationTemplateCallable _ prepare written inv invProof ->
          DeclarationTemplateCallable (Just evaluated) prepare written inv invProof
        CallableFunction _ prepare bodyId inputs inv validation views invProof ->
          CallableFunction (Just evaluated) prepare bodyId inputs inv validation views invProof
        other -> other
    }

makePrimitiveFunctionBody
  :: PrimitiveFunctionBodyKind
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makePrimitiveFunctionBody kind inverseProof body =
  makePrimitiveFunctionBodyWithIdentity kind inverseProof (\_ _ -> body)

makePrimitiveFunctionBodyWithIdentity
  :: PrimitiveFunctionBodyKind
  -> Maybe (Either InterpretingError FunctionInverseProof)
  -> (EvaluationIdentity -> ScopeActivation -> InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makePrimitiveFunctionBodyWithIdentity kind inverseProof body =
  buildValue
    (FunctionForm implementation)
    (TotalMapCarrier NoInsertion emptyInterpretedMap IndeterminateInterpretedMapLength Nothing)
    (FunctionBodySemantics kind)
  where
    implementation = EvaluatedFunction
      { functionDomain = anyTypeValue
      , functionCodomain = anyTypeValue
      , functionKind = PrimitiveFunctionBody
          (makePrimitiveFunctionBodyIdentity kind)
          (\callId activation prepared -> do
            value <- body callId activation (functionPreparedArgument prepared)
            pure (EvaluatedFunctionInvocation value Nothing))
          inverseProof
      }

interpretedFunction :: InterpretedValue -> Maybe EvaluatedFunction
interpretedFunction value = case exactValueForm value of
  Just (FunctionForm function) -> Just function
  _ -> Nothing

interpretedFunctionBody :: InterpretedValue -> Maybe EvaluatedFunction
interpretedFunctionBody value = case valueSourceForm value of
  FunctionForm function
    | PrimitiveFunctionBody {} <- functionKind function -> Just function
  DependentDeclarationValueForm decl ->
    interpretedFunctionBody (declarationEffectivePayload decl)
  _ -> Nothing

interpretedFunctionInverse
  :: InterpretedValue
  -> Maybe (Either InterpretingError FunctionInverseProof)
interpretedFunctionInverse value =
  interpretedFunction value >>= functionInverse

functionAlternatives :: InterpretedValue -> [EvaluatedFunction]
functionAlternatives value = case valueSourceForm value of
  EitherForm alternatives ->
    functionAlternatives (evaluatedEitherLeft alternatives)
      <> functionAlternatives (evaluatedEitherRight alternatives)
  DependentDeclarationValueForm decl ->
    functionAlternatives (declarationEffectivePayload decl)
  FunctionForm function -> [function]
  _ -> []

-- | True only when every branch of the value is callable. Merely finding a
-- function somewhere inside an Either is not enough: mixed federations still
-- use ordinary structural specification and subfederation rules.
isFunctionFamily :: InterpretedValue -> Bool
isFunctionFamily value = case valueSourceForm value of
  EitherForm alternatives ->
    isFunctionFamily (evaluatedEitherLeft alternatives)
      && isFunctionFamily (evaluatedEitherRight alternatives)
  DependentDeclarationValueForm decl ->
    isFunctionFamily (declarationEffectivePayload decl)
  FunctionForm _ -> True
  _ -> False

dependentSumSpecify
  :: DependentSumView
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
dependentSumSpecify (CollectionSumView c) = collectionSpecify c
dependentSumSpecify (ExistentialSumView e) = existentialSpecify e

makeDependentSumCollectionValue
  :: CollectionDependentSumKind
  -> ValueSemantics
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeDependentSumCollectionValue kind semantics staticTarget specify access =
  makeFederationMapValue
    (DependentSumForm (CollectionDependentSum staticTarget specify access kind))
    (interpretedInsertionCapability staticTarget)
    (interpretedMap staticTarget)
    (interpretedAtlasMapFederation staticTarget)
    UnknownInhabitation
    IndeterminateInterpretedMapLength
    NoOrderedView
    semantics

makeListDependentSumValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeListDependentSumValue elementType =
  makeDependentSumCollectionValue
    (ListDependentSum elementType)
    (ListSemantics (interpretedSemantics elementType))

makeStreamDependentSumValue
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeStreamDependentSumValue elementType =
  makeDependentSumCollectionValue
    (StreamDependentSum elementType)
    (StreamSemantics (interpretedSemantics elementType))

-- | Construct an existential package validation view for a generic function
-- value. 'reservationTarget' is retained lazily without forcing the body.
makeExistentialPackageView
  :: InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Maybe InterpretedValue
  -> ExistentialPackageView
makeExistentialPackageView = ExistentialPackageView

collectionDependentSumView :: InterpretedValue -> Maybe CollectionDependentSum
collectionDependentSumView value =
  case exactValueForm value of
    Just (DependentSumForm dependent) -> Just dependent
    Just (CoalizationForm inner) -> collectionDependentSumView inner
    _ -> Nothing

dependentSumView :: InterpretedValue -> Maybe DependentSumView
dependentSumView value =
  case collectionDependentSumView value of
    Just dependent -> Just (CollectionSumView dependent)
    Nothing -> case exactValueForm value of
      Just (FunctionForm function) -> ExistentialSumView <$> functionExistentialView function
      _ -> Nothing

dependentSumElementType :: InterpretedValue -> Maybe InterpretedValue
dependentSumElementType value =
  case interpretedSpecificationTargetEvidence value
      >>= dependentSumElementType of
    Just elementType -> Just elementType
    Nothing ->
      case collectionKind <$> collectionDependentSumView value of
        Just (ListDependentSum elementType) -> Just elementType
        Just (StreamDependentSum elementType) -> Just elementType
        Nothing -> case valueView value of
          SpecifiedValue (FederationSpecification _ _ branches) _ ->
            commonElementTypes (map dependentSumElementType branches)
          SpecifiedValue spec _ ->
            dependentSumElementType (valueSpecificationTarget spec)
          ExactValue (EitherForm alternatives) -> commonElementType
            (dependentSumElementType (evaluatedEitherLeft alternatives))
            (dependentSumElementType (evaluatedEitherRight alternatives))
          _ -> Nothing
  where
    commonElementType (Just left) (Just right)
      | valuesProveEqual left right =
          Just left
    commonElementType _ _ = Nothing
    commonElementTypes [] = Nothing
    commonElementTypes (first : remaining) =
      foldl commonElementType first remaining

hasDependentArgumentFamily :: InterpretedValue -> Bool
hasDependentArgumentFamily value =
  case dependentSumView value of
    Just _ -> True
    Nothing -> case exactValueForm value of
      Just (EitherForm alternatives) ->
        hasDependentArgumentFamily (evaluatedEitherLeft alternatives)
          || hasDependentArgumentFamily (evaluatedEitherRight alternatives)
      _ -> False

-- | Internal helper for 'Evaluation.Overload' transforming a projected
-- collection dependent sum's access projection. Not exported from 'DatraTypes'.
mapCollectionDependentSumAccess
  :: (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
mapCollectionDependentSumAccess access value =
  case exactValueForm value of
    Just (DependentSumForm dependent) ->
      updateValueForm (DependentSumForm (dependent { collectionAccess = access })) value
    Just (CoalizationForm inner) ->
      updateValueForm (CoalizationForm (mapCollectionDependentSumAccess access inner)) value
    _ -> value
