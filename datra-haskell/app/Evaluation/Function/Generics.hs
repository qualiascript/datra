-- | Prepare generic names and enforce telescope, witness and projection rules.
--
-- Isolated from raw string / 'NonEmptyStringLang' logic: generic binders and
-- ordinary parameters are tracked strictly by position ('genericBinderPosition'
-- / 'ParameterSlotIndex') and opaque 'BinderName' capabilities (precomputed
-- 'NamePrivacy', overlap, admittance, and reference matching — no 'Eq').
module Evaluation.Function.Generics
  ( prepareGenericBinders
  , validateGenericFunctionType
  , genericDomainBindings
  , genericWitnessDeclarations
  , evaluateGenericBound
  , validateGenericArgumentsExcept
  , inferGenericArgument
  , prepareProtectedDomain
  , splitExistentialRow
  , genericFamilyEnvelope
  , genericFunctionCoalizedMapView
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, unless, when)
import Data.Either (isRight)
import Data.List (find)
import Data.Maybe (isNothing)
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  , mapExpressionChildren
  )
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes
import DatraTypes.Evaluation (Interpreter, ResolutionStack, ScopedInterpreter)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , forwardGenericBoundReference
  , functionTypeIdentifiers
  , genericBinders
  )
import DatraTypes.Scope (DependentDeclarationBinding, Scope (..))
import Evaluation.Scope
  ( bindBinderName
  , bindParameterSlot
  , enterScopeWithReceiver
  , extendDependentDeclarations
  , handoffScopeValue
  , scopeChildEvaluationIdentity
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff, protectGenericExistential)
import Evaluation.Scope.Protection (currentScopeLabel, protectWithPoliciesOf)

prepareGenericBinders
  :: Interpreter
  -> Expression
  -> Either InterpretingError [GenericBinder BinderName]
prepareGenericBinders evaluate = traverse prepare . indexedSlots . genericBinders
  where
    prepare (slot, argument) = do
      mName <- evaluateStaticIdentifierName evaluate (genericArgumentName argument)
      binderName <- maybe (Left AmbiguousStringTemplate) Right mName
      when (genericArgumentOptional argument) (requirePublicOptionalBinder binderName)
      pure (GenericBinder (slotOffset slot) argument binderName)

validateGenericFunctionType
  :: Interpreter
  -> [GenericBinder BinderName]
  -> Expression
  -> Expression
  -> Either InterpretingError ()
validateGenericFunctionType evaluate generics domain codomain = do
  checkDistinctPairs validatePeer generics
  case forwardGenericBoundReference
      (SimpleIdentifierString . binderNameDiagnosticLabel)
      binderNameMatchesReference generics of
    Just (SimpleIdentifierString owner, SimpleIdentifierString referenced) ->
      Left (ForwardGenericBoundReference owner referenced)
    Nothing -> pure ()
  let introduced = functionTypeIdentifiers domain <> functionTypeIdentifiers codomain
  mapM_ (\binder -> mapM_ (validateIdentifier binder) introduced) generics
  where
    validatePeer binder peer =
      requireDisjointNameOverlap
        (Just <$> binderNamesOverlap (genericBinderNames binder) (genericBinderNames peer))
        (Just (binderSource binder, binderSource peer))

    validateIdentifier binder (nameExpr, providerExpr) = do
      mOther <- evaluateStaticIdentifierName evaluate nameExpr
      case mOther of
        Nothing -> pure ()
        Just otherName ->
          requireDisjointNameOverlap
            (Just <$> binderNamesOverlap (genericBinderNames binder) otherName)
            (Just (binderSource binder, providerExpr))

    binderSource = GenericIntroductionExpression . genericBinderArgument

genericWitnessDeclarations
  :: GenericBinder BinderName -> InterpretedValue -> [DependentDeclarationBinding]
genericWitnessDeclarations binder witness =
  [bindBinderName (genericArgumentName (genericBinderArgument binder)) (genericBinderNames binder) witness]

-- | Install completed witness slots directly by binder position and compiled
-- parameter slot, retaining each opaque 'BinderName' namespace.
genericDomainBindings
  :: [GenericBinder BinderName] -> MatchedArgumentBindings -> [DependentDeclarationBinding]
genericDomainBindings binders (MatchedArgumentBindings generics named) =
  concat
    [ genericWitnessDeclarations binder value
    | (position, value) <- generics
    , Just binder <- [find ((== position) . genericBinderPosition) binders]
    ]
    <> [bindParameterSlot (matchedBindingName binding) (matchedBindingValue binding) | binding <- named]

evaluateGenericBound
  :: ScopedInterpreter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclarationBinding]
  -> GenericBinder BinderName
  -> Either InterpretingError InterpretedValue
evaluateGenericBound evaluate identity scope resolving prior binder =
  maybe (Right anyTypeValue)
    (evaluate identity (extendDependentDeclarations prior scope) resolving)
    (genericArgumentBound (genericBinderArgument binder))

requireGenericWitness
  :: GenericBinder BinderName
  -> [(Int, InterpretedValue)]
  -> Either InterpretingError InterpretedValue
requireGenericWitness binder bindings =
  maybe
    (Left (UnknownIdentifier (binderNameDiagnosticLabel (genericBinderNames binder))))
    Right
    (lookup (genericBinderPosition binder) bindings)

-- | Validate the generic telescope from left to right, then validate ordinary
-- parameter slots strictly by 'ParameterSlotIndex' in the resulting scope.
validateGenericArgumentsExcept
  :: ScopedInterpreter
  -> [Int]
  -> Scope
  -> ResolutionStack
  -> [GenericBinder BinderName]
  -> [CompiledOrdinarySlot]
  -> MatchedArgumentBindings
  -> Either InterpretingError ()
validateGenericArgumentsExcept
    evaluate trustedPositions captured resolving generics ordinarySlots supplied =
  validateGenerics [] generics
  where
    validateGenerics genericScope [] =
      validateSlots genericScope [] ordinarySlots
    validateGenerics genericScope (binder : remaining) = do
      let position = genericBinderPosition binder
      witness <- requireGenericWitness binder (matchedGenericBindings supplied)
      unless (position `elem` trustedPositions) $ do
        target <- evaluateGenericBound evaluate
          (scopeChildEvaluationIdentity (fromIntegral position) captured)
          captured resolving genericScope binder
        () <$ specifyValues witness target
      validateGenerics
        (genericWitnessDeclarations binder witness <> genericScope)
        remaining

    validateSlots _ _ [] = Right ()
    validateSlots genericScope priorNamed (slot : remaining) = do
      nextPrior <- case findSlotBinding (ordinarySlotIndex slot) of
        Just binding -> do
          case ordinarySlotAnnotation slot of
            Just annotation -> do
              target <- evaluate
                (scopeChildEvaluationIdentity
                  (fromIntegral (length genericScope + length priorNamed)) captured)
                (extendDependentDeclarations (priorNamed <> genericScope) captured)
                resolving
                annotation
              () <$ specifyValues (matchedBindingValue binding) target
            Nothing -> Right ()
          pure (bindParameterSlot (matchedBindingName binding) (matchedBindingValue binding) : priorNamed)
        Nothing -> pure priorNamed
      validateSlots genericScope nextPrior remaining

    findSlotBinding slotIdx =
      find ((== slotIdx) . matchedBindingSlotIndex) (matchedNamedBindings supplied)

inferGenericArgument
  :: ScopedInterpreter
  -> Scope
  -> ResolutionStack
  -> [GenericBinder BinderName]
  -> GenericArgumentBinder
  -> InterpretedValue
  -> [InterpretedValue]
  -> [(GenericArgumentBinder, InterpretedValue)]
  -> Either InterpretingError InterpretedValue
inferGenericArgument evaluate captured resolving generics binder _ evidence prior = do
  selected <- maybe (Left (UnknownIdentifier label)) Right
    (find ((== genericArgumentBinderPosition binder) . genericBinderPosition) generics)
  let currentBindings = genericDomainBindings generics
        (MatchedArgumentBindings [(genericArgumentBinderPosition p, v) | (p, v) <- prior] [])
  bound <- evaluateGenericBound evaluate
    (scopeChildEvaluationIdentity (fromIntegral (length prior)) captured)
    captured resolving currentBindings selected
  let admissible = filter (isRight . (`specifyValues` bound)) evidence
  case admissible of
    [] -> Left (OverloadError OverloadNoMatch)
    first : remaining -> foldM combineInferenceEvidence first remaining
  where
    label = binderNameDiagnosticLabel (genericArgumentBinderName binder)

    isSubfederation source target =
      either (const False) id (subfederationValues source target >>= booleanCondition)

    combineInferenceEvidence left right
      | isSubfederation left right = Right right
      | isSubfederation right left = Right left
      | otherwise = eitherValue left right

-- | Split a dependent-sum package without letting an optional generic slot
-- consume the entire package as one positional value. Explicitly named
-- witnesses win; optional names may otherwise consume the next unnamed
-- member. The unconsumed members form the dependent fibre.
splitExistentialRow
  :: [GenericBinder BinderName]
  -> [InterpretedValue]
  -> Maybe ([InterpretedValue], [InterpretedValue])
splitExistentialRow binders = select [] binders
  where
    select selected [] remaining = Just (reverse selected, remaining)
    select selected (binder : later) remaining = do
      let optionalName = genericArgumentOptional (genericBinderArgument binder)
      (witness, rest) <-
        removeFirst
          (maybe False (binderNameAdmitsSupplied (genericBinderNames binder)) . fst . suppliedArgumentValue)
          remaining
          <|> if optionalName
            then removeFirst
              (isNothing . fst . suppliedArgumentValue)
              remaining
            else Nothing
      select (witness : selected) later rest

    removeFirst _ [] = Nothing
    removeFirst predicate (value : remaining)
      | predicate value = Just (value, remaining)
      | otherwise = do
          (selected, rest) <- removeFirst predicate remaining
          pure (selected, value : rest)

-- | A leading ordinal-indexed generic gives a function an ordinary lazy Atlas
-- view. Atomic valued ranges and products of them share this interface. Each
-- selected witness fixes one telescope entry; another enumerable entry makes
-- the next curried map. Naming optionality and privacy affect calls, not
-- whether this map view exists.
genericFunctionCoalizedMapView
  :: ScopedInterpreter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [GenericBinder BinderName]
  -> ( [(Int, InterpretedValue)]
       -> InterpretedValue
       -> Either InterpretingError PreparedFunctionArgument)
  -> ( EvaluationIdentity
       -> ScopeActivation
       -> PreparedFunctionArgument
       -> Either InterpretingError EvaluatedFunctionInvocation)
  -> Either InterpretingError (Maybe InterpretedValue)
genericFunctionCoalizedMapView
    evaluate identity captured resolving generics prepare invoke =
  case generics of
    [] -> Right Nothing
    _ -> build [] generics
  where
    build selected [] = do
      prepared <- prepare (reverse selected) (makeAtlasMap 0 [])
      invocation <- invoke
        (childEvaluationIdentity (fromIntegral (length selected)) identity)
        (scopeActivation captured) prepared
      let mapped = functionInvocationValue invocation
      pure (if isEmptyMap mapped then Nothing else Just mapped)
    build selected (binder : remaining) = do
      let selectedScope = genericDomainBindings generics (MatchedArgumentBindings selected [])
      bound <- evaluateGenericBound evaluate
        (childEvaluationIdentity (fromIntegral (length selected)) identity)
        captured resolving selectedScope binder
      case interpretedDependentDeclarationFamily bound of
        Just sourceFamily
          | Just sourceEnum <- dependentDeclarationFamilyEnumeration sourceFamily ->
              let (mappedFamily, mappedEnum) = mapFamily selected binder remaining bound sourceFamily sourceEnum
              in Just <$> coalizePreferredEnumeration mappedFamily mappedEnum
        _ -> case ordinalIndexedValueFamily bound of
          Nothing -> pure Nothing
          Just family -> pure (Just (makeCheckedLazyMapValue
            (ordinalIndexedFamilyOrderType family)
            (\position -> ordinalIndexedFamilyValueAt family position >>= maybe (Right Nothing)
              (\witness -> build ((genericBinderPosition binder, witness) : selected) remaining))))

    mapFamily selected binder remaining bound sourceFamily sourceEnum =
      (DependentDeclarationFamily Nothing mappedNs (Just mappedEnum), mappedEnum)
      where
        sourceNs = dependentDeclarationFamilyNamespace sourceFamily
        mappedNs = NamedNamespace (namedNamespaceKeyDomain sourceNs) $ \name -> do
          matched <- namedNamespaceSelectMember sourceNs name
          case matched of
            Nothing -> Right Nothing
            Just demandSource -> case demandSource >>= mapNamedMember selected binder remaining bound of
              Left failure -> Right (Just (Left failure))
              Right Nothing -> Right Nothing
              Right (Just member) -> Right (Just (Right member))
        mappedEnum = DeclarationFamilyEnumeration
          (mapOrdinalProjection <$> familyCollectionProjection sourceEnum)
          (fmap (fmap mapOrdinalProjection) (familyOrdinalProjection sourceEnum))
        mapOrdinalProjection sourceOrdinal = OrdinalMemberProjection
          (ordinalMemberOrderType sourceOrdinal)
          (\position -> do
            sourceMember <- ordinalMemberAt sourceOrdinal position
            case sourceMember of
              Nothing -> Right Nothing
              Just member -> mapNamedMember selected binder remaining bound member)

    mapNamedMember selected binder remaining bound member = do
      witness <- case dependentSumElementType bound of
        Just elementType -> specifyDependentSumElement
          (namedMemberValue member) elementType
        Nothing -> Right (namedMemberValue member)
      mapped <- build
          ( (genericBinderPosition binder, witness)
          : selected
          )
          remaining
      pure (NamedMember (namedMemberName member) <$> mapped)

-- | Replace a prefix ending at a generic-sum witness with its open-prefix
-- envelope.  The resulting value contains every identifier name admitted by
-- the family, which lets argument matching reserve such names before choosing
-- one concrete page.
genericFamilyEnvelope
  :: [GenericBinder BinderName]
  -> Expression
  -> Maybe Expression
genericFamilyEnvelope generics expressionValue =
  if null sumBinders
    then Nothing
    else
      let transformed = go expressionValue
      in if transformed == expressionValue then Nothing else Just transformed
  where
    sumBinders = filter
      ((== GenericSum) . genericArgumentPolarity . genericBinderArgument) generics
    go current =
      case current of
        SuperEllipsisRange lower (IdentifierReference name)
          | any ((`binderNameMatchesReference` name) . genericBinderNames) sumBinders ->
              SuperEllipsisRangePlus (go lower)
        FunctionTypeExpression {} -> current
        _ -> mapExpressionChildren go current

-- | Protect every generic witness and ordinary parameter slot by
-- 'ParameterSlotIndex' in telescope order, returning the complete protected
-- 'MatchedArgumentBindings' for body installation.
prepareProtectedDomain
  :: ScopedInterpreter
  -> Scope
  -> Scope
  -> ResolutionStack
  -> [GenericBinder BinderName]
  -> [CompiledOrdinarySlot]
  -> MatchedArgumentBindings
  -> Either InterpretingError MatchedArgumentBindings
prepareProtectedDomain
    evaluate bodyScope parent resolving generics ordinarySlots supplied = do
  preparedGenerics <- go [] generics
  preparedNamed <- protectBindings preparedGenerics [] (matchedNamedBindings supplied)
  pure MatchedArgumentBindings
    { matchedGenericBindings =
        [(position, handoffScopeValue domainScope value) | (position, value) <- preparedGenerics]
    , matchedNamedBindings =
        [ binding { matchedBindingValue = handoffScopeValue domainScope (matchedBindingValue binding) }
        | binding <- preparedNamed
        ]
    }
  where
    domainScope = enterScopeWithReceiver
      (scopeChildEvaluationIdentity 0 parent)
      (scopeActivation bodyScope)
      genericContinuationHandoff
      parent
    domainActivation = scopeActivation domainScope
    domainLabel = currentScopeLabel domainActivation

    go prepared [] = Right (reverse prepared)
    go prepared (binder : remaining) = do
      let position = genericBinderPosition binder
          dependentScope = genericDomainBindings generics (MatchedArgumentBindings prepared [])
      witness <- requireGenericWitness binder (matchedGenericBindings supplied)
      protectedWitness <- case genericArgumentPolarity (genericBinderArgument binder) of
        GenericSum -> pure (protectGenericExistential domainLabel witness)
        GenericProduct -> do
          target <- evaluateGenericBound evaluate
            (scopeChildEvaluationIdentity (fromIntegral position) domainScope)
            domainScope resolving dependentScope binder
          pure (protectWithPoliciesOf domainActivation [target] witness)
      go ((position, protectedWitness) : prepared) remaining

    protectBindings _ prepared [] = Right (reverse prepared)
    protectBindings preparedGenerics prepared (binding : remaining) = do
      protectedBinding <- case findSlotAnnotation (matchedBindingSlotIndex binding) of
        Just annotation -> do
          target <- evaluate
            (scopeChildEvaluationIdentity
              (fromIntegral (length preparedGenerics + length prepared)) domainScope)
            (extendDependentDeclarations
              (genericDomainBindings generics (MatchedArgumentBindings preparedGenerics (reverse prepared)))
              domainScope)
            resolving
            annotation
          let protected = protectWithPoliciesOf domainActivation [target] (matchedBindingValue binding)
          pure (binding { matchedBindingValue = protected })
        Nothing -> Right binding
      protectBindings preparedGenerics (protectedBinding : prepared) remaining

    findSlotAnnotation slotIdx =
      find ((== slotIdx) . ordinarySlotIndex) ordinarySlots >>= ordinarySlotAnnotation
