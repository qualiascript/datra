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
import Control.Monad (foldM, unless)
import Control.Monad.Trans.Writer.Strict (runWriter, tell)
import Data.Either (isRight)
import Data.List (find)
import Data.Maybe (isJust, isNothing)
import Data.Monoid (Any (..))
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  , traverseExpressionChildren
  )
import DatraLanguage.SlotIndex (indexedSlots)
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , Interpreter
  , askIdentity
  , askScope
  , captureEval
  , evalExpression
  , inEvalContext
  , liftEitherEval
  , withEvalIdentity
  , withEvalScope
  )
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , forwardGenericBoundReference
  , functionTypeIdentifiers
  , genericBinders
  )
import DatraTypes.Scope (DependentDeclarationBinding, Scope, scopeActivation)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( bindBinderName
  , bindParameterSlot
  , enterScopeWithReceiver
  , extendDependentDeclarations
  , handoffScopeValue
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff, protectGenericExistential)
import Evaluation.Scope.Protection (currentScopeLabel, protectWithPoliciesOf)

prepareGenericBinders
  :: Interpreter
  -> Expression
  -> Either InterpretingError [GenericBinder NamedSlotBinding]
prepareGenericBinders evaluate = traverse prepare . indexedSlots . genericBinders
  where
    prepare (slot, argument) = do
      mBinding <- evaluateIdentifierHead evaluate (genericArgumentName argument)
      binding <- maybe (Left AmbiguousStringTemplate) Right mBinding
      pure (GenericBinder slot argument binding)

validateGenericFunctionType
  :: Interpreter
  -> [GenericBinder NamedSlotBinding]
  -> Expression
  -> Expression
  -> Either InterpretingError ()
validateGenericFunctionType evaluate generics domain codomain = do
  checkDistinctPairs validatePeer generics
  case forwardGenericBoundReference
      (SimpleIdentifierString . Strings.nonEmptyLangRepresentative . binderNameLanguage . namedSlotBinder)
      (binderNameMatchesReference . namedSlotBinder) generics of
    Just (SimpleIdentifierString owner, SimpleIdentifierString referenced) ->
      Left (ForwardGenericBoundReference
        (Strings.nonEmptyStringToText owner)
        (Strings.nonEmptyStringToText referenced))
    Nothing -> pure ()
  let introduced = functionTypeIdentifiers domain <> functionTypeIdentifiers codomain
  mapM_ (\binder -> mapM_ (validateIdentifier binder) introduced) generics
  where
    validatePeer binder peer =
      requireDisjointNameOverlap
        (Just <$> binderNamesOverlap
          (namedSlotBinder (genericBinderNames binder))
          (namedSlotBinder (genericBinderNames peer)))
        (Just (binderSource binder, binderSource peer))

    validateIdentifier binder (nameExpr, providerExpr) = do
      mOther <- evaluateStaticIdentifierName evaluate nameExpr
      case mOther of
        Nothing -> pure ()
        Just otherName ->
          requireDisjointNameOverlap
            (Just <$> binderNamesOverlap (namedSlotBinder (genericBinderNames binder)) otherName)
            (Just (binderSource binder, providerExpr))

    binderSource = GenericIntroductionExpression . genericBinderArgument

genericWitnessDeclarations
  :: GenericBinder NamedSlotBinding -> InterpretedValue -> [DependentDeclarationBinding]
genericWitnessDeclarations binder witness =
  [bindBinderName (genericArgumentName (genericBinderArgument binder))
    (namedSlotBinder (genericBinderNames binder)) witness]

-- | Install completed witness slots directly by binder position and compiled
-- parameter slot, retaining each opaque 'BinderName' namespace.
genericDomainBindings
  :: [GenericBinder NamedSlotBinding] -> MatchedArgumentBindings -> [DependentDeclarationBinding]
genericDomainBindings binders (MatchedArgumentBindings generics named) =
  concat
    [ genericWitnessDeclarations binder value
    | (position, value) <- generics
    , Just binder <- [find ((== position) . genericBinderPosition) binders]
    ]
    <> [bindParameterSlot (matchedBindingName binding) (matchedBindingValue binding) | binding <- named]

evaluateGenericBound
  :: [DependentDeclarationBinding]
  -> GenericBinder NamedSlotBinding
  -> EvalM InterpretedValue
evaluateGenericBound prior binder = case genericArgumentBound (genericBinderArgument binder) of
  Nothing -> pure anyTypeValue
  Just boundExpr -> do
    scope <- askScope
    withEvalScope (extendDependentDeclarations prior scope) (evalExpression boundExpr)

requireGenericWitness
  :: GenericBinder NamedSlotBinding
  -> [(GenericBinderIndex, InterpretedValue)]
  -> Either InterpretingError InterpretedValue
requireGenericWitness binder bindings =
  maybe
    (Left (UnknownIdentifier (binderNameDiagnosticLabel (namedSlotBinder (genericBinderNames binder)))))
    Right
    (lookup (genericBinderPosition binder) bindings)

-- | Validate the generic telescope from left to right, then validate ordinary
-- parameter slots strictly by 'ParameterSlotIndex' in the resulting scope.
validateGenericArgumentsExcept
  :: [GenericBinderIndex]
  -> [GenericBinder NamedSlotBinding]
  -> [CompiledOrdinarySlot]
  -> MatchedArgumentBindings
  -> EvalM ()
validateGenericArgumentsExcept trustedPositions generics ordinarySlots supplied = do
  identity <- askIdentity
  captured <- askScope
  let genericsId :& slotsId :& _ = forkIdentities identity
      validateGenerics genericScope [] =
        validateSlots genericScope [] ordinarySlots
      validateGenerics genericScope (binder : remaining) = do
        let position = genericBinderPosition binder
        witness <- liftEitherEval (requireGenericWitness binder (matchedGenericBindings supplied))
        unless (position `elem` trustedPositions) $ do
          target <- withEvalIdentity (slotEvaluationIdentity position genericsId)
            (evaluateGenericBound genericScope binder)
          () <$ liftEitherEval (specifyValues witness target)
        validateGenerics
          (genericWitnessDeclarations binder witness <> genericScope)
          remaining

      validateSlots _ _ [] = pure ()
      validateSlots genericScope priorNamed (slot : remaining) = do
        nextPrior <- case findSlotBinding (ordinarySlotIndex slot) of
          Just binding -> do
            case ordinarySlotAnnotation slot of
              Just annotation -> do
                target <- inEvalContext
                  (slotEvaluationIdentity (ordinarySlotIndex slot) slotsId)
                  (extendDependentDeclarations (priorNamed <> genericScope) captured)
                  (evalExpression annotation)
                () <$ liftEitherEval (specifyValues (matchedBindingValue binding) target)
              Nothing -> pure ()
            pure (bindParameterSlot (matchedBindingName binding) (matchedBindingValue binding) : priorNamed)
          Nothing -> pure priorNamed
        validateSlots genericScope nextPrior remaining

      findSlotBinding slotIdx =
        find ((== slotIdx) . matchedBindingSlotIndex) (matchedNamedBindings supplied)
  validateGenerics [] generics

inferGenericArgument
  :: [GenericBinder NamedSlotBinding]
  -> GenericArgumentBinder
  -> InterpretedValue
  -> [InterpretedValue]
  -> [(GenericArgumentBinder, InterpretedValue)]
  -> EvalM InterpretedValue
inferGenericArgument generics binder _ evidence prior = do
  identity <- askIdentity
  selected <- liftEitherEval $ maybe (Left (UnknownIdentifier label)) Right
    (find ((== genericArgumentBinderPosition binder) . genericBinderPosition) generics)
  let currentBindings = genericDomainBindings generics
        (MatchedArgumentBindings [(genericArgumentBinderPosition p, v) | (p, v) <- prior] [])
  bound <- withEvalIdentity (slotEvaluationIdentity (genericArgumentBinderPosition binder) identity)
    (evaluateGenericBound currentBindings selected)
  let admissible = filter (isRight . (`specifyValues` bound)) evidence
  liftEitherEval $ case admissible of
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
  :: [GenericBinder NamedSlotBinding]
  -> [InterpretedValue]
  -> Maybe ([InterpretedValue], [InterpretedValue])
splitExistentialRow binders = select [] binders
  where
    select selected [] remaining = Just (reverse selected, remaining)
    select selected (binder : later) remaining = do
      let named = genericBinderNames binder
          optionalName = namedSlotIsOptional named
      (witness, rest) <-
        removeFirst
          (maybe False (binderNameAdmitsSupplied (namedSlotBinder named)) . fst . suppliedArgumentValue)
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
  :: [GenericBinder NamedSlotBinding]
  -> ( [(GenericBinderIndex, InterpretedValue)]
       -> InterpretedValue
       -> Either InterpretingError PreparedFunctionArgument)
  -> ( EvaluationIdentity
       -> ScopeActivation
       -> PreparedFunctionArgument
       -> Either InterpretingError EvaluatedFunctionInvocation)
  -> EvalM (Maybe InterpretedValue)
genericFunctionCoalizedMapView generics prepare invoke = do
  identity <- askIdentity
  captured <- askScope
  evalBound <- captureEval (\(boundId, selectedScope, binder) ->
    withEvalIdentity boundId (evaluateGenericBound selectedScope binder))
  let build currentId selected [] = do
        prepared <- prepare (reverse selected) emptyAtlasMap
        invocation <- invoke currentId (scopeActivation captured) prepared
        let mapped = functionInvocationValue invocation
        pure (if isEmptyMap mapped then Nothing else Just mapped)
      build currentId selected (binder : remaining) = do
        let boundId :& nextId :& _ = forkIdentities currentId
            selectedScope = genericDomainBindings generics (MatchedArgumentBindings selected [])
        bound <- evalBound (boundId, selectedScope, binder)
        case interpretedDependentDeclarationFamily bound of
          Just sourceFamily
            | isJust (dependentDeclarationFamilyEnumeration sourceFamily) ->
                let mappedFamily = mapDependentDeclarationFamily
                      (mapNamedMember nextId selected binder remaining bound)
                      sourceFamily
                in coalizeDependentDeclarationFamily mappedFamily
          _ -> case ordinalIndexedValueFamily bound of
            Nothing -> pure Nothing
            Just family -> pure (Just (makeCheckedLazyMapValue
              (ordinalFamilyOrderType family)
              (\position -> ordinalFamilyValueAt family position >>= maybe (Right Nothing)
                (\witness -> build nextId ((genericBinderPosition binder, witness) : selected) remaining))))

      mapNamedMember nextId selected binder remaining bound member = do
        witness <- case dependentSumElementType bound of
          Just elementType -> specifyDependentSumElement
            (namedMemberValue member) elementType
          Nothing -> Right (namedMemberValue member)
        mapped <- build nextId
            ( (genericBinderPosition binder, witness)
            : selected
            )
            remaining
        pure (NamedMember (namedMemberName member) <$> mapped)
  liftEitherEval $ case generics of
    [] -> Right Nothing
    _ -> build identity [] generics

-- | Replace a prefix ending at a generic-sum witness with its open-prefix
-- envelope.  The resulting value contains every identifier name admitted by
-- the family, which lets argument matching reserve such names before choosing
-- one concrete page.
genericFamilyEnvelope
  :: [GenericBinder NamedSlotBinding]
  -> Expression
  -> Maybe Expression
genericFamilyEnvelope generics expressionValue
  | null sumBinders = Nothing
  | otherwise = case runWriter (go expressionValue) of
      (transformed, Any True) -> Just transformed
      (_, Any False) -> Nothing
  where
    sumBinders = filter
      ((== GenericSum) . genericArgumentPolarity . genericBinderArgument) generics
    go current =
      case current of
        SuperEllipsisRange lower (IdentifierReference name)
          | any ((`binderNameMatchesReference` name) . namedSlotBinder . genericBinderNames) sumBinders ->
              tell (Any True) >> SuperEllipsisRangePlus <$> go lower
        FunctionTypeExpression {} -> pure current
        _ -> traverseExpressionChildren go current

-- | Protect every generic witness and ordinary parameter slot by
-- 'ParameterSlotIndex' in telescope order, returning the complete protected
-- 'MatchedArgumentBindings' for body installation.
prepareProtectedDomain
  :: Scope
  -> [GenericBinder NamedSlotBinding]
  -> [CompiledOrdinarySlot]
  -> MatchedArgumentBindings
  -> EvalM MatchedArgumentBindings
prepareProtectedDomain bodyScope generics ordinarySlots supplied = do
  identity <- askIdentity
  parent <- askScope
  let domainId :& genericsId :& slotsId :& _ = forkIdentities identity
      domainScope = enterScopeWithReceiver
        domainId
        (scopeActivation bodyScope)
        genericContinuationHandoff
        parent
      domainActivation = scopeActivation domainScope
      domainLabel = currentScopeLabel domainActivation

      go prepared [] = pure (reverse prepared)
      go prepared (binder : remaining) = do
        let position = genericBinderPosition binder
            dependentScope = genericDomainBindings generics (MatchedArgumentBindings prepared [])
        witness <- liftEitherEval (requireGenericWitness binder (matchedGenericBindings supplied))
        protectedWitness <- case genericArgumentPolarity (genericBinderArgument binder) of
          GenericSum -> pure (protectGenericExistential domainLabel witness)
          GenericProduct -> do
            target <- inEvalContext (slotEvaluationIdentity position genericsId) domainScope
              (evaluateGenericBound dependentScope binder)
            pure (protectWithPoliciesOf domainActivation [target] witness)
        go ((position, protectedWitness) : prepared) remaining

      protectBindings _ prepared [] = pure (reverse prepared)
      protectBindings preparedGenerics prepared (binding : remaining) = do
        protectedBinding <- case findSlotAnnotation (matchedBindingSlotIndex binding) of
          Just annotation -> do
            target <- inEvalContext
              (slotEvaluationIdentity (matchedBindingSlotIndex binding) slotsId)
              (extendDependentDeclarations
                (genericDomainBindings generics (MatchedArgumentBindings preparedGenerics (reverse prepared)))
                domainScope)
              (evalExpression annotation)
            let protected = protectWithPoliciesOf domainActivation [target] (matchedBindingValue binding)
            pure (binding { matchedBindingValue = protected })
          Nothing -> pure binding
        protectBindings preparedGenerics (protectedBinding : prepared) remaining

      findSlotAnnotation slotIdx =
        find ((== slotIdx) . ordinarySlotIndex) ordinarySlots >>= ordinarySlotAnnotation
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
