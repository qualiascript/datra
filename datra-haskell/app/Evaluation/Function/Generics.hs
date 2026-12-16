-- | Prepare generic names and enforce telescope, witness and projection rules.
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
import Control.Monad (foldM, unless, zipWithM)
import Data.Either (isRight)
import Data.List (find)
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , mapExpressionChildren
  , simpleIdentifierStringText
  )
import DatraLanguage.Scoping (staticDependentArgument)
import DatraTypes
import DatraTypes.Evaluation (Interpreter, ResolutionStack, ScopedInterpreter)
import DatraTypes.FunctionType
  ( FunctionTypeIdentifier (..)
  , GenericBinder (..)
  , forwardGenericBoundReference
  , functionTypeIdentifiers
  , genericBinders
  )
import DatraTypes.Scope (DependentDeclarationBinding (..), DependentDeclarationImplementation (..), Scope (..))
import Evaluation.Identifier (interpretIdentifierExpression)
import Evaluation.Scope
  ( enterScopeWithReceiver
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , handoffScopeValue
  , scopeChildEvaluationIdentity
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff, protectGenericExistential)
import Evaluation.Scope.Protection (currentScopeLabel, protectWithPoliciesOf)

prepareGenericBinders :: Interpreter -> Expression
  -> Either InterpretingError [GenericBinder NonEmptyStringLang]
prepareGenericBinders evaluate = zipWithM prepare [0 ..] . genericBinders
  where
    prepare position argument = do
      let IdentifierExpressionBody name = genericArgumentName argument
      identifier <- interpretIdentifierExpression evaluate name
      lang <- maybe (Left AmbiguousStringTemplate) Right (identifierExpressionLang identifier)
      pure (GenericBinder position argument lang)

validateGenericFunctionType
  :: Interpreter
  -> [GenericBinder NonEmptyStringLang]
  -> Expression
  -> Expression
  -> Either InterpretingError ()
validateGenericFunctionType evaluate generics domain codomain = do
  checkDistinctPairs validatePeer generics
  case forwardGenericBoundReference
      (SimpleIdentifierString . identifierRepresentative)
      (\names -> flip identifierMember names . simpleIdentifierStringText) generics of
    Just (SimpleIdentifierString owner, SimpleIdentifierString referenced) ->
      Left (ForwardGenericBoundReference owner referenced)
    Nothing -> pure ()
  let introduced = functionTypeIdentifiers domain <> functionTypeIdentifiers codomain
  mapM_ (\binder -> mapM_ (validateIdentifier binder) introduced) generics
  where
    validatePeer binder peer =
      requireDisjointNameOverlap
        (identifierLangOverlap (genericBinderNames binder) (genericBinderNames peer))
        (Just (binderSource binder, binderSource peer))

    validateIdentifier binder introduced = case introduced of
      SimpleFunctionTypeIdentifier name ->
        if genericBinderAcceptsName (simpleIdentifierStringText name) binder
          then collision binder (IdentifierReference name) (Just (simpleIdentifierStringText name))
          else pure ()
      DependentFunctionTypeIdentifier expressionValue -> do
        identifier <- evaluate expressionValue
        case identifierNameLanguage identifier of
          Nothing -> collision binder expressionValue Nothing
          Just lang -> compareNames binder expressionValue lang

    compareNames binder provider other =
      requireDisjointNameOverlap
        (identifierOverlap (genericBinderNames binder) other)
        (Just (binderSource binder, provider))

    binderSource = GenericIntroductionExpression . genericBinderArgument
    collision binder provider witness =
      Left (OverlappingNames (NameOverlap witness (Just (binderSource binder, provider))))

genericBinderAcceptsName :: String -> GenericBinder NonEmptyStringLang -> Bool
genericBinderAcceptsName name = identifierMember name . genericBinderNames

genericWitnessDeclarations
  :: GenericBinder NonEmptyStringLang -> InterpretedValue -> [DependentDeclarationBinding]
genericWitnessDeclarations binder witness =
  [DependentDeclarationBinding (genericArgumentName (genericBinderArgument binder)) []
    (BoundGenericWitness (genericBinderNames binder) witness)]

-- | Install completed witness slots directly by binder position and ordinary
-- parameter name, retaining the full lexical namespace for each generic slot.
genericDomainBindings
  :: [GenericBinder NonEmptyStringLang] -> MatchedArgumentBindings -> [DependentDeclarationBinding]
genericDomainBindings binders (MatchedArgumentBindings generics named) =
  concat
    [ genericWitnessDeclarations binder value
    | (position, value) <- generics
    , Just binder <- [find ((== position) . genericBinderPosition) binders]
    ]
    <> [evaluatedDependentDeclaration name value | (name, value) <- named]

evaluateGenericBound
  :: ScopedInterpreter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclarationBinding]
  -> GenericBinder NonEmptyStringLang
  -> Either InterpretingError InterpretedValue
evaluateGenericBound evaluate identity scope resolving prior binder =
  evaluate identity (extendDependentDeclarations prior scope)
    resolving (genericArgumentBound (genericBinderArgument binder))

-- | Validate the generic telescope from left to right, then validate ordinary
-- named parameters in the resulting scope. Polarity affects protection, not
-- telescope name resolution.
validateGenericArgumentsExcept
  :: ScopedInterpreter
  -> [Int]
  -> Scope
  -> ResolutionStack
  -> [GenericBinder NonEmptyStringLang]
  -> [Expression]
  -> MatchedArgumentBindings
  -> Either InterpretingError ()
validateGenericArgumentsExcept
    evaluate trustedPositions captured resolving generics domain supplied =
  validateGenerics [] generics
  where
    isGenericName name = any (genericBinderAcceptsName name) generics
    validateGenerics genericScope [] =
      validateEntries genericScope domain
    validateGenerics genericScope (binder : remaining) = do
      let position = genericBinderPosition binder
      witness <- maybe
        (Left (UnknownIdentifier (identifierRepresentative (genericBinderNames binder))))
        Right
        (lookup position (matchedGenericBindings supplied))
      unless (position `elem` trustedPositions) $ do
        target <- evaluateGenericBound evaluate
          (scopeChildEvaluationIdentity (fromIntegral position) captured)
          captured resolving genericScope binder
        () <$ specifyValues witness target
      validateGenerics
        (genericWitnessDeclarations binder witness <> genericScope)
        remaining
    validateEntries _ [] = Right ()
    validateEntries genericScope (entry : remaining) = do
      case namedDomainParameter entry of
        Just (name, annotation)
          | not (isGenericName name) -> validateNamed genericScope name annotation
        _ -> Right ()
      validateEntries genericScope remaining
    validateNamed genericScope name annotation =
      case lookup name (matchedNamedBindings supplied) of
        Nothing -> Right ()
        Just value -> do
          target <- evaluate
            (scopeChildEvaluationIdentity
              (fromIntegral (length genericScope)) captured)
            (extendDependentDeclarations genericScope captured) resolving annotation
          () <$ specifyValues value target

inferGenericArgument
  :: ScopedInterpreter
  -> Scope
  -> ResolutionStack
  -> [GenericBinder NonEmptyStringLang]
  -> GenericArgumentBinder
  -> InterpretedValue
  -> [InterpretedValue]
  -> [(GenericArgumentBinder, InterpretedValue)]
  -> Either InterpretingError InterpretedValue
inferGenericArgument evaluate captured resolving generics binder _ evidence prior = do
  selected <- maybe (Left (UnknownIdentifier name)) Right
    (find ((== genericArgumentBinderPosition binder) . genericBinderPosition) generics)
  let currentBindings =
        [ binding
        | (priorBinder, value) <- prior
        , Just telescopeBinder <- [find ((== genericArgumentBinderPosition priorBinder) . genericBinderPosition) generics]
        , binding <- genericWitnessDeclarations telescopeBinder value
        ]
  bound <- evaluateGenericBound evaluate
    (scopeChildEvaluationIdentity (fromIntegral (length prior)) captured)
    captured resolving currentBindings selected
  let admissible = filter (isRight . (`specifyValues` bound)) evidence
  case admissible of
    [] -> Left (OverloadError OverloadNoMatch)
    first : remaining -> foldM combineInferenceEvidence first remaining
  where
    name = identifierRepresentative (genericArgumentBinderNames binder)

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
  :: [GenericBinder NonEmptyStringLang]
  -> [InterpretedValue]
  -> Maybe ([InterpretedValue], [InterpretedValue])
splitExistentialRow binders = select [] binders
  where
    select selected [] remaining = Just (reverse selected, remaining)
    select selected (binder : later) remaining = do
      let optionalName = genericArgumentOptional (genericBinderArgument binder)
      (witness, rest) <-
        removeFirst
          (maybe False (`genericBinderAcceptsName` binder) . fst . suppliedArgumentValue)
          remaining
          <|> if optionalName
            then removeFirst
              ((== Nothing) . fst . suppliedArgumentValue)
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
  -> [GenericBinder NonEmptyStringLang]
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
      let selectedScope = concat
            [ genericWitnessDeclarations selectedBinder witness
            | selectedBinder <- generics
            , Just witness <- [lookup (genericBinderPosition selectedBinder) selected]
            ]
      bound <- evaluateGenericBound evaluate
        (childEvaluationIdentity (fromIntegral (length selected)) identity)
        captured resolving selectedScope binder
      case namedMapViewForValue bound of
        Just sourceView -> Just <$> coalizePreferredNamedMapView
          (mapNamedView selected binder remaining bound sourceView)
        Nothing -> case ordinalIndexedValueFamily bound of
          Nothing -> pure Nothing
          Just family -> pure (Just (makeCheckedLazyMapValue
            (ordinalIndexedFamilyOrderType family)
            (\position -> ordinalIndexedFamilyValueAt family position >>= maybe (Right Nothing)
              (\witness -> build ((genericBinderPosition binder, witness) : selected) remaining))))

    mapNamedView selected binder remaining bound sourceView =
      NamedMapView (NamedMapProjection
        (mapOrdinalProjection
          <$> namedProjectionCollection sourceProjection)
        (mapAvailability <$> namedProjectionOrdinalAvailability sourceProjection)
        (fmap (fmap Right) . mapMemberByName selected binder remaining bound sourceView))
      where
        sourceProjection = namedMapProjection sourceView
        mapAvailability availability = case availability of
          NamedMapOrdinalAvailable projection ->
            NamedMapOrdinalAvailable (mapOrdinalProjection projection)
          NamedMapOrdinalUnavailable _ -> availability
        mapOrdinalProjection sourceOrdinal = NamedMapOrdinalProjection
          (namedOrdinalProjectionOrderType sourceOrdinal)
          (\position -> do
            sourceMember <-
              namedOrdinalProjectionMemberAt sourceOrdinal position
            case sourceMember of
              Nothing -> Right Nothing
              Just member -> mapNamedMember
                selected binder remaining bound member)

    mapMemberByName selected binder remaining bound sourceView name = do
      sourceMember <- namedMapMemberByName sourceView name
      case sourceMember of
        Nothing -> Right Nothing
        Just member -> mapNamedMember
          selected binder remaining bound member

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
      -- The source member's name indexes the mapped family independently of
      -- any names carried by the mapped value itself.
      pure (NamedMember (namedMemberName member) <$> mapped)

-- | Replace a prefix ending at a generic-sum witness with its open-prefix
-- envelope.  The resulting value contains every identifier name admitted by
-- the family, which lets argument matching reserve such names before choosing
-- one concrete page.
genericFamilyEnvelope
  :: [GenericBinder NonEmptyStringLang]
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
        SuperEllipsisRange lower
            (IdentifierReference (SimpleIdentifierString name))
          | any (genericBinderAcceptsName name) sumBinders -> SuperEllipsisRangePlus (go lower)
        FunctionTypeExpression {} -> current
        _ -> mapExpressionChildren go current

prepareProtectedDomain
  :: ScopedInterpreter
  -> Scope
  -> Scope
  -> ResolutionStack
  -> [GenericBinder NonEmptyStringLang]
  -> [Expression]
  -> MatchedArgumentBindings
  -> Either InterpretingError MatchedArgumentBindings
prepareProtectedDomain
    evaluate bodyScope parent resolving generics domain supplied = do
  preparedGenerics <- go [] generics
  preparedNamed <- protectEntries preparedGenerics [] domain
  pure MatchedArgumentBindings
    { matchedGenericBindings =
        [(position, handoffScopeValue domainScope value) | (position, value) <- preparedGenerics]
    , matchedNamedBindings =
        [(name, handoffScopeValue domainScope value) | (name, value) <- preparedNamed]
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
      witness <- maybe
        (Left (UnknownIdentifier (identifierRepresentative (genericBinderNames binder))))
        Right
        (lookup position (matchedGenericBindings supplied))
      protectedWitness <- case genericArgumentPolarity (genericBinderArgument binder) of
        GenericSum -> pure (protectGenericExistential domainLabel witness)
        GenericProduct -> do
          target <- evaluateGenericBound evaluate
            (scopeChildEvaluationIdentity (fromIntegral position) domainScope)
            domainScope resolving dependentScope binder
          pure (protectWithPoliciesOf domainActivation [target] witness)
      go ((position, protectedWitness) : prepared) remaining

    -- An ordinary parameter inherits every protection policy carried by its
    -- evaluated annotation.  For example, after protecting the existential
    -- witness in @^T@, both @marker : T@ and @value : T@ must enter the body
    -- protected as well.  Merely validating them against T is insufficient:
    -- it would install their raw values and allow the existential to escape.
    protectEntries _ prepared [] = Right prepared
    protectEntries preparedGenerics prepared (entry : remaining) = do
      extended <- case namedDomainParameter entry of
        Just (name, annotation)
          | not (isGenericName name)
          , Just value <- lookup name (matchedNamedBindings supplied) -> do
              target <- evaluate
                (scopeChildEvaluationIdentity
                  (fromIntegral (length preparedGenerics + length prepared)) domainScope)
                (extendDependentDeclarations
                  (genericDomainBindings generics (MatchedArgumentBindings preparedGenerics prepared))
                  domainScope)
                resolving
                annotation
              let protected = protectWithPoliciesOf
                    domainActivation [target] value
              pure ((name, protected) : prepared)
        _ -> Right prepared
      protectEntries preparedGenerics extended remaining

    isGenericName name = any (genericBinderAcceptsName name) generics

namedDomainParameter :: Expression -> Maybe (String, Expression)
namedDomainParameter entry = do
  (SimpleIdentifierString name, _, annotation, _) <- staticDependentArgument entry
  pure (name, annotation)
