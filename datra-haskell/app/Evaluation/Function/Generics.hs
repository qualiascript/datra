-- | Prepare generic names and enforce telescope, witness and projection rules.
module Evaluation.Function.Generics
  ( prepareGenericBinders
  , validateGenericFunctionType
  , genericDomainBindings
  , genericWitnessDeclarations
  , genericBinderParts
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
import Data.Either (isRight)
import Data.List (find)
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , mapExpressionChildren
  )
import DatraLanguage.Scoping (dependentArgumentParts)
import DatraTypes
import DatraTypes.Evaluation (Interpreter, ResolutionStack, ScopedInterpreter)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , forwardGenericBoundReference
  , functionTypeIdentifiers
  )
import DatraTypes.Scope (DependentDeclarationBinding (..), DependentDeclarationImplementation (..), Scope (..))
import Evaluation.Declaration.Admission (checkDistinctPairs, requireDisjointImageOverlap)
import Evaluation.Scope
  ( enterScopeWithReceiver
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , handoffScopeValue
  , scopeChildEvaluationIdentity
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff, protectGenericExistential)
import Evaluation.Scope.Protection (currentScopeLabel, protectWithPoliciesOf)
import Numeric.Natural (Natural)

prepareGenericBinders :: Interpreter -> Expression
  -> Either InterpretingError [GenericBinder GenericNameFamily]
prepareGenericBinders = prepareGenericBindersWith

validateGenericFunctionType
  :: Interpreter
  -> [GenericBinder GenericNameFamily]
  -> Expression
  -> Expression
  -> Either InterpretingError ()
validateGenericFunctionType evaluate generics domain codomain = do
  checkDistinctPairs validatePeer generics
  case forwardGenericBoundReference
      genericNameRepresentative
      (flip genericNameMember)
      (genericArgumentNameAccepts evaluate)
      generics of
    Just (owner, referenced) ->
      Left (ForwardGenericBoundReference owner referenced)
    Nothing -> pure ()
  let introduced = functionTypeIdentifiers domain <> functionTypeIdentifiers codomain
  mapM_ (\binder -> mapM_ (validateIdentifier binder) introduced) generics
  where
    validatePeer binder peer =
      case find shared representatives of
        Just witness -> collision binder (binderSource peer) (Just witness)
        Nothing -> compareNames binder (binderSource peer) (genericNameImage (genericBinderNames peer))
      where
        representatives = map (genericNameRepresentative . genericBinderNames) [binder, peer]
        shared name = genericBinderAcceptsName name binder && genericBinderAcceptsName name peer

    validateIdentifier binder expressionValue =
      case dependentArgumentParts expressionValue of
        Just (IdentifierExpressionBody nameBody, _, _, _) ->
          case evaluate nameBody of
            Right nameValue ->
              compareNames binder expressionValue (evaluatedStringNameImage nameValue)
            Left _ -> validateEvaluatedIdentifier binder expressionValue
        Nothing -> validateEvaluatedIdentifier binder expressionValue

    validateEvaluatedIdentifier binder expressionValue = do
      identifier <- evaluate expressionValue
      case identifierNameImage identifier of
        Nothing -> collision binder expressionValue Nothing
        Just image -> compareNames binder expressionValue image

    compareNames binder provider other =
      requireDisjointImageOverlap (binderSource binder, provider)
        (decideStringImageOverlap (genericNameImage (genericBinderNames binder)) other)

    binderSource = GenericIntroductionExpression . genericBinderArgument
    collision binder provider witness =
      Left (OverlappingNames (NameOverlap witness (Just (binderSource binder, provider))))

genericBinderAcceptsName :: String -> GenericBinder GenericNameFamily -> Bool
genericBinderAcceptsName name = genericNameMember name . genericBinderNames

genericWitnessDeclarations
  :: GenericBinder GenericNameFamily -> InterpretedValue -> [DependentDeclarationBinding]
genericWitnessDeclarations binder witness =
  [DependentDeclarationBinding (genericArgumentName (genericBinderArgument binder)) []
    (BoundGenericWitness (genericBinderNames binder) witness)]

-- | Install completed witness slots by their position's representative,
-- retaining the full lexical namespace for each slot.
genericDomainBindings
  :: [GenericBinder GenericNameFamily] -> [(String, InterpretedValue)] -> [DependentDeclarationBinding]
genericDomainBindings binders = concatMap binding
  where
    binding (name, value) = case find ((== name) . genericNameRepresentative . genericBinderNames) binders of
      Just binder -> genericWitnessDeclarations binder value
      Nothing -> [evaluatedDependentDeclaration name value]

genericBinderParts
  :: GenericBinder GenericNameFamily
  -> (String, Bool, Expression)
genericBinderParts binder =
  ( genericNameRepresentative (genericBinderNames binder)
  , genericArgumentOptional argument
  , genericArgumentBound argument
  )
  where
    argument = genericBinderArgument binder

evaluateGenericBound
  :: ScopedInterpreter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclarationBinding]
  -> GenericBinder GenericNameFamily
  -> Either InterpretingError InterpretedValue
evaluateGenericBound evaluate identity scope resolving prior binder =
  evaluate identity (extendDependentDeclarations prior scope)
    resolving (genericArgumentBound (genericBinderArgument binder))

-- | Validate the generic telescope from left to right, then validate ordinary
-- named parameters in the resulting scope. Polarity affects protection, not
-- telescope name resolution.
validateGenericArgumentsExcept
  :: ScopedInterpreter
  -> [String]
  -> Scope
  -> ResolutionStack
  -> [GenericBinder GenericNameFamily]
  -> [Expression]
  -> [(String, InterpretedValue)]
  -> Either InterpretingError ()
validateGenericArgumentsExcept
    evaluate trusted captured resolving generics domain supplied =
  validateGenerics [] generics
  where
    isGenericName name = any (genericBinderAcceptsName name) generics
    validateGenerics genericScope [] =
      validateEntries genericScope domain
    validateGenerics genericScope (binder : remaining) = do
      let (name, _, _) = genericBinderParts binder
      witness <- maybe (Left (UnknownIdentifier name)) Right
        (lookup name supplied)
      unless (name `elem` trusted) $ do
        target <- evaluateGenericBound evaluate
          (scopeChildEvaluationIdentity (fromIntegral (genericBinderPosition binder)) captured)
          captured resolving genericScope binder
        () <$ specifyValues witness target
      validateGenerics
        (genericWitnessDeclarations binder witness <> genericScope)
        remaining
    validateEntries _ [] = Right ()
    validateEntries genericScope (entry : remaining) = do
      let currentScope = extendDependentDeclarations genericScope captured
          evalInCurrent offset = evaluate
            (scopeChildEvaluationIdentity offset captured)
            currentScope resolving
      case matchingDomainParameters evalInCurrent (fromIntegral (length genericScope)) isGenericName supplied entry of
        Just (matching, annotation) -> do
          target <- evalInCurrent (fromIntegral (length genericScope + 1)) annotation
          mapM_ (\(_, value) -> () <$ specifyValues value target) matching
        Nothing -> Right ()
      validateEntries genericScope remaining

inferGenericArgument
  :: ScopedInterpreter
  -> Scope
  -> ResolutionStack
  -> [GenericBinder GenericNameFamily]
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
    name = genericArgumentBinderName binder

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
  :: [GenericBinder GenericNameFamily]
  -> [InterpretedValue]
  -> Maybe ([InterpretedValue], [InterpretedValue])
splitExistentialRow binders = select [] binders
  where
    select selected [] remaining = Just (reverse selected, remaining)
    select selected (binder : later) remaining = do
      let (_, optionalName, _) = genericBinderParts binder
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
  -> [GenericBinder GenericNameFamily]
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
  :: [GenericBinder GenericNameFamily]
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
  -> [GenericBinder GenericNameFamily]
  -> [Expression]
  -> [(String, InterpretedValue)]
  -> Either InterpretingError [(String, InterpretedValue)]
prepareProtectedDomain
    evaluate bodyScope parent resolving generics domain supplied = do
  preparedGenerics <- go [] generics
  prepared <- protectEntries preparedGenerics domain
  pure
    [ (name, handoffScopeValue domainScope value)
    | (name, value) <- prepared
    ]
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
      let (name, _, _) = genericBinderParts binder
          dependentScope = genericDomainBindings generics prepared
      witness <- maybe (Left (UnknownIdentifier name)) Right
        (lookup name supplied)
      protectedWitness <- case genericArgumentPolarity (genericBinderArgument binder) of
        GenericSum -> pure (protectGenericExistential domainLabel witness)
        GenericProduct -> do
          target <- evaluateGenericBound evaluate
            (scopeChildEvaluationIdentity (fromIntegral (genericBinderPosition binder)) domainScope)
            domainScope resolving dependentScope binder
          pure (protectWithPoliciesOf domainActivation [target] witness)
      go ((name, protectedWitness) : prepared) remaining

    -- An ordinary parameter inherits every protection policy carried by its
    -- evaluated annotation.  For example, after protecting the existential
    -- witness in @^T@, both @marker : T@ and @value : T@ must enter the body
    -- protected as well.  Merely validating them against T is insufficient:
    -- it would install their raw values and allow the existential to escape.
    protectEntries prepared [] = Right prepared
    protectEntries prepared (entry : remaining) = do
      let currentScope = extendDependentDeclarations
            (genericDomainBindings generics prepared) domainScope
          evalInCurrent offset = evaluate
            (scopeChildEvaluationIdentity offset domainScope)
            currentScope resolving
      extended <- case matchingDomainParameters evalInCurrent (fromIntegral (length prepared)) isGenericName supplied entry of
        Just (matching, effective) -> do
          target <- evalInCurrent (fromIntegral (length prepared + 1)) effective
          let protected =
                [ (name, protectWithPoliciesOf domainActivation [target] value)
                | (name, value) <- matching
                ]
          pure (protected <> prepared)
        Nothing -> Right prepared
      protectEntries extended remaining

    isGenericName name = any (genericBinderAcceptsName name) generics

matchingDomainParameters
  :: (Natural -> Expression -> Either InterpretingError InterpretedValue)
  -> Natural
  -> (String -> Bool)
  -> [(String, InterpretedValue)]
  -> Expression
  -> Maybe ([(String, InterpretedValue)], Expression)
matchingDomainParameters evalAt offset isGenericName supplied entry = do
  (IdentifierExpressionBody nameBody, _, annotation, given) <- dependentArgumentParts entry
  effective <- annotation <|> given
  nameValue <- either (const Nothing) Just (evalAt offset nameBody)
  let nameDomain = evaluatedIdentifierNameDomain nameValue
      matching =
        [ (name, value)
        | (name, value) <- supplied
        , not (isGenericName name)
        , selectNameDomainMember nameDomain name == DecisionProved ()
        ]
  case matching of
    [] -> Nothing
    _ -> Just (matching, effective)
