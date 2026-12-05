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
import Control.Monad (foldM, unless, zipWithM)
import Data.List (find, nub)
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , dependentArgumentExpression
  , literalIdentifierName
  , mapExpressionChildren
  , optionalIdentifierExpression
  , simpleIdentifierStringText
  )
import DatraOrdinal (finiteOrdinal)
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
import Evaluation.Scope
  ( enterScopeWithReceiver
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , handoffScopeValue
  , scopeChildEvaluationIdentity
  )
import Evaluation.Scope.GenericProtection (genericDomainToBodyHandoff, protectGenericExistential)
import Evaluation.Scope.Protection (currentScopeLabel, protectWithPoliciesOf)

prepareGenericBinders :: Interpreter -> Expression
  -> Either InterpretingError [GenericBinder GenericNameFamily]
prepareGenericBinders evaluate = zipWithM prepare [0 ..] . genericBinders
  where
    prepare position argument = do
      let IdentifierExpressionBody name = genericArgumentName argument
      values <- evaluateNameParts name
      federation <- case traverse finiteStringFederationMembers values of
        Just parts -> traverse asciiStringValue (nub (concat parts)) >>= unionNames
        Nothing -> unionNames values
      representative <- maybe (Left InjectiveValueConstructionNotImplemented) Right
        (stringFederationRepresentative federation)
      let image = evaluatedStringNameImage federation
          names = image { selectStringImageMember = eraseWitness . selectStringImageMember image }
      case selectStringImageMember names representative of
        DecisionProved () -> pure (GenericBinder position argument
          (GenericNameFamily representative federation names))
        _ -> Left InjectiveValueConstructionNotImplemented

    evaluateNameParts expressionValue = case expressionValue of
      IdentifierExpression body -> evaluateNameParts body
      SyntaxBoundary body -> evaluateNameParts body
      EitherType left right -> (<>) <$> evaluateNameParts left <*> evaluateNameParts right
      _ -> pure <$> evaluate expressionValue
    unionNames [] = Left InjectiveValueConstructionNotImplemented
    unionNames (first : rest) = foldM eitherValue first rest
    eraseWitness decision = case decision of
      DecisionProved _ -> DecisionProved ()
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable

validateGenericFunctionType
  :: Interpreter
  -> [GenericBinder GenericNameFamily]
  -> Expression
  -> Expression
  -> Either InterpretingError ()
validateGenericFunctionType evaluate generics domain codomain = do
  checkGenericPairs generics
  case forwardGenericBoundReference
      (SimpleIdentifierString . genericNameRepresentative)
      (\names -> flip genericNameMember names . simpleIdentifierStringText) generics of
    Just (SimpleIdentifierString owner, SimpleIdentifierString referenced) ->
      Left (ForwardGenericBoundReference owner referenced)
    Nothing -> pure ()
  let introduced = functionTypeIdentifiers domain <> functionTypeIdentifiers codomain
  mapM_ (\binder -> mapM_ (validateIdentifier binder) introduced) generics
  where
    checkGenericPairs [] = Right ()
    checkGenericPairs (binder : remaining) = do
      mapM_ (validatePeer binder) remaining
      checkGenericPairs remaining

    validatePeer binder peer =
      case find shared representatives of
        Just witness -> collision binder (binderSource peer) (Just witness)
        Nothing -> compareNames binder (binderSource peer) (genericNameImage (genericBinderNames peer))
      where
        representatives = map (genericNameRepresentative . genericBinderNames) [binder, peer]
        shared name = genericBinderAcceptsName name binder && genericBinderAcceptsName name peer

    validateIdentifier binder introduced = case introduced of
      SimpleFunctionTypeIdentifier name ->
        if genericBinderAcceptsName (simpleIdentifierStringText name) binder
          then collision binder (IdentifierReference name) (Just (simpleIdentifierStringText name))
          else pure ()
      DependentFunctionTypeIdentifier expressionValue -> do
        identifier <- evaluate expressionValue
        compareNames binder expressionValue (identifierNameImage identifier)

    compareNames binder provider other =
      case decideStringImageOverlap (genericNameImage (genericBinderNames binder)) other of
        DecisionRefuted -> pure ()
        DecisionProved (name, _, _) -> collision binder provider (Just name)
        DecisionUndecidable -> collision binder provider Nothing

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
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> [DependentDeclarationBinding]
  -> GenericBinder GenericNameFamily
  -> Either InterpretingError InterpretedValue
evaluateGenericBound evaluate identity reduction scope resolving prior binder =
  evaluate identity reduction (extendDependentDeclarations prior scope)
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
          UnrestrictedReduction captured resolving genericScope binder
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
      case lookup name supplied of
        Nothing -> Right ()
        Just value -> do
          target <- evaluate
            (scopeChildEvaluationIdentity
              (fromIntegral (length genericScope)) captured)
            UnrestrictedReduction
            (extendDependentDeclarations genericScope captured) resolving annotation
          () <$ specifyValues value target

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
    UnrestrictedReduction captured resolving currentBindings selected
  admissible <- keepSuccessful (`specifyValues` bound) evidence
  case admissible of
    [] -> Left (OverloadError OverloadNoMatch)
    first : remaining -> foldM combineInferenceEvidence first remaining
  where
    name = genericArgumentBinderName binder
    keepSuccessful operation = go
      where
        go [] = Right []
        go (value : remaining) = do
          later <- go remaining
          pure (case operation value of
            Right _ -> value : later
            Left _ -> later)

    isSubfederation source target =
      case subfederationValues source target >>= booleanCondition of
        Right included -> Right included
        Left _ -> Right False

    combineInferenceEvidence left right = do
      leftInRight <- isSubfederation left right
      rightInLeft <- isSubfederation right left
      if leftInRight
        then Right right
        else if rightInLeft
          then Right left
          else eitherValue left right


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
  -> ReductionContext
  -> [GenericBinder GenericNameFamily]
  -> ( [(Int, InterpretedValue)]
       -> InterpretedValue
       -> Either InterpretingError PreparedFunctionArgument)
  -> ( EvaluationIdentity
       -> ScopeActivation
       -> ReductionContext
       -> PreparedFunctionArgument
       -> Either InterpretingError EvaluatedFunctionInvocation)
  -> Either InterpretingError (Maybe InterpretedValue)
genericFunctionCoalizedMapView
    evaluate identity captured resolving reduction generics prepare invoke =
  case generics of
    [] -> Right Nothing
    _ -> build [] generics
  where
    build selected [] = do
      prepared <- prepare (reverse selected) (makeAtlasMap 0 [])
      invocation <- invoke
        (childEvaluationIdentity (fromIntegral (length selected)) identity)
        (scopeActivation captured) reduction prepared
      pure (Just (functionInvocationValue invocation))
    build selected (binder : remaining) = do
      let selectedScope = concat
            [ genericWitnessDeclarations selectedBinder witness
            | selectedBinder <- generics
            , Just witness <- [lookup (genericBinderPosition selectedBinder) selected]
            ]
      bound <- evaluateGenericBound evaluate
        (childEvaluationIdentity (fromIntegral (length selected)) identity)
        reduction captured resolving selectedScope binder
      case namedMapViewForValue bound of
        Just sourceView -> Just <$> coalizePreferredNamedMapView
          (mapNamedView selected binder remaining bound sourceView)
        Nothing -> case ordinalIndexedValueFamily bound of
          Nothing -> pure Nothing
          Just family -> pure (Just (makeCheckedLazyMapValue
            (ordinalIndexedFamilyOrderType family)
            (\position -> case ordinalIndexedFamilyValueAt family position of
              Nothing -> Right Nothing
              Just witness -> build
                ((genericBinderPosition binder, witness) : selected)
                remaining)))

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
      let name = namedMemberName member
      pure (mapped >>= mappedMember name)

    -- The source member's name indexes the mapped family; it is not also the
    -- witness's structural field namespace. Preserve that outer index here
    -- instead of overwriting @_key@ and @_value@ on a specified declaration
    -- entry. An empty body contributes no member to the induced map.
    mappedMember name mapped
      | interpretedMapFinalOrderType (interpretedMap mapped)
          == finiteOrdinal 0 = Nothing
      | otherwise = Just (NamedMember name mapped)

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
      genericDomainToBodyHandoff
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
            UnrestrictedReduction domainScope resolving dependentScope binder
          pure (protectWithPoliciesOf domainActivation [target] witness)
      go ((name, protectedWitness) : prepared) remaining

    -- An ordinary parameter inherits every protection policy carried by its
    -- evaluated annotation.  For example, after protecting the existential
    -- witness in @^T@, both @marker : T@ and @value : T@ must enter the body
    -- protected as well.  Merely validating them against T is insufficient:
    -- it would install their raw values and allow the existential to escape.
    protectEntries prepared [] = Right prepared
    protectEntries prepared (entry : remaining) = do
      extended <- case namedDomainParameter entry of
        Just (name, annotation)
          | not (isGenericName name)
          , Just value <- lookup name supplied -> do
              target <- evaluate
                (scopeChildEvaluationIdentity
                  (fromIntegral (length prepared)) domainScope)
                UnrestrictedReduction
                (extendDependentDeclarations
                  (genericDomainBindings generics prepared) domainScope)
                resolving
                annotation
              let protected = protectWithPoliciesOf
                    domainActivation [target] value
              pure ((name, protected) : prepared)
        _ -> Right prepared
      protectEntries extended remaining

    isGenericName name = any (genericBinderAcceptsName name) generics

namedDomainParameter :: Expression -> Maybe (String, Expression)
namedDomainParameter entry =
  namedArgument entry <|> (optionalIdentifierExpression entry >>= namedArgument . fst)
  where
    namedArgument value = do
      (nameExpression, annotation, given) <- dependentArgumentExpression value
      effective <- annotation <|> given
      SimpleIdentifierString name <- literalIdentifierName nameExpression
      pure (name, effective)
