-- | Default-bearing map overloading. The left operand supplies the shape and
-- defaults; the right operand is matched against the same shape with those
-- defaults erased, then replaces only the slots it supplies.
module Evaluation.Overload
  ( ArgumentSchema
  , CompiledOrdinarySlot (..)
  , GenericArgumentBinder
  , genericArgumentBinder
  , genericArgumentBinderPosition
  , genericArgumentBinderName
  , argumentSchemaFromValue
  , argumentSchemaFromValueWithExpression
  , extractSlotFromValue
  , argumentSlotSchema
  , argumentSlotSchemaWithExpression
  , argumentSchemaOrdinarySlots
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotExpectedType
  , preparedDependentSlotsArgumentSchema
  , PreparedDependentSlotApplication (..)
  , PreparedDependentSlotCapture
  , preparedCaptureSlot
  , preparedCaptureRawValue
  , preparedCaptureSlotValue
  , preparedDependentSlotRawValues
  , prepareDependentSlotApplication
  , prepareDependentSlotCapture
  , prepareDependentSlotWitness
  , prepareDependentSlotWitnessCaptures
  , prepareDependentSlotWitnesses
  , genericArgumentSlotSchema
  , genericEvidenceArgumentSchema
  , orderedArgumentSchema
  , unorderedArgumentSchema
  , concatenatedArgumentSchema
  , projectedArgumentSchema
  , projectedArgumentSchemaWithExpression
  , argumentSchemaBindings
  , argumentSchemaDomain
  , argumentSchemaBodyDomain
  , argumentSchemaBodyValues
  , argumentSchemaPositionalDomain
  , argumentSchemaVariadicElementType
  , argumentSchemaValuesComplete
  , argumentValuesComplete
  , suppliedArgumentValue
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithTrustedGenerics
  , argumentSchemaInferredGenericPositions
  , argumentSchemaValidationArgument
  , splitGenericPrefix
  , overloadValues
  , safeOverloadValues
  , overloadValuesComplete
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM)
import Control.Monad.Trans.State.Strict (State, evalState, state)
import Data.Foldable (traverse_)
import Data.List (find, nub, nubBy, permutations)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (nextSlot, zeroSlot, zipExact)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , GenericBinderIndex
  , PreparedFunctionDomainKind (..)
  )
import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , omega
  , ordinalGT
  , ordinalGTE
  , ordinalLTE
  )
import Evaluation.Arguments
  ( argumentRows
  , makeArgumentativeMap
  , makeDistinctUnion
  , overloadArgumentRows
  , packPositionalAggregate
  )
import Evaluation.Access (accessValues)
import Evaluation.Coalization (coalizeValue)
import Evaluation.Construction (makeNatural)
import Evaluation.Either (makeEitherValue)
import Evaluation.Federation.Structure (finiteMapValues)
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSpecification)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , AtlasMapFederationUncertainty
      (NoAtlasMapFederationDecisionProcedure)
  , CallPreparationFailure (..)
  , InterpretingError (..)
  , OverloadFailure (..)
  , toCallPreparationFailure
  )
import Evaluation.Identifier
  ( DeclarationSlotView (..)
  , binderNameAdmitsSupplied
  , binderNameTypeValue
  , declarationSlotView
  , extractSlotFromValue
  , namedSlotAssignedValue
  , namedSlotTypeValue
  )
import Evaluation.Map
  ( concatenateValues
  , emptyAtlasMap
  , makeAtlasMap
  , makeFlatAtlasMap
  , makeFlatAtlasMapPreservingSingleton
  )
import Evaluation.Specification
  ( specifyCaptureSlot
  , specifyValues
  )
import Evaluation.Specification.ArgumentativeMap qualified as ArgumentativeMap
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import OrdinalEnumeration (ordinalEnumeration, ordinalEnumerationPositions)

data GenericBindingMode
  = InferredPrivateGeneric
  | PositionalGeneric
  | RequiredNamedGeneric
  deriving (Show)

data GenericArgumentBinder = GenericArgumentBinder
  { genericArgumentBinderPosition :: !GenericBinderIndex
  , genericArgumentBinderMode :: !GenericBindingMode
  , genericArgumentBinderSlot :: !NamedSlotBinding
  }

genericArgumentBinderName :: GenericArgumentBinder -> BinderName
genericArgumentBinderName = namedSlotBinder . genericArgumentBinderSlot

genericArgumentBinder
  :: PreparedFunctionDomainKind
  -> GenericBinder NamedSlotBinding
  -> GenericArgumentBinder
genericArgumentBinder domainKind binder = GenericArgumentBinder
  (genericBinderPosition binder)
  mode
  named
  where
    named = genericBinderNames binder
    mode = foldNamedSlotBinding
      (\_ -> case domainKind of
        PreparedArgumentFunctionDomain -> InferredPrivateGeneric
        _ -> PositionalGeneric)
      (\_ requirement -> case (domainKind, requirement) of
        (PreparedArgumentFunctionDomain, RequiredSlotName) -> RequiredNamedGeneric
        _ -> PositionalGeneric)
      named

-- | Validated 'NamedSlotBinding' representing how a generic binder appears in
-- domain types and overloaded templates without re-validating privacy rules.
genericSlotDomainBinding :: GenericArgumentBinder -> NamedSlotBinding
genericSlotDomainBinding binder
  | genericArgumentBinderAllowsPositional binder =
      foldNamedSlotBinding
        PrivateNamedSlot
        (\name _ -> PublicNamedSlot name OptionalSlotName)
        (genericArgumentBinderSlot binder)
  | otherwise = genericArgumentBinderSlot binder

genericArgumentBinderIsInferred :: GenericArgumentBinder -> Bool
genericArgumentBinderIsInferred binder = case genericArgumentBinderMode binder of
  InferredPrivateGeneric -> True
  _ -> False

genericArgumentBinderAllowsPositional :: GenericArgumentBinder -> Bool
genericArgumentBinderAllowsPositional binder = case genericArgumentBinderMode binder of
  PositionalGeneric -> True
  _ -> False

-- | One ordinary (non-generic) parameter slot keyed by its normalized
-- 'ParameterSlotIndex' in the enclosing 'Map', retaining its optional written
-- annotation expression for telescope validation and @^T@ protection.
data CompiledOrdinarySlot = CompiledOrdinarySlot
  { ordinarySlotName :: !(Maybe BinderName)
  , ordinarySlotAnnotation :: !(Maybe Expression)
  }

-- | Single unified sum type for all parameter, capture, and generic slots.
-- Illegal combinations (defaults on capture/generic slots, dummy bindings on
-- generic slots, optional private/unnamed bindings) are unrepresentable.
data SlotKind
  = OrdinarySlot !SlotBinding !(Maybe Expression) !(Maybe InterpretedValue)
  | DependentCaptureSlot !SlotBinding
  | GenericSlot !GenericArgumentBinder

data ArgumentSchema
  = ArgumentSlotSchema ParameterSlotIndex SlotKind InterpretedValue
  | GenericEvidenceArgumentSchema [GenericBinderIndex] ArgumentSchema
  | OrderedArgumentSchema AtlasPageCount [ArgumentSchema]
  | UnorderedArgumentSchema [ArgumentSchema]
  | ConcatenatedArgumentSchema ArgumentSchema ArgumentSchema
  | ProjectedArgumentSchema InterpretedValue
  | EmptyArgumentSchema

data Slot = Slot
  { slotIndex :: !ParameterSlotIndex
  , slotKind :: !SlotKind
  , slotAnnotation :: !InterpretedValue
  , slotEvidenceBinders :: [GenericBinderIndex]
  }

slotGenericBinder :: Slot -> Maybe GenericArgumentBinder
slotGenericBinder slot = case slotKind slot of
  GenericSlot binder -> Just binder
  _ -> Nothing

slotOrdinaryBinding :: Slot -> Maybe SlotBinding
slotOrdinaryBinding slot = case slotKind slot of
  OrdinarySlot binding _ _ -> Just binding
  DependentCaptureSlot binding -> Just binding
  GenericSlot _ -> Nothing

slotBinder :: Slot -> Maybe BinderName
slotBinder slot = case slotKind slot of
  GenericSlot binder -> Just (genericArgumentBinderName binder)
  OrdinarySlot binding _ _ -> slotBindingName binding
  DependentCaptureSlot binding -> slotBindingName binding

slotName :: Slot -> Maybe BinderName
slotName slot = slotOrdinaryBinding slot >>= slotBindingName

slotAnnotationExpression :: Slot -> Maybe Expression
slotAnnotationExpression slot = case slotKind slot of
  OrdinarySlot _ annotationExpr _ -> annotationExpr
  _ -> Nothing

slotDefault :: Slot -> Maybe InterpretedValue
slotDefault slot = case slotKind slot of
  OrdinarySlot _ _ defaultValue -> defaultValue
  DependentCaptureSlot _ -> Nothing
  GenericSlot binder
    | genericArgumentBinderIsInferred binder -> Just (slotAnnotation slot)
    | otherwise -> Nothing

slotAcceptsNamedCall :: Slot -> Bool
slotAcceptsNamedCall slot = case slotKind slot of
  GenericSlot binder -> not (genericArgumentBinderIsInferred binder)
  OrdinarySlot (NamedSlot (PublicNamedSlot {})) _ _ -> True
  DependentCaptureSlot (NamedSlot (PublicNamedSlot {})) -> True
  _ -> False

slotAcceptsPositionalCall :: Slot -> Bool
slotAcceptsPositionalCall slot = case slotKind slot of
  GenericSlot binder -> genericArgumentBinderAllowsPositional binder
  _ -> case slotOrdinaryBinding slot of
    Just (NamedSlot (PublicNamedSlot _ RequiredSlotName)) -> False
    _ -> True

slotIsInferred :: Slot -> Bool
slotIsInferred slot = case slotKind slot of
  GenericSlot binder -> genericArgumentBinderIsInferred binder
  _ -> False

slotIsPrivatePositional :: Slot -> Bool
slotIsPrivatePositional slot = case slotOrdinaryBinding slot of
  Just (NamedSlot (PrivateNamedSlot _)) -> True
  _ -> False

type Replacements = Map ParameterSlotIndex SlotReplacement

type GenericEvidence = Map GenericBinderIndex [InterpretedValue]

-- | Three-way outcome of matching a single argument value against a slot:
-- hard evaluation, lexical, shadowing, or undecidability errors propagate
-- immediately rather than collapsing to 'SlotMismatch'.
data SlotMatchOutcome a
  = SlotMatched a
  | SlotMismatch
  | SlotHardFailure !InterpretingError

-- | Overload the defaults and supplied values in a runtime value. Missing
-- non-defaulted slots remain types, which makes the operator useful for
-- incrementally constructing argumentative maps.
overloadValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
overloadValues templateValue supplied = do
  let template = normalizeArgumentSchema (argumentSchemaFromValue templateValue)
  replacements <- resolveReplacements template supplied
  buildTemplate replacements template

-- | Overload only slots without defaults, or slots whose supplied value is
-- canonically equal to their existing default. This preserves the partial
-- update behavior of 'overloadValues' while making defaults immutable.
safeOverloadValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
safeOverloadValues templateValue supplied = do
  let template = normalizeArgumentSchema (argumentSchemaFromValue templateValue)
      slots = templateSlots template
  replacements <- resolveReplacements template supplied
  traverse_ (preserveDefault slots) (Map.toList replacements)
  buildTemplate replacements template

preserveDefault
  :: [Slot]
  -> (ParameterSlotIndex, SlotReplacement)
  -> Either InterpretingError ()
preserveDefault slots (index, replacement) =
  case replacement of
    SkippedSlot -> Right ()
    SuppliedSlot replacementValue ->
      case slotDefault =<< find ((== index) . slotIndex) slots of
        Nothing -> Right ()
        Just defaultValue
          | valuesProveEqual replacementValue defaultValue -> Right ()
          | otherwise -> Left (OverloadError OverloadChangedDefault)

-- | Function application uses the same operation, but additionally requires
-- every slot to have a supplied value, an explicit default, or a total type
-- annotation. The returned bindings contain all matched slots (named and
-- unnamed) in normalized slot order.
overloadValuesComplete
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (InterpretedValue, MatchedArgumentBindings)
overloadValuesComplete templateValue =
  overloadArgumentSchemaComplete (argumentSchemaFromValue templateValue)

resolveReplacements
  :: ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError Replacements
resolveReplacements template supplied
  | [slot] <- suppliedSlots
  , not (isSkip supplied) =
      case matchSlot (slotsAcceptName [slot]) slot supplied of
        SlotMatched value -> Right (Map.singleton (slotIndex slot) (SuppliedSlot value))
        SlotHardFailure err -> Left err
        SlotMismatch -> resolveMultiSlot
  | otherwise = resolveMultiSlot
  where
    resolveMultiSlot = do
      let acceptsName = slotsAcceptName suppliedSlots
          rowSource = case suppliedValue supplied of
            (Just name, underlying)
              | not (any slotIsPrivatePositional suppliedSlots)
              , not (acceptsName name) -> underlying
            _ -> supplied
      rows <- overloadArgumentRows rowSource
      writtenRows <-
        case exactValueForm rowSource of
          Just (ArgumentativeMapForm members _) ->
            overloadArgumentRows (makeFlatAtlasMap members)
          _ -> pure rows
      let writtenOrder = suppliedSlots
          slotOrders = templateSlotOrders template
          namedPrivateFailure =
            any slotIsPrivatePositional suppliedSlots
              && any (any suppliedInputIsNamed) rows
          noMatch = OverloadError
            (if namedPrivateFailure
              then OverloadNamedPrivateSlot
              else OverloadNoMatch)
      writtenRoutes <- nubBy sameReplacements . concat <$>
        traverse (matchInputs writtenOrder) writtenRows
      routes <- traverse
        (\row -> concat <$> traverse (`matchInputs` row) slotOrders)
        rows
      if any null routes
        then Left noMatch
        else case writtenRoutes of
          -- Written order is the canonical positional interpretation.
          -- Prefer it even when equal annotations admit permutations.
          [replacements] -> Right replacements
          [] ->
            case nubBy sameReplacements (concat routes) of
              [] -> Left noMatch
              [replacements] -> Right replacements
              _ -> Left (OverloadError
                OverloadAmbiguousWithoutWrittenOrder)
          _ -> Left (OverloadError OverloadAmbiguousWrittenOrder)
    suppliedSlots = filter (not . slotIsInferred) (templateSlots template)
    isSkip value = case exactValueForm value of
      Just (SkipForm _) -> True
      _ -> False
    sameReplacements left right = sameSlots (Map.toAscList left) (Map.toAscList right)
    sameSlots [] [] = True
    sameSlots ((leftIndex, left) : leftRest) ((rightIndex, right) : rightRest) =
      leftIndex == rightIndex && sameReplacement left right && sameSlots leftRest rightRest
    sameSlots _ _ = False
    sameReplacement SkippedSlot SkippedSlot = True
    sameReplacement (SuppliedSlot left) (SuppliedSlot right) = valuesProveEqual left right
    sameReplacement _ _ = False
    suppliedInputIsNamed SkippedSlot = False
    suppliedInputIsNamed (SuppliedSlot value) =
      case suppliedValue value of
        (Just _, _) -> True
        (Nothing, _) -> False

matchInputs :: [Slot] -> [SlotReplacement] -> Either InterpretingError [Replacements]
matchInputs slots inputs = do
  mNamed <- matchNamed slots inputs [] Map.empty
  case mNamed of
    Nothing -> Right []
    Just (remainingSlots, positionalInputs, named) -> do
      positionalRoutes <- matchPositional remainingSlots (reverse positionalInputs)
      Right (map (Map.union named) positionalRoutes)
  where
    acceptsName = slotsAcceptName slots

    matchNamed remaining [] positional named =
      Right (Just (remaining, positional, named))
    matchNamed remaining (input : laterInputs) positional named =
      case admittedInputName input of
        Nothing ->
          matchNamed remaining laterInputs (input : positional) named
        Just (name, inputVal) ->
          case removeNamedSlot name remaining of
            Nothing -> Right Nothing
            Just (slot, laterSlots) -> case matchSlot acceptsName slot inputVal of
              SlotMatched value ->
                matchNamed laterSlots laterInputs positional
                  (Map.insert (slotIndex slot) (SuppliedSlot value) named)
              SlotMismatch -> Right Nothing
              SlotHardFailure err -> Left err

    admittedInputName SkippedSlot = Nothing
    admittedInputName (SuppliedSlot value) =
      case suppliedValue value of
        (Just name, _) | acceptsName name -> Just (name, value)
        _ -> Nothing

    removeNamedSlot _ [] = Nothing
    removeNamedSlot name (slot : remaining)
      | slotAcceptsName name slot = Just (slot, remaining)
      | otherwise = do
          (selected, later) <- removeNamedSlot name remaining
          pure (selected, slot : later)

    matchPositional _ [] = Right [Map.empty]
    matchPositional [] _ = Right []
    matchPositional [slot] positional
      | length positional > 1
      , Just values <- traverse (suppliedPositional acceptsName) positional =
          case matchSlot acceptsName slot (makeFlatAtlasMap values) of
            SlotMatched grouped ->
              Right [Map.singleton (slotIndex slot) (SuppliedSlot grouped)]
            SlotMismatch -> Right []
            SlotHardFailure err -> Left err
    matchPositional (slot : remainingSlots) (SkippedSlot : remainingInputs) = do
      laterRoutes <- matchPositional remainingSlots remainingInputs
      Right (map (Map.insert (slotIndex slot) SkippedSlot) laterRoutes)
    matchPositional (slot : remainingSlots) positional@(SuppliedSlot input : remainingInputs) =
      case matchSlot acceptsName slot input of
        SlotMatched value -> do
          laterRoutes <- matchPositional remainingSlots remainingInputs
          Right (map (Map.insert (slotIndex slot) (SuppliedSlot value)) laterRoutes)
        SlotMismatch -> matchPositional remainingSlots positional
        SlotHardFailure err -> Left err

    suppliedPositional _ SkippedSlot = Nothing
    suppliedPositional accepts (SuppliedSlot value) = positionalInput accepts value

-- An identifier not admitted by any target slot participates in the
-- positional pass.  Erase it before collecting several remaining inputs into
-- one variadic slot; otherwise the grouped value still carries labels and
-- cannot inhabit an ordinary sequence such as @List T@.
positionalInput :: (NonEmptyStringLang -> Bool) -> InterpretedValue -> Maybe InterpretedValue
positionalInput acceptsName input =
  case suppliedValue input of
    (Nothing, value) -> positionalContents acceptsName value
    (Just name, value)
      | not (acceptsName name) -> positionalContents acceptsName value
      | otherwise -> Nothing

positionalContents :: (NonEmptyStringLang -> Bool) -> InterpretedValue -> Maybe InterpretedValue
positionalContents acceptsName value =
  case exactValueForm value of
    Just (CoalizationForm operand) ->
      coalizeValue <$> positionalContents acceptsName operand
    Just (ArgumentativeMapForm members _) ->
      makeFlatAtlasMap <$> traverse (positionalInput acceptsName) members
    Just (SequentialMapForm members) ->
      makeAtlasMap
        (interpretedMapPageCount (interpretedMap value))
        <$> traverse (positionalInput acceptsName) members
    _ -> Just value

slotsAcceptName :: [Slot] -> NonEmptyStringLang -> Bool
slotsAcceptName slots name = any accepts slots
  where
    accepts slot = slotAcceptsNamedCall slot && slotAcceptsName name slot

slotAcceptsName :: NonEmptyStringLang -> Slot -> Bool
slotAcceptsName name slot =
  maybe False (`binderNameAdmitsSupplied` name) (slotBinder slot)

-- | Split a dependent-sum package row into its generic witness prefix and the
-- remaining dependent fibre using the schema's own compiled generic slots and
-- named-then-positional routing rules.
splitGenericPrefix
  :: ArgumentSchema
  -> [InterpretedValue]
  -> Maybe ([InterpretedValue], [InterpretedValue])
splitGenericPrefix schema = select [] explicitGenericSlots
  where
    explicitGenericSlots =
      [ slot
      | slot <- templateSlots (normalizeArgumentSchema schema)
      , isJust (slotGenericBinder slot)
      , not (slotIsInferred slot)
      ]

    select selected [] remaining = Just (reverse selected, remaining)
    select selected (slot : later) remaining = do
      (witness, rest) <-
        (if slotAcceptsNamedCall slot
          then removeFirst
            (maybe False (`slotAcceptsName` slot) . fst . suppliedValue)
            remaining
          else Nothing)
        <|> (if slotAcceptsPositionalCall slot
          then removeFirst (isNothing . fst . suppliedValue) remaining
          else Nothing)
      select (witness : selected) later rest

    removeFirst _ [] = Nothing
    removeFirst predicate (value : remaining)
      | predicate value = Just (value, remaining)
      | otherwise = do
          (selected, rest) <- removeFirst predicate remaining
          pure (selected, value : rest)

matchSlot :: (NonEmptyStringLang -> Bool) -> Slot -> InterpretedValue -> SlotMatchOutcome InterpretedValue
matchSlot acceptsName slot input
  | not routingAdmitted = SlotMismatch
  | otherwise = tryCandidates (suppliedInput : positionalFallback inputName)
  where
    (suppliedName, suppliedInput) = case slotOrdinaryBinding slot of
      Just UnnamedSlot -> (Nothing, input)
      _ -> suppliedValue input
    inputName = case suppliedName of
      Just name | not (acceptsName name) -> Nothing
      _ -> suppliedName
    routingAdmitted = case (slotOrdinaryBinding slot, inputName) of
      (Just UnnamedSlot, _) -> True
      (Just (NamedSlot (PrivateNamedSlot _)), Just _) -> False
      (Just (NamedSlot (PrivateNamedSlot _)), Nothing) -> True
      (_, Just actual) ->
        slotAcceptsName actual slot
          && (case slotKind slot of
                OrdinarySlot {} -> True
                _ -> suppliedAsNamedIdentifier input)
      (_, Nothing) -> slotAcceptsPositionalCall slot
    positionalFallback Nothing =
      maybe [] (:[]) (positionalInput acceptsName input)
    positionalFallback (Just _) = []
    tryCandidates [] = SlotMismatch
    tryCandidates (candidate : rest) = case matchSlotValue slot candidate of
      SlotMatched value -> SlotMatched value
      SlotHardFailure err -> SlotHardFailure err
      SlotMismatch -> tryCandidates rest

matchSlotValue :: Slot -> InterpretedValue -> SlotMatchOutcome InterpretedValue
matchSlotValue slot input = case specifyCaptureSlot input annotation of
  Right prepared
    | hasDependentArgumentFamily annotation -> SlotMatched prepared
    | DecisionProved () <- decideValueSubfederation input annotation -> SlotMatched input
    | otherwise -> SlotMatched prepared
  Left err -> case toCallPreparationFailure err of
    CallHardFailure failure -> SlotHardFailure failure
    _ -> SlotMismatch
  where
    annotation = slotAnnotation slot

suppliedValue :: InterpretedValue -> (Maybe NonEmptyStringLang, InterpretedValue)
suppliedValue value =
  case exactValueForm value of
    Just (CoalizationForm operand) ->
      case suppliedValue operand of
        (Just name, supplied) -> (Just name, coalizeValue supplied)
        _ -> ordinary
    _ -> ordinary
  where
    ordinary = case declarationSlotView value of
      Just slot ->
        ( Just (binderNameLanguage (namedSlotBinder (declSlotBinding slot)))
        , maybe (declSlotBody slot) id (declSlotAssigned slot)
        )
      Nothing -> (Nothing, value)

-- | Observe the routing name and underlying value of one supplied argument.
-- Existential packaging uses the same name erasure as ordinary application
-- before splitting the generic prefix from its dependent fibre.
suppliedArgumentValue
  :: InterpretedValue
  -> (Maybe NonEmptyStringLang, InterpretedValue)
suppliedArgumentValue = suppliedValue

suppliedAsNamedIdentifier :: InterpretedValue -> Bool
suppliedAsNamedIdentifier = isJust . declarationSlotView

makeSlot :: ParameterSlotIndex -> SlotKind -> InterpretedValue -> Slot
makeSlot index kind annotation = Slot index kind annotation []

withEvidenceBinders :: [GenericBinderIndex] -> Slot -> Slot
withEvidenceBinders binderIds slot =
  slot
    { slotEvidenceBinders = nub (binderIds <> slotEvidenceBinders slot) }

templateSlots :: ArgumentSchema -> [Slot]
templateSlots = slots
  where
    slots template = case template of
      ArgumentSlotSchema index kind annotation -> [makeSlot index kind annotation]
      GenericEvidenceArgumentSchema binderIds child ->
        map (withEvidenceBinders binderIds) (slots child)
      OrderedArgumentSchema _ children -> concatMap slots children
      UnorderedArgumentSchema children -> concatMap slots children
      ConcatenatedArgumentSchema left right ->
        slots left <> slots right
      ProjectedArgumentSchema _ -> []
      EmptyArgumentSchema -> []

-- Ordered maps retain one slot order. Argumentative maps contribute every member
-- order, so unnamed values remain ambiguous while named values normalize to
-- one replacement set. Concatenation preserves the order of its segments.
templateSlotOrders :: ArgumentSchema -> [[Slot]]
templateSlotOrders = orders
  where
    orders template = case template of
      ArgumentSlotSchema _ (GenericSlot binder) _
        | genericArgumentBinderIsInferred binder -> [[]]
      ArgumentSlotSchema index kind annotation -> [[makeSlot index kind annotation]]
      GenericEvidenceArgumentSchema binderIds child ->
        [ map (withEvidenceBinders binderIds) childSlots
        | childSlots <- orders child]
      OrderedArgumentSchema _ children -> combine children
      UnorderedArgumentSchema children ->
        concatMap combine (permutations children)
      ConcatenatedArgumentSchema left right ->
        [leftSlots <> rightSlots
        | leftSlots <- orders left
        , rightSlots <- orders right
        ]
      ProjectedArgumentSchema _ -> [[]]
      EmptyArgumentSchema -> [[]]
    combine children = map concat (sequence (map orders children))

nextSlotIndex :: State ParameterSlotIndex ParameterSlotIndex
nextSlotIndex = state (\next -> (next, nextSlot next))

namedSlotFromValue :: InterpretedValue -> Maybe (State ParameterSlotIndex ArgumentSchema)
namedSlotFromValue current = do
  (binding, annotation, defaultValue) <- extractSlotFromValue current
  pure $ do
    index <- nextSlotIndex
    pure (ArgumentSlotSchema index
      (OrdinarySlot binding Nothing defaultValue)
      annotation)

argumentSchemaFromValue :: InterpretedValue -> ArgumentSchema
argumentSchemaFromValue = argumentSchemaFromValueWithExpression Nothing

-- | Compile an evaluated value into an 'ArgumentSchema', preserving an
-- optional source annotation expression whenever the top-level value compiles
-- directly to a single unnamed slot (such as @T@, @^T@, @List T@, or
-- @(a : ^T) | (b : Nat)@).
argumentSchemaFromValueWithExpression
  :: Maybe Expression
  -> InterpretedValue
  -> ArgumentSchema
argumentSchemaFromValueWithExpression topExpr value =
  evalState (fromValue topExpr value) zeroSlot
  where
    fromValue expr current = maybe (fromComposite expr current) id (namedSlotFromValue current)
    fromComposite expr current =
      case exactValueForm current of
        Just (ArgumentativeMapForm members _) ->
          unorderedArgumentSchema <$> traverse (fromValue Nothing) members
        Just (ConcatenatedMapForm left right) -> do
          leftTemplate <- fromProjected left
          rightTemplate <- fromProjected right
          pure (concatenatedArgumentSchema [leftTemplate, rightTemplate])
        Just (SequentialMapForm _) -> fromFiniteMap expr current
        Just (MapForm _) -> fromFiniteMap expr current
        _ -> positionalSlot expr current
    fromFiniteMap expr current =
      case finiteMapValues current of
        Just [] -> pure EmptyArgumentSchema
        Just members ->
          OrderedArgumentSchema
            (interpretedMapPageCount (interpretedMap current))
            <$> traverse directSlot members
        Nothing -> positionalSlot expr current
    positionalSlot expr current = do
      index <- nextSlotIndex
      pure (ArgumentSlotSchema index (OrdinarySlot UnnamedSlot expr Nothing) current)
    fromProjected current
      | isEmptyMap current = pure EmptyArgumentSchema
      | Just (CoalizationForm operand) <- exactValueForm current = fromValue Nothing operand
      | hasDependentArgumentFamily current = pure (ProjectedArgumentSchema current)
      | otherwise = fromValue Nothing current
    directSlot current = maybe (positionalSlot Nothing current) id (namedSlotFromValue current)

normalizeArgumentSchema :: ArgumentSchema -> ArgumentSchema
normalizeArgumentSchema schema = evalState (go schema) zeroSlot
  where
    go current =
      case current of
        ArgumentSlotSchema _ kind annotation -> do
          index <- nextSlotIndex
          pure (ArgumentSlotSchema index kind annotation)
        GenericEvidenceArgumentSchema binderIds child ->
          GenericEvidenceArgumentSchema binderIds <$> go child
        OrderedArgumentSchema cardinality children ->
          OrderedArgumentSchema cardinality <$> traverse go children
        UnorderedArgumentSchema children ->
          UnorderedArgumentSchema <$> traverse go children
        ConcatenatedArgumentSchema left right ->
          ConcatenatedArgumentSchema <$> go left <*> go right
        ProjectedArgumentSchema target ->
          pure (ProjectedArgumentSchema target)
        EmptyArgumentSchema -> pure EmptyArgumentSchema

argumentSlotSchema
  :: SlotBinding
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> ArgumentSchema
argumentSlotSchema binding annotation defaultValue =
  ArgumentSlotSchema zeroSlot (OrdinarySlot binding Nothing defaultValue) annotation

argumentSlotSchemaWithExpression
  :: SlotBinding
  -> InterpretedValue
  -> Expression
  -> Maybe InterpretedValue
  -> ArgumentSchema
argumentSlotSchemaWithExpression binding annotation annotationExpr defaultValue =
  ArgumentSlotSchema zeroSlot (OrdinarySlot binding (Just annotationExpr) defaultValue) annotation

argumentSchemaOrdinarySlots :: ArgumentSchema -> Map ParameterSlotIndex CompiledOrdinarySlot
argumentSchemaOrdinarySlots schema = Map.fromList
  [ (slotIndex slot, CompiledOrdinarySlot (slotName slot) (slotAnnotationExpression slot))
  | slot <- templateSlots (normalizeArgumentSchema schema)
  , isNothing (slotGenericBinder slot)
  ]

prepareDependentSlot
  :: Maybe Expression
  -> SlotBinding
  -> InterpretedValue
  -> PreparedDependentSlot
prepareDependentSlot headExpr binding target = PreparedDependentSlot
  headExpr
  binding
  target
  (argumentSchemaPositionalDomain (argumentSchemaFromValue target))

-- | Single authority computing the semantic domain type of a slot binding.
slotBindingDomain
  :: SlotBinding
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
slotBindingDomain binding annotation = case binding of
  UnnamedSlot -> Right annotation
  NamedSlot named -> Right (namedSlotTypeValue named annotation)

-- | Single authority computing the expected value type of a syntax-rewrite
-- capture hole: private slots accept bare/positional values of the target.
preparedDependentSlotExpectedType
  :: PreparedDependentSlot
  -> Either InterpretingError InterpretedValue
preparedDependentSlotExpectedType slot = case preparedDependentSlotBinding slot of
  NamedSlot (PrivateNamedSlot _) -> Right (preparedDependentSlotTarget slot)
  binding -> slotBindingDomain binding (preparedDependentSlotTarget slot)

preparedDependentSlotArgumentSchema
  :: PreparedDependentSlot
  -> ArgumentSchema
preparedDependentSlotArgumentSchema slot =
  ArgumentSlotSchema
    zeroSlot
    (DependentCaptureSlot (preparedDependentSlotBinding slot))
    (preparedDependentSlotTarget slot)

preparedDependentSlotsArgumentSchema
  :: [PreparedDependentSlot]
  -> ArgumentSchema
preparedDependentSlotsArgumentSchema = orderedArgumentSchema
  . map preparedDependentSlotArgumentSchema

data PreparedDependentSlotApplication = PreparedDependentSlotApplication
  { preparedDependentSlotAggregate :: InterpretedValue
  , preparedDependentSlotValues :: [InterpretedValue]
  , preparedDependentSlotBindings :: Map ParameterSlotIndex MatchedSlotBinding
  }

preparedDependentSlotRawValues :: PreparedDependentSlotApplication -> [InterpretedValue]
preparedDependentSlotRawValues =
  map matchedSlotValue . Map.elems . preparedDependentSlotBindings

finishDependentSlotApplication
  :: ArgumentSchema
  -> [Slot]
  -> [InterpretedValue]
  -> PreparedDependentSlotApplication
finishDependentSlotApplication schema slots completed =
  let members = zipWith namedSlotValue slots completed
  in PreparedDependentSlotApplication
      (bodyAggregate schema members)
      members
      (Map.fromList
        [ (slotIndex slot, MatchedSlotBinding (slotName slot) value)
        | (slot, value) <- zip slots completed
        ])

prepareDependentSlotApplication
  :: [PreparedDependentSlot]
  -> InterpretedValue
  -> Either InterpretingError
      PreparedDependentSlotApplication
prepareDependentSlotApplication captures supplied = do
  let normalized = normalizeArgumentSchema (preparedDependentSlotsArgumentSchema captures)
      slots = templateSlots normalized
  replacements <- resolveReplacements normalized supplied
  completed <- traverse (completeSlot replacements) slots
  pure (finishDependentSlotApplication normalized slots completed)

-- | Opaque validated capture pairing one 'PreparedDependentSlot' with its
-- unwrapped payload and slot-wrapped value. Constructed solely by
-- 'prepareDependentSlotCapture' and 'prepareDependentSlotWitness'.
data PreparedDependentSlotCapture = PreparedDependentSlotCapture
  { preparedCaptureSlot :: !PreparedDependentSlot
  , preparedCaptureRawValue :: !InterpretedValue
  , preparedCaptureSlotValue :: !InterpretedValue
  }

-- | Validate and prepare a single already-aligned capture argument against
-- its slot (accepting matching optional/required names as well as positional
-- values).
prepareDependentSlotCapture
  :: PreparedDependentSlot
  -> InterpretedValue
  -> Either InterpretingError PreparedDependentSlotCapture
prepareDependentSlotCapture capture supplied = do
  prepared <- prepareDependentSlotApplication [capture] supplied
  case (preparedDependentSlotRawValues prepared, preparedDependentSlotValues prepared) of
    ([rawVal], [slotVal]) -> Right (PreparedDependentSlotCapture capture rawVal slotVal)
    _ -> Left (OverloadError OverloadNoMatch)

requireSlotMatch :: Slot -> InterpretedValue -> Either InterpretingError InterpretedValue
requireSlotMatch slot supplied = case matchSlotValue slot supplied of
  SlotMatched prepared -> Right prepared
  SlotMismatch -> Left (OverloadError OverloadNoMatch)
  SlotHardFailure err -> Left err

-- | Validate and wrap a single already-unwrapped witness payload against its
-- slot (for inverse/ordinal witness replay and family-function dispatch).
prepareDependentSlotWitness
  :: PreparedDependentSlot
  -> InterpretedValue
  -> Either InterpretingError PreparedDependentSlotCapture
prepareDependentSlotWitness capture supplied =
  case templateSlots (preparedDependentSlotArgumentSchema capture) of
    [slot] -> do
      prepared <- requireSlotMatch slot supplied
      Right (PreparedDependentSlotCapture capture prepared (namedSlotValue slot prepared))
    _ -> Left (OverloadError OverloadNoMatch)

-- | Validate and wrap an aligned list of witness payloads against their slots.
prepareDependentSlotWitnessCaptures
  :: [PreparedDependentSlot]
  -> [InterpretedValue]
  -> Either InterpretingError [PreparedDependentSlotCapture]
prepareDependentSlotWitnessCaptures captures supplied =
  case zipExact captures supplied of
    Nothing -> Left (OverloadError OverloadNoMatch)
    Just pairs -> traverse (uncurry prepareDependentSlotWitness) pairs

-- | An inverse or ordinal projection has already selected which value belongs
-- to each slot. Prepare those values for the written targets in that order.
prepareDependentSlotWitnesses
  :: [PreparedDependentSlot]
  -> [InterpretedValue]
  -> Either InterpretingError PreparedDependentSlotApplication
prepareDependentSlotWitnesses captures supplied = do
  let normalized = normalizeArgumentSchema (preparedDependentSlotsArgumentSchema captures)
      slots = templateSlots normalized
  case zipExact slots supplied of
    Nothing -> Left (OverloadError OverloadNoMatch)
    Just pairs ->
      finishDependentSlotApplication normalized slots
        <$> traverse (uncurry requireSlotMatch) pairs

genericArgumentSlotSchema
  :: GenericArgumentBinder
  -> InterpretedValue
  -> ArgumentSchema
genericArgumentSlotSchema binder annotation =
  ArgumentSlotSchema zeroSlot (GenericSlot binder) annotation

genericEvidenceArgumentSchema
  :: [GenericBinderIndex]
  -> ArgumentSchema
  -> ArgumentSchema
genericEvidenceArgumentSchema [] schema = schema
genericEvidenceArgumentSchema binderIds schema =
  GenericEvidenceArgumentSchema binderIds schema

orderedArgumentSchema :: [ArgumentSchema] -> ArgumentSchema
orderedArgumentSchema = OrderedArgumentSchema flatAtlasPages

unorderedArgumentSchema :: [ArgumentSchema] -> ArgumentSchema
unorderedArgumentSchema schemas =
  case schemas of
    -- A singleton projected family has no alternate argumentative-map ordering.
    -- Keep the projection visible so its dependent fibres can prepare calls
    -- and construct the named value exposed to the function body.
    [projected@ProjectedArgumentSchema {}] -> projected
    _ -> UnorderedArgumentSchema schemas

concatenatedArgumentSchema :: [ArgumentSchema] -> ArgumentSchema
concatenatedArgumentSchema = foldl append EmptyArgumentSchema
  where
    append EmptyArgumentSchema right = right
    append left EmptyArgumentSchema = left
    append left right = ConcatenatedArgumentSchema left right

projectedArgumentSchema :: InterpretedValue -> ArgumentSchema
projectedArgumentSchema = projectedArgumentSchemaWithExpression Nothing

projectedArgumentSchemaWithExpression
  :: Maybe Expression
  -> InterpretedValue
  -> ArgumentSchema
projectedArgumentSchemaWithExpression expr target
  | isEmptyMap target = EmptyArgumentSchema
  | Just (CoalizationForm operand) <- exactValueForm target =
      argumentSchemaFromValueWithExpression expr operand
  | hasDependentArgumentFamily target = ProjectedArgumentSchema target
  | otherwise = argumentSchemaFromValueWithExpression expr target

argumentSchemaBindings :: ArgumentSchema -> [(BinderName, InterpretedValue)]
argumentSchemaBindings schema =
  [(name, slotAnnotation slot) | slot <- templateSlots schema, Just name <- [slotName slot]]

slotKindDomain
  :: SlotKind
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
slotKindDomain kind annotation = case kind of
  OrdinarySlot binding _ _ -> slotBindingDomain binding annotation
  DependentCaptureSlot binding -> slotBindingDomain binding annotation
  GenericSlot binder -> Right (namedSlotTypeValue (genericSlotDomainBinding binder) annotation)

argumentSchemaDomain
  :: ArgumentSchema
  -> Either InterpretingError InterpretedValue
argumentSchemaDomain schema =
  case projectedGenericInferenceParts (normalizeArgumentSchema schema) of
    Just (genericSlots, _, ProjectedArgumentSchema target) -> do
      prefix <- makeFlatAtlasMapPreservingSingleton
        <$> traverse (\slot -> slotKindDomain (slotKind slot) (slotAnnotation slot)) genericSlots
      concatenateValues prefix target
    _ -> ordinary schema
  where
    ordinary current =
      case current of
        ArgumentSlotSchema _ kind annotation -> slotKindDomain kind annotation
        GenericEvidenceArgumentSchema _ child -> argumentSchemaDomain child
        OrderedArgumentSchema cardinality children ->
          makeAtlasMap cardinality <$> traverse argumentSchemaDomain children
        UnorderedArgumentSchema children ->
          traverse argumentSchemaDomain children >>= makeUnorderedSchemaValue
        ConcatenatedArgumentSchema _ _ -> do
          alternatives <- schemaPages schema
          let presentations = map makeFlatAtlasMap alternatives
          case nubBy sameValue presentations of
            [] -> pure emptyAtlasMap
            first : remaining -> foldM makeEitherValue first remaining
        ProjectedArgumentSchema target -> pure target
        EmptyArgumentSchema -> pure emptyAtlasMap
    sameValue left right =
      valuesProveEqual left right
    schemaPages current =
      case current of
        GenericEvidenceArgumentSchema _ child -> schemaPages child
        OrderedArgumentSchema _ entries ->
          (:[]) <$> traverse argumentSchemaDomain entries
        unordered@(UnorderedArgumentSchema _) ->
          argumentSchemaDomain unordered >>= argumentRows
        ConcatenatedArgumentSchema left right ->
          (\(leftPages, rightPages) ->
              [leftPage <> rightPage
              | leftPage <- leftPages
              , rightPage <- rightPages])
            <$> ((,) <$> schemaPages left <*> schemaPages right)
        ProjectedArgumentSchema target -> argumentRows target
        EmptyArgumentSchema -> pure [[]]
        entry -> (\value -> [[value]]) <$> argumentSchemaDomain entry

-- | Build an unordered schema's value representation. The runtime schema
-- retains unordered routing and gives the written positional order priority;
-- when optional or overlapping labels make its permuted federation collide,
-- keep the written positional Atlas map instead of rejecting a callable schema.
makeUnorderedSchemaValue
  :: [InterpretedValue]
  -> Either InterpretingError InterpretedValue
makeUnorderedSchemaValue members =
  case makeArgumentativeMap members of
    Right domain -> Right domain
    Left EitherAlternativesNotDistinct -> Right (makeFlatAtlasMap members)
    Left failure -> Left failure

-- | The body sees completed slots in written order, with names retained even
-- when a caller supplies an optional name positionally.
argumentSchemaBodyDomain :: ArgumentSchema -> InterpretedValue
argumentSchemaBodyDomain schema = case schema of
  ProjectedArgumentSchema target -> projectedBodyDomain target
  GenericEvidenceArgumentSchema _ child -> argumentSchemaBodyDomain child
  _ -> bodyAggregate normalized
    [ namedSlotValue slot (slotAnnotation slot)
    | slot <- templateSlots normalized
    ]
  where
    normalized = normalizeArgumentSchema schema

-- Projection selects ordinary schemas, including optional names. The body
-- always sees their completed, named form, independently of library spelling.
projectedBodyDomain :: InterpretedValue -> InterpretedValue
projectedBodyDomain target =
  case collectionDependentSumView target of
    Just collection ->
      mapCollectionDependentSumAccess
        (fmap (argumentSchemaBodyDomain . argumentSchemaFromValue) . collectionAccess collection)
        target
    Nothing -> maybe
      (argumentSchemaBodyDomain (argumentSchemaFromValue target))
      id
      (mapEitherAlternatives projectedBodyDomain target)

namedSlotValue :: Slot -> InterpretedValue -> InterpretedValue
namedSlotValue slot value = case slotGenericBinder slot of
  Just binder -> binderNameTypeValue (genericArgumentBinderName binder) value
  Nothing -> maybe value (`binderNameTypeValue` value) (slotName slot)

argumentSchemaBodyValues
  :: ArgumentSchema -> InterpretedValue
  -> Either InterpretingError InterpretedValue
argumentSchemaBodyValues schema supplied = case schema of
  ProjectedArgumentSchema target ->
    case orderedAtlasMapView target of
      Just _ -> enumeratedArgumentValuesComplete target supplied
      Nothing -> do
        selected <- specifyValues supplied target
        argumentSchemaBodyValues (argumentSchemaFromValue selected) selected
  GenericEvidenceArgumentSchema _ child ->
    argumentSchemaBodyValues child supplied
  _ -> do
    let normalized = normalizeArgumentSchema schema
        slots = templateSlots normalized
    replacements <- resolveReplacements normalized supplied
    completed <- traverse (completeSlot replacements) slots
    pure (bodyAggregate normalized (zipWith namedSlotValue slots completed))

-- A direct unnamed domain such as @Nat -> Nat@ exposes its sole value as
-- @_it@. Named and structurally composite domains expose a positional Atlas
-- map, so their singleton boundary remains meaningful.
bodyAggregate :: ArgumentSchema -> [InterpretedValue] -> InterpretedValue
bodyAggregate schema values =
  case schema of
    ArgumentSlotSchema _ kind _
      | OrdinarySlot UnnamedSlot _ _ <- kind -> makeFlatAtlasMap values
      | DependentCaptureSlot UnnamedSlot <- kind -> makeFlatAtlasMap values
    GenericEvidenceArgumentSchema _ child -> bodyAggregate child values
    _ -> packPositionalAggregate values

-- | Values-only view of the written slots, used to infer identifier erasure.
argumentSchemaPositionalDomain
  :: ArgumentSchema
  -> InterpretedValue
argumentSchemaPositionalDomain schema =
  case schema of
    ProjectedArgumentSchema target -> projectedPositionalDomain target
    GenericEvidenceArgumentSchema _ child ->
      argumentSchemaPositionalDomain child
    _ -> makeFlatAtlasMap
      [ slotAnnotation slot
      | slot <- templateSlots (normalizeArgumentSchema schema)
      ]

-- | A projected finite-prefix family erases to the homogeneous sequence
-- whose element is exposed by its first nonempty page. Exact call membership
-- remains the responsibility of the projected family itself.
argumentSchemaVariadicElementType
  :: ArgumentSchema
  -> Maybe InterpretedValue
argumentSchemaVariadicElementType schema =
  case schema of
    ProjectedArgumentSchema target ->
      either (const Nothing) Just
        (accessValues (projectedPositionalDomain target) (makeNatural 0))
    _ -> Nothing

-- The erased view of a projected argument federation preserves the family
-- and removes identifier wrappers after a page has been selected.
projectedPositionalDomain :: InterpretedValue -> InterpretedValue
projectedPositionalDomain target =
  case collectionDependentSumView target of
    Just collection ->
      mapCollectionDependentSumAccess
        (\insertion -> collectionAccess collection insertion >>= eraseNames)
        target
    Nothing -> case exactValueForm target of
      Just (EitherForm alternatives) ->
        case makeDistinctUnion
            [ projectedPositionalDomain (evaluatedEitherLeft alternatives)
            , projectedPositionalDomain (evaluatedEitherRight alternatives)
            ] of
          Right value -> value
          Left _ -> target
      _ -> target
  where
    eraseNames value =
      case exactValueForm value of
        Just (DependentDeclarationValueForm decl) ->
          eraseNames (declarationEffectivePayload decl)
        Just (EitherForm alternatives) ->
          traverse eraseNames
            [ evaluatedEitherLeft alternatives
            , evaluatedEitherRight alternatives
            ]
            >>= makeDistinctUnion
        _ -> Right value

-- | Complete the schema and expose the resulting values in written positional
-- order, without identifier wrappers.
argumentSchemaValuesComplete
  :: ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
argumentSchemaValuesComplete schema supplied =
  case schema of
    ProjectedArgumentSchema target ->
      case orderedAtlasMapView target of
        Just _ -> enumeratedArgumentValuesCompleteWith
          argumentSchemaValuesComplete target supplied
        Nothing -> do
          selected <- specifyValues supplied target
          argumentSchemaValuesComplete
            (argumentSchemaFromValue selected) selected
    _ -> do
      let normalized = normalizeArgumentSchema schema
      replacements <- resolveReplacements normalized supplied
      completed <- traverse (completeSlot replacements) (templateSlots normalized)
      pure (makeFlatAtlasMap completed)

-- | Complete an evaluated argumentative-map type and expose named slots in the
-- type's canonical positional order. Dependent projections use this same
-- machinery, so named and positional calls cannot acquire separate rules.
argumentValuesComplete
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
argumentValuesComplete template =
  argumentSchemaBodyValues (argumentSchemaFromValue template)

-- | Select the first matching page in a generic family's canonical fair enumeration
-- traversal. Finite families are exhausted and may therefore be refuted. An
-- infinite family is observed only through a finite, source-derived frontier:
-- finding a page proves the application, while exhausting that frontier is
-- undecidable rather than a false refutation.
enumeratedArgumentValuesComplete
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
enumeratedArgumentValuesComplete =
  enumeratedArgumentValuesCompleteWith argumentSchemaBodyValues

-- Page selection is independent of the representation exposed afterwards.
-- Calls retain the selected page's identifiers for body bindings, while
-- values-only conversions erase them into canonical positional order.
enumeratedArgumentValuesCompleteWith
  :: (ArgumentSchema
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
enumeratedArgumentValuesCompleteWith complete family supplied = do
  coalizedView <- interpretedCoalizedMapViewChecked family
  let ordinalFamily = maybe family coalizedMapOrdinalValue coalizedView
  ordered <- maybe undecidable Right (orderedAtlasMapView ordinalFamily)
  reservations <- decisionEither
    (ArgumentativeMap.argumentReservations supplied [family])
  let positional =
        ArgumentativeMap.positionalArgumentSource reservations supplied
  rows <- argumentRows supplied
  let orderType = ordinalSequenceOrderType ordered
      traversal = maybe
        (ordinalEnumeration orderType)
        coalizedMapEnumeration
        coalizedView
      sourceFrontier = 1 + maximum (0 : map length rows)
      positions = case naturalAtOrdinal orderType of
        Just _ -> ordinalEnumerationPositions traversal
        Nothing -> take sourceFrontier (ordinalEnumerationPositions traversal)
      exhausted = case naturalAtOrdinal orderType of
        Just _ -> refuted
        Nothing -> undecidable
  suppliedOrder <- argumentOrder supplied
  search reservations positional suppliedOrder
    (ordinalLTE orderType omega) Nothing ordered positions exhausted
  where

    search _ _ _ _ _ _ [] exhausted = exhausted
    search reservations positional suppliedOrder monotonicFamily previousOrder
        ordered (position : remaining) exhausted =
      case ordinalSequenceValueAt ordered position of
        Nothing -> undecidable
        Just (Left failure) -> Left failure
        Just (Right candidate) -> do
          candidateOrder <- argumentOrder candidate
          let monotonic = monotonicFamily && maybe True
                (candidateOrder `ordinalGT`) previousOrder
              conclusive = monotonic
                && candidateOrder `ordinalGTE` suppliedOrder
          case decisionEither
              (ArgumentativeMap.argumentReservations supplied [candidate]) of
            Left _ -> undecidable
            Right candidateReservations -> case reservationsAdmit
                reservations candidateReservations of
              Nothing -> undecidable
              Just admitsReserved -> if not admitsReserved
                then if conclusive then missing else later candidateOrder
                else case complete
                    (argumentSchemaFromValue candidate) positional of
                  Right selected -> Right selected
                  Left failure ->
                    if conclusive then Left failure else later candidateOrder
      where
        later candidateOrder = search reservations positional suppliedOrder
          monotonicFamily (Just candidateOrder) ordered
          remaining exhausted

    reservationsAdmit [] [] = Just True
    reservationsAdmit (reserved : remainingReserved)
        (admitted : remainingAdmitted) =
      ((not reserved || admitted) &&)
        <$> reservationsAdmit remainingReserved remainingAdmitted
    reservationsAdmit _ _ = Nothing

    decisionEither decision =
      case decision of
        DecisionProved value -> Right value
        DecisionRefuted -> refuted
        DecisionUndecidable -> undecidable

    argumentOrder value = do
      valueRows <- argumentRows value
      case nubBy (==)
          [finiteOrdinal (fromIntegral (length row)) | row <- valueRows] of
        [orderType] -> Right orderType
        _ -> undecidable

    refuted = Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)
    undecidable = Left
      (AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure
          AtlasMapFederationSpecification))
    missing = Left (OverloadError OverloadMissingRequiredSlot)

overloadArgumentSchemaComplete
  :: ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError (InterpretedValue, MatchedArgumentBindings)
overloadArgumentSchemaComplete schema supplied =
  overloadArgumentSchemaCompleteWithTrustedGenerics
    (\_ annotation _ _ -> Right annotation)
    Map.empty
    schema
    supplied

-- | Complete a call while accepting selected generic witnesses directly from
-- their declared indexing family. Projection uses this path after obtaining
-- a witness from the bound itself; explicit caller arguments continue through
-- ordinary slot specification.
overloadArgumentSchemaCompleteWithTrustedGenerics
  :: ( GenericArgumentBinder
       -> InterpretedValue
       -> [InterpretedValue]
       -> Map GenericBinderIndex InterpretedValue
       -> Either InterpretingError InterpretedValue)
  -> Map GenericBinderIndex InterpretedValue
  -> ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError (InterpretedValue, MatchedArgumentBindings)
overloadArgumentSchemaCompleteWithTrustedGenerics
    infer trusted schema supplied =
  let normalized = normalizeArgumentSchema schema
  in case projectedGenericInferenceParts normalized of
    Just (genericSlots, evidenceBinders, projection) -> do
      projected <- argumentSchemaBodyValues projection supplied
      projectedMembers <- canonicalArgumentMembers projected
      let evidence = Map.fromList
            [ (binderId, uniqueValues (map eraseIdentifier projectedMembers))
            | binderId <- evidenceBinders
            ]
          provisional = map trustedValue genericSlots
      completed <- completeGenericSlots trustedInfer
        evidence genericSlots provisional
      bindings <- completedBindings genericSlots completed
      let prepared = makeFlatAtlasMapPreservingSingleton
            (zipWith namedSlotValue genericSlots completed <> projectedMembers)
      pure (prepared, bindings)
    Nothing -> case schema of
      ProjectedArgumentSchema _ -> do
        prepared <- argumentSchemaBodyValues schema supplied
        pure (prepared, mempty)
      _ -> do
        replacements <- resolveReplacements normalized supplied
        let slots = templateSlots normalized
        provisional <- traverse (completeTrustedSlot replacements) slots
        evidence <- genericEvidence slots provisional
        completed <- completeGenericSlots trustedInfer
          evidence slots provisional
        bindings <- completedBindings slots completed
        let prepared = bodyAggregate normalized (zipWith namedSlotValue slots completed)
        pure (prepared, bindings)
  where
    completedBindings slots completed = align slots completed Map.empty Map.empty
      where
        align [] [] generics ordinary =
          Right (makeMatchedArgumentBindings generics ordinary)
        align (slot : remainingSlots) (value : remainingCompleted) generics ordinary =
          case slotGenericBinder slot of
            Just binder ->
              align remainingSlots remainingCompleted
                (Map.insert (genericArgumentBinderPosition binder) (trustedBindingValue slot value) generics)
                ordinary
            Nothing ->
              align remainingSlots remainingCompleted generics
                (Map.insert (slotIndex slot)
                  (MatchedSlotBinding (slotName slot) value)
                  ordinary)
        align _ _ _ _ = Left (OverloadError OverloadNoMatch)
    trustedBindingValue slot fallback =
      case slotGenericBinder slot of
        Just binder -> maybe fallback id
          (Map.lookup (genericArgumentBinderPosition binder) trusted)
        Nothing -> fallback
    trustedValue slot =
      case slotGenericBinder slot of
        Just binder -> maybe (slotAnnotation slot) id
          (Map.lookup (genericArgumentBinderPosition binder) trusted)
        Nothing -> slotAnnotation slot
    completeTrustedSlot replacements slot =
      case slotGenericBinder slot >>= \binder ->
          Map.lookup (genericArgumentBinderPosition binder) trusted of
        Just value -> Right value
        Nothing -> completeSlot replacements slot
    trustedInfer binder annotation evidence prior =
      case Map.lookup (genericArgumentBinderPosition binder) trusted of
        Just value -> Right value
        Nothing -> infer binder annotation evidence prior

-- A private generic prefix consumes no caller slots. When its only ordinary
-- suffix is a projected family such as @Args _T@, delegate the entire supplied
-- value to that family, then prepend the inferred witnesses to its selected
-- body page. Public/explicit prefix slots still use ordinary routing.
projectedGenericInferenceParts
  :: ArgumentSchema
  -> Maybe ([Slot], [GenericBinderIndex], ArgumentSchema)
projectedGenericInferenceParts schema = do
  (genericSlots, projections) <- collect [] schema
  case projections of
    [(binderIds, projection)]
      | not (null genericSlots)
      , all slotIsInferred genericSlots ->
          Just (genericSlots, binderIds, projection)
    _ -> Nothing
  where
    collect inherited current =
      case current of
        ArgumentSlotSchema _ (GenericSlot _) _ ->
          Just (templateSlots current, [])
        GenericEvidenceArgumentSchema binderIds child ->
          collect (nub (inherited <> binderIds)) child
        ProjectedArgumentSchema {} ->
          Just ([], [(inherited, current)])
        OrderedArgumentSchema _ children -> collectChildren inherited children
        UnorderedArgumentSchema children -> collectChildren inherited children
        ConcatenatedArgumentSchema left right ->
          collectChildren inherited [left, right]
        EmptyArgumentSchema -> Just ([], [])
        ArgumentSlotSchema {} -> Nothing
    collectChildren inherited children = do
      parts <- traverse (collect inherited) children
      pure
        ( concatMap fst parts
        , concatMap snd parts
        )

canonicalArgumentMembers
  :: InterpretedValue
  -> Either InterpretingError [InterpretedValue]
canonicalArgumentMembers value =
  case exactValueForm value of
    Just (ArgumentativeMapForm members _) -> Right members
    _ -> do
      rows <- argumentRows value
      case rows of
        [members] -> Right members
        _ -> Left (OverloadError OverloadNoMatch)

eraseIdentifier :: InterpretedValue -> InterpretedValue
eraseIdentifier value =
  case suppliedValue value of
    (Just _, underlying) -> eraseIdentifier underlying
    (Nothing, underlying) -> underlying

uniqueValues :: [InterpretedValue] -> [InterpretedValue]
uniqueValues = nubBy sameValue
  where
    sameValue left right =
      valuesProveEqual left right

completeGenericSlots
  :: ( GenericArgumentBinder
       -> InterpretedValue
       -> [InterpretedValue]
       -> Map GenericBinderIndex InterpretedValue
       -> Either InterpretingError InterpretedValue)
  -> GenericEvidence
  -> [Slot]
  -> [InterpretedValue]
  -> Either InterpretingError [InterpretedValue]
completeGenericSlots infer evidence = go Map.empty
  where
    go _ [] [] = Right []
    go generics (slot : remainingSlots) (completed : remainingCompleted) =
      case slotGenericBinder slot of
        Just binder | genericArgumentBinderIsInferred binder -> do
          let pos = genericArgumentBinderPosition binder
          witness <- infer binder (slotAnnotation slot)
            (Map.findWithDefault [] pos evidence)
            generics
          remaining <- go (Map.insert pos witness generics)
            remainingSlots remainingCompleted
          pure (witness : remaining)
        Just binder -> do
          let pos = genericArgumentBinderPosition binder
          remaining <- go (Map.insert pos completed generics)
            remainingSlots remainingCompleted
          pure (completed : remaining)
        Nothing -> (completed :) <$> go generics remainingSlots remainingCompleted
    go _ _ _ = Left (OverloadError OverloadNoMatch)

genericEvidence
  :: [Slot]
  -> [InterpretedValue]
  -> Either InterpretingError GenericEvidence
genericEvidence = collect Map.empty
  where
    collect acc [] [] = Right acc
    collect acc (slot : remainingSlots) (value : remainingCompleted) =
      collect (add (slot, value) acc) remainingSlots remainingCompleted
    collect _ _ _ = Left (OverloadError OverloadNoMatch)
    add (slot, value) evidence =
      foldr (insertEvidence (eraseIdentifier value)) evidence
        (slotEvidenceBinders slot)
    insertEvidence value = Map.alter $ \existing -> case existing of
      Nothing -> Just [value]
      Just values
        | any (valuesProveEqual value) values -> Just values
        | otherwise -> Just (value : values)

argumentSchemaInferredGenericPositions :: ArgumentSchema -> Set GenericBinderIndex
argumentSchemaInferredGenericPositions schema = Set.fromList
  [ genericArgumentBinderPosition binder
  | slot <- templateSlots schema
  , Just binder <- [slotGenericBinder slot]
  , genericArgumentBinderIsInferred binder
  ]

-- Function specifications validate the hidden prefix against its declared
-- domain. Keep the joined witness for the body and lexical binding, while the
-- redundant structural validation uses one already-checked evidence value.
-- The concatenated projected suffix remains expanded and concrete.
argumentSchemaValidationArgument
  :: ArgumentSchema
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
argumentSchemaValidationArgument schema supplied prepared
  | Set.null (argumentSchemaInferredGenericPositions schema) = Right supplied
  | otherwise = case projectedGenericInferenceParts (normalizeArgumentSchema schema) of
      Just (genericSlots, _, ProjectedArgumentSchema _) -> do
        members <- canonicalArgumentMembers prepared
        let suffix = drop (length genericSlots) members
            representative = case suffix of
              first : _ -> eraseIdentifier first
              [] -> emptyAtlasMap
            prefix =
              [ namedSlotValue slot representative
              | slot <- genericSlots
              ]
        pure (makeFlatAtlasMapPreservingSingleton (prefix <> suffix))
      _ -> Right prepared

completeSlot
  :: Replacements
  -> Slot
  -> Either InterpretingError InterpretedValue
completeSlot replacements slot =
  case Map.lookup (slotIndex slot) replacements of
    Just (SuppliedSlot value) -> Right value
    Just SkippedSlot -> fillSlot OverloadSkippedRequiredSlot
    Nothing -> fillSlot OverloadMissingRequiredSlot
  where
    fillSlot failure =
      case slotDefault slot of
        Just value -> Right value
        Nothing -> case uniqueInhabitant (slotAnnotation slot) of
          Just witness -> Right witness
          Nothing ->
            let empty = emptyAtlasMap
            in case specifyValues empty (slotAnnotation slot) of
              Right _ -> Right empty
              Left _ -> Left (OverloadError failure)

buildTemplate
  :: Replacements
  -> ArgumentSchema
  -> Either InterpretingError InterpretedValue
buildTemplate replacements template =
  case template of
    ArgumentSlotSchema index kind annotation -> case kind of
      OrdinarySlot binding _ defaultValue ->
        buildSlot binding annotation (replacementAt index replacements <|> defaultValue)
      DependentCaptureSlot binding ->
        buildSlot binding annotation (replacementAt index replacements)
      GenericSlot binder ->
        buildGenericSlot binder annotation
          (replacementAt index replacements
            <|> if genericArgumentBinderIsInferred binder then Just annotation else Nothing)
    GenericEvidenceArgumentSchema _ child -> buildTemplate replacements child
    OrderedArgumentSchema cardinality children ->
      makeAtlasMap cardinality <$> traverse (buildTemplate replacements) children
    UnorderedArgumentSchema children ->
      traverse (buildTemplate replacements) children >>= makeUnorderedSchemaValue
    ConcatenatedArgumentSchema left right ->
      do
        leftValue <- buildTemplate replacements left
        rightValue <- buildTemplate replacements right
        concatenateValues leftValue rightValue
    ProjectedArgumentSchema target -> Right target
    EmptyArgumentSchema -> Right emptyAtlasMap

replacementAt :: ParameterSlotIndex -> Replacements -> Maybe InterpretedValue
replacementAt index replacements =
  case Map.lookup index replacements of
    Just (SuppliedSlot value) -> Just value
    _ -> Nothing

buildGenericSlot
  :: GenericArgumentBinder
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> Either InterpretingError InterpretedValue
buildGenericSlot binder annotation supplied = do
  let named = genericSlotDomainBinding binder
  case supplied of
    Nothing -> Right (namedSlotTypeValue named annotation)
    Just value -> do
      _ <- specifyValues value annotation
      Right (namedSlotTypeValue named value)

buildSlot
  :: SlotBinding
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> Either InterpretingError InterpretedValue
buildSlot binding annotation supplied = case binding of
  UnnamedSlot -> Right (maybe annotation id supplied)
  NamedSlot named -> case supplied of
    Nothing -> Right (namedSlotTypeValue named annotation)
    Just value -> do
      specified <- specifyValues value annotation
      if namedSlotIsPrivate named
        then Right (namedSlotTypeValue named value)
        else Right (namedSlotAssignedValue named annotation value specified)
