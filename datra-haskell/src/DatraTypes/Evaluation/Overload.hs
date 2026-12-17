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
  , genericArgumentBinderOptional
  , argumentSchemaFromValue
  , argumentSlotSchema
  , argumentSlotSchemaWithExpression
  , argumentSchemaOrdinarySlots
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotsArgumentSchema
  , PreparedDependentSlotApplication (..)
  , prepareDependentSlotApplication
  , prepareDependentSlotWitnesses
  , genericArgumentSlotSchema
  , genericEvidenceArgumentSchema
  , orderedArgumentSchema
  , unorderedArgumentSchema
  , concatenatedArgumentSchema
  , projectedArgumentSchema
  , argumentSchemaBindings
  , argumentSchemaDomain
  , argumentSchemaBodyDomain
  , argumentSchemaBodyValues
  , argumentSchemaPositionalDomain
  , argumentSchemaVariadicElementType
  , argumentSchemaValuesComplete
  , argumentValuesComplete
  , suppliedArgumentValue
  , foliageArgumentValuesComplete
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithTrustedGenerics
  , argumentSchemaHasInferredGenerics
  , argumentSchemaInferredGenericPositions
  , argumentSchemaValidationArgument
  , overloadValues
  , safeOverloadValues
  , overloadValuesComplete
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM)
import Control.Monad.Trans.State.Strict (State, evalState, state)
import Data.Foldable (traverse_)
import Data.List (find, nub, nubBy, permutations, sortOn)
import Data.Maybe (isJust, isNothing)
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
import DatraTypes.FunctionType (GenericBinder (..))
import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omega
  , ordinalGT
  , ordinalGTE
  , ordinalLTE
  )
import DatraTypes.Strings.Internal.Lang (nonEmptyLangIsSubset)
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
  , InterpretingError (..)
  , OverloadFailure (..)
  )
import Evaluation.Identifier
  ( binderNameAdmitsSupplied
  , binderNameTypeValue
  , identifierFixedNames
  , makeBinderName
  )
import Evaluation.Map
  ( concatenateValues
  , makeAtlasMap
  , makeAtlasMapPreservingSingleton
  )
import Evaluation.Specification
  ( assignIdentifierValues
  , contextuallySpecifyValues
  , specifyValues
  )
import Evaluation.Specification.ArgumentativeMap qualified as ArgumentativeMap
import Evaluation.Specification.Composition (selectFederationMember)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import FoliageMap (foliageMap, foliageMapPositionAt)
import Numeric.Natural (Natural)

data GenericArgumentBinder = GenericArgumentBinder
  { genericArgumentBinderPosition :: Int
  , genericArgumentBinderOptional :: Bool
  , genericArgumentBinderName :: BinderName
  }

genericArgumentBinder
  :: GenericBinder BinderName
  -> Bool
  -> GenericArgumentBinder
genericArgumentBinder binder optional = GenericArgumentBinder
  (genericBinderPosition binder)
  optional
  (genericBinderNames binder)

genericIdentifierType :: GenericArgumentBinder -> InterpretedValue -> InterpretedValue
genericIdentifierType = binderNameTypeValue . genericArgumentBinderName

genericArgumentBinderIsInferred :: GenericArgumentBinder -> Bool
genericArgumentBinderIsInferred binder =
  binderNamePrivacy (genericArgumentBinderName binder) == PrivateName
    && not (genericArgumentBinderOptional binder)

-- | One ordinary (non-generic) parameter slot keyed by its normalized slot
-- index, retaining its optional written annotation expression for telescope
-- validation and @^T@ protection without re-parsing domain ASTs or touching names.
data CompiledOrdinarySlot = CompiledOrdinarySlot
  { ordinarySlotIndex :: !ParameterSlotIndex
  , ordinarySlotName :: !(Maybe BinderName)
  , ordinarySlotAnnotation :: !(Maybe Expression)
  }

data ArgumentSchema
  = ArgumentSlotSchema
      ParameterSlotIndex
      (Maybe BinderName)
      Bool
      Bool
      InterpretedValue
      (Maybe Expression)
      (Maybe InterpretedValue)
  | GenericArgumentSlotSchema
      ParameterSlotIndex GenericArgumentBinder InterpretedValue
  | GenericEvidenceArgumentSchema [Int] ArgumentSchema
  | OrderedArgumentSchema Natural [ArgumentSchema]
  | UnorderedArgumentSchema [ArgumentSchema]
  | ConcatenatedArgumentSchema ArgumentSchema ArgumentSchema
  | ProjectedArgumentSchema InterpretedValue
  | EmptyArgumentSchema

data Slot = Slot
  { slotIndex :: ParameterSlotIndex
  , slotName :: Maybe BinderName
  , slotOptionalName :: Bool
  , slotDependentBinder :: Bool
  , slotGenericBinder :: Maybe GenericArgumentBinder
  , slotEvidenceBinders :: [Int]
  , slotAnnotation :: InterpretedValue
  , slotAnnotationExpression :: Maybe Expression
  , slotDefault :: Maybe InterpretedValue
  }

data SlotRouting
  = UnnamedSlot
  | RequiredNamedSlot
  | OptionalNamedSlot
  | PrivatePositionalSlot
  deriving (Eq)

slotRouting :: Slot -> SlotRouting
slotRouting slot =
  case slotGenericBinder slot of
    Just binder ->
      if genericArgumentBinderOptional binder
        then OptionalNamedSlot
        else RequiredNamedSlot
    Nothing -> case slotName slot of
      Nothing -> UnnamedSlot
      Just name
        | binderNamePrivacy name == PrivateName -> PrivatePositionalSlot
        | slotOptionalName slot -> OptionalNamedSlot
        | otherwise -> RequiredNamedSlot

slotHasName :: Slot -> Bool
slotHasName slot = isJust (slotGenericBinder slot) || isJust (slotName slot)

slotIsInferred :: Slot -> Bool
slotIsInferred slot =
  maybe False genericArgumentBinderIsInferred (slotGenericBinder slot)

slotIsPrivatePositional :: Slot -> Bool
slotIsPrivatePositional slot =
  case slotRouting slot of
    PrivatePositionalSlot -> True
    _ -> False

-- 'Nothing' records an explicit positional @*@.  Keeping it distinct from an
-- absent entry lets complete calls diagnose a skipped required slot while
-- partial overload expressions may still leave that slot as a type.
type Replacements = [(ParameterSlotIndex, Maybe InterpretedValue)]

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
  traverse_ (preserveDefault slots) replacements
  buildTemplate replacements template

preserveDefault
  :: [Slot]
  -> (ParameterSlotIndex, Maybe InterpretedValue)
  -> Either InterpretingError ()
preserveDefault slots (index, replacement) =
  case replacement of
    Nothing -> Right ()
    Just replacementValue ->
      case slotDefault =<< find ((== index) . slotIndex) slots of
        Nothing -> Right ()
        Just defaultValue
          | valuesProveEqual replacementValue defaultValue -> Right ()
          | otherwise -> Left (OverloadError OverloadChangedDefault)

-- | Function application uses the same operation, but additionally requires
-- every slot to have a supplied value, an explicit default, or a total type
-- annotation. The returned bindings contain the unwrapped values seen by the
-- function body.
overloadValuesComplete
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (InterpretedValue, [MatchedNamedBinding])
overloadValuesComplete templateValue =
  overloadArgumentSchemaComplete (argumentSchemaFromValue templateValue)

resolveReplacements
  :: ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError Replacements
resolveReplacements template supplied
  | [slot] <- suppliedSlots
  , not (isSkip supplied)
  , Just value <- matchSlot (slotsAcceptName [slot]) slot supplied =
      Right [(slotIndex slot, Just value)]
  | otherwise = do
      let acceptsName = slotsAcceptName suppliedSlots
          rowSource = case suppliedValue supplied of
            (Just name, underlying)
              | not (any slotIsPrivatePositional suppliedSlots)
              , not (acceptsName name) -> underlying
            _ -> supplied
      rows <- overloadArgumentRows rowSource
      writtenRows <-
        case interpretedForm rowSource of
          ArgumentativeMapForm members _ ->
            overloadArgumentRows (makeAtlasMap 2 members)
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
          writtenRoutes =
            nubBy sameReplacements
              [ replacements
              | row <- writtenRows
              , replacements <- matchInputs writtenOrder row
              ]
          routes =
            [ concat
                [ matchInputs slots row
                | slots <- slotOrders
                ]
            | row <- rows
            ]
      let routeResult =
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
      routeResult
  where
    suppliedSlots = filter (not . slotIsInferred) (templateSlots template)
    isSkip value = case interpretedForm value of
      SkipForm _ -> True
      _ -> False
    sameReplacements left right = sameSlots (sortOn fst left) (sortOn fst right)
    sameSlots [] [] = True
    sameSlots ((leftIndex, left) : leftRest) ((rightIndex, right) : rightRest) =
      leftIndex == rightIndex && sameValue left right && sameSlots leftRest rightRest
    sameSlots _ _ = False
    sameValue Nothing Nothing = True
    sameValue (Just left) (Just right) = valuesProveEqual left right
    sameValue _ _ = False
    suppliedInputIsNamed Nothing = False
    suppliedInputIsNamed (Just value) =
      case suppliedValue value of
        (Just _, _) -> True
        (Nothing, _) -> False

matchInputs :: [Slot] -> [Maybe InterpretedValue] -> [Replacements]
matchInputs slots inputs =
  case matchNamed slots inputs [] [] of
    Nothing -> []
    Just (remainingSlots, positionalInputs, named) ->
      map (reverse named <>)
        (matchPositional remainingSlots (reverse positionalInputs))
  where
    acceptsName = slotsAcceptName slots

    matchNamed remaining [] positional named =
      Just (remaining, positional, named)
    matchNamed remaining (input : laterInputs) positional named =
      case admittedInputName input of
        Nothing ->
          matchNamed remaining laterInputs (input : positional) named
        Just name ->
          case removeNamedSlot name remaining of
            Nothing -> Nothing
            Just (slot, laterSlots) -> do
              value <- input >>= matchSlot acceptsName slot
              matchNamed laterSlots laterInputs positional
                ((slotIndex slot, Just value) : named)

    admittedInputName Nothing = Nothing
    admittedInputName (Just value) =
      case suppliedValue value of
        (Just name, _) | acceptsName name -> Just name
        _ -> Nothing

    removeNamedSlot _ [] = Nothing
    removeNamedSlot name (slot : remaining)
      | slotAcceptsName name slot = Just (slot, remaining)
      | otherwise = do
          (selected, later) <- removeNamedSlot name remaining
          pure (selected, slot : later)

    matchPositional _ [] = [[]]
    matchPositional [] _ = []
    matchPositional [slot] positional
      | length positional > 1
      , Just values <- traverse
          (>>= positionalInput acceptsName)
          positional
      , Just grouped <- matchSlot
          acceptsName slot (makeAtlasMap 2 values) =
          [[(slotIndex slot, Just grouped)]]
    matchPositional (slot : remainingSlots)
        (Nothing : remainingInputs) =
      [ (slotIndex slot, Nothing) : later
      | later <- matchPositional remainingSlots remainingInputs
      ]
    matchPositional (slot : remainingSlots)
        positional@(Just input : remainingInputs) =
      case matchSlot acceptsName slot input of
        Just value ->
          [ (slotIndex slot, Just value) : later
          | later <- matchPositional remainingSlots remainingInputs
          ]
        Nothing -> matchPositional remainingSlots positional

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
  case interpretedForm value of
    CoalizationForm operand -> positionalContents acceptsName operand
    ArgumentativeMapForm members _ ->
      makeAtlasMap 2 <$> traverse (positionalInput acceptsName) members
    SequentialMapForm -> do
      members <- finiteMapValues value
      makeAtlasMap
        (interpretedMapPageCardinality (interpretedMap value))
        <$> traverse (positionalInput acceptsName) members
    _ -> Just value

slotsAcceptName :: [Slot] -> NonEmptyStringLang -> Bool
slotsAcceptName slots name = any accepts slots
  where
    accepts slot = case slotRouting slot of
      RequiredNamedSlot -> slotAcceptsName name slot
      OptionalNamedSlot -> slotAcceptsName name slot
      _ -> False

slotAcceptsName :: NonEmptyStringLang -> Slot -> Bool
slotAcceptsName name slot =
  case slotGenericBinder slot of
    Just binder -> binderNameAdmitsSupplied (genericArgumentBinderName binder) name
    Nothing -> maybe False (`binderNameAdmitsSupplied` name) (slotName slot)

matchSlot :: (NonEmptyStringLang -> Bool) -> Slot -> InterpretedValue -> Maybe InterpretedValue
matchSlot acceptsName slot input = do
  case slotRouting slot of
    PrivatePositionalSlot ->
      case suppliedValue input of
        (Nothing, _) -> pure ()
        (Just name, _)
          | not (acceptsName name) -> pure ()
          | otherwise -> Nothing
    _ -> pure ()
  let named = slotHasName slot
      (suppliedName, suppliedInput) =
        if named then suppliedValue input else (Nothing, input)
      inputName = case suppliedName of
        Just name | not (acceptsName name) -> Nothing
        _ -> suppliedName
  case (named, inputName) of
    (True, Just actual)
      | slotAcceptsName actual slot
      , not (slotDependentBinder slot) || suppliedAsNamedIdentifier input -> pure ()
      | otherwise -> Nothing
    (True, Nothing)
      | slotOptionalName slot
          || slotRouting slot == PrivatePositionalSlot -> pure ()
      | otherwise -> Nothing
    (False, Nothing) -> pure ()
    (False, Just _) -> Nothing
  case
      [ matched
      | inputValue <- suppliedInput : positionalFallback inputName
      , Just matched <- [matchSlotValue slot inputValue]
      ] of
    matched : _ -> Just matched
    [] -> Nothing
  where
    positionalFallback Nothing =
      maybe [] (:[]) (positionalInput acceptsName input)
    positionalFallback (Just _) = []

matchSlotValue :: Slot -> InterpretedValue -> Maybe InterpretedValue
matchSlotValue slot input = case specifySlot input annotation of
  Right prepared
    | hasDependentArgumentFamily annotation -> Just prepared
    | DecisionProved () <- decideValueSubfederation input annotation -> Just input
    | otherwise -> Just prepared
  Left _ -> Nothing
  where
    annotation = slotAnnotation slot
    specifySlot = case slotRouting slot of
      UnnamedSlot -> contextuallySpecifyValues
      _ -> specifyValues

suppliedValue :: InterpretedValue -> (Maybe NonEmptyStringLang, InterpretedValue)
suppliedValue value =
  case interpretedForm value of
    CoalizationForm operand ->
      case suppliedValue operand of
        (Just name, supplied) -> (Just name, coalizeValue supplied)
        _ -> ordinary
    _ -> ordinary
  where
    ordinary =
      case optionalNamedParts value of
        Just (sourceNames, _, _, Just supplied) -> (Just sourceNames, supplied)
        _ ->
          case namedParts value of
            Just (sourceNames, _, annotation, supplied) ->
              (Just sourceNames, maybe annotation id supplied)
            Nothing -> (Nothing, value)

-- | Observe the routing name and underlying value of one supplied argument.
-- Existential packaging uses the same name erasure as ordinary application
-- before splitting the generic prefix from its dependent fibre.
suppliedArgumentValue
  :: InterpretedValue
  -> (Maybe NonEmptyStringLang, InterpretedValue)
suppliedArgumentValue = suppliedValue

suppliedAsNamedIdentifier :: InterpretedValue -> Bool
suppliedAsNamedIdentifier value =
  case interpretedForm value of
    AssignmentForm _ -> True
    _ -> case interpretedSemanticResult value of
      CanonicalAssignment {} -> True
      CanonicalDependentArgumentType {} -> True
      _ -> False

argumentSlot
  :: ParameterSlotIndex
  -> Maybe BinderName
  -> Bool
  -> Bool
  -> InterpretedValue
  -> Maybe Expression
  -> Maybe InterpretedValue
  -> Slot
argumentSlot index name optional dependent annotation annotationExpr defaultValue =
  Slot index name optional dependent Nothing [] annotation annotationExpr defaultValue

genericSlot :: ParameterSlotIndex -> GenericArgumentBinder -> InterpretedValue -> Slot
genericSlot index binder annotation =
  Slot
    index
    Nothing
    (genericArgumentBinderOptional binder)
    True
    (Just binder)
    []
    annotation
    Nothing
    (if genericArgumentBinderIsInferred binder then Just annotation else Nothing)

withEvidenceBinders :: [Int] -> Slot -> Slot
withEvidenceBinders binderIds slot =
  slot
    { slotEvidenceBinders = nub (binderIds <> slotEvidenceBinders slot) }

templateSlots :: ArgumentSchema -> [Slot]
templateSlots = slots
  where
    slots template = case template of
      ArgumentSlotSchema index name optional dependent annotation annotationExpr defaultValue ->
        [argumentSlot index name optional dependent annotation annotationExpr defaultValue]
      GenericArgumentSlotSchema index binder annotation ->
        [genericSlot index binder annotation]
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
      ArgumentSlotSchema index name optional dependent annotation annotationExpr defaultValue ->
        [[argumentSlot index name optional dependent annotation annotationExpr defaultValue]]
      GenericArgumentSlotSchema index binder annotation
        | genericArgumentBinderIsInferred binder -> [[]]
        | otherwise -> [[genericSlot index binder annotation]]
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
namedSlotFromValue current =
  case optionalNamedParts current of
    Just (_, targetNames, annotation, defaultValue) -> Just $ do
      index <- nextSlotIndex
      pure (ArgumentSlotSchema index (Just (makeBinderName targetNames)) True False annotation Nothing defaultValue)
    Nothing ->
      case namedParts current of
        Just (_, targetNames, annotation, defaultValue) -> Just $ do
          index <- nextSlotIndex
          pure (ArgumentSlotSchema index (Just (makeBinderName targetNames)) False False annotation Nothing defaultValue)
        Nothing -> Nothing

argumentSchemaFromValue :: InterpretedValue -> ArgumentSchema
argumentSchemaFromValue value = evalState (fromValue value) zeroSlot
  where
    fromValue current = maybe (fromComposite current) id (namedSlotFromValue current)
    fromComposite current =
      case interpretedForm current of
        ArgumentativeMapForm members _ ->
          unorderedArgumentSchema <$> traverse fromValue members
        ConcatenatedMapForm left right -> do
          leftTemplate <- fromProjected left
          rightTemplate <- fromProjected right
          pure (concatenatedArgumentSchema [leftTemplate, rightTemplate])
        SequentialMapForm -> fromFiniteMap current
        MapForm -> fromFiniteMap current
        _ -> positionalSlot current
    fromFiniteMap current =
      case finiteMapValues current of
        Just [] -> pure EmptyArgumentSchema
        Just members ->
          OrderedArgumentSchema
            (interpretedMapPageCardinality (interpretedMap current))
            <$> traverse directSlot members
        Nothing -> positionalSlot current
    positionalSlot current = do
      index <- nextSlotIndex
      pure (ArgumentSlotSchema index Nothing False False current Nothing Nothing)
    fromProjected current
      | isEmptyMap current = pure EmptyArgumentSchema
      | CoalizationForm operand <- interpretedForm current = fromValue operand
      | hasDependentArgumentFamily current = pure (ProjectedArgumentSchema current)
      | otherwise = fromValue current
    directSlot current = maybe (positionalSlot current) id (namedSlotFromValue current)

normalizeArgumentSchema :: ArgumentSchema -> ArgumentSchema
normalizeArgumentSchema schema = evalState (go schema) zeroSlot
  where
    go current =
      case current of
        ArgumentSlotSchema _ name optional dependent annotation annotationExpr defaultValue -> do
          index <- nextSlotIndex
          pure (ArgumentSlotSchema index name optional dependent annotation annotationExpr defaultValue)
        GenericArgumentSlotSchema _ binder annotation -> do
          index <- nextSlotIndex
          pure (GenericArgumentSlotSchema index binder annotation)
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
  :: Maybe BinderName
  -> Bool
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> ArgumentSchema
argumentSlotSchema name optional annotation defaultValue =
  ArgumentSlotSchema zeroSlot name optional False annotation Nothing defaultValue

argumentSlotSchemaWithExpression
  :: Maybe BinderName
  -> Bool
  -> InterpretedValue
  -> Expression
  -> Maybe InterpretedValue
  -> ArgumentSchema
argumentSlotSchemaWithExpression name optional annotation annotationExpr defaultValue =
  ArgumentSlotSchema zeroSlot name optional False annotation (Just annotationExpr) defaultValue

argumentSchemaOrdinarySlots :: ArgumentSchema -> [CompiledOrdinarySlot]
argumentSchemaOrdinarySlots schema =
  [ CompiledOrdinarySlot
      (slotIndex slot)
      (slotName slot)
      (slotAnnotationExpression slot)
  | slot <- templateSlots (normalizeArgumentSchema schema)
  , isNothing (slotGenericBinder slot)
  ]

prepareDependentSlot
  :: Maybe BinderName
  -> InterpretedValue
  -> PreparedDependentSlot
prepareDependentSlot name target = PreparedDependentSlot
  name
  target
  (argumentSchemaPositionalDomain (argumentSchemaFromValue target))

preparedDependentSlotArgumentSchema
  :: Bool
  -> PreparedDependentSlot
  -> ArgumentSchema
preparedDependentSlotArgumentSchema optional slot =
  ArgumentSlotSchema
    zeroSlot
    (preparedDependentSlotName slot)
    optional
    (case preparedDependentSlotName slot of
      Just _ -> True
      Nothing -> False)
    (preparedDependentSlotTarget slot)
    Nothing
    Nothing

preparedDependentSlotsArgumentSchema
  :: [PreparedDependentSlot]
  -> ArgumentSchema
preparedDependentSlotsArgumentSchema = orderedArgumentSchema 2
  . map (preparedDependentSlotArgumentSchema False)

data PreparedDependentSlotApplication = PreparedDependentSlotApplication
  { preparedDependentSlotAggregate :: InterpretedValue
  , preparedDependentSlotValues :: [InterpretedValue]
  , preparedDependentSlotBindings :: [MatchedNamedBinding]
  }

prepareDependentSlotApplication
  :: [PreparedDependentSlot]
  -> InterpretedValue
  -> Either InterpretingError
      PreparedDependentSlotApplication
prepareDependentSlotApplication slots supplied = do
  (prepared, bindings) <- overloadArgumentSchemaComplete
    (preparedDependentSlotsArgumentSchema slots)
    supplied
  values <- canonicalArgumentMembers prepared
  aligned <- align slots values
  pure (PreparedDependentSlotApplication prepared aligned bindings)
  where
    align [] [] = Right []
    align (_ : remainingSlots) (value : remainingValues) =
      (value :) <$> align remainingSlots remainingValues
    align _ _ = Left (OverloadError OverloadNoMatch)

-- | An inverse or ordinal projection has already selected which value belongs
-- to each slot. Prepare those values for the written targets in that order.
prepareDependentSlotWitnesses
  :: [PreparedDependentSlot]
  -> [InterpretedValue]
  -> Either InterpretingError PreparedDependentSlotApplication
prepareDependentSlotWitnesses captures supplied = do
  let slots = templateSlots (normalizeArgumentSchema schema)
  completed <- align slots supplied
  let members = zipWith namedSlotValue slots completed
  pure (PreparedDependentSlotApplication (bodyAggregate schema members) members
    [ MatchedNamedBinding (slotIndex slot) name value
    | (slot, value) <- zip slots completed
    , Just name <- [slotName slot]
    ])
  where
    schema = preparedDependentSlotsArgumentSchema captures
    align [] [] = Right []
    align (slot : slots) (value : values) = do
      prepared <- maybe (Left (OverloadError OverloadNoMatch)) Right (matchSlotValue slot value)
      (prepared :) <$> align slots values
    align _ _ = Left (OverloadError OverloadNoMatch)

genericArgumentSlotSchema
  :: GenericArgumentBinder
  -> InterpretedValue
  -> ArgumentSchema
genericArgumentSlotSchema binder annotation =
  GenericArgumentSlotSchema zeroSlot binder annotation

genericEvidenceArgumentSchema
  :: [Int]
  -> ArgumentSchema
  -> ArgumentSchema
genericEvidenceArgumentSchema [] schema = schema
genericEvidenceArgumentSchema binderIds schema =
  GenericEvidenceArgumentSchema binderIds schema

orderedArgumentSchema :: Natural -> [ArgumentSchema] -> ArgumentSchema
orderedArgumentSchema = OrderedArgumentSchema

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
projectedArgumentSchema target
  | CoalizationForm operand <- interpretedForm target =
      argumentSchemaFromValue operand
  | hasDependentArgumentFamily target = ProjectedArgumentSchema target
  | otherwise = argumentSchemaFromValue target

argumentSchemaBindings :: ArgumentSchema -> [(BinderName, InterpretedValue)]
argumentSchemaBindings schema =
  [(name, slotAnnotation slot) | slot <- templateSlots schema, Just name <- [slotName slot]]

argumentSchemaDomain
  :: ArgumentSchema
  -> Either InterpretingError InterpretedValue
argumentSchemaDomain schema =
  case projectedGenericInferenceParts (normalizeArgumentSchema schema) of
    Just (genericSlots, _, ProjectedArgumentSchema target) -> do
      prefix <- makeAtlasMapPreservingSingleton 2
        <$> traverse genericSlotDomain genericSlots
      concatenateValues prefix target
    _ -> ordinary schema
  where
    genericSlotDomain slot =
      case slotGenericBinder slot of
        Just binder -> do
          let named = genericIdentifierType binder (slotAnnotation slot)
          if genericArgumentBinderOptional binder
            then makeEitherValue named (slotAnnotation slot)
            else pure named
        Nothing -> Left (OverloadError OverloadNoMatch)
    ordinary current =
      case current of
        ArgumentSlotSchema _ Nothing _ _ annotation _ _ -> pure annotation
        ArgumentSlotSchema _ (Just name) optional _ annotation _ _ -> do
          let named = binderNameTypeValue name annotation
          if optional then makeEitherValue named annotation else pure named
        GenericArgumentSlotSchema _ binder annotation -> do
          let named = genericIdentifierType binder annotation
          if genericArgumentBinderOptional binder
            then makeEitherValue named annotation
            else pure named
        GenericEvidenceArgumentSchema _ child -> argumentSchemaDomain child
        OrderedArgumentSchema cardinality children ->
          makeAtlasMap cardinality <$> traverse argumentSchemaDomain children
        UnorderedArgumentSchema children ->
          traverse argumentSchemaDomain children >>= makeUnorderedSchemaValue
        ConcatenatedArgumentSchema _ _ -> do
          alternatives <- schemaPages schema
          let presentations = map (makeAtlasMap 2) alternatives
          case nubBy sameValue presentations of
            [] -> pure (makeAtlasMap 0 [])
            first : remaining -> foldM makeEitherValue first remaining
        ProjectedArgumentSchema target -> pure target
        EmptyArgumentSchema -> pure (makeAtlasMap 0 [])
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
    Left EitherAlternativesNotDistinct -> Right (makeAtlasMap 2 members)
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
  case dependentSumView target >>= evaluatedDependentSumAccess of
    Just project ->
      withDependentSumAccess
        (fmap (argumentSchemaBodyDomain . argumentSchemaFromValue) . project)
        target
    Nothing -> maybe
      (argumentSchemaBodyDomain (argumentSchemaFromValue target))
      id
      (mapEitherAlternatives projectedBodyDomain target)

namedSlotValue :: Slot -> InterpretedValue -> InterpretedValue
namedSlotValue slot value = case slotGenericBinder slot of
  Just binder -> genericIdentifierType binder value
  Nothing -> maybe value (`binderNameTypeValue` value) (slotName slot)

argumentSchemaBodyValues
  :: ArgumentSchema -> InterpretedValue
  -> Either InterpretingError InterpretedValue
argumentSchemaBodyValues schema supplied = case schema of
  ProjectedArgumentSchema target ->
    case orderedAtlasMapView target of
      Just _ -> foliageArgumentValuesComplete target supplied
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
    ArgumentSlotSchema _ Nothing _ _ _ _ _ -> makeAtlasMap 2 values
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
    _ -> makeAtlasMap 2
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
  case dependentSumView target >>= evaluatedDependentSumAccess of
    Just project ->
      withDependentSumAccess
        (\insertion -> project insertion >>= eraseNames)
        target
    Nothing -> case interpretedForm target of
      EitherForm alternatives ->
        case makeDistinctUnion
            [ projectedPositionalDomain (evaluatedEitherLeft alternatives)
            , projectedPositionalDomain (evaluatedEitherRight alternatives)
            ] of
          Right value -> value
          Left _ -> target
      _ -> target
  where
    eraseNames value =
      case interpretedForm value of
        DependentArgumentTypeForm identifier ->
          eraseNames (evaluatedIdentifierUnderlying identifier)
        EitherForm alternatives ->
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
        Just _ -> foliageArgumentValuesCompleteWith
          argumentSchemaValuesComplete target supplied
        Nothing -> do
          selected <- specifyValues supplied target
          argumentSchemaValuesComplete
            (argumentSchemaFromValue selected) selected
    _ -> do
      let normalized = normalizeArgumentSchema schema
      replacements <- resolveReplacements normalized supplied
      completed <- traverse (completeSlot replacements) (templateSlots normalized)
      pure (makeAtlasMap 2 completed)

-- | Complete an evaluated argumentative-map type and expose named slots in the
-- type's canonical positional order. Dependent projections use this same
-- machinery, so named and positional calls cannot acquire separate rules.
argumentValuesComplete
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
argumentValuesComplete template =
  argumentSchemaBodyValues (argumentSchemaFromValue template)

-- | Select the first matching page in a generic family's canonical foliage
-- traversal. Finite families are exhausted and may therefore be refuted. An
-- infinite family is observed only through a finite, source-derived frontier:
-- finding a page proves the application, while exhausting that frontier is
-- undecidable rather than a false refutation.
foliageArgumentValuesComplete
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
foliageArgumentValuesComplete =
  foliageArgumentValuesCompleteWith argumentSchemaBodyValues

-- Page selection is independent of the representation exposed afterwards.
-- Calls retain the selected page's identifiers for body bindings, while
-- values-only conversions erase them into canonical positional order.
foliageArgumentValuesCompleteWith
  :: (ArgumentSchema
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
foliageArgumentValuesCompleteWith complete family supplied = do
  ordered <- maybe undecidable Right (orderedAtlasMapView ordinalFamily)
  reservations <- decisionEither
    (ArgumentativeMap.argumentReservations
      selectFederationMember supplied [family])
  let positional =
        ArgumentativeMap.positionalArgumentSource reservations supplied
  rows <- argumentRows supplied
  let orderType = ordinalOrderedValuesOrderType ordered
      traversal = maybe
        (foliageMap orderType)
        coalizedMapFoliageTraversal
        coalizedView
      sourceFrontier = 1 + maximum (0 : map (fromIntegral . length) rows)
      ranks = case naturalAtOrdinal orderType of
        Just count -> naturalPositions count
        Nothing -> naturalPositions sourceFrontier
      exhausted = case naturalAtOrdinal orderType of
        Just _ -> refuted
        Nothing -> undecidable
  suppliedOrder <- argumentOrder supplied
  search reservations positional suppliedOrder
    (ordinalLTE orderType omega) Nothing ordered traversal ranks exhausted
  where
    coalizedView = interpretedCoalizedMapView family
    ordinalFamily = maybe family coalizedMapOrdinalValue coalizedView

    search _ _ _ _ _ _ _ [] exhausted = exhausted
    search reservations positional suppliedOrder monotonicFamily previousOrder
        ordered traversal
        (rank : remaining) exhausted =
      case foliageMapPositionAt traversal rank
          >>= ordinalOrderedValueAt ordered of
        Nothing -> undecidable
        Just (Left failure) -> Left failure
        Just (Right candidate) -> do
          candidateOrder <- argumentOrder candidate
          let monotonic = monotonicFamily && maybe True
                (candidateOrder `ordinalGT`) previousOrder
              conclusive = monotonic
                && candidateOrder `ordinalGTE` suppliedOrder
          case decisionEither
              (ArgumentativeMap.argumentReservations
                selectFederationMember supplied [candidate]) of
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
          monotonicFamily (Just candidateOrder) ordered traversal
          remaining exhausted

    naturalPositions = naturalsBelow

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
  -> Either InterpretingError (InterpretedValue, [MatchedNamedBinding])
overloadArgumentSchemaComplete schema supplied = do
  (prepared, bindings) <- overloadArgumentSchemaCompleteWithTrustedGenerics
    (\_ annotation _ _ -> Right annotation)
    []
    schema
    supplied
  pure (prepared, matchedNamedBindings bindings)

-- | Complete a call while accepting selected generic witnesses directly from
-- their declared indexing family. Projection uses this path after obtaining
-- a witness from the bound itself; explicit caller arguments continue through
-- ordinary slot specification.
overloadArgumentSchemaCompleteWithTrustedGenerics
  :: ( GenericArgumentBinder
       -> InterpretedValue
       -> [InterpretedValue]
       -> [(GenericArgumentBinder, InterpretedValue)]
       -> Either InterpretingError InterpretedValue)
  -> [(Int, InterpretedValue)]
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
      let evidence =
            [ (binderId, uniqueValues (map eraseIdentifier projectedMembers))
            | binderId <- evidenceBinders
            ]
          provisional = map trustedValue genericSlots
      completed <- completeGenericSlots trustedInfer
        evidence genericSlots provisional
      bindings <- completedBindings genericSlots completed
      let prepared = makeAtlasMapPreservingSingleton 2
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
    completedBindings slots completed = align slots completed
      where
        align [] [] = Right mempty
        align (slot : remainingSlots) (value : remainingCompleted) = do
          MatchedArgumentBindings generics named <- align remainingSlots remainingCompleted
          pure $ case slotGenericBinder slot of
            Just binder ->
              MatchedArgumentBindings
                ((genericArgumentBinderPosition binder, trustedBindingValue slot value) : generics)
                named
            Nothing -> case slotName slot of
              Just selected ->
                MatchedArgumentBindings generics
                  (MatchedNamedBinding (slotIndex slot) selected value : named)
              Nothing -> MatchedArgumentBindings generics named
        align _ _ = Left (OverloadError OverloadNoMatch)
    trustedBindingValue slot fallback =
      case slotGenericBinder slot of
        Just binder -> maybe fallback id
          (lookup (genericArgumentBinderPosition binder) trusted)
        Nothing -> fallback
    trustedValue slot =
      case slotGenericBinder slot of
        Just binder -> maybe (slotAnnotation slot) id
          (lookup (genericArgumentBinderPosition binder) trusted)
        Nothing -> slotAnnotation slot
    completeTrustedSlot replacements slot =
      case slotGenericBinder slot >>= \binder ->
          lookup (genericArgumentBinderPosition binder) trusted of
        Just value -> Right value
        Nothing -> completeSlot replacements slot
    trustedInfer binder annotation evidence prior =
      case lookup (genericArgumentBinderPosition binder) trusted of
        Just value -> Right value
        Nothing -> infer binder annotation evidence prior

-- A private generic prefix consumes no caller slots. When its only ordinary
-- suffix is a projected family such as @Args _T@, delegate the entire supplied
-- value to that family, then prepend the inferred witnesses to its selected
-- body page. Public/explicit prefix slots still use ordinary routing.
projectedGenericInferenceParts
  :: ArgumentSchema
  -> Maybe ([Slot], [Int], ArgumentSchema)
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
        GenericArgumentSlotSchema {} ->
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
  case interpretedForm value of
    ArgumentativeMapForm members _ -> Right members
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
       -> [(GenericArgumentBinder, InterpretedValue)]
       -> Either InterpretingError InterpretedValue)
  -> [(Int, [InterpretedValue])]
  -> [Slot]
  -> [InterpretedValue]
  -> Either InterpretingError [InterpretedValue]
completeGenericSlots infer evidence = go []
  where
    go _ [] [] = Right []
    go generics (slot : remainingSlots) (completed : remainingCompleted) =
      case slotGenericBinder slot of
        Just binder | genericArgumentBinderIsInferred binder -> do
          witness <- infer binder (slotAnnotation slot)
            (maybe [] id (lookup (genericArgumentBinderPosition binder) evidence))
            (reverse generics)
          remaining <- go ((binder, witness) : generics)
            remainingSlots remainingCompleted
          pure (witness : remaining)
        Just binder -> do
          remaining <- go ((binder, completed) : generics)
            remainingSlots remainingCompleted
          pure (completed : remaining)
        Nothing -> (completed :) <$> go generics remainingSlots remainingCompleted
    go _ _ _ = Left (OverloadError OverloadNoMatch)

genericEvidence
  :: [Slot]
  -> [InterpretedValue]
  -> Either InterpretingError [(Int, [InterpretedValue])]
genericEvidence = collect
  where
    collect [] [] = Right []
    collect (slot : remainingSlots) (value : remainingCompleted) = do
      evidence <- collect remainingSlots remainingCompleted
      pure (add (slot, value) evidence)
    collect _ _ = Left (OverloadError OverloadNoMatch)
    add (slot, value) evidence =
      foldr (insertEvidence (eraseIdentifier value)) evidence
        (slotEvidenceBinders slot)
    insertEvidence value binderId evidence =
      case lookup binderId evidence of
        Nothing -> (binderId, [value]) : evidence
        Just values
          | any (sameValue value) values -> evidence
          | otherwise ->
              (binderId, value : values)
                : filter ((/= binderId) . fst) evidence
    sameValue left right =
      valuesProveEqual left right

argumentSchemaHasInferredGenerics :: ArgumentSchema -> Bool
argumentSchemaHasInferredGenerics = any slotIsInferred . templateSlots

argumentSchemaInferredGenericPositions :: ArgumentSchema -> [Int]
argumentSchemaInferredGenericPositions schema =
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
  -> Either InterpretingError InterpretedValue
argumentSchemaValidationArgument schema prepared =
  case projectedGenericInferenceParts (normalizeArgumentSchema schema) of
    Just (genericSlots, _, ProjectedArgumentSchema _) -> do
      members <- canonicalArgumentMembers prepared
      let suffix = drop (length genericSlots) members
          representative = case suffix of
            first : _ -> eraseIdentifier first
            [] -> makeAtlasMap 0 []
          prefix =
            [ namedSlotValue slot representative
            | slot <- genericSlots
            ]
      pure (makeAtlasMapPreservingSingleton 2 (prefix <> suffix))
    _ -> Right prepared

optionalNamedParts
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, NonEmptyStringLang, InterpretedValue, Maybe InterpretedValue)
optionalNamedParts value = do
  alternatives <-
    case interpretedForm value of
      EitherForm eitherValue -> Just eitherValue
      _ -> Nothing
  parts@(_, _, annotation, _) <-
    namedParts (evaluatedEitherLeft alternatives)
  if valuesProveEqual annotation (evaluatedEitherRight alternatives)
    then Just parts
    else Nothing

namedParts
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, NonEmptyStringLang, InterpretedValue, Maybe InterpretedValue)
namedParts value =
  case interpretedForm value of
    DependentArgumentTypeForm identifier -> do
      names <- identifierFixedNames identifier
      pure (names, names, evaluatedIdentifierUnderlying identifier, Nothing)
    AssignmentForm specification -> specificationParts specification
    SpecificationForm specification -> specificationParts specification
    _ -> Nothing
  where
    specificationParts specification = do
      (_, targetNames, annotation, _) <-
        namedParts (evaluatedSpecificationTarget specification)
      (sourceNames, _, supplied, _) <-
        namedParts (evaluatedSpecificationSourceValue specification)
      case nonEmptyLangIsSubset sourceNames targetNames of
        DecisionProved () -> Just (sourceNames, targetNames, annotation, Just supplied)
        _ -> Nothing

completeSlot
  :: Replacements
  -> Slot
  -> Either InterpretingError InterpretedValue
completeSlot replacements slot =
  case lookup (slotIndex slot) replacements of
    Just (Just value) -> Right value
    Just Nothing -> fillSlot OverloadSkippedRequiredSlot
    Nothing -> fillSlot OverloadMissingRequiredSlot
  where
    fillSlot failure =
      case slotDefault slot of
        Just value -> Right value
        Nothing
          | interpretedTypeIsTotal (slotAnnotation slot) ->
              Right (slotAnnotation slot)
          | otherwise ->
              let empty = makeAtlasMap 0 []
              in case specifyValues empty (slotAnnotation slot) of
                Right _ -> Right empty
                Left _ -> Left (OverloadError failure)

buildTemplate
  :: Replacements
  -> ArgumentSchema
  -> Either InterpretingError InterpretedValue
buildTemplate replacements template =
  case template of
    ArgumentSlotSchema index name optional dependent annotation _ defaultValue ->
      buildSlot name optional dependent annotation
        (replacementAt index replacements <|> defaultValue)
    GenericArgumentSlotSchema index binder annotation ->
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
    EmptyArgumentSchema -> Right (makeAtlasMap 0 [])

replacementAt :: ParameterSlotIndex -> Replacements -> Maybe InterpretedValue
replacementAt index replacements =
  case lookup index replacements of
    Just (Just value) -> Just value
    _ -> Nothing

buildGenericSlot
  :: GenericArgumentBinder
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> Either InterpretingError InterpretedValue
buildGenericSlot binder annotation supplied = do
  present <- case supplied of
    Nothing -> Right (genericIdentifierType binder annotation)
    Just value -> do
      _ <- specifyValues value annotation
      Right (genericIdentifierType binder value)
  if genericArgumentBinderOptional binder
    then makeEitherValue present annotation
    else Right present

buildSlot
  :: Maybe BinderName
  -> Bool
  -> Bool
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> Either InterpretingError InterpretedValue
buildSlot Nothing _ _ annotation supplied =
  Right (maybe annotation id supplied)
buildSlot (Just name) optional dependent annotation supplied = do
  present <-
    case supplied of
      Nothing -> Right (binderNameTypeValue name annotation)
      Just value
        | binderNamePrivacy name == PrivateName && not dependent -> do
            _ <- specifyValues value annotation
            Right (binderNameTypeValue name value)
      Just value ->
        case assignIdentifierValues (binderNameLanguage name) annotation value of
          Right assigned -> Right assigned
          Left _ -> do
            -- Some non-total values (notably functions and AST adapters) are
            -- valid members without carrying a total Atlas witness through an
            -- identifier assignment. Preserve their name after validating the
            -- same annotation used during matching.
            _ <- specifyValues value annotation
            Right (binderNameTypeValue name value)
  if optional
    then makeEitherValue present annotation
    else Right present
