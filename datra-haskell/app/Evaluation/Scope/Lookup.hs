-- | Single Zipper-driven lexical visibility, import-precedence, @def@-shadowing,
-- @rule@-exclusion, and group-selection authority over 'Scope'.
module Evaluation.Scope.Lookup
  ( SelectedMember (..)
  , SelectMember (..)
  , scopeLookupNameVisible
  , scopeLookupCandidateKeys
  , resolveIdentifierAccess
  , selectLexicalDeclaration
  , selectForwardedDeclarationSyntax
  , selectUnprotectedDeclaration
  , recoverVisibleDeclarationInScope
  , scopeNearestExactDeclaration
  , selectDeclarationMemberInGroup
  ) where

import Control.Applicative ((<|>))
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.List (partition)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes, isJust, listToMaybe)
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.Cursor (Zipper (..), zipperPositions)
import DatraTypes
  ( DeclarationCanonicalEvidence
  , InterpretedValue
  , InterpretingError (..)
  , LazyMember (demandNamedMember)
  , NameOverlap (..)
  , NamedMember (..)
  , PreparedDependentDeclaration (..)
  , decideValueSubfederation
  , decisionProved
  , decisionRefuted
  , declarationCanonicalEvidence
  , declarationNameSelector
  , declarationPreparedBranches
  , langFiniteKeysOverlapping
  , namedNamespaceMatchingKeys
  , selectNamedNamespaceMember
  )
import DatraTypes.Scope
  ( DeclarationGroup
  , DeclarationRole (SyntaxRuleDeclaration, ValueDeclaration)
  , Scope
  , ScopedDependentDeclaration
  , declarationGroupIsAdmitted
  , declarationGroupMembers
  , scopedDeclarationEvidence
  )
import Evaluation.Scope.Internal
  ( DeclarationLayerImportPolicy (StrictImport)
  , DependentDeclarationBinding (BoundSyntaxBinding)
  , DependentDeclarationLayer (ImportedLayer)
  , DependentDeclarationLayerContent (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , declarationGroupHasProtected
  , declarationGroupNameCandidates
  , layerContent
  , layerDeclarationGroup
  )
import Evaluation.Scope.Refinement (refineValueInScope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( declarationBranchSkeletonLang
  , declarationIsCanonicalValue
  , declarationRole
  , declarationStaticNameLang
  , layerExposesName
  , scopeHasForwardedSyntax
  , scopeExactDeclarationCandidatesFor
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationHead
  , scopedIdentifierBranches
  )

-- | Lazy demands produced by selecting a declaration member for a name:
-- 'selectedMemberValue' demands the member's value, while
-- 'selectedMemberContract' is 'Just' a lazy @def@ shadowing-contract thunk
-- (annotation when annotated, value when unannotated) or 'Nothing' when
-- unprotected.
data SelectedMember = SelectedMember
  { selectedMemberValue :: !LazyMember
  , selectedMemberContract :: !(Maybe LazyMember)
  }

-- | Opaque member-selection capability supplied by 'Evaluation.Declaration.Invoke'.
-- 'selectProtectionContract' skips unprotected declarations in O(1) without
-- exposing raw boolean predicates to lookup consumers.
data SelectMember = SelectMember
  { selectMemberValue
      :: ScopedDependentDeclaration
      -> Strings.NonEmptyDatraString
      -> Either InterpretingError (Maybe SelectedMember)
  , selectProtectionContract
      :: ScopedDependentDeclaration
      -> Strings.NonEmptyDatraString
      -> Either InterpretingError (Maybe LazyMember)
  }

data LexicalMember = LexicalMember
  { lexicalDeclaration :: Maybe ScopedDependentDeclaration
  , lexicalSelected :: SelectedMember
  , lexicalProtectedContracts :: [LazyMember]
  }

isStrictLayer :: DependentDeclarationLayer -> Bool
isStrictLayer (ImportedLayer StrictImport _) = True
isStrictLayer _ = False

isValueDeclaration :: ScopedDependentDeclaration -> Bool
isValueDeclaration scoped = case declarationRole scoped of
  ValueDeclaration -> True
  SyntaxRuleDeclaration -> False

-- | Whether @name@ is visible to dynamic @~@ lookup in @scope@. Resolves the
-- innermost lexical owner first so an inner @rule@ shadows outer bindings
-- instead of leaking them, while excluding @rule@ owners from @~@ results.
scopeLookupNameVisible
  :: SelectMember -> Scope -> Strings.NonEmptyDatraString -> Either InterpretingError Bool
scopeLookupNameVisible select scope name =
  maybe False (maybe True isValueDeclaration . lexicalDeclaration)
    <$> selectLexicalMember select scope name

resolveIdentifierAccess
  :: SelectMember -> Scope -> Strings.NonEmptyDatraString -> Either InterpretingError InterpretedValue
resolveIdentifierAccess select scope name = do
  selection <- selectLexicalMember select scope name
  case selection of
    Nothing -> Left (UnknownIdentifier (Strings.nonEmptyStringToText name))
    Just member -> do
      rawSelected <- namedMemberValue <$> demandNamedMember (selectedMemberValue (lexicalSelected member))
      selected <- refineValueInScope scope rawSelected
      case lexicalProtectedContracts member of
        [] -> pure selected
        outerContracts -> do
          originals <- traverse (fmap namedMemberValue . demandNamedMember) outerContracts
          mapM_ (validateAgainst selected) originals
          case selectedMemberContract (lexicalSelected member) of
            Nothing -> pure ()
            Just ownContract -> do
              ownVal <- namedMemberValue <$> demandNamedMember ownContract
              mapM_ (validateAgainst ownVal) originals
          pure selected
  where
    validateAgainst candidate original
      | decisionProved (decideValueSubfederation candidate original) = Right ()
      | otherwise = Left (InconsistentShadowing (Strings.nonEmptyStringToText name))

-- | Select the declaration that owns a free reference without demanding its value.
selectLexicalDeclaration
  :: SelectMember -> Scope -> SimpleIdentifierString
  -> Either InterpretingError (Maybe ScopedDependentDeclaration)
selectLexicalDeclaration select scope (SimpleIdentifierString name) =
  (>>= lexicalDeclaration) <$> selectLexicalMember select scope name

-- | Only an installed structural capture can be forwarded. Once a visible
-- candidate exists, ordinary lexical selection determines whether it owns the name.
selectForwardedDeclarationSyntax
  :: SelectMember -> Scope -> Expression
  -> Either InterpretingError (Maybe (Scope, Expression))
selectForwardedDeclarationSyntax select scope = forward
  where
    forward (IdentifierReference ident@(SimpleIdentifierString name))
      | scopeHasForwardedSyntax name scope = do
          selected <- selectLexicalDeclaration select scope ident
          pure (selected >>= forwardedImplementation)
    forward _ = Right Nothing

    forwardedImplementation candidate = case scopedDeclarationBinding candidate of
      BoundSyntaxBinding _ _ scopeAtCapture expression -> Just (scopeAtCapture, expression)
      _ -> Nothing

-- | Select the lexical owner when access needs no outer @def@ protection checks.
selectUnprotectedDeclaration
  :: SelectMember -> Scope -> SimpleIdentifierString -> Maybe ScopedDependentDeclaration
selectUnprotectedDeclaration select scope (SimpleIdentifierString name) =
  case selectLexicalMember select scope name of
    Right (Just member) | null (lexicalProtectedContracts member) ->
      lexicalDeclaration member
    _ -> Nothing

-- | Nearest visible exact-literal declaration for non-forcing structural checks
-- (e.g. capture-parameter shadowing and recursive prefix recognition), honoring
-- 'layerExposesName' without allowing unrelated wildcard patterns to shadow
-- exact names.
scopeNearestExactDeclaration
  :: Strings.NonEmptyDatraString -> Scope -> Maybe ScopedDependentDeclaration
scopeNearestExactDeclaration name = listToMaybe . scopeExactDeclarationCandidatesFor name

-- | Recover a canonical declaration name in @scope@ using the exact same
-- layer-visibility and @StrictImport@ conflict model as identifier resolution.
recoverVisibleDeclarationInScope
  :: Scope
  -> (DeclarationCanonicalEvidence -> Maybe String)
  -> Maybe String
recoverVisibleDeclarationInScope scope recoverFromCanonical =
  foldr ((<|>) . recoverInLayer) Nothing (zipperPositions (scopeDependentDeclarationLayers scope))
  where
    recoverInLayer (Zipper innerLayersRev layer outerLayers) =
      case layerDeclarationGroup layer of
        Nothing -> Nothing
        Just group ->
          let conflictingLayers =
                innerLayersRev
                  <> [peer | isStrictLayer layer, peer <- outerLayers, isStrictLayer peer]
              (literalEntries, parameterizedEntries) = partition scopedDeclarationHasNoCaptures
                [ scoped
                | scoped <- declarationGroupMembers group
                , declarationIsCanonicalValue scoped
                ]
              tryEntry scoped = do
                canonical <- either (const Nothing) Just
                  =<< declarationCanonicalEvidence
                  =<< scopedDeclarationEvidence scoped
                rawName <- recoverFromCanonical canonical
                name <- Strings.nonEmptyFromText rawName
                if not (layerExposesName layer name) || any (layerBindsName name) conflictingLayers
                  then Nothing
                  else Just rawName
          in foldr ((<|>) . tryEntry) Nothing (literalEntries <> parameterizedEntries)

layerBindsName :: Strings.NonEmptyDatraString -> DependentDeclarationLayer -> Bool
layerBindsName name layer
  | not (layerExposesName layer name) = False
  | otherwise = case layerContent layer of
      DeclarationGroupLayer group ->
        any entryBinds (declarationGroupNameCandidates name group)
      ValueNamespaceLayer ns -> either (const False) isJust (selectNamedNamespaceMember ns name)
  where
    textName = Strings.nonEmptyStringToText name
    entryBinds scoped
      | Just evidence <- scopedDeclarationEvidence scoped
      , Right Nothing <- declarationNameSelector evidence textName = False
      | otherwise = True

-- | Discover all visible, non-@rule@ candidate keys in @scope@ overlapping
-- strictly non-empty @queryLang@ for @~@ lookup.
scopeLookupCandidateKeys
  :: Strings.NonEmptyStringLang
  -> Scope
  -> Either InterpretingError [Strings.NonEmptyDatraString]
scopeLookupCandidateKeys queryLang scope =
  concat <$> traverse layerLookupKeys (scopeDependentDeclarationLayers scope)
  where
    layerLookupKeys layer =
      filter (layerExposesName layer) <$>
        case layerContent layer of
          DeclarationGroupLayer group ->
            concat <$> traverse entryLookupKeys (declarationGroupMembers group)
          ValueNamespaceLayer ns ->
            namedNamespaceMatchingKeys queryLang ns

    entryLookupKeys scoped
      | not (isValueDeclaration scoped) = Right []
      | Just domain <- declarationStaticNameLang scoped =
          langFiniteKeysOverlapping (Strings.nonEmptyLangToLang domain) queryLang
      | Just evidence <- scopedDeclarationEvidence scoped =
          concat <$> traverse branchKeys
            (zip (scopedIdentifierBranches scoped) (declarationPreparedBranches evidence))
      | otherwise =
          concat <$> traverse
            (\b -> langFiniteKeysOverlapping (declarationBranchSkeletonLang (NonEmpty.toList b)) queryLang)
            (scopedIdentifierBranches scoped)

    branchKeys (writtenBranch, preparedEither)
      | decisionRefuted
          (Strings.langOverlapWitness
            (declarationBranchSkeletonLang (NonEmpty.toList writtenBranch))
            (Strings.nonEmptyLangToLang queryLang)) = Right []
      | otherwise = do
          prepared <- preparedEither
          case prepared of
            LiteralDeclarationBranch lit -> Right [lit]
            ParameterizedDeclarationBranch _ branchTemplate -> do
              federation <- Strings.prepareTemplateIdentifierImage branchTemplate
              langFiniteKeysOverlapping
                (Strings.nonEmptyLangToLang (Strings.nonEmptyFederationLang federation))
                queryLang

selectLexicalMember
  :: SelectMember -> Scope -> Strings.NonEmptyDatraString
  -> Either InterpretingError (Maybe LexicalMember)
selectLexicalMember select scope name = runMaybeT $ do
  (Zipper _ layer outer, (declaration, selected)) <-
    selectFirstLayer (selectMember name select) (zipperPositions (scopeDependentDeclarationLayers scope))
  let outerCandidates =
        [ guarded
        | outerLayer <- outer
        , layerExposesName outerLayer name
        , Just group <- [layerDeclarationGroup outerLayer]
        , declarationGroupHasProtected group
        , guarded <- declarationGroupNameCandidates name group
        ]
  protectedContracts <- lift $ catMaybes <$>
    traverse (\decl -> selectProtectionContract select decl name) outerCandidates
  if isStrictLayer layer
    then do
      peer <- lift $ runMaybeT $
        selectFirstLayer (selectMember name select)
          (zipperPositions (filter isStrictLayer outer))
      case peer of
        Nothing -> pure ()
        Just _ -> lift (Left (AmbiguousStrictImport (Strings.nonEmptyStringToText name)))
    else pure ()
  pure (LexicalMember declaration selected protectedContracts)

selectMember
  :: Strings.NonEmptyDatraString -> SelectMember -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe (Maybe ScopedDependentDeclaration, SelectedMember))
selectMember name select layer
  | not (layerExposesName layer name) = Right Nothing
  | otherwise = case layerContent layer of
      DeclarationGroupLayer group ->
        fmap (\(decl, selected) -> (Just decl, selected))
          <$> selectDeclarationMemberInGroup
                (\declaration -> selectMemberValue select declaration name)
                name
                group
      ValueNamespaceLayer ns ->
        fmap (\demand -> (Nothing, SelectedMember demand Nothing))
          <$> selectNamedNamespaceMember ns name

selectFirstLayer
  :: (DependentDeclarationLayer -> Either InterpretingError (Maybe member))
  -> [Zipper DependentDeclarationLayer]
  -> MaybeT (Either InterpretingError) (Zipper DependentDeclarationLayer, member)
selectFirstLayer select = go
  where
    go [] = MaybeT (Right Nothing)
    go (zipper : rest) = do
      found <- lift (select (zipperFocus zipper))
      case found of
        Nothing -> go rest
        Just member -> pure (zipper, member)

-- | Resolve one declaration within a group from its name evidence. The
-- selected result carries a deferred payload.
selectDeclarationMemberInGroup
  :: (ScopedDependentDeclaration -> Either InterpretingError (Maybe result))
  -> Strings.NonEmptyDatraString
  -> DeclarationGroup
  -> Either InterpretingError (Maybe (ScopedDependentDeclaration, result))
selectDeclarationMemberInGroup prepare name group =
  select Nothing (declarationGroupNameCandidates name group)
  where
    admitted = declarationGroupIsAdmitted group
    select selected [] = Right selected
    select selected (declaration : remaining)
      | Just (first, _) <- selected
      , admitted
      , isValueDeclaration first
      , isValueDeclaration declaration =
          select selected remaining
      | otherwise = do
          member <- prepare declaration
          case (selected, member) of
            (_, Nothing) -> select selected remaining
            (Nothing, Just found) -> select (Just (declaration, found)) remaining
            (Just (first, _), Just _) ->
              Left (OverlappingNames (NameOverlap (Just (Strings.nonEmptyStringToText name))
                ((,) <$> scopedDependentDeclarationHead first <*> scopedDependentDeclarationHead declaration)))
