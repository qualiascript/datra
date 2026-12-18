-- | Single Zipper-driven lexical visibility, import-precedence, @def@-shadowing,
-- @rule@-exclusion, and group-selection authority over 'Scope'.
module Evaluation.Scope.Lookup
  ( SelectMember
  , scopeLookupNameVisible
  , scopeLookupCandidateKeys
  , resolveIdentifierAccess
  , selectLexicalDeclaration
  , selectForwardedDeclarationSyntax
  , selectUnprotectedDeclaration
  , recoverVisibleDeclarationInScope
  , scopeNearestVisibleDeclaration
  , selectDeclarationMemberInGroup
  ) where

import Control.Applicative ((<|>))
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.List (partition)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation
  )
import DatraLanguage.Cursor (Zipper (..), zipperPositions)
import DatraTypes
  ( DeclarationNameEvidence (..)
  , Decision (DecisionProved, DecisionRefuted)
  , InterpretedValue
  , InterpretingError (..)
  , LazyMember (demandNamedMember)
  , NameOverlap (..)
  , NamedMember (..)
  , PreparedDependentDeclaration (..)
  , decideValueEquality
  , namedNamespaceMatchingKeys
  , selectNamedNamespaceMember
  )
import DatraTypes.Scope
  ( DeclarationGroup
  , DeclarationLayerImportPolicy (StrictImport)
  , DependentDeclarationBinding (dependentDeclarationBindingHead)
  , DependentDeclarationImplementation
      ( BoundDeclarationSyntax
      , BoundEvaluatedValue
      , ContextualBinding
      )
  , DependentDeclarationLayer (ImportedLayer)
  , DependentDeclarationLayerContent (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , declarationGroupEntries
  , layerContent
  , layerDeclarationGroup
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( contextualBindingName
  , declarationAcceptsName
  , declarationBranchSkeletonLang
  , declarationIsCanonicalValue
  , declarationIsShadowProtected
  , declarationParticipatesInPairwiseAdmission
  , declarationVisibleToDynamicLookup
  , layerExposesName
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationImplementation
  , scopedIdentifierBranches
  , scopeHasForwardedSyntax
  )

type SelectMember = ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> String
  -> Either InterpretingError (Maybe LazyMember)

type DeclarationCandidate = (ScopedDependentDeclaration, Maybe DeclarationNameEvidence)

data LexicalMember = LexicalMember
  { lexicalDeclaration :: Maybe ScopedDependentDeclaration
  , lexicalDemand :: LazyMember
  , lexicalProtectedDeclarations :: [DeclarationCandidate]
  }

isStrictLayer :: DependentDeclarationLayer -> Bool
isStrictLayer (ImportedLayer StrictImport _) = True
isStrictLayer _ = False

-- | Whether @name@ is visible to dynamic @~@ lookup in @scope@. Resolves the
-- innermost lexical owner first so an inner @rule@ shadows outer bindings
-- instead of leaking them, while excluding @rule@ owners from @~@ results.
scopeLookupNameVisible
  :: SelectMember -> Scope -> String -> Either InterpretingError Bool
scopeLookupNameVisible select scope name =
  maybe False (maybe True declarationVisibleToDynamicLookup . lexicalDeclaration)
    <$> selectLexicalMember select scope name

resolveIdentifierAccess
  :: SelectMember -> Scope -> String -> Either InterpretingError InterpretedValue
resolveIdentifierAccess select scope name = do
  selection <- selectLexicalMember select scope name
  case selection of
    Nothing -> Left (UnknownIdentifier name)
    Just member -> do
      selected <- namedMemberValue <$> demandNamedMember (lexicalDemand member)
      mapM_ (validateProtected selected)
        (lexicalProtectedDeclarations member)
      pure selected
  where
    validateProtected selected (declaration, admitted) = do
      protected <- select declaration admitted name >>= traverse demandNamedMember
      case protected of
        Nothing -> Right ()
        Just original
          | DecisionProved () <- decideValueEquality (namedMemberValue original) selected ->
              Right ()
          | otherwise -> Left (InconsistentShadowing name)

-- | Select the declaration that owns a free reference without demanding its value.
selectLexicalDeclaration
  :: SelectMember -> Scope -> String
  -> Either InterpretingError (Maybe ScopedDependentDeclaration)
selectLexicalDeclaration select scope name =
  (>>= lexicalDeclaration) <$> selectLexicalMember select scope name

-- | Only an installed structural capture can be forwarded. Once a visible
-- candidate exists, ordinary lexical selection determines whether it owns the name.
selectForwardedDeclarationSyntax
  :: SelectMember -> Scope -> Expression
  -> Either InterpretingError (Maybe (Scope, Expression))
selectForwardedDeclarationSyntax select scope = forward
  where
    forward (SyntaxBoundary inner) = forward inner
    forward (IdentifierReference (SimpleIdentifierString name))
      | scopeHasForwardedSyntax name scope = do
          selected <- selectLexicalDeclaration select scope name
          pure (selected >>= forwardedImplementation)
    forward _ = Right Nothing

    forwardedImplementation candidate = case scopedDependentDeclarationImplementation candidate of
      BoundDeclarationSyntax _ scopeAtCapture expression -> Just (scopeAtCapture, expression)
      _ -> Nothing

-- | Select the lexical owner when access needs no outer @def@ protection checks.
selectUnprotectedDeclaration
  :: SelectMember -> Scope -> String -> Maybe ScopedDependentDeclaration
selectUnprotectedDeclaration select scope name =
  case selectLexicalMember select scope name of
    Right (Just member) | null (lexicalProtectedDeclarations member) ->
      lexicalDeclaration member
    _ -> Nothing

-- | Nearest visible declaration candidate for structural checks (e.g. rewrite
-- capture-parameter shadowing), honoring 'layerExposesName'.
scopeNearestVisibleDeclaration :: String -> Scope -> Maybe ScopedDependentDeclaration
scopeNearestVisibleDeclaration name scope =
  case [ decl
       | layer <- scopeDependentDeclarationLayers scope
       , layerExposesName layer name
       , Just group <- [layerDeclarationGroup layer]
       , (decl, _) <- nameCandidates name group
       ] of
    found : _ -> Just found
    [] -> Nothing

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
              (literalEntries, parameterizedEntries) = partition (scopedDeclarationHasNoCaptures . fst)
                [ entry
                | entry@(scoped, _) <- declarationGroupEntries group
                , declarationIsCanonicalValue scoped
                ]
              tryEntry (_, admitted) = do
                canonical <- either (const Nothing) Just =<< declarationCanonicalEvidence =<< admitted
                name <- recoverFromCanonical canonical
                if not (layerExposesName layer name) || any (layerBindsName name) conflictingLayers
                  then Nothing
                  else Just name
          in foldr ((<|>) . tryEntry) Nothing (literalEntries <> parameterizedEntries)

layerBindsName :: String -> DependentDeclarationLayer -> Bool
layerBindsName name layer
  | not (layerExposesName layer name) = False
  | otherwise = case layerContent layer of
      DeclarationGroupLayer group -> any entryBinds (declarationGroupEntries group)
      ValueNamespaceLayer ns -> either (const False) isJust (selectNamedNamespaceMember ns name)
  where
    entryBinds (scoped, admitted)
      | not (declarationAcceptsName name scoped) = False
      | Just evidence <- admitted, Right Nothing <- declarationNameSelector evidence name = False
      | otherwise = True

-- | Discover all visible, non-@rule@ candidate keys in @scope@ overlapping
-- @queryLang@ for @~@ lookup.
scopeLookupCandidateKeys
  :: Strings.StringLang
  -> Scope
  -> Either InterpretingError [Strings.NonEmptyDatraString]
scopeLookupCandidateKeys queryLang scope =
  concat <$> traverse layerLookupKeys (scopeDependentDeclarationLayers scope)
  where
    layerLookupKeys layer =
      filter (layerExposesName layer . Strings.nonEmptyStringToText) <$>
        case layerContent layer of
          DeclarationGroupLayer group ->
            concat <$> traverse entryLookupKeys (declarationGroupEntries group)
          ValueNamespaceLayer ns ->
            namedNamespaceMatchingKeys queryLang ns

    entryLookupKeys (scoped, mEvidence)
      | not (declarationVisibleToDynamicLookup scoped) = Right []
      | Just names <- boundNames = finiteKeysOverlapping queryLang names
      | Just evidence <- mEvidence =
          concat <$> traverse branchKeys
            (zip (scopedIdentifierBranches scoped) (declarationPreparedBranches evidence))
      | otherwise =
          concat <$> traverse (uncheckedBranchKeys . NonEmpty.toList)
            (scopedIdentifierBranches scoped)
      where
        boundNames = case scopedDependentDeclarationImplementation scoped of
          BoundEvaluatedValue names _ -> Just names
          BoundDeclarationSyntax names _ _ -> Just names
          ContextualBinding role mDepth _ ->
            Strings.nonEmptyLangLiteral <$> Strings.nonEmptyFromText (contextualBindingName role mDepth)
          _ -> Nothing

    uncheckedBranchKeys :: [StringTemplateInterpolation Expression] -> Either InterpretingError [Strings.NonEmptyDatraString]
    uncheckedBranchKeys parts =
      let skel = declarationBranchSkeletonLang parts
      in case Strings.langOverlapWitness skel queryLang of
        DecisionRefuted -> Right []
        _ -> case Strings.langSingleLiteral skel of
          Just (Just lit) -> Right [lit]
          _ -> Left AmbiguousStringTemplate

    branchKeys (writtenBranch, preparedEither) =
      case Strings.langOverlapWitness (declarationBranchSkeletonLang (NonEmpty.toList writtenBranch)) queryLang of
        DecisionRefuted -> Right []
        _ -> do
          prepared <- preparedEither
          case prepared of
            LiteralDeclarationBranch lit -> Right [lit]
            ParameterizedDeclarationBranch _ branchTemplate -> do
              federation <- Strings.prepareTemplateIdentifierImage branchTemplate
              finiteKeysOverlapping queryLang (Strings.nonEmptyFederationLang federation)

finiteKeysOverlapping
  :: Strings.StringLang
  -> Strings.NonEmptyStringLang
  -> Either InterpretingError [Strings.NonEmptyDatraString]
finiteKeysOverlapping queryLang names =
  case Strings.langOverlapWitness (Strings.nonEmptyLangToLang names) queryLang of
    DecisionRefuted -> Right []
    _ -> maybe (Left AmbiguousStringTemplate) Right (Strings.nonEmptyLangFiniteKeys names)

selectLexicalMember
  :: SelectMember -> Scope -> String
  -> Either InterpretingError (Maybe LexicalMember)
selectLexicalMember select scope name = runMaybeT $ do
  (Zipper _ layer outer, (declaration, demand)) <-
    selectFirstLayer (selectMember name select) (zipperPositions (scopeDependentDeclarationLayers scope))
  let protected =
        [ guarded
        | outerLayer <- outer
        , layerExposesName outerLayer name
        , Just group <- [layerDeclarationGroup outerLayer]
        , guarded <- nameCandidates name group
        , declarationIsShadowProtected (fst guarded)
        ]
  if isStrictLayer layer
    then do
      peer <- lift $ runMaybeT $
        selectFirstLayer (selectMember name select)
          (zipperPositions (filter isStrictLayer outer))
      case peer of
        Nothing -> pure ()
        Just _ -> lift (Left (AmbiguousStrictImport name))
    else pure ()
  pure (LexicalMember declaration demand protected)

selectMember
  :: String -> SelectMember -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe (Maybe ScopedDependentDeclaration, LazyMember))
selectMember name select layer
  | not (layerExposesName layer name) = Right Nothing
  | otherwise = case layerContent layer of
      DeclarationGroupLayer group ->
        fmap (\(decl, demand) -> (Just decl, demand))
          <$> selectDeclarationMemberInGroup
                (\declaration admitted -> select declaration admitted name)
                name
                group
      ValueNamespaceLayer ns ->
        fmap (Nothing,) <$> selectNamedNamespaceMember ns name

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
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> Either InterpretingError (Maybe result))
  -> String
  -> DeclarationGroup
  -> Either InterpretingError (Maybe (ScopedDependentDeclaration, result))
selectDeclarationMemberInGroup prepare name group =
  select Nothing (nameCandidates name group)
  where
    select selected [] = Right selected
    select selected ((declaration, admitted) : remaining)
      | Just (first, _) <- selected
      , Just _ <- admitted
      , declarationParticipatesInPairwiseAdmission first
      , declarationParticipatesInPairwiseAdmission declaration =
          select selected remaining
      | otherwise = do
          member <- prepare declaration admitted
          case (selected, member) of
            (_, Nothing) -> select selected remaining
            (Nothing, Just found) -> select (Just (declaration, found)) remaining
            (Just (first, _), Just _) -> Left (OverlappingNames (NameOverlap (Just name)
              (Just (writtenHead first, writtenHead declaration))))
    writtenHead scoped = case dependentDeclarationBindingHead (scopedDeclarationBinding scoped) of
      IdentifierExpressionBody expression -> expression

nameCandidates :: String -> DeclarationGroup -> [DeclarationCandidate]
nameCandidates name =
  filter (declarationAcceptsName name . fst) . declarationGroupEntries
