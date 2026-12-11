-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( DeclarationProjections (..)
  , declarationFamily
  , dependentDeclarationProjections
  ) where

import Data.Foldable qualified as Foldable
import Data.List (genericDrop)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression (IdentifierReference), SimpleIdentifierString (..))
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Evaluation (ResolutionStack)
import DatraTypes.Scope
  ( DeclarationGroup, declarationGroupEntries
  , DependentDeclarationImplementation (..), ScopedDependentDeclaration (scopedDeclarationBinding) )
import Evaluation.Declaration
import Evaluation.Expression.Template
  ( canonicalDeclarationDescriptorText
  , requireTemplateOrdinalFamily
  )
import Evaluation.Scope
  ( scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationIsCanonicalValue
  , scopedIdentifierBranches
  , sourceDeclarationFromBinding
  )
import Evaluation.Scope.Lookup (selectDeclarationMemberInGroup)
import Numeric.Natural (Natural)

data DeclarationProjections = DeclarationProjections
  { declarationCollectionProjection :: Either InterpretingError NamedMapOrdinalProjection
  , declarationOrdinalProjection :: Either InterpretingError NamedMapOrdinalAvailability
  }

declarationFamily
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> String
       -> Either InterpretingError (Maybe (Either InterpretingError NamedMember)))
  -> (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> DeclarationProjections)
  -> DeclarationGroup
  -> DependentDeclarationFamily
declarationFamily select project group = DependentDeclarationFamily group
  (view <$ NonEmpty.nonEmpty entries)
  where
    entries = declarationGroupEntries group
    projections = map (uncurry project) entries
    view = NamedMapView NamedMapProjection
      { namedProjectionCollection =
          appendProjections <$> traverse declarationCollectionProjection projections
      , namedProjectionOrdinalAvailability =
          appendOrdinalProjections (map declarationOrdinalProjection projections)
      , namedProjectionSelectMember = fmap (fmap snd) . selectMember
      }
    selectMember name = selectDeclarationMemberInGroup (\declaration admitted ->
      select declaration admitted name) name group

-- | Build a finite descriptor collection and an independent ordinal view.
-- Their shared branch preparation is demanded only by the view in use.
sourceDeclarationProjections
  :: Bool
  -> Either InterpretingError [PreparedDependentDeclaration]
  -> (Natural -> String -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> (Natural -> String -> PreparedDependentDeclaration -> [InterpretedValue] -> Either InterpretingError NamedMember)
  -> DeclarationProjections
sourceDeclarationProjections canonical prepared describe evaluateMember = DeclarationProjections
  { declarationCollectionProjection = if canonical
      then ordinal >>= requireNamedOrdinalProjection
      else (`declarationDescriptorProjection` describe) <$> prepared
  , declarationOrdinalProjection = ordinal
  }
  where
    ordinal = appendOrdinalProjections
      . zipWith (\branchOrdinal branch -> Right (branchProjection branchOrdinal branch)) [0 ..]
      =<< prepared
    branchProjection branchOrdinal branch =
      case requireTemplateOrdinalFamily (preparedDeclarationTemplate branch) of
        Left failure -> NamedMapOrdinalUnavailable failure
        Right family -> NamedMapOrdinalAvailable
          (NamedMapOrdinalProjection (ordinalIndexedProductOrderType family)
            (memberAt branchOrdinal branch family))
    memberAt branchOrdinal branch family position =
      ordinalIndexedProductValuesAt family position >>= traverse (evaluateAt branchOrdinal branch)
    evaluateAt branchOrdinal branch values = do
      name <- canonicalTemplateText (preparedDeclarationTemplate branch) values
      evaluateMember branchOrdinal name branch values

declarationDescriptorProjection
  :: [PreparedDependentDeclaration]
  -> (Natural -> String -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> NamedMapOrdinalProjection
declarationDescriptorProjection branches describe = NamedMapOrdinalProjection
  (finiteOrdinal (fromIntegral (length branches))) memberAt
  where
    memberAt position = case naturalAtOrdinal position of
      Just index | branch : _ <- genericDrop index branches -> do
        name <- canonicalDeclarationDescriptorText (preparedDeclarationTemplate branch)
        Just <$> describe index name branch
      _ -> Right Nothing

appendProjections :: [NamedMapOrdinalProjection] -> NamedMapOrdinalProjection
appendProjections projections = case projections of
  [] -> emptyProjection
  first : rest -> Foldable.foldl' appendNamedMapOrdinals first rest

appendOrdinalProjections
  :: [Either InterpretingError NamedMapOrdinalAvailability]
  -> Either InterpretingError NamedMapOrdinalAvailability
appendOrdinalProjections = foldr appendNamedMapOrdinalAvailability
  (Right (NamedMapOrdinalAvailable emptyProjection))

emptyProjection :: NamedMapOrdinalProjection
emptyProjection = NamedMapOrdinalProjection (finiteOrdinal 0) (const (Right Nothing))

dependentDeclarationProjections
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationProjections
dependentDeclarationProjections evaluate resolving scoped admitted =
  case scopedDependentDeclarationImplementation scoped of
    EvaluatedDependentDeclarationImplementation implementation ->
      evaluatedProjections implementation
    BoundEvaluatedValue value ->
      evaluatedProjections (InterpretedDependentDeclarationValue value)
    SourceDependentDeclarationImplementation implementation -> sourceProjections implementation
    BoundDeclarationSyntax _ implementation -> sourceProjections implementation
    DeclarationCaptureParameter -> DeclarationProjections unavailable unavailable
    BoundGenericWitness {} -> DeclarationProjections unavailable unavailable
  where
    evaluatedProjections implementation =
      let descriptors = do
            prepared <- branches
            pure (declarationDescriptorProjection prepared (\branchOrdinal name branch ->
              evaluatedDescriptorMember branchOrdinal name branch implementation))
      in DeclarationProjections descriptors (NamedMapOrdinalAvailable <$> descriptors)
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    unavailable = Left AmbiguousStringTemplate
    branches = case admitted of
      Just evidence -> declarationPreparedBranches evidence
      Nothing -> prepareDependentDeclarationBranches evaluate familyCaptured resolving
        (scopedIdentifierBranches scoped)

    evaluatedDescriptorMember branchOrdinal name branch implementation =
      case (preparedDeclarationCaptures branch, implementation) of
        ([], InterpretedDependentDeclarationValue payload) ->
          NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted
            (DeclarationSourceWitness branchOrdinal branch []) payload
        _ -> pure (selectedDeclarationMember name branch implementation)

    sourceProjections implementation = sourceDeclarationProjections
      (scopedDependentDeclarationIsCanonicalValue scoped)
      branches
      describe evaluateMember
      where
        declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped) implementation
        describe branchOrdinal name branch = do
          payload <- case preparedDeclarationCaptures branch of
            [] -> do
              raw <- evaluateDependentDeclarationPayload evaluate scoped resolving
                implementation [] [] [] [] (preparedDeclarationTemplate branch)
              attachCanonicalWitness evaluate resolving scoped admitted
                (DeclarationSourceWitness branchOrdinal branch []) raw
            _ -> makeDeclarationFamilyFunction evaluate resolving scoped admitted branchOrdinal
              implementation (IdentifierReference (SimpleIdentifierString name)) branch []
          pure (NamedMember name payload)
        evaluateMember branchOrdinal name branch values =
          evaluateDependentDeclarationMember evaluate
            scoped resolving admitted declaration
            (DeclarationSourceWitness branchOrdinal branch values) name
