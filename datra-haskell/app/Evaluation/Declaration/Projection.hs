-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( DeclarationProjections (..)
  , declarationFamily
  , sourceDeclarationProjections
  , dependentDeclarationProjections
  ) where

import Data.Foldable qualified as Foldable
import Data.List (genericDrop)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression (IdentifierReference), SimpleIdentifierString (..))
import DatraLanguage.DependentDeclaration (dependentDeclarationIsCanonicalValue)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Evaluation (ResolutionStack)
import DatraTypes.Scope
  ( DeclarationGroup, declarationGroupEntries
  , DependentDeclarationImplementation (..), ScopedDependentDeclaration (scopedDeclarationBinding) )
import Evaluation.Declaration
import Evaluation.Expression.Template
  ( canonicalDeclarationDescriptorText
  , compileCaptureOrdinalFamily
  , templateCaptures
  )
import Evaluation.Scope
  ( scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation, scopedIdentifierBranches, sourceDeclarationFromBinding )
import Evaluation.Scope.Lookup (selectDeclarationMemberInGroup)

data DeclarationProjections = DeclarationProjections
  { declarationCollectionProjection :: Either InterpretingError NamedMapOrdinalProjection
  , declarationOrdinalProjection :: Either InterpretingError NamedMapOrdinalAvailability
  }

declarationFamily
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameSelector -> String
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
  -> (String -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> (String -> PreparedDependentDeclaration -> [InterpretedValue] -> Either InterpretingError NamedMember)
  -> DeclarationProjections
sourceDeclarationProjections canonical prepared describe evaluateMember = DeclarationProjections
  { declarationCollectionProjection = if canonical
      then ordinal >>= requireNamedOrdinalProjection
      else (`declarationDescriptorProjection` describe) <$> prepared
  , declarationOrdinalProjection = ordinal
  }
  where
    ordinal = appendOrdinalProjections . map (Right . branchProjection) =<< prepared
    branchProjection branch =
      case compileCaptureOrdinalFamily (templateCaptures (preparedDeclarationTemplate branch)) of
        Left failure -> NamedMapOrdinalUnavailable failure
        Right family -> NamedMapOrdinalAvailable
          (NamedMapOrdinalProjection (ordinalIndexedProductOrderType family)
            (memberAt branch family))
    memberAt branch family position =
      traverse (evaluateAt branch) (ordinalIndexedProductValuesAt family position)
    evaluateAt branch values = do
      name <- canonicalTemplateText (preparedDeclarationTemplate branch) values
      evaluateMember name branch values

declarationDescriptorProjection
  :: [PreparedDependentDeclaration]
  -> (String -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> NamedMapOrdinalProjection
declarationDescriptorProjection branches describe = NamedMapOrdinalProjection
  (finiteOrdinal (fromIntegral (length branches))) memberAt
  where
    memberAt position = case naturalAtOrdinal position of
      Just index | branch : _ <- genericDrop index branches -> do
        name <- canonicalDeclarationDescriptorText (preparedDeclarationTemplate branch)
        Just <$> describe name branch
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
  -> ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationProjections
dependentDeclarationProjections evaluate reduction resolving scoped admitted =
  case scopedDependentDeclarationImplementation scoped of
    EvaluatedDependentDeclarationImplementation implementation ->
      let descriptors = do
            canonicalName <- evaluatedCanonicalValueName scoped implementation
            prepared <- branches
            pure (declarationDescriptorProjection prepared (\name branch ->
              Right (selectedDeclarationMember canonicalName name branch implementation)))
      in DeclarationProjections descriptors (NamedMapOrdinalAvailable <$> descriptors)
    SourceDependentDeclarationImplementation implementation -> sourceProjections implementation
    BoundDeclarationSyntax _ implementation -> sourceProjections implementation
    DeclarationCaptureParameter -> DeclarationProjections unavailable unavailable
    BoundGenericWitness {} -> DeclarationProjections unavailable unavailable
  where
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    unavailable = Left AmbiguousStringTemplate
    branches = case (reduction, admitted) of
      (UnrestrictedReduction, Just evidence) -> declarationPreparedBranches evidence
      _ -> prepareDependentDeclarationBranches evaluate reduction familyCaptured resolving
        (scopedIdentifierBranches scoped)

    sourceProjections implementation = sourceDeclarationProjections
      (dependentDeclarationIsCanonicalValue declaration)
      (requireImplementedDeclaration declaration >> branches)
      describe evaluateMember
      where
        declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped) implementation
        describe name branch = do
          payload <- case preparedDeclarationCaptures branch of
            [] -> evaluateDependentDeclarationPayload evaluate reduction scoped resolving
              implementation [] [] [] [] (preparedDeclarationTemplate branch)
            _ -> makeDeclarationFamilyFunction evaluate scoped resolving implementation
              (IdentifierReference (SimpleIdentifierString name)) branch []
          pure (selectedDeclarationMember (canonicalValueDeclarationName declaration)
            name branch (InterpretedDependentDeclarationValue payload))
        evaluateMember name branch = evaluateDependentDeclarationMember evaluate
          reduction scoped resolving declaration
          (preparedDeclarationCaptures branch) (preparedDeclarationTemplate branch) name
