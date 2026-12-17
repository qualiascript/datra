-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( DeclarationProjections (..)
  , declarationFamily
  , dependentDeclarationProjections
  ) where

import Data.Foldable qualified as Foldable
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression, StringTemplateInterpolation, stringTemplateExpression)
import DatraLanguage.SlotIndex (indexedSlots, listSlotAt, slotOffset)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Evaluation (ResolutionStack)
import DatraTypes.Scope
  ( DeclarationGroup, Scope, declarationGroupEntries
  , DependentDeclarationImplementation (..), ScopedDependentDeclaration (scopedDeclarationBinding) )
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration
import Evaluation.Expression.Template (requireTemplateOrdinalFamily)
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
  :: Scope
  -> Bool
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> [Either InterpretingError PreparedDependentDeclaration]
  -> (Natural -> String -> Expression -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> (Natural -> String -> PreparedDependentDeclaration -> [InterpretedValue] -> Either InterpretingError NamedMember)
  -> DeclarationProjections
sourceDeclarationProjections familyScope canonical writtenBranches prepared describe evaluateMember = DeclarationProjections
  { declarationCollectionProjection = if canonical
      then ordinal >>= requireNamedOrdinalProjection
      else Right (declarationDescriptorProjection (zip writtenBranches prepared) describe)
  , declarationOrdinalProjection = ordinal
  }
  where
    ordinal = appendOrdinalProjections
      [ branchProjection (slotOffset branchSlot) <$> preparedBranch
      | (branchSlot, preparedBranch) <- indexedSlots prepared
      ]
    branchProjection branchOrdinal branch =
      case branch of
        LiteralDeclarationBranch literal ->
          NamedMapOrdinalAvailable
            (NamedMapOrdinalProjection (finiteOrdinal 1) $ \position ->
              if position == finiteOrdinal 0
                then Just <$> evaluateMember branchOrdinal (Strings.nonEmptyStringToText literal) branch []
                else Right Nothing)
        ParameterizedDeclarationBranch _ template ->
          case requireTemplateOrdinalFamily familyScope template of
            Left failure -> NamedMapOrdinalUnavailable failure
            Right family -> NamedMapOrdinalAvailable
              (NamedMapOrdinalProjection (ordinalIndexedProductOrderType family)
                (memberAt branchOrdinal branch family))
    memberAt branchOrdinal branch family position =
      ordinalIndexedProductValuesAt family position >>= traverse (evaluateAt branchOrdinal branch)
    evaluateAt branchOrdinal branch values = do
      name <- projectDeclarationSourceName (DeclarationSourceWitness branchOrdinal branch values)
      evaluateMember branchOrdinal name branch values

declarationDescriptorProjection
  :: [(NonEmpty (StringTemplateInterpolation Expression), Either InterpretingError PreparedDependentDeclaration)]
  -> (Natural -> String -> Expression -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> NamedMapOrdinalProjection
declarationDescriptorProjection branches describe = NamedMapOrdinalProjection
  (finiteOrdinal (fromIntegral (length branches))) memberAt
  where
    memberAt position = case naturalAtOrdinal position of
      Just idx | Just (written, preparedBranch) <- listSlotAt idx branches -> do
        branch <- preparedBranch
        name <- projectDeclarationBranchDescriptor branch
        Just <$> describe idx name (stringTemplateExpression (NonEmpty.toList written)) branch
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
    writtenBranches = scopedIdentifierBranches scoped
    evaluatedProjections implementation =
      let descriptors = Right
            (declarationDescriptorProjection (zip writtenBranches branches) (\branchOrdinal name _ branch ->
              NamedMember name <$> evaluatePreparedValueBranch evaluate resolving scoped admitted
                branchOrdinal branch implementation))
      in DeclarationProjections descriptors (NamedMapOrdinalAvailable <$> descriptors)
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    unavailable = Left AmbiguousStringTemplate
    branches = case admitted of
      Just evidence -> declarationPreparedBranches evidence
      Nothing -> map (prepareDependentDeclarationBranch evaluate familyCaptured resolving) writtenBranches

    sourceProjections implementation = sourceDeclarationProjections
      familyCaptured
      (scopedDependentDeclarationIsCanonicalValue scoped)
      writtenBranches
      branches
      describe evaluateMember
      where
        declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped) implementation
        describe branchOrdinal name writtenSource branch =
          NamedMember name <$> evaluatePreparedSourceBranch evaluate resolving scoped admitted
            branchOrdinal implementation writtenSource branch (preparedDeclarationCaptures branch) []
        evaluateMember branchOrdinal name branch values =
          evaluateDependentDeclarationMember evaluate
            scoped resolving admitted declaration
            (DeclarationSourceWitness branchOrdinal branch values) name
