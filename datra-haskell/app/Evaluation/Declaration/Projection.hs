-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( declarationFamily
  , dependentDeclarationProjections
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression, stringTemplateExpression)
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
  ( declarationGroupSkeletonLang
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationIsCanonicalValue
  , scopedIdentifierBranches
  , sourceDeclarationFromBinding
  )
import Evaluation.Scope.Lookup (selectDeclarationMemberInGroup)
import Numeric.Natural (Natural)

declarationFamily
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> String
       -> Either InterpretingError (Maybe (Either InterpretingError NamedMember)))
  -> (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> DeclarationFamilyEnumeration)
  -> DeclarationGroup
  -> DependentDeclarationFamily
declarationFamily select project group =
  DependentDeclarationFamily (Just group) namespace enumeration
  where
    entries = declarationGroupEntries group
    projections = map (uncurry project) entries
    namespace = NamedNamespace (declarationGroupSkeletonLang group) selectMember
    selectMember name = fmap snd <$> selectDeclarationMemberInGroup
      (\declaration admitted -> select declaration admitted name)
      name
      group
    enumeration =
      DeclarationFamilyEnumeration
        (appendOrdinalMemberProjections <$> traverse familyCollectionProjection projections)
        (appendOrdinalMemberAvailability (map familyOrdinalProjection projections))
      <$ NonEmpty.nonEmpty entries

-- | Build a finite descriptor collection and an independent ordinal view.
-- Their shared branch preparation is demanded only by the view in use.
sourceDeclarationProjections
  :: Scope
  -> Bool
  -> [(Expression, Either InterpretingError PreparedDependentDeclaration)]
  -> (Natural -> String -> Expression -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> (Natural -> String -> PreparedDependentDeclaration -> [InterpretedValue] -> Either InterpretingError NamedMember)
  -> DeclarationFamilyEnumeration
sourceDeclarationProjections familyScope canonical branchEntries describe evaluateMember =
  DeclarationFamilyEnumeration
    { familyCollectionProjection = if canonical
        then ordinal >>= id
        else Right (declarationDescriptorProjection branchEntries describe)
    , familyOrdinalProjection = ordinal
    }
  where
    ordinal = appendOrdinalMemberAvailability
      [ branchProjection (slotOffset branchSlot) <$> preparedBranch
      | (branchSlot, (_, preparedBranch)) <- indexedSlots branchEntries
      ]
    branchProjection branchOrdinal branch =
      case branch of
        LiteralDeclarationBranch literal ->
          Right
            (OrdinalMemberProjection (finiteOrdinal 1) $ \position ->
              if position == finiteOrdinal 0
                then Just <$> evaluateMember branchOrdinal (Strings.nonEmptyStringToText literal) branch []
                else Right Nothing)
        ParameterizedDeclarationBranch _ template ->
          case requireTemplateOrdinalFamily familyScope template of
            Left failure -> Left failure
            Right family -> Right
              (OrdinalMemberProjection (ordinalIndexedProductOrderType family)
                (memberAt branchOrdinal branch family))
    memberAt branchOrdinal branch family position =
      ordinalIndexedProductValuesAt family position >>= traverse (evaluateAt branchOrdinal branch)
    evaluateAt branchOrdinal branch values = do
      name <- projectDeclarationSourceName (DeclarationSourceWitness branchOrdinal branch values)
      evaluateMember branchOrdinal name branch values

declarationDescriptorProjection
  :: [(Expression, Either InterpretingError PreparedDependentDeclaration)]
  -> (Natural -> String -> Expression -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> OrdinalMemberProjection
declarationDescriptorProjection branches describe = OrdinalMemberProjection
  (finiteOrdinal (fromIntegral (length branches))) memberAt
  where
    memberAt position = case naturalAtOrdinal position of
      Just idx | Just (written, preparedBranch) <- listSlotAt idx branches -> do
        branch <- preparedBranch
        name <- projectDeclarationBranchDescriptor branch
        Just <$> describe idx name written branch
      _ -> Right Nothing

dependentDeclarationProjections
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationFamilyEnumeration
dependentDeclarationProjections evaluate resolving scoped admitted =
  case scopedDependentDeclarationImplementation scoped of
    EvaluatedDependentDeclarationImplementation implementation ->
      evaluatedProjections implementation
    BoundEvaluatedValue names value ->
      case Strings.nonEmptyLangSingleLiteral names of
        Just _ -> evaluatedProjections (InterpretedDependentDeclarationValue value)
        Nothing -> DeclarationFamilyEnumeration unavailable unavailable
    ContextualSurfaceBinding _ _ -> DeclarationFamilyEnumeration unavailable unavailable
    SourceDependentDeclarationImplementation implementation -> sourceProjections implementation
    BoundDeclarationSyntax _ _ implementation -> sourceProjections implementation
    DeclarationCaptureParameter -> DeclarationFamilyEnumeration unavailable unavailable
  where
    writtenBranches = scopedIdentifierBranches scoped
    branchEntries = zipWith
      (\written branch -> (stringTemplateExpression (NonEmpty.toList written), branch))
      writtenBranches
      branches
    evaluatedProjections implementation =
      let descriptors = Right
            (declarationDescriptorProjection branchEntries (\branchOrdinal name _ branch ->
              NamedMember name <$> evaluatePreparedValueBranch evaluate resolving scoped admitted
                branchOrdinal branch implementation))
      in DeclarationFamilyEnumeration descriptors (Right <$> descriptors)
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    unavailable = Left AmbiguousStringTemplate
    branches = case admitted of
      Just evidence -> declarationPreparedBranches evidence
      Nothing -> map (prepareDependentDeclarationBranch evaluate familyCaptured resolving) writtenBranches

    sourceProjections implementation = sourceDeclarationProjections
      familyCaptured
      (scopedDependentDeclarationIsCanonicalValue scoped)
      branchEntries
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
