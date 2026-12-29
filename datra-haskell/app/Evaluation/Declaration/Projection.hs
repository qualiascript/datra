-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( declarationFamily
  , dependentDeclarationProjections
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (BranchIndex, Expression, stringTemplateExpression)
import DatraLanguage.SlotIndex (atSlot, indexedSlots, slotFromNatural)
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
  , declarationIsCanonicalValue
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationScope
  , scopedIdentifierBranches
  , sourceDeclarationFromBinding
  )
import Evaluation.Scope.Lookup (SelectMember, selectDeclarationMemberInGroup)

declarationFamily
  :: SelectMember
  -> (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> DeclarationFamilyEnumeration)
  -> DeclarationGroup
  -> DependentDeclarationFamily
declarationFamily select project group =
  declarationGroupFamily group namespace enumeration
  where
    entries = declarationGroupEntries group
    namespace = namedNamespaceFromSelector (declarationGroupSkeletonLang group) selectMember
    selectMember name = fmap snd <$> selectDeclarationMemberInGroup
      (\declaration admitted -> select declaration admitted name)
      name
      group
    enumeration = combineDeclarationFamilyEnumerations (map (uncurry project) entries)

-- | Build a finite descriptor collection and an independent ordinal view.
-- Their shared branch preparation is demanded only by the view in use.
sourceDeclarationProjections
  :: Scope
  -> Bool
  -> [(Expression, Either InterpretingError PreparedDependentDeclaration)]
  -> (BranchIndex -> String -> Expression -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> (BranchIndex -> String -> PreparedDependentDeclaration -> [InterpretedValue] -> Either InterpretingError NamedMember)
  -> DeclarationFamilyEnumeration
sourceDeclarationProjections familyScope canonical branchEntries describe evaluateMember =
  makeDeclarationFamilyEnumeration
    (if canonical
      then ordinal >>= requireOrdinalAvailable
      else Right (declarationDescriptorProjection branchEntries describe))
    ordinal
  where
    ordinal = appendOrdinalAvailability
      [ branchProjection branchSlot <$> preparedBranch
      | (branchSlot, (_, preparedBranch)) <- indexedSlots branchEntries
      ]
    branchProjection branchOrdinal branch =
      case branch of
        LiteralDeclarationBranch literal ->
          ordinalAvailable $ singletonOrdinalProjection
            (evaluateMember branchOrdinal (Strings.nonEmptyStringToText literal) branch [])
        ParameterizedDeclarationBranch _ template ->
          case requireTemplateOrdinalFamily familyScope template of
            Left failure -> ordinalUnavailable failure
            Right family -> ordinalAvailable $
              ordinalProjection (ordinalFamilyOrderType family)
                (memberAt branchOrdinal branch family)
    memberAt branchOrdinal branch family position =
      ordinalFamilyValueAt family position >>= traverse (evaluateAt branchOrdinal branch)
    evaluateAt branchOrdinal branch values = do
      name <- projectDeclarationSourceName (DeclarationSourceWitness branchOrdinal branch values)
      evaluateMember branchOrdinal name branch values

declarationDescriptorProjection
  :: [(Expression, Either InterpretingError PreparedDependentDeclaration)]
  -> (BranchIndex -> String -> Expression -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> OrdinalMemberProjection
declarationDescriptorProjection branches describe = ordinalProjection
  (finiteOrdinal (fromIntegral (length branches))) memberAt
  where
    memberAt position = case naturalAtOrdinal position of
      Just idx
        | let branchIndex = slotFromNatural idx
        , Just (written, preparedBranch) <- atSlot branchIndex branches -> do
            branch <- preparedBranch
            name <- projectDeclarationBranchDescriptor branch
            Just <$> describe branchIndex name written branch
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
        Nothing -> unavailableDeclarationFamilyEnumeration AmbiguousStringTemplate
    ContextualBinding {} -> unavailableDeclarationFamilyEnumeration AmbiguousStringTemplate
    SourceDependentDeclarationImplementation implementation -> sourceProjections implementation
    BoundDeclarationSyntax _ _ implementation -> sourceProjections implementation
    DeclarationCaptureParameter -> unavailableDeclarationFamilyEnumeration AmbiguousStringTemplate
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
      in makeDeclarationFamilyEnumeration descriptors (ordinalAvailable <$> descriptors)
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    branches = case admitted of
      Just evidence -> declarationPreparedBranches evidence
      Nothing -> map (prepareDependentDeclarationBranch evaluate scoped resolving) writtenBranches

    sourceProjections implementation = sourceDeclarationProjections
      familyCaptured
      (declarationIsCanonicalValue scoped)
      branchEntries
      describe evaluateMember
      where
        declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped) implementation
        describe branchOrdinal name writtenSource branch =
          NamedMember name <$> evaluatePreparedSourceBranch evaluate resolving scoped admitted
            (scopedDependentDeclarationScope scoped)
            branchOrdinal implementation writtenSource branch (preparedDeclarationCaptures branch) []
        evaluateMember branchOrdinal name branch values =
          evaluateDependentDeclarationMember evaluate
            scoped resolving admitted declaration
            (DeclarationSourceWitness branchOrdinal branch values) name
