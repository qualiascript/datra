-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( captureDeclarationFamily
  , captureDeclarationProjections
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (BranchIndex, Expression, stringTemplateExpression)
import DatraLanguage.SlotIndex (atSlot, indexedSlots, slotFromNatural)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Evaluation (EvalM, captureEval)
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
import Evaluation.Scope.Lookup (selectDeclarationMemberInGroup)

-- | Capture the current 'EvalM' environment once and return a pure, lazy
-- builder projecting any 'DeclarationGroup' into its 'DependentDeclarationFamily'
-- without forcing the group's entries spine (essential for cyclic @this@ knots).
captureDeclarationFamily :: EvalM (DeclarationGroup -> DependentDeclarationFamily)
captureDeclarationFamily = do
  selectMemberM <- captureSelectMember
  projectEntry <- captureDeclarationProjections
  let buildFamily group = declarationGroupFamily group namespace enumeration
        where
          entries = declarationGroupEntries group
          namespace = namedNamespaceFromSelector (declarationGroupSkeletonLang group) selectMember
          selectMember name = fmap snd <$> selectDeclarationMemberInGroup
            (\decl adm -> selectMemberM decl adm name)
            name
            group
          enumeration = combineDeclarationFamilyEnumerations
            (map (uncurry projectEntry) entries)
  pure buildFamily

captureDeclarationProjections
  :: EvalM (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> DeclarationFamilyEnumeration)
captureDeclarationProjections = do
  evalValueBranch <- captureEval (\(scoped, admitted, branchOrdinal, branch, implementation) ->
    evaluatePreparedValueBranch scoped admitted branchOrdinal branch implementation)
  evalSourceBranch <- captureEval (\(scoped, admitted, branchOrdinal, implementation, writtenSource, branch) ->
    evaluatePreparedSourceBranch scoped admitted (scopedDependentDeclarationScope scoped)
      branchOrdinal implementation writtenSource branch (preparedDeclarationCaptures branch) [])
  evalSourceMember <- captureEval (\(scoped, admitted, declaration, witness, name) ->
    evaluateDependentDeclarationMember scoped admitted declaration witness name)
  prepBranch <- captureEval (\(scoped, template) ->
    prepareDependentDeclarationBranch scoped template)
  let projectEntry scoped admitted =
        case scopedDependentDeclarationImplementation scoped of
          EvaluatedDependentDeclarationImplementation implementation ->
            evaluatedProjections implementation
          BoundEvaluatedValue names value ->
            case Strings.nonEmptyLangFiniteKeys names of
              Just keys ->
                let keyList = NonEmpty.toList keys
                    projection = ordinalProjection
                      (finiteOrdinal (fromIntegral (length keyList)))
                      (\pos -> pure $ case naturalAtOrdinal pos of
                        Just idx
                          | Just key <- atSlot (slotFromNatural idx) keyList ->
                              Just (NamedMember (Strings.nonEmptyStringToText key) value)
                        _ -> Nothing)
                in makeDeclarationFamilyEnumeration (Right projection) (Right (ordinalAvailable projection))
              Nothing -> unavailableDeclarationFamilyEnumeration AmbiguousStringTemplate
          ContextualBinding {} -> unavailableDeclarationFamilyEnumeration AmbiguousStringTemplate
          SourceDependentDeclarationImplementation implementation -> sourceProjections implementation
          BoundDeclarationSyntax _ _ implementation -> sourceProjections implementation
          DeclarationCaptureParameter -> unavailableDeclarationFamilyEnumeration AmbiguousStringTemplate
        where
          writtenBranches = scopedIdentifierBranches scoped
          branches = case admitted of
            Just evidence -> declarationPreparedBranches evidence
            Nothing -> map (\tpl -> prepBranch (scoped, tpl)) writtenBranches
          branchEntries = zipWith
            (\written branch -> (stringTemplateExpression (NonEmpty.toList written), branch))
            writtenBranches
            branches
          evaluatedProjections implementation =
            let descriptors = Right
                  (declarationDescriptorProjection branchEntries (\branchOrdinal name _ branch ->
                    NamedMember name <$> evalValueBranch (scoped, admitted, branchOrdinal, branch, implementation)))
            in makeDeclarationFamilyEnumeration descriptors (ordinalAvailable <$> descriptors)
          familyCaptured = scopedDependentDeclarationFamilyScope scoped
          sourceProjections implementation = sourceDeclarationProjections
            familyCaptured
            (declarationIsCanonicalValue scoped)
            branchEntries
            describe evaluateMember
            where
              declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped) implementation
              describe branchOrdinal name writtenSource branch =
                NamedMember name <$> evalSourceBranch (scoped, admitted, branchOrdinal, implementation, writtenSource, branch)
              evaluateMember branchOrdinal name branch values =
                evalSourceMember (scoped, admitted, declaration, DeclarationSourceWitness branchOrdinal branch values, name)
  pure projectEntry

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
