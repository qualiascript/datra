-- | Declaration name-image admission (exclude @rule@ declarations from
-- pairwise string-name disjointness while keeping concrete lookup strict).
module Evaluation.Declaration.Admission
  ( proveDeclarationNames
  , declarationNameEvidenceFor
  , admitSingleDeclaration
  ) where

import Control.Applicative ((<|>))
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression
  , StringTemplateInterpolation
  , stringTemplateExpression
  )
import DatraLanguage.SlotIndex (atSlot, indexedSlots)
import DatraTypes
  ( DeclarationNameEvidence
  , DeclarationNameSelector
  , DeclarationSourceWitness (..)
  , Decision (..)
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , PreparedBranchCache
  , PreparedDependentDeclaration (..)
  , checkDistinctPairs
  , declarationBranchCaches
  , makeDeclarationNameEvidence
  , preparedBranchCacheValue
  , requireDisjointNameOverlap
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope (DeclarationRole (..), ScopedDependentDeclaration, scopedDeclarationEvidence)
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Branch (buildPreparedBranchCache)
import Evaluation.Expression.Template (requireNameWitness)
import Evaluation.Scope
  ( declarationBranchSkeletonLang
  , declarationRole
  , scopedIdentifierBranches
  )
import StringInterpolation (CaptureSlot)

-- | Written alternatives and the evidence available when their lexical
-- schemas are demanded. The skeleton can exclude a match without evaluating
-- either the schema or the declaration implementation.
data DeclarationNameAlternatives
  = DeclarationNameAlternatives DeclarationRole [DeclarationNameAlternative]

data DeclarationNameAlternative = DeclarationNameAlternative
  { writtenNameAlternative :: Expression
  , nameAlternativeSkeleton :: Strings.StringLang
  , preparedNameCache :: PreparedBranchCache
  , preparedNameLang :: Either InterpretingError Strings.NonEmptyStringLang
  , matchNameCandidate
      :: Strings.NonEmptyDatraString
      -> Either InterpretingError (Decision [InterpretedValue])
  }

declarationNameAlternatives
  :: DeclarationRole
  -> Maybe [PreparedBranchCache]
  -> (CaptureSlot -> Interpreter)
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> DeclarationNameAlternatives
declarationNameAlternatives role mCached evaluate branches =
  DeclarationNameAlternatives role
    [ alternative (mCached >>= atSlot branchIdx) parts
    | (branchIdx, parts) <- indexedSlots branches
    ]
  where
    alternative cached parts =
      let partList = NonEmpty.toList parts
          cache = case cached of
            Just existing | Right _ <- preparedBranchCacheValue existing -> existing
            _ -> buildPreparedBranchCache evaluate parts
          prepared = preparedBranchCacheValue cache
          (nameLang, matchCandidate) = case prepared of
            Left failure -> (Left failure, const (Left failure))
            Right (LiteralDeclarationBranch literal) ->
              ( Right (Strings.nonEmptyLangLiteral literal)
              , \candidate -> Right (if candidate == literal then DecisionProved [] else DecisionRefuted)
              )
            Right (ParameterizedDeclarationBranch _ template) ->
              let image = Strings.prepareTemplateIdentifierImage template
              in ( Strings.nonEmptyFederationLang <$> image
                 , \candidate -> flip Strings.nonEmptyFederationMember candidate <$> image
                 )
      in DeclarationNameAlternative
        (stringTemplateExpression partList)
        (declarationBranchSkeletonLang partList)
        cache
        nameLang
        matchCandidate

declarationNameAlternativesFor
  :: (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> ScopedDependentDeclaration
  -> DeclarationNameAlternatives
declarationNameAlternativesFor evaluate declaration =
  declarationNameAlternatives
    (declarationRole declaration)
    (declarationBranchCaches <$> scopedDeclarationEvidence declaration)
    (evaluate declaration)
    (scopedIdentifierBranches declaration)

-- | Verify frame-wide name disjointness for ordinary declarations, reusing any
-- per-branch caches already attached to the provisional declarations.
proveDeclarationNames
  :: (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> [ScopedDependentDeclaration]
  -> Either InterpretingError ()
proveDeclarationNames evaluate declarations =
  requireDisjointAlternatives
    [ declarationNameAlternativesFor evaluate declaration
    | declaration <- declarations
    , declarationRole declaration == ValueDeclaration
    ]

-- | Build lazy per-branch name evidence bound to a declaration.
declarationNameEvidenceFor
  :: (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
declarationNameEvidenceFor evaluate declaration =
  admittedDeclarationNameEvidence $
    declarationNameAlternatives
      (declarationRole declaration)
      Nothing
      (evaluate declaration)
      (scopedIdentifierBranches declaration)

-- | Admit a single unchecked declaration and build its lazy name evidence.
admitSingleDeclaration
  :: (CaptureSlot -> Interpreter)
  -> ScopedDependentDeclaration
  -> Either InterpretingError DeclarationNameEvidence
admitSingleDeclaration evaluate declaration = do
  let role = declarationRole declaration
      alternatives = declarationNameAlternatives
        role
        Nothing
        evaluate
        (scopedIdentifierBranches declaration)
  case role of
    ValueDeclaration -> requireDisjointAlternatives [alternatives]
    SyntaxRuleDeclaration -> Right ()
  pure (admittedDeclarationNameEvidence alternatives)

admittedDeclarationNameEvidence :: DeclarationNameAlternatives -> DeclarationNameEvidence
admittedDeclarationNameEvidence declaration@(DeclarationNameAlternatives _ branches) =
  makeDeclarationNameEvidence
    (selectAdmittedDeclarationName declaration)
    (map preparedNameCache branches)

requireDisjointAlternatives :: [DeclarationNameAlternatives] -> Either InterpretingError ()
requireDisjointAlternatives declarations =
  checkDistinctPairs checkNameAlternatives
    [ alternative
    | DeclarationNameAlternatives _ alternatives <- declarations
    , alternative <- alternatives
    ]

checkNameAlternatives
  :: DeclarationNameAlternative
  -> DeclarationNameAlternative
  -> Either InterpretingError ()
checkNameAlternatives left right =
  case skeletonOverlap (nameAlternativeSkeleton left) (nameAlternativeSkeleton right) of
    DecisionUndecidable -> refine
    decision -> requireDisjointNameOverlap decision (Just providers)
  where
    providers = (writtenNameAlternative left, writtenNameAlternative right)
    skeletonOverlap leftSkel rightSkel =
      case Strings.langOverlapWitness leftSkel rightSkel of
        DecisionRefuted -> DecisionRefuted
        DecisionProved witness
          | isJust (Strings.langSingleLiteral leftSkel)
          , isJust (Strings.langSingleLiteral rightSkel) ->
              DecisionProved (Strings.nonEmptyStringToText <$> witness)
          | otherwise -> DecisionUndecidable
        DecisionUndecidable -> DecisionUndecidable
    refine = case preparedNameLang left of
      Right leftLang
        | DecisionRefuted <- Strings.langOverlapWitness (Strings.nonEmptyLangToLang leftLang) (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameLang right of
            Right rightLang -> requireDisjointNameOverlap
              (Just . Strings.nonEmptyStringToText <$> Strings.nonEmptyLangOverlapWitness leftLang rightLang)
              (Just providers)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameLang right of
        Right rightLang
          | DecisionRefuted <- Strings.langOverlapWitness (Strings.nonEmptyLangToLang rightLang) (nameAlternativeSkeleton left) ->
              Right ()
        Left rightFailure
          | AmbiguousStringTemplate <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable AmbiguousStringTemplate =
      requireDisjointNameOverlap DecisionUndecidable (Just providers)
    unavailable failure = Left failure

-- | Concrete string lookup over a declaration's alternatives.
-- Empty keys are rejected immediately because declaration names are strictly nonempty.
selectAdmittedDeclarationName :: DeclarationNameAlternatives -> DeclarationNameSelector
selectAdmittedDeclarationName (DeclarationNameAlternatives _ branches) key =
  case Strings.nonEmptyFromText key of
    Just candidate -> recover candidate Nothing Nothing (indexedSlots branches)
    Nothing -> Right Nothing
  where
    recover _ selected undecidable [] = case selected of
      Just (witness, _) -> Right (Just witness)
      Nothing -> requireNameWitness (maybe DecisionRefuted (const DecisionUndecidable) undecidable)
    recover candidate selected undecidable ((branchSlot, alternative) : remaining)
      | DecisionRefuted <- Strings.langMember (nameAlternativeSkeleton alternative) (Just candidate) =
          recover candidate selected undecidable remaining
      | otherwise = do
          matched <- matchNameCandidate alternative candidate
          case matched of
            DecisionProved values -> case (selected, undecidable) of
              (Just (_, firstWritten), _) ->
                overlap firstWritten (writtenNameAlternative alternative)
              (Nothing, Just earlierWritten) ->
                overlap earlierWritten (writtenNameAlternative alternative)
              (Nothing, Nothing) -> do
                branch <- preparedBranchCacheValue (preparedNameCache alternative)
                let witness = DeclarationSourceWitness branchSlot branch values
                recover candidate (Just (witness, writtenNameAlternative alternative)) undecidable remaining
            DecisionRefuted -> recover candidate selected undecidable remaining
            DecisionUndecidable -> case selected of
              Just (_, firstWritten) ->
                overlap firstWritten (writtenNameAlternative alternative)
              Nothing ->
                recover candidate selected (undecidable <|> Just (writtenNameAlternative alternative)) remaining

    overlap leftWritten rightWritten =
      Left (OverlappingNames (NameOverlap (Just key) (Just (leftWritten, rightWritten))))
