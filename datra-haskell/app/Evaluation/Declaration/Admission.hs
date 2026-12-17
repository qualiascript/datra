-- | Declaration name-image admission (exclude @rule@ declarations from
-- pairwise string-name disjointness while keeping concrete lookup strict).
module Evaluation.Declaration.Admission
  ( DeclarationAdmissionKind (..)
  , DeclarationNameAlternative (..)
  , DeclarationNameAlternatives (..)
  , declarationAdmissionKindFor
  , declarationNameAlternatives
  , admitDeclarationNames
  , proveDeclarationNames
  , declarationNameEvidenceFor
  , admitDeclarationNameAlternatives
  , admittedDeclarationNameEvidence
  , requireDisjointAlternatives
  , prepareDeclarationNameImage
  , selectAdmittedDeclarationName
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
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes
  ( DeclarationNameEvidence (..)
  , DeclarationNameSelector
  , DeclarationSourceWitness (..)
  , Decision (..)
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , PreparedDependentDeclaration (..)
  , checkDistinctPairs
  , identifierLangOverlap
  , identifierOverlap
  , requireDisjointNameOverlap
  )
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes.Evaluation (Interpreter)
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes.Scope (ScopedDependentDeclaration)
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Branch (prepareDependentDeclarationBranchWith)
import Evaluation.Expression.Template (requireNameWitness)
import Evaluation.Scope
  ( declarationBranchSkeletonLang
  , scopedDependentDeclarationIsRule
  , scopedIdentifierBranches
  )
import Numeric.Natural (Natural)

-- | Whether a declaration participates in frame-wide pairwise string-name
-- disjointness (ordinary declarations) or skips pairwise stringification at
-- admission time while enforcing concrete lookup collisions (@rule@).
data DeclarationAdmissionKind
  = OrdinaryDeclarationAdmission
  | RuleDeclarationAdmission
  deriving (Eq, Show)

-- | Written alternatives and the evidence available when their lexical
-- schemas are demanded. The skeleton can exclude a match without evaluating
-- either the schema or the declaration implementation.
data DeclarationNameAlternatives = DeclarationNameAlternatives
  { declarationAdmissionKind :: DeclarationAdmissionKind
  , declarationNameAlternativeEntries :: [DeclarationNameAlternative]
  }

data DeclarationNameAlternative = DeclarationNameAlternative
  { writtenNameAlternative :: Expression
  , nameAlternativeSkeleton :: Strings.StringLang
  , preparedNameBranch :: Either InterpretingError PreparedDependentDeclaration
  , preparedNameLang :: Either InterpretingError Strings.NonEmptyStringLang
  , matchNameCandidate
      :: Strings.NonEmptyDatraString
      -> Either InterpretingError (Decision [InterpretedValue])
  }

declarationAdmissionKindFor :: ScopedDependentDeclaration -> DeclarationAdmissionKind
declarationAdmissionKindFor scoped
  | scopedDependentDeclarationIsRule scoped = RuleDeclarationAdmission
  | otherwise = OrdinaryDeclarationAdmission

declarationNameAlternatives
  :: DeclarationAdmissionKind
  -> (Natural -> Interpreter)
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> DeclarationNameAlternatives
declarationNameAlternatives kind evaluate =
  DeclarationNameAlternatives kind . map alternative
  where
    alternative parts =
      let partList = NonEmpty.toList parts
          prepared = prepareDependentDeclarationBranchWith evaluate parts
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
        prepared
        nameLang
        matchCandidate

declarationNameAlternativesFor
  :: (ScopedDependentDeclaration -> Natural -> Interpreter)
  -> ScopedDependentDeclaration
  -> DeclarationNameAlternatives
declarationNameAlternativesFor evaluate declaration =
  declarationNameAlternatives
    (declarationAdmissionKindFor declaration)
    (evaluate declaration)
    (scopedIdentifierBranches declaration)

-- | Admit an ordered lexical frame using the shared name-image evidence.
admitDeclarationNames
  :: (ScopedDependentDeclaration -> Natural -> Interpreter)
  -> [ScopedDependentDeclaration]
  -> Either InterpretingError [DeclarationNameEvidence]
admitDeclarationNames evaluate =
  admitDeclarationNameAlternatives . map (declarationNameAlternativesFor evaluate)

-- | Verify frame-wide name disjointness for ordinary declarations without
-- retaining per-declaration evidence built over provisional scopes.
proveDeclarationNames
  :: (ScopedDependentDeclaration -> Natural -> Interpreter)
  -> [ScopedDependentDeclaration]
  -> Either InterpretingError ()
proveDeclarationNames evaluate declarations =
  requireDisjointAlternatives
    [ declarationNameAlternativesFor evaluate declaration
    | declaration <- declarations
    , declarationAdmissionKindFor declaration == OrdinaryDeclarationAdmission
    ]

-- | Build lazy per-branch name evidence bound to a finalized declaration.
declarationNameEvidenceFor
  :: (ScopedDependentDeclaration -> Natural -> Interpreter)
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
declarationNameEvidenceFor evaluate =
  admittedDeclarationNameEvidence . declarationNameAlternativesFor evaluate

admitDeclarationNameAlternatives
  :: [DeclarationNameAlternatives] -> Either InterpretingError [DeclarationNameEvidence]
admitDeclarationNameAlternatives declarations = do
  requireDisjointAlternatives
    [ decl
    | decl <- declarations
    , declarationAdmissionKind decl == OrdinaryDeclarationAdmission
    ]
  pure (map admittedDeclarationNameEvidence declarations)

admittedDeclarationNameEvidence :: DeclarationNameAlternatives -> DeclarationNameEvidence
admittedDeclarationNameEvidence declaration@(DeclarationNameAlternatives _ branches) =
  DeclarationNameEvidence (selectAdmittedDeclarationName declaration)
    (map preparedNameBranch branches)
    Nothing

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
        | DecisionRefuted <- identifierOverlap leftLang (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameLang right of
            Right rightLang -> requireDisjointNameOverlap
              (identifierLangOverlap leftLang rightLang)
              (Just providers)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameLang right of
        Right rightLang
          | DecisionRefuted <- identifierOverlap rightLang (nameAlternativeSkeleton left) ->
              Right ()
        Left rightFailure
          | AmbiguousStringTemplate <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable AmbiguousStringTemplate =
      requireDisjointNameOverlap DecisionUndecidable (Just providers)
    unavailable failure = Left failure

prepareDeclarationNameImage
  :: DeclarationNameAlternatives
  -> Either InterpretingError DeclarationNameSelector
prepareDeclarationNameImage declaration = do
  case declarationAdmissionKind declaration of
    OrdinaryDeclarationAdmission -> requireDisjointAlternatives [declaration]
    RuleDeclarationAdmission -> Right ()
  pure (selectAdmittedDeclarationName declaration)

-- | Concrete string lookup over a declaration's alternatives.
-- Empty keys are rejected immediately because declaration names are strictly nonempty.
selectAdmittedDeclarationName :: DeclarationNameAlternatives -> DeclarationNameSelector
selectAdmittedDeclarationName (DeclarationNameAlternatives kind branches) key =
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
          let branchOrdinal = slotOffset branchSlot
          case matched of
            DecisionProved values -> case (kind, selected, undecidable) of
              (_, Just (_, firstWritten), _) ->
                overlap firstWritten (writtenNameAlternative alternative)
              (RuleDeclarationAdmission, Nothing, Just earlierWritten) ->
                overlap earlierWritten (writtenNameAlternative alternative)
              (OrdinaryDeclarationAdmission, Nothing, _) -> do
                branch <- preparedNameBranch alternative
                pure (Just (DeclarationSourceWitness branchOrdinal branch values))
              (RuleDeclarationAdmission, Nothing, Nothing) -> do
                branch <- preparedNameBranch alternative
                let witness = DeclarationSourceWitness branchOrdinal branch values
                recover candidate (Just (witness, writtenNameAlternative alternative)) undecidable remaining
            DecisionRefuted -> recover candidate selected undecidable remaining
            DecisionUndecidable -> case selected of
              Just (_, firstWritten) ->
                overlap firstWritten (writtenNameAlternative alternative)
              Nothing ->
                recover candidate selected (undecidable <|> Just (writtenNameAlternative alternative)) remaining

    overlap leftWritten rightWritten =
      Left (OverlappingNames (NameOverlap (Just key) (Just (leftWritten, rightWritten))))
