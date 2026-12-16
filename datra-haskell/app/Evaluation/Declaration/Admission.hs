-- | Declaration name-image admission (exclude @rule@ declarations from
-- pairwise string-name disjointness while keeping concrete lookup strict).
module Evaluation.Declaration.Admission
  ( DeclarationAdmissionKind (..)
  , DeclarationNameAlternative (..)
  , DeclarationNameAlternatives (..)
  , declarationAdmissionKindFor
  , declarationNameAlternatives
  , admitDeclarationNames
  , admitDeclarationNameAlternatives
  , admittedDeclarationNameEvidence
  , requireDisjointAlternatives
  , prepareDeclarationNameImage
  , selectAdmittedDeclarationName
  , skeletonLang
  ) where

import Control.Applicative ((<|>))
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression (StringTemplate)
  , StringTemplateInterpolation
  )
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
  , requireDisjointNameOverlap
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope (ScopedDependentDeclaration)
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Branch (prepareDependentDeclarationBranchWith)
import Evaluation.Expression.Template (requireNameWitness)
import Evaluation.Scope
  ( scopedDependentDeclarationIsRule
  , scopedIdentifierBranches
  )
import Numeric.Natural (Natural)
import StringInterpolation (declarationNameSegment)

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
  , preparedNameImage
      :: Either InterpretingError (Strings.NonEmptyStringLang, Strings.StringFederation [InterpretedValue])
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
      let prepared = prepareDependentDeclarationBranchWith evaluate parts
      in DeclarationNameAlternative
        (StringTemplate parts)
        (skeletonLang (NonEmpty.toList parts))
        prepared
        (prepared >>= branchNameImage)
    branchNameImage (LiteralDeclarationBranch literal) =
      Right (Strings.nonEmptyLangLiteral literal, Strings.stringFederationLiteral (Just literal) [])
    branchNameImage (ParameterizedDeclarationBranch _ template) =
      Strings.prepareTemplateIdentifierImage template

-- | Admit an ordered lexical frame using the shared name-image evidence.
admitDeclarationNames
  :: (ScopedDependentDeclaration -> Natural -> Interpreter)
  -> [ScopedDependentDeclaration]
  -> Either InterpretingError [DeclarationNameEvidence]
admitDeclarationNames evaluate = admitDeclarationNameAlternatives . map alternatives
  where
    alternatives declaration = declarationNameAlternatives
      (declarationAdmissionKindFor declaration)
      (evaluate declaration)
      (scopedIdentifierBranches declaration)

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
    (traverse preparedNameBranch branches)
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
    langOverlap leftLang rightLang =
      fmap (fmap Strings.nonEmptyStringToText) (Strings.langOverlapWitness leftLang rightLang)
    skeletonOverlap leftSkel rightSkel =
      case Strings.langOverlapWitness leftSkel rightSkel of
        DecisionRefuted -> DecisionRefuted
        DecisionProved witness
          | isJust (Strings.langSingleLiteral leftSkel)
          , isJust (Strings.langSingleLiteral rightSkel) ->
              DecisionProved (Strings.nonEmptyStringToText <$> witness)
          | otherwise -> DecisionUndecidable
        DecisionUndecidable -> DecisionUndecidable
    refine = case preparedNameImage left of
      Right (leftLang, _)
        | DecisionRefuted <- langOverlap (Strings.nonEmptyLangToLang leftLang) (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameImage right of
            Right (rightLang, _) -> requireDisjointNameOverlap
              (langOverlap (Strings.nonEmptyLangToLang leftLang) (Strings.nonEmptyLangToLang rightLang))
              (Just providers)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameImage right of
        Right (rightLang, _)
          | DecisionRefuted <- langOverlap (nameAlternativeSkeleton left) (Strings.nonEmptyLangToLang rightLang) ->
              Right ()
        Left rightFailure
          | AmbiguousStringTemplate <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable AmbiguousStringTemplate =
      requireDisjointNameOverlap DecisionUndecidable (Just providers)
    unavailable failure = Left failure

skeletonLang :: [StringTemplateInterpolation Expression] -> Strings.StringLang
skeletonLang parts =
  Strings.declarationSkeletonLang
    [ case declarationNameSegment part of
        Right literal -> Left literal
        Left _ -> Right ()
    | part <- parts
    ]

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
  case Strings.fromCharString key of
    Right (Just candidate) -> recover candidate Nothing Nothing (zip [0 ..] branches)
    _ -> Right Nothing
  where
    recover _ selected undecidable [] = case selected of
      Just (witness, _) -> Right (Just witness)
      Nothing -> requireNameWitness (maybe DecisionRefuted (const DecisionUndecidable) undecidable)
    recover candidate selected undecidable ((branchOrdinal, alternative) : remaining)
      | DecisionRefuted <- Strings.langMember (nameAlternativeSkeleton alternative) (Just candidate) =
          recover candidate selected undecidable remaining
      | otherwise = do
          (_, image) <- preparedNameImage alternative
          case Strings.stringFederationMember image (Just candidate) of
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
