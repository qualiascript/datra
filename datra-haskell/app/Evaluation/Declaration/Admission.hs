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
  , skeletonImage
  ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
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
  , nameAlternativeSkeleton :: Strings.StringFederation ()
  , preparedNameBranch :: Either InterpretingError PreparedDependentDeclaration
  , preparedNameImage :: Either InterpretingError (Strings.StringFederation [InterpretedValue])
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
        (skeletonImage (NonEmpty.toList parts))
        prepared
        (prepared >>= branchNameImage)
    branchNameImage (LiteralDeclarationBranch literal) =
      Right (Strings.stringFederationLiteral literal [])
    branchNameImage (ParameterizedDeclarationBranch _ template) =
      Strings.prepareTemplateImage template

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

-- | Compare the written alternatives within and across the ordinary
-- declarations of one frame. @rule@ declarations still receive lazy
-- 'DeclarationNameEvidence' so projections and concrete lookup share the same
-- witness path, without requiring static stringification of syntax-category,
-- optional-prefix, or non-stringifiable rule templates.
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
    decision -> requireDisjointNameOverlap providers decision
  where
    providers = (writtenNameAlternative left, writtenNameAlternative right)
    overlapDecision leftFed rightFed =
      (\(witness, _, _) -> Strings.nonEmptyStringToText <$> witness)
        <$> Strings.stringFederationOverlap leftFed rightFed
    skeletonOverlap leftSkel rightSkel =
      case Strings.langOverlapWitness (Strings.stringFederationLang leftSkel) (Strings.stringFederationLang rightSkel) of
        DecisionRefuted -> DecisionRefuted
        DecisionProved witness
          | isExactSkeleton leftSkel && isExactSkeleton rightSkel ->
              DecisionProved (Strings.nonEmptyStringToText <$> witness)
          | otherwise -> DecisionUndecidable
        DecisionUndecidable -> DecisionUndecidable
    isExactSkeleton skel = case Strings.stringFederationCardinality skel of
      Strings.LangCardFinite 1 _ -> True
      _ -> False
    refine = case preparedNameImage left of
      Right leftImage
        | DecisionRefuted <- overlapDecision leftImage (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameImage right of
            Right rightImage -> requireDisjointNameOverlap providers
              (overlapDecision leftImage rightImage)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameImage right of
        Right rightImage
          | DecisionRefuted <- overlapDecision (nameAlternativeSkeleton left) rightImage ->
              Right ()
        Left rightFailure
          | AmbiguousStringTemplate <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable AmbiguousStringTemplate =
      requireDisjointNameOverlap providers DecisionUndecidable
    unavailable failure = Left failure

skeletonImage :: [StringTemplateInterpolation Expression] -> Strings.StringFederation ()
skeletonImage parts =
  Strings.declarationSkeletonFederation
    [ case declarationNameSegment part of
        Right literal -> Left literal
        Left _ -> Right ()
    | part <- parts
    ]

-- | Require the same disjointness evidence as block admission for ordinary
-- declarations, then expose the inverse of the whole declaration. An exact
-- query prepares only the alternatives whose skeleton can accept that name.
prepareDeclarationNameImage
  :: DeclarationNameAlternatives
  -> Either InterpretingError DeclarationNameSelector
prepareDeclarationNameImage declaration = do
  case declarationAdmissionKind declaration of
    OrdinaryDeclarationAdmission -> requireDisjointAlternatives [declaration]
    RuleDeclarationAdmission -> Right ()
  pure (selectAdmittedDeclarationName declaration)

-- | Concrete string lookup over a declaration's alternatives.
--
-- Non-matching skeletons are refuted in O(1) without forcing schemas.
-- Matching skeletons strictly demand 'preparedNameImage' so temporary
-- stringification boundaries propagate explicitly rather than looking absent.
-- For 'RuleDeclarationAdmission', remaining branches continue to be checked
-- after a match so intra-@rule@ branch collisions report 'OverlappingNames'.
selectAdmittedDeclarationName :: DeclarationNameAlternatives -> DeclarationNameSelector
selectAdmittedDeclarationName (DeclarationNameAlternatives kind branches) key =
  case Strings.fromCharString key of
    Left _ -> Right Nothing
    Right candidate -> recover candidate Nothing Nothing (zip [0 ..] branches)
  where
    recover _ selected undecidable [] = case selected of
      Just (witness, _) -> Right (Just witness)
      Nothing -> requireNameWitness (maybe DecisionRefuted (const DecisionUndecidable) undecidable)
    recover candidate selected undecidable ((branchOrdinal, alternative) : remaining)
      | DecisionRefuted <- Strings.stringFederationMember (nameAlternativeSkeleton alternative) candidate =
          recover candidate selected undecidable remaining
      | otherwise = do
          image <- preparedNameImage alternative
          case Strings.stringFederationMember image candidate of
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
                recover candidate selected (Just (maybe (writtenNameAlternative alternative) id undecidable)) remaining

    overlap leftWritten rightWritten =
      Left (OverlappingNames (NameOverlap (Just key) (Just (leftWritten, rightWritten))))
