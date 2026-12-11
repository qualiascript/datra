-- | Declaration name-image admission (Option A: exclude @rule@ declarations
-- from pairwise string-name disjointness while keeping concrete lookup strict)
-- and shared pairwise overlap helpers.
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
  , checkDistinctPairs
  , requireDisjointNameOverlap
  , requireDisjointImageOverlap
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
  , NameDomain
  , NameOverlap (..)
  , PreparedDependentDeclaration (preparedDeclarationTemplate)
  , StringImage (..)
  , decideNameDomainImageOverlap
  , decideNameDomainOverlap
  , decideStringImageOverlap
  , mapDecision
  , prepareTemplateNameImage
  , selectNameDomainMember
  , selectStringImageMember
  , skeletonNameDomain
  )
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope (ScopedDependentDeclaration)
import Evaluation.Declaration.Branch (prepareDependentDeclarationBranchWith)
import Evaluation.Expression.Template (requireNameWitness)
import Evaluation.Scope
  ( scopedDependentDeclarationIsRule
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
  , nameAlternativeSkeleton :: NameDomain
  , preparedNameBranch :: Either InterpretingError PreparedDependentDeclaration
  , preparedNameImage :: Either InterpretingError (StringImage [InterpretedValue])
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
        (skeletonNameDomain (NonEmpty.toList parts))
        prepared
        (prepared >>= prepareTemplateNameImage . preparedDeclarationTemplate)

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
  case decideNameDomainOverlap (nameAlternativeSkeleton left) (nameAlternativeSkeleton right) of
    DecisionUndecidable -> refine
    decision -> requireDisjointNameOverlap providers decision
  where
    providers = (writtenNameAlternative left, writtenNameAlternative right)
    refine = case preparedNameImage left of
      Right leftImage
        | DecisionRefuted <- decideNameDomainImageOverlap (nameAlternativeSkeleton right) leftImage ->
            Right ()
        | otherwise -> case preparedNameImage right of
            Right rightImage -> requireDisjointImageOverlap providers
              (decideStringImageOverlap leftImage rightImage)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameImage right of
        Right rightImage
          | DecisionRefuted <- decideNameDomainImageOverlap (nameAlternativeSkeleton left) rightImage ->
              Right ()
        Left rightFailure
          | AmbiguousStringTemplate <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable AmbiguousStringTemplate =
      requireDisjointNameOverlap providers DecisionUndecidable
    unavailable failure = Left failure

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
  recover 0 Nothing Nothing branches
  where
    recover _ selected undecidable [] = case selected of
      Just (witness, _) -> Right (Just witness)
      Nothing -> requireNameWitness (maybe DecisionRefuted (const DecisionUndecidable) undecidable)
    recover branchOrdinal selected undecidable (alternative : remaining)
      | DecisionRefuted <- selectNameDomainMember (nameAlternativeSkeleton alternative) key =
          recover (branchOrdinal + 1) selected undecidable remaining
      | otherwise = do
          image <- preparedNameImage alternative
          case selectStringImageMember image key of
            DecisionProved values -> case (selected, undecidable) of
              (Just (_, firstWritten), _) ->
                overlap firstWritten (writtenNameAlternative alternative)
              (Nothing, Just earlierWritten) ->
                overlap earlierWritten (writtenNameAlternative alternative)
              (Nothing, Nothing) -> do
                branch <- preparedNameBranch alternative
                let witness = DeclarationSourceWitness branchOrdinal branch values
                case kind of
                  OrdinaryDeclarationAdmission -> pure (Just witness)
                  RuleDeclarationAdmission ->
                    recover (branchOrdinal + 1)
                      (Just (witness, writtenNameAlternative alternative))
                      undecidable
                      remaining
            DecisionRefuted -> recover (branchOrdinal + 1) selected undecidable remaining
            DecisionUndecidable -> case selected of
              Just (_, firstWritten) ->
                overlap firstWritten (writtenNameAlternative alternative)
              Nothing ->
                recover (branchOrdinal + 1) selected
                  (Just (maybe (writtenNameAlternative alternative) id undecidable))
                  remaining

    overlap leftWritten rightWritten =
      Left (OverlappingNames (NameOverlap (Just key) (Just (leftWritten, rightWritten))))

-- | Run a pairwise validation check across all unordered distinct pairs of a
-- list in source order.
checkDistinctPairs :: Monad m => (a -> a -> m ()) -> [a] -> m ()
checkDistinctPairs _ [] = pure ()
checkDistinctPairs check (first : remaining) = do
  mapM_ (check first) remaining
  checkDistinctPairs check remaining

requireDisjointImageOverlap
  :: (Expression, Expression)
  -> Decision (String, left, right)
  -> Either InterpretingError ()
requireDisjointImageOverlap providers =
  requireDisjointNameOverlap providers . mapDecision (\(key, _, _) -> key)

requireDisjointNameOverlap
  :: (Expression, Expression)
  -> Decision String
  -> Either InterpretingError ()
requireDisjointNameOverlap providers decision =
  case decision of
    DecisionRefuted -> Right ()
    DecisionProved key -> conflict (Just key)
    DecisionUndecidable -> conflict Nothing
  where
    conflict witness = Left (OverlappingNames (NameOverlap witness (Just providers)))
