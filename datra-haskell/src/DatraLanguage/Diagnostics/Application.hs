-- | Typed failures at the parser, filesystem, syntax-expansion, and command-
-- line boundaries. Human-language rendering belongs to the locale modules.
module DatraLanguage.Diagnostics.Application
  ( ParseFailure (..)
  , LiteralTemplateParseFailure (..)
  , ModuleInputFailure (..)
  , CandidateRejectionReason (..)
  , CandidateRejectionReport (..)
  , SyntaxRewriteFailure (..)
  , CommandLineOptionFailure (..)
  ) where

import DatraLanguage.AST (DeclarationModifier, Expression)
import DatraLanguage.Diagnostics (DatraError)
import Evaluation.Error (InterpretingError)
import Evaluation.Value (ValuePresentation)

data ParseFailure
  = DatraSourceParseFailure String
  | DatraLiteralTemplateParseFailure LiteralTemplateParseFailure
  | SyntaxEnvironmentParseFailure InterpretingError
  | SyntaxRewriteParseFailure SyntaxRewriteFailure
  | StandardLibraryParseFailure FilePath ParseFailure
  deriving (Eq, Show)

data LiteralTemplateParseFailure
  = MixedTemplateLiteral
  | InvalidLiteralTemplateSpacing
  | NullableLiteralTemplate
  deriving (Eq, Ord, Show)

data ModuleInputFailure
  = ModulePathResolutionFailed FilePath FilePath String
  | ModuleReadFailed String FilePath String
  | ModuleParseFailed FilePath ParseFailure
  | ModulePreparationFailed FilePath InterpretingError
  deriving (Eq, Show)

data CandidateRejectionReason
  = TypedHoleMismatch
  | GenericBoundMismatch
  | RequiredChildExhausted
  deriving (Eq, Ord, Show)

data CandidateRejectionReport = CandidateRejectionReport
  { rejectedCandidateBranch :: Int
  , rejectedCandidateCapture :: Int
  , rejectedCandidateSource :: Expression
  , rejectedCandidateExpected :: Maybe (Either InterpretingError String)
  , rejectedCandidateActual :: Maybe (Either InterpretingError String)
  , rejectedCandidateInputs :: [(Int, Either InterpretingError String)]
  , rejectedCandidateReason :: CandidateRejectionReason
  , rejectedCandidateCauses :: [InterpretingError]
  }
  deriving (Eq, Show)

data SyntaxRewriteFailure
  = AmbiguousBareSkipApplication
  | RewriteStackExhausted
  | DeclarationAdmissionFailure InterpretingError
  | InvalidDependentDeclarationModifiers
      (Either [DeclarationModifier] ValuePresentation)
      (Either [DeclarationModifier] ValuePresentation)
  | ScopedSourceOpenFailed Expression InterpretingError
  | RejectedSyntaxCandidates [DatraError CandidateRejectionReport]
  deriving (Eq, Show)

data CommandLineOptionFailure
  = UnsupportedDiagnosticLocale String
  deriving (Eq, Show)
