-- | Opaque compiled string template representation and catamorphic compiler.
--
-- Parameterized over @value@ so 'Evaluation.Value' can hold
-- @CompiledStringTemplate InterpretedValue@ without import cycles.
-- Literal segments are strictly nonempty ('NonEmptyDatraString'), and
-- 'CompiledStringTemplate' is guaranteed by construction to contain @>= 1@
-- capture; 0-capture templates collapse to 'StaticTemplateLiteral'.
module DatraTypes.Strings.Internal.Template
  ( CompiledTemplateSegment (..)
  , CompiledTemplateEvidence (..)
  , CompiledStringTemplate
  , CompiledTemplateResult (..)
  , TemplatePiece (..)
  , compiledTemplateSegments
  , compiledTemplateEvidence
  , compiledTemplateResultSegments
  , renderCompiledTemplate
  , makeCompiledStringTemplate
  , singletonCaptureTemplate
  , compileStringTemplate
  , withCompiledTemplateEvidence
  , compiledTemplateCaptures
  , compiledTemplateLang
  ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraOrdinal (Ordinal)
import DatraTypes.Strings.Internal.Lang
  ( StringFederation
  , StringLang
  , stringFederationLang
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString, nonEmptyStringToText)
import Evaluation.Error (InterpretingError)
import Evaluation.Specification.Decision (Decision)
import Numeric.Natural (Natural)

data CompiledTemplateSegment value
  = CompiledTemplateLiteral !NonEmptyDatraString
  | CompiledTemplateCapture !Natural value value

data CompiledTemplateEvidence value = CompiledTemplateEvidence
  { compiledTemplateImage :: StringFederation [value]
  , compiledTemplatePositions
      :: Maybe (Maybe NonEmptyDatraString -> Either InterpretingError (Decision (Ordinal, [value])))
  }

-- | Compiled string template guaranteed to contain @>= 1@ capture segment.
data CompiledStringTemplate value = CompiledStringTemplate
  { compiledTemplateSegments :: [CompiledTemplateSegment value]
  , compiledTemplateEvidence :: Maybe (CompiledTemplateEvidence value)
  }

-- | Type-level split between 0-capture static literals and parameterized
-- (@>= 1@ capture) templates.
data CompiledTemplateResult value
  = StaticTemplateLiteral !(Maybe NonEmptyDatraString)
  | ParameterizedTemplate !(CompiledStringTemplate value)

-- | One piece yielded by a caller's template-segment algebra.
data TemplatePiece value
  = TemplateLiteralPiece !(Maybe NonEmptyDatraString)
  | TemplateCapturePiece value value

compiledTemplateResultSegments :: CompiledTemplateResult value -> [CompiledTemplateSegment value]
compiledTemplateResultSegments (StaticTemplateLiteral Nothing) = []
compiledTemplateResultSegments (StaticTemplateLiteral (Just literal)) =
  [CompiledTemplateLiteral literal]
compiledTemplateResultSegments (ParameterizedTemplate template) =
  compiledTemplateSegments template

-- | Render a compiled template by projecting each capture segment through the
-- caller's text algebra while preserving literal segments directly.
renderCompiledTemplate
  :: (Natural -> value -> Either InterpretingError String)
  -> CompiledTemplateResult value
  -> Either InterpretingError String
renderCompiledTemplate renderCapture =
  fmap concat . traverse renderSegment . compiledTemplateResultSegments
  where
    renderSegment (CompiledTemplateLiteral literal) =
      Right (nonEmptyStringToText literal)
    renderSegment (CompiledTemplateCapture index schema _) =
      renderCapture index schema

-- | Coalesce adjacent literal segments and classify statically into a
-- 0-capture literal or a guaranteed-parameterized 'CompiledStringTemplate'.
makeCompiledStringTemplate
  :: [CompiledTemplateSegment value]
  -> CompiledTemplateResult value
makeCompiledStringTemplate segments =
  case reverse (foldl' push [] segments) of
    [] -> StaticTemplateLiteral Nothing
    [CompiledTemplateLiteral literal] -> StaticTemplateLiteral (Just literal)
    normalized -> ParameterizedTemplate (CompiledStringTemplate normalized Nothing)
  where
    push (CompiledTemplateLiteral previous : earlier) (CompiledTemplateLiteral literal) =
      CompiledTemplateLiteral (previous <> literal) : earlier
    push acc segment = segment : acc

-- | Construct a guaranteed 1-capture template directly (no unreachable
-- 'StaticTemplateLiteral' branch at call sites).
singletonCaptureTemplate :: value -> value -> CompiledStringTemplate value
singletonCaptureTemplate schema bound =
  CompiledStringTemplate [CompiledTemplateCapture 0 schema bound] Nothing

-- | Single catamorphic compiler for template segments across expressions,
-- declaration branches, scopes, and inverses. Assigns sequential capture
-- indices, drops empty literal pieces, and coalesces adjacent nonempty literals.
compileStringTemplate
  :: Monad m
  => (a -> m (TemplatePiece value))
  -> NonEmpty a
  -> m (CompiledTemplateResult value)
compileStringTemplate classify parts = do
  pieces <- traverse classify (NonEmpty.toList parts)
  pure (makeCompiledStringTemplate (assignIndices 0 pieces))
  where
    assignIndices _ [] = []
    assignIndices index (TemplateLiteralPiece Nothing : rest) =
      assignIndices index rest
    assignIndices index (TemplateLiteralPiece (Just text) : rest) =
      CompiledTemplateLiteral text : assignIndices index rest
    assignIndices index (TemplateCapturePiece schema bound : rest) =
      CompiledTemplateCapture index schema bound : assignIndices (index + 1) rest

withCompiledTemplateEvidence
  :: CompiledTemplateEvidence value
  -> CompiledStringTemplate value
  -> CompiledStringTemplate value
withCompiledTemplateEvidence evidence template =
  template { compiledTemplateEvidence = Just evidence }

compiledTemplateCaptures :: CompiledStringTemplate value -> [(Natural, value, value)]
compiledTemplateCaptures template =
  [ (index, schema, bound)
  | CompiledTemplateCapture index schema bound <- compiledTemplateSegments template
  ]

compiledTemplateLang :: CompiledStringTemplate value -> Maybe StringLang
compiledTemplateLang template =
  stringFederationLang . compiledTemplateImage <$> compiledTemplateEvidence template
