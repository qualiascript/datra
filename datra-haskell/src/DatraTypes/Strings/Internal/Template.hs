-- | Opaque compiled string template representation and catamorphic compiler.
--
-- Parameterized over @value@ so 'Evaluation.Value' can hold
-- @CompiledStringTemplate InterpretedValue@ without import cycles.
-- Literal segments are strictly nonempty ('NonEmptyDatraString'); an empty
-- segment list @[]@ denotes the empty template @""@.
module DatraTypes.Strings.Internal.Template
  ( CompiledTemplateSegment (..)
  , CompiledTemplateEvidence (..)
  , CompiledStringTemplate (..)
  , TemplatePiece (..)
  , makeCompiledStringTemplate
  , compileStringTemplate
  , withCompiledTemplateEvidence
  , compiledTemplateHasCaptures
  , compiledTemplateCaptures
  , compiledTemplateStaticLiteral
  , compiledTemplateLang
  , compiledTemplateSkeleton
  ) where

import Data.List (foldl')
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraOrdinal (Ordinal)
import DatraTypes.Strings.Internal.Lang
  ( StringFederation
  , StringLang
  , stringFederationLang
  , stringFederationSkeleton
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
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

data CompiledStringTemplate value = CompiledStringTemplate
  { compiledTemplateSegments :: [CompiledTemplateSegment value]
  , compiledTemplateEvidence :: Maybe (CompiledTemplateEvidence value)
  }

-- | One piece yielded by a caller's template-segment algebra.
data TemplatePiece value
  = TemplateLiteralPiece !(Maybe NonEmptyDatraString)
  | TemplateCapturePiece value value

-- | Coalesce adjacent literal segments into one normalized template.
-- Empty literal chunks are never represented.
makeCompiledStringTemplate
  :: [CompiledTemplateSegment value]
  -> CompiledStringTemplate value
makeCompiledStringTemplate segments =
  CompiledStringTemplate (reverse (foldl' push [] segments)) Nothing
  where
    push (CompiledTemplateLiteral previous : earlier) (CompiledTemplateLiteral literal) =
      CompiledTemplateLiteral (previous <> literal) : earlier
    push acc segment = segment : acc

-- | Single catamorphic compiler for template segments across expressions,
-- declaration branches, and inverses. Assigns sequential capture indices,
-- drops empty literal pieces, and coalesces adjacent nonempty literals.
compileStringTemplate
  :: Monad m
  => (a -> m (TemplatePiece value))
  -> NonEmpty a
  -> m (CompiledStringTemplate value)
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

compiledTemplateHasCaptures :: CompiledStringTemplate value -> Bool
compiledTemplateHasCaptures = any isCapture . compiledTemplateSegments
  where
    isCapture CompiledTemplateCapture {} = True
    isCapture CompiledTemplateLiteral {} = False

compiledTemplateCaptures :: CompiledStringTemplate value -> [(Natural, value, value)]
compiledTemplateCaptures template =
  [ (index, schema, bound)
  | CompiledTemplateCapture index schema bound <- compiledTemplateSegments template
  ]

-- | Returns @Just Nothing@ for @""@, @Just (Just text)@ for a concrete nonempty
-- template, and @Nothing@ if the template retains captures.
compiledTemplateStaticLiteral :: CompiledStringTemplate value -> Maybe (Maybe NonEmptyDatraString)
compiledTemplateStaticLiteral template =
  case compiledTemplateSegments template of
    [] -> Just Nothing
    [CompiledTemplateLiteral literal] -> Just (Just literal)
    _ -> Nothing

compiledTemplateLang :: CompiledStringTemplate value -> Maybe StringLang
compiledTemplateLang template =
  stringFederationLang . compiledTemplateImage <$> compiledTemplateEvidence template

-- | O(1)-lazy skeleton federation from literal chunks without inspecting capture schemas.
compiledTemplateSkeleton :: CompiledStringTemplate value -> StringFederation ()
compiledTemplateSkeleton template =
  stringFederationSkeleton
    [ case segment of
        CompiledTemplateLiteral literal -> Left (Just literal)
        CompiledTemplateCapture {} -> Right ()
    | segment <- compiledTemplateSegments template
    ]
