-- | Opaque compiled string template representation and catamorphic compiler.
--
-- Parameterized over @value@ so 'Evaluation.Value' can hold
-- @CompiledStringTemplate InterpretedValue@ without import cycles.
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
  , templateExactSplitBytes
  ) where

import Data.List (foldl', stripPrefix)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraOrdinal (Ordinal)
import DatraTypes.Strings.Internal.Byte (DatraByte)
import DatraTypes.Strings.Internal.Lang
  ( StringFederation
  , StringLang
  , stringFederationLang
  , stringFederationSkeleton
  )
import DatraTypes.Strings.Internal.Text
  ( DatraString (..)
  , concatDatraString
  , datraStringToBytes
  , fromBytes
  )
import Evaluation.Error (InterpretingError)
import Evaluation.Specification.Decision (Decision)
import Numeric.Natural (Natural)

data CompiledTemplateSegment value
  = CompiledTemplateLiteral !DatraString
  | CompiledTemplateCapture !Natural value value

data CompiledTemplateEvidence value = CompiledTemplateEvidence
  { compiledTemplateImage :: StringFederation [value]
  , compiledTemplatePositions
      :: Maybe (DatraString -> Either InterpretingError (Decision (Ordinal, [value])))
  }

data CompiledStringTemplate value = CompiledStringTemplate
  { compiledTemplateSegments :: NonEmpty (CompiledTemplateSegment value)
  , compiledTemplateEvidence :: Maybe (CompiledTemplateEvidence value)
  }

-- | One piece yielded by a caller's template-segment algebra.
data TemplatePiece value
  = TemplateLiteralPiece !DatraString
  | TemplateCapturePiece value value

-- | Coalesce adjacent literal segments into one normalized template.
makeCompiledStringTemplate
  :: NonEmpty (CompiledTemplateSegment value)
  -> CompiledStringTemplate value
makeCompiledStringTemplate (first :| remaining) =
  CompiledStringTemplate (foldl' appendOne (first :| []) remaining) Nothing
  where
    appendOne segments (CompiledTemplateLiteral literal) =
      case NonEmpty.reverse segments of
        CompiledTemplateLiteral previous :| earlier ->
          NonEmpty.reverse
            (CompiledTemplateLiteral (concatDatraString previous literal) :| earlier)
        _ -> segments <> (CompiledTemplateLiteral literal :| [])
    appendOne segments capture@CompiledTemplateCapture {} =
      segments <> (capture :| [])

-- | Single catamorphic compiler for template segments across expressions,
-- declaration branches, and inverses. Assigns sequential capture indices and
-- coalesces adjacent literals uniformly.
compileStringTemplate
  :: Monad m
  => (a -> m (TemplatePiece value))
  -> NonEmpty a
  -> m (CompiledStringTemplate value)
compileStringTemplate classify parts = do
  pieces <- traverse classify parts
  pure (makeCompiledStringTemplate (assignIndices 0 pieces))
  where
    assignIndices :: Natural -> NonEmpty (TemplatePiece value) -> NonEmpty (CompiledTemplateSegment value)
    assignIndices index (piece :| rest) =
      let (segment, nextIndex) = toSegment index piece
      in segment :| go nextIndex rest
    go :: Natural -> [TemplatePiece value] -> [CompiledTemplateSegment value]
    go _ [] = []
    go index (piece : rest) =
      let (segment, nextIndex) = toSegment index piece
      in segment : go nextIndex rest
    toSegment index (TemplateLiteralPiece text) = (CompiledTemplateLiteral text, index)
    toSegment index (TemplateCapturePiece schema bound) =
      (CompiledTemplateCapture index schema bound, index + 1)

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
  | CompiledTemplateCapture index schema bound <- NonEmpty.toList (compiledTemplateSegments template)
  ]

compiledTemplateStaticLiteral :: CompiledStringTemplate value -> Maybe DatraString
compiledTemplateStaticLiteral template =
  case compiledTemplateSegments template of
    CompiledTemplateLiteral literal :| [] -> Just literal
    _ -> Nothing

compiledTemplateLang :: CompiledStringTemplate value -> Maybe StringLang
compiledTemplateLang template =
  stringFederationLang . compiledTemplateImage <$> compiledTemplateEvidence template

-- | O(1)-lazy skeleton federation from literal chunks without inspecting capture schemas.
compiledTemplateSkeleton :: CompiledStringTemplate value -> StringFederation ()
compiledTemplateSkeleton template =
  stringFederationSkeleton
    [ case segment of
        CompiledTemplateLiteral literal -> Left literal
        CompiledTemplateCapture {} -> Right ()
    | segment <- NonEmpty.toList (compiledTemplateSegments template)
    ]

-- | Literal-guided exact boundary splitting for runtime capture decoding.
templateExactSplitBytes
  :: [Either DatraString capture]
  -> DatraString
  -> [[(capture, DatraString)]]
templateExactSplitBytes segments input =
  go segments (datraStringToBytes input)
  where
    go [] [] = [[]]
    go [] (_ : _) = []
    go (Left literal : rest) remaining =
      case stripPrefix (datraStringToBytes literal) remaining of
        Just after -> go rest after
        Nothing -> []
    go [Right capture] remaining =
      [[(capture, fromBytes remaining)]]
    go (Right capture : Left delimiter : rest) remaining =
      [ (capture, fromBytes prefix) : tailMatches
      | (prefix, afterDelimiter) <- delimiterSplits (datraStringToBytes delimiter) remaining
      , tailMatches <- go rest afterDelimiter
      ]
    go (Right capture : rest) remaining =
      [ (capture, fromBytes prefix) : tailMatches
      | i <- [0 .. length remaining]
      , let (prefix, suffix) = splitAt i remaining
      , tailMatches <- go rest suffix
      ]

    delimiterSplits :: [DatraByte] -> [DatraByte] -> [([DatraByte], [DatraByte])]
    delimiterSplits [] bytes =
      [(take i bytes, drop i bytes) | i <- [0 .. length bytes]]
    delimiterSplits delim bytes = scan [] bytes
      where
        scan revPrefix rest =
          let here = case stripPrefix delim rest of
                Just after -> [(reverse revPrefix, after)]
                Nothing -> []
          in case rest of
              [] -> here
              b : bs -> here <> scan (b : revPrefix) bs
