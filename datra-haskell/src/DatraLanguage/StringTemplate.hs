{-# LANGUAGE DeriveTraversable #-}

-- | Unified string-template representations backed by validated
-- 'NonEmptyDatraString' segments:
--   * 'StringTemplateBody': quoted string template with zero or more
--     interpolations and no adjacent literals. Plain string literals are
--     0-interpolation templates; empty string is @StringTemplateBody Nothing []@.
--   * 'StringTemplateInterpolation': individual nonempty literal or
--     interpolation segment used for expanded declaration branches and rendering.
module DatraLanguage.StringTemplate
  ( StringTemplateInterpolation (..)
  , StringTemplateBody (..)
  , stringLiteralTemplate
  , nonEmptyStringTemplate
  , staticStringTemplate
  , stringTemplateBodySegments
  , stringTemplateBodyFromSegments
  ) where

import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)

data StringTemplateInterpolation expression
  = TemplateLiteral !NonEmptyDatraString
  | TemplateInterpolation expression
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Unified string template: optional nonempty leading literal followed by
-- zero or more @(interpolation, optional nonempty trailing literal)@ pairs.
-- Adjacent literals, empty literal chunks, and non-ASCII bytes are
-- unrepresentable by construction.
data StringTemplateBody expression = StringTemplateBody
  { stringTemplateLeadingLiteral :: !(Maybe NonEmptyDatraString)
  , stringTemplateInterpolations :: ![(expression, Maybe NonEmptyDatraString)]
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

stringLiteralTemplate :: Maybe NonEmptyDatraString -> StringTemplateBody expression
stringLiteralTemplate literal = StringTemplateBody literal []

nonEmptyStringTemplate :: NonEmptyDatraString -> StringTemplateBody expression
nonEmptyStringTemplate literal = StringTemplateBody (Just literal) []

staticStringTemplate
  :: StringTemplateBody expression
  -> Maybe (Maybe NonEmptyDatraString)
staticStringTemplate (StringTemplateBody leading []) = Just leading
staticStringTemplate _ = Nothing

stringTemplateBodySegments
  :: StringTemplateBody expression
  -> [StringTemplateInterpolation expression]
stringTemplateBodySegments (StringTemplateBody leading interpolations) =
  maybe [] (pure . TemplateLiteral) leading
    <> concatMap
      (\(expr, mLit) -> TemplateInterpolation expr : maybe [] (pure . TemplateLiteral) mLit)
      interpolations

-- | Normalize any segment list into a canonical 'StringTemplateBody' with no
-- adjacent literals.
stringTemplateBodyFromSegments
  :: [StringTemplateInterpolation expression]
  -> StringTemplateBody expression
stringTemplateBodyFromSegments = go Nothing []
  where
    appendLit Nothing s = Just s
    appendLit (Just a) b = Just (a <> b)

    go leading revPairs [] = StringTemplateBody leading (reverse revPairs)
    go leading [] (TemplateLiteral s : rest) =
      go (appendLit leading s) [] rest
    go leading ((expr, trail) : revRest) (TemplateLiteral s : rest) =
      go leading ((expr, appendLit trail s) : revRest) rest
    go leading revPairs (TemplateInterpolation expr : rest) =
      go leading ((expr, Nothing) : revPairs) rest
