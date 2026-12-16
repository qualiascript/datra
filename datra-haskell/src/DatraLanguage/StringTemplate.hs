{-# LANGUAGE DeriveTraversable #-}

-- | Typed string-template representations:
--   * 'StringTemplateBody': strictly parameterized quoted string template
--     (guaranteed @>= 1@ interpolation and no adjacent literals, strictly
--     disjoint from 'AsciiStringLiteral').
--   * 'StringTemplateInterpolation': individual literal or interpolation
--     segment used for expanded declaration branches and rendering.
module DatraLanguage.StringTemplate
  ( StringTemplateInterpolation (..)
  , StringTemplateBody (..)
  , stringTemplateBodySegments
  , stringTemplateBodyFromSegments
  ) where

import Data.List.NonEmpty (NonEmpty (..))

data StringTemplateInterpolation expression
  = TemplateLiteral String
  | TemplateInterpolation expression
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Strictly parameterized string template: optional leading literal text
-- followed by one or more @(interpolation, optional trailing literal)@ pairs.
-- Adjacent literals and 0-interpolation literals are unrepresentable by construction.
data StringTemplateBody expression = StringTemplateBody
  { stringTemplateLeadingLiteral :: !(Maybe String)
  , stringTemplateInterpolations :: !(NonEmpty (expression, Maybe String))
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

stringTemplateBodySegments
  :: StringTemplateBody expression
  -> NonEmpty (StringTemplateInterpolation expression)
stringTemplateBodySegments (StringTemplateBody leading ((firstExpr, firstTrail) :| rest)) =
  let firstTail = maybe [] (pure . TemplateLiteral) firstTrail
      restSegments =
        concatMap
          (\(expr, mLit) -> TemplateInterpolation expr : maybe [] (pure . TemplateLiteral) mLit)
          rest
  in case leading of
      Just lit -> TemplateLiteral lit :| (TemplateInterpolation firstExpr : firstTail <> restSegments)
      Nothing -> TemplateInterpolation firstExpr :| (firstTail <> restSegments)

-- | Normalize a segment list into either a static literal ('Left') or a
-- strictly parameterized 'StringTemplateBody' ('Right').
stringTemplateBodyFromSegments
  :: [StringTemplateInterpolation expression]
  -> Either String (StringTemplateBody expression)
stringTemplateBodyFromSegments = go Nothing []
  where
    appendLit Nothing s = if null s then Nothing else Just s
    appendLit (Just a) b = Just (a <> b)

    go leading [] [] = Left (maybe [] id leading)
    go leading revPairs [] = case reverse revPairs of
      first : rest -> Right (StringTemplateBody leading (first :| rest))
      [] -> Left (maybe [] id leading)
    go leading [] (TemplateLiteral s : rest) =
      go (appendLit leading s) [] rest
    go leading ((expr, trail) : revRest) (TemplateLiteral s : rest) =
      go leading ((expr, appendLit trail s) : revRest) rest
    go leading revPairs (TemplateInterpolation expr : rest) =
      go leading ((expr, Nothing) : revPairs) rest
