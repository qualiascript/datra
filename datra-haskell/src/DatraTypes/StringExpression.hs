-- | String-producing expressions used by declared syntax. A declaration is a
-- source-order concatenation of literal strings and typed string expressions.
module StringExpression
  ( StringExpression (..)
  , stringExpressionValue
  , mapStringExpression
  , StringTemplateInterpolation (..)
  , StringInterpolationTemplate
  , FunctionSyntax (..)
  , TemplateSelection (..)
  , templateSelectionProjection
  , traverseStringInterpolationTemplate
  ) where

import DatraLanguage.StringTemplate (StringTemplateInterpolation (..))

data StringExpression value
  = LiteralString String
  | TypedString
      { typedStringTarget :: value
      , typedStringPayload :: value
      }
  deriving (Eq, Show)

stringExpressionValue :: StringExpression value -> Maybe value
stringExpressionValue expression = case expression of
  LiteralString {} -> Nothing
  TypedString _ value -> Just value

mapStringExpression
  :: (source -> target)
  -> StringExpression source
  -> StringExpression target
mapStringExpression transform expression = case expression of
  LiteralString value -> LiteralString value
  TypedString target value ->
    TypedString (transform target) (transform value)

type StringInterpolationTemplate value =
  [StringTemplateInterpolation (StringExpression value)]

newtype FunctionSyntax value = FunctionSyntax
  { functionStringInterpolationTemplates
      :: [StringInterpolationTemplate value]
  } deriving (Eq, Show)

-- | The evidence retained by any successful dependent presentation match.
-- Position zero is the complete presented value; the remaining positions are
-- the payload selected by its interpolation expressions.
data TemplateSelection whole capture = TemplateSelection
  { templateSelectionWhole :: whole
  , templateSelectionCaptures :: [capture]
  } deriving (Eq, Show)

templateSelectionProjection :: TemplateSelection value value -> [value]
templateSelectionProjection selection =
  templateSelectionWhole selection : templateSelectionCaptures selection

traverseStringInterpolationTemplate
  :: Applicative f
  => (source -> f target)
  -> StringInterpolationTemplate source
  -> f (StringInterpolationTemplate target)
traverseStringInterpolationTemplate transform = traverse traversePart
  where
    traversePart (StringTemplateInterpolation expression) =
      StringTemplateInterpolation
        <$> traverseStringExpression expression
    traverseStringExpression expression = case expression of
      LiteralString value -> pure (LiteralString value)
      TypedString target value ->
        TypedString <$> transform target <*> transform value
