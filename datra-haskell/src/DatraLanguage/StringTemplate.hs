{-# LANGUAGE DeriveTraversable #-}

-- | Typed components of a string template: literal text chunks vs.
-- interpolated expressions.
module DatraLanguage.StringTemplate
  ( StringTemplateInterpolation (..)
  ) where

data StringTemplateInterpolation expression
  = TemplateLiteral String
  | TemplateInterpolation expression
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)
