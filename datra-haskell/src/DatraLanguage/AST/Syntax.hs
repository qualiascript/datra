{-# LANGUAGE PostfixOperators #-}

-- | Symbolic Haskell constructors for Datra ASTs.
module DatraLanguage.AST.Syntax
  ( natural
  , dependentArgumentType
  , assignment
  , asciiString
  , stringTemplate
  , emptyMap
  , (...)
  , (<:>)
  , (<+>)
  , (<..>)
  , (..+)
  , (..-)
  , eitherType
  , optional
  , equal
  , less
  , lessOrEqual
  , greater
  , greaterOrEqual
  , plus
  , minus
  , (-)
  , (+)
  , (*)
  , (^)
  , (<.>)
  , (<@>)
  , (~>)
  ) where

import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation
  , literalIdentifierExpression
  , parseNaturalLiteralExpression
  , stringLiteralExpression
  , stringTemplateExpression
  )
import DatraTypes.Strings.Internal.Text (fromCharString)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Numeric.Natural (Natural)
import Prelude hiding ((+), (-), (*), (^))

natural :: Natural -> Expression
natural = parseNaturalLiteralExpression

dependentArgumentType :: String -> Expression -> Expression
dependentArgumentType identifierString typeAnnotation =
  DependentArgument
    (literalIdentifierExpression
      (SimpleIdentifierString identifierString))
    (Just typeAnnotation)

assignment :: String -> Expression -> Expression -> Expression
assignment identifierString typeAnnotation givenValue =
  MapSpecification givenValue
    (DependentArgument
      (literalIdentifierExpression
        (SimpleIdentifierString identifierString))
      (if typeAnnotation == givenValue then Nothing else Just typeAnnotation))

asciiString :: String -> Expression
asciiString text = case fromCharString text of
  Right value -> stringLiteralExpression value
  Left character ->
    error ("DatraLanguage.AST.Syntax.asciiString: non-Datra byte " <> show character)

stringTemplate
  :: NonEmpty (StringTemplateInterpolation Expression)
  -> Expression
stringTemplate = stringTemplateExpression . NonEmpty.toList

emptyMap :: Expression
emptyMap = AtlasMap []

(...) :: Expression
(...) = EllipsisLiteral

infixr 7 <:>

(<:>) :: Expression -> Expression -> Expression
left <:> right = AtlasMap (sequenceMembers left <> sequenceMembers right)
  where
    sequenceMembers (AtlasMap members) = members
    sequenceMembers expressionValue = [expressionValue]

infix 6 <+>

(<+>) :: Expression -> Expression -> Expression
(<+>) = MapExpansion

infix 5 <..>

(<..>) :: Expression -> Expression -> Expression
(<..>) = SuperEllipsisRange

infixl 5 ..+, ..-

(..+) :: Expression -> Expression
(..+) = SuperEllipsisRangePlus

(..-) :: Expression -> Expression
(..-) = SuperEllipsisRangeMinus

eitherType :: Expression -> Expression -> Expression
eitherType = EitherType

optional :: Expression -> Expression
optional = OptionalType

equal :: Expression -> Expression -> Expression
equal = Equality

less :: Expression -> Expression -> Expression
less = LessThan

lessOrEqual :: Expression -> Expression -> Expression
lessOrEqual = LessThanOrEqual

greater :: Expression -> Expression -> Expression
greater = GreaterThan

greaterOrEqual :: Expression -> Expression -> Expression
greaterOrEqual = GreaterThanOrEqual

plus :: Expression -> Expression
plus = Plus

minus :: Expression -> Expression
minus = Minus

infixl 6 +

(+) :: Expression -> Expression -> Expression
(+) = Addition

infixl 6 -

(-) :: Expression -> Expression -> Expression
(-) = Subtraction

infixl 7 *

(*) :: Expression -> Expression -> Expression
(*) = Multiplication

infixr 8 ^

(^) :: Expression -> Expression -> Expression
(^) = Exponentiation

infixr 7 <.>

(<.>) :: Expression -> Expression -> Expression
(<.>) = MapConcatenation

infixl 8 <@>

(<@>) :: Expression -> Expression -> Expression
(<@>) = MapAccess

infixl 4 ~>

(~>) :: Expression -> Expression -> Expression
(~>) = MapSpecification
