{-# LANGUAGE PostfixOperators #-}

-- | Symbolic Haskell constructors for Datra ASTs (primarily for tests).
module Datra.TestSyntax
  ( ident
  , contextualAccessAt
  , natural
  , staticNaturalLiteral
  , dependentArgumentType
  , optionalDependentType
  , declarationValue
  , optionalDeclarationValue
  , typedDeclaration
  , optionalTypedDeclaration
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

import Data.Char (isDigit)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation
  , declareType
  , declareTypedValue
  , declareValue
  , literalIdentifierExpression
  , nonEmptyStringExpression
  , staticStringTemplate
  , stringLiteralExpression
  , stringTemplateExpression
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole
  , contextualAccess
  , contextualIdentifier
  )
import DatraTypes.Strings (encodeNatural, fromCharString, nonEmptyFromText, nonEmptyStringToText)
import Numeric.Natural (Natural)
import Text.Read (readMaybe)
import Prelude hiding ((+), (-), (*), (^))

ident :: String -> SimpleIdentifierString
ident text = case nonEmptyFromText text of
  Just nonEmpty -> SimpleIdentifierString nonEmpty
  Nothing -> error ("Datra.TestSyntax.ident: invalid identifier " <> show text)

natural :: Natural -> Expression
natural value =
  FunctionApplication
    (ScopedExpression
      (IdentifierReference (ident "Datra"))
      (IdentifierReference (ident "parse_natural_body")))
    (nonEmptyStringExpression (encodeNatural value))

staticNaturalLiteral :: Expression -> Maybe Natural
staticNaturalLiteral
    (FunctionApplication
      (ScopedExpression
        (IdentifierReference datra)
        (IdentifierReference parser))
      (StringTemplate body))
  | datra == ident "Datra"
  , parser == ident "parse_natural_body"
  , Just (Just literal) <- staticStringTemplate body
  , let digits = nonEmptyStringToText literal
  , all isDigit digits =
      readMaybe digits
staticNaturalLiteral _ = Nothing

contextualAccessAt :: ContextualRole -> Natural -> Expression
contextualAccessAt role 0 = contextualAccess role
contextualAccessAt role depth =
  FunctionApplication (IdentifierReference (contextualIdentifier role)) (natural depth)

dependentArgumentType :: String -> Expression -> Expression
dependentArgumentType identifierString typeAnnotation =
  DeclarationExpression
    (declareType (literalIdentifierExpression (ident identifierString)) typeAnnotation)

optionalDependentType :: String -> Expression -> Expression
optionalDependentType identifierString typeAnnotation =
  DeclarationExpression
    (declareType (OptionalType (literalIdentifierExpression (ident identifierString))) typeAnnotation)

declarationValue :: String -> Expression -> Expression
declarationValue identifierString givenValue =
  DeclarationExpression
    (declareValue (literalIdentifierExpression (ident identifierString)) givenValue)

optionalDeclarationValue :: String -> Expression -> Expression
optionalDeclarationValue identifierString givenValue =
  DeclarationExpression
    (declareValue (OptionalType (literalIdentifierExpression (ident identifierString))) givenValue)

typedDeclaration :: String -> Expression -> Expression -> Expression
typedDeclaration identifierString typeAnnotation givenValue =
  DeclarationExpression
    (declareTypedValue (literalIdentifierExpression (ident identifierString)) typeAnnotation givenValue)

optionalTypedDeclaration :: String -> Expression -> Expression -> Expression
optionalTypedDeclaration identifierString typeAnnotation givenValue =
  DeclarationExpression
    (declareTypedValue (OptionalType (literalIdentifierExpression (ident identifierString))) typeAnnotation givenValue)

assignment :: String -> Expression -> Expression -> Expression
assignment = typedDeclaration

asciiString :: String -> Expression
asciiString text = case fromCharString text of
  Right value -> stringLiteralExpression value
  Left character ->
    error ("Datra.TestSyntax.asciiString: non-Datra byte " <> show character)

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
