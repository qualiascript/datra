{-# LANGUAGE PostfixOperators #-}

-- | Symbolic Haskell constructors for Datra ASTs (primarily for tests).
module Datra.TestSyntax
  ( natural
  , dependentArgumentType
  , declarationValue
  , typedDeclaration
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

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DependentDeclaration (..)
  , DependentDeclarationBody (..)
  , Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation
  , literalIdentifierExpression
  , nonEmptyStringExpression
  , stringLiteralExpression
  , stringTemplateExpression
  )
import DatraTypes.Strings.Internal.Decimal (encodeNatural)
import DatraTypes.Strings.Internal.Text (fromCharString, nonEmptyFromText)
import Numeric.Natural (Natural)
import Prelude hiding ((+), (-), (*), (^))

requireIdentifier :: String -> SimpleIdentifierString
requireIdentifier text = case nonEmptyFromText text of
  Just nonEmpty -> SimpleIdentifierString nonEmpty
  Nothing -> error ("DatraLanguage.AST.Syntax: invalid identifier " <> show text)

natural :: Natural -> Expression
natural value =
  FunctionApplication
    (ScopedExpression
      (IdentifierReference (requireIdentifier "Datra"))
      (IdentifierReference (requireIdentifier "parse_natural_body")))
    (nonEmptyStringExpression (encodeNatural value))

dependentArgumentType :: String -> Expression -> Expression
dependentArgumentType identifierString typeAnnotation =
  DeclarationExpression DependentDeclaration
    { dependentDeclarationHead = literalIdentifierExpression (requireIdentifier identifierString)
    , dependentDeclarationModifierApplications = []
    , dependentDeclarationBody = DeclaredType typeAnnotation
    }

declarationValue :: String -> Expression -> Expression
declarationValue identifierString givenValue =
  DeclarationExpression DependentDeclaration
    { dependentDeclarationHead = literalIdentifierExpression (requireIdentifier identifierString)
    , dependentDeclarationModifierApplications = []
    , dependentDeclarationBody = DeclaredValue givenValue
    }

typedDeclaration :: String -> Expression -> Expression -> Expression
typedDeclaration identifierString typeAnnotation givenValue =
  DeclarationExpression DependentDeclaration
    { dependentDeclarationHead = literalIdentifierExpression (requireIdentifier identifierString)
    , dependentDeclarationModifierApplications = []
    , dependentDeclarationBody = DeclaredTypedValue typeAnnotation givenValue
    }

assignment :: String -> Expression -> Expression -> Expression
assignment = typedDeclaration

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
