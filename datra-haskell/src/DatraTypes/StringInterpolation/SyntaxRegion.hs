-- | Source-order syntax spans. A span reconstructs its capture from the parsed
-- operands and their owners. Written symbols can delimit a capture without
-- becoming synthetic expressions inside it.
module StringInterpolation.SyntaxRegion
  ( SyntaxRegion
  , SourceCharacter (..)
  , syntaxRegion
  , sourceCharacters
  , captureRegion
  ) where

import Data.List (dropWhileEnd)
import DatraLanguage.Application (rawApplicationPhrase, unresolvedApplicationFrom)
import DatraLanguage.AST
import DatraLanguage.AST.Operator
import DatraLanguage.AST.Source (renderSourceExpression, sourceOperatorSpelling)
import DatraLanguage.ConcreteSyntax (StructuralDelimiter (..), delimiterText)
import DatraLanguage.Pretty (renderIdentifierString)

data SourceCharacter = Written Char | Space | Break
  deriving (Eq)

data SyntaxRegion = SyntaxRegion Expression Int [Piece] Composition [SourceCharacter]

data Piece = Lexeme String | Layout SourceCharacter | Operand SyntaxRegion

data Composition = Whole | Sequence ([Expression] -> Expression) | Pair (Expression -> Expression -> Expression)

syntaxRegion :: Expression -> SyntaxRegion
syntaxRegion expression = case expression of
  IdentifierReference {} -> spelledAtom
  UnresolvedSyntaxLiteral {} -> spelledAtom
  EllipsisNatural {} -> spelledAtom
  EllipsisLiteral -> spelledAtom
  AsciiStringLiteral {} -> spelledAtom
  IdentifierExpression (AsciiStringLiteral {}) -> spelledAtom
  LineBreak -> region [Layout Break] Whole
  SyntaxBoundary (AtlasMap members) -> sequenceRegion members
  SyntaxBoundary (MapSequence members) -> sequenceRegion members
  SyntaxBoundary child -> enclosed OpenParenthesis CloseParenthesis [operand child]
  UnresolvedApplication members -> phrase unresolvedApplicationFrom members
  FunctionApplication {} -> phrase applicationFrom (rawApplicationPhrase expression)
  AtlasMap [] -> spelledAtom
  AtlasMap members -> sequenceRegion members
  MapSequence [] -> spelledAtom
  MapSequence members -> sequenceRegion members
  ArgumentativeMap members -> enclosed OpenBrace CloseBrace (separated semicolon members)
  MapSpecification given (DependentArgument name annotation) ->
    binary AssignmentOperator (flip MapSpecification) (DependentArgument name annotation) given
  DependentArgument (IdentifierExpressionBody (AsciiStringLiteral name)) Nothing ->
    atom (renderIdentifierString name)
  DependentArgument name (Just annotation)
    | Just (SimpleIdentifierString literal) <- literalIdentifierName name ->
        region ([Lexeme (renderIdentifierString literal)] <> spaced DependentArgumentTypeOperator <> [operand annotation]) Whole
  MapSpecification left right -> binary SpecificationOperator MapSpecification left right
  ReverseMapSpecification left right -> binary ReverseSpecificationOperator ReverseMapSpecification left right
  Overload left right -> binary OverloadOperator Overload left right
  ReverseOverload left right -> binary ReverseOverloadOperator ReverseOverload left right
  SafeOverload left right -> binary SafeOverloadOperator SafeOverload left right
  ReverseSafeOverload left right -> binary ReverseSafeOverloadOperator ReverseSafeOverload left right
  Addition left right -> binary AdditionOperator Addition left right
  Subtraction left right -> binary SubtractionOperator Subtraction left right
  Multiplication left right -> binary MultiplicationOperator Multiplication left right
  Exponentiation left right -> binary ExponentiationOperator Exponentiation left right
  Equality left right -> binary EqualityOperator Equality left right
  Inequality left right -> binary InequalityOperator Inequality left right
  LessThan left right -> binary LessThanOperator LessThan left right
  LessThanOrEqual left right -> binary LessThanOrEqualOperator LessThanOrEqual left right
  GreaterThan left right -> binary GreaterThanOperator GreaterThan left right
  GreaterThanOrEqual left right -> binary GreaterThanOrEqualOperator GreaterThanOrEqual left right
  SuperEllipsisRange left right -> binary RangeOperator SuperEllipsisRange left right
  MapConcatenation left right -> binary ConcatenationOperator MapConcatenation left right
  EitherType left right -> binary EitherOperator EitherType left right
  FunctionTypeExpression left right -> binary FunctionTypeOperator FunctionTypeExpression left right
  MaybeThen left right -> binary MaybeThenOperator MaybeThen left right
  OptionalType child -> region [operand child, symbol OptionalOperator] Whole
  Plus child -> prefix AdditionOperator child
  Minus child -> prefix SubtractionOperator child
  Lookup child -> prefix LookupOperator child
  Coalization child -> prefix CoalizationOperator child
  MapAccess left right -> region
    [operand left, delimiter OpenBracket, operand right, delimiter CloseBracket] Whole
  _ -> spelledAtom
  where
    region pieces composition = SyntaxRegion expression (sum (map pieceWidth pieces))
      pieces composition (concatMap pieceCharacters pieces)
    atom spelling = region [Lexeme spelling] Whole
    spelledAtom = atom (renderSourceExpression expression)
    binary operator construct left right = region
      ([operand left] <> spaced operator <> [operand right])
      (Pair construct)
    prefix operator child = region [symbol operator, operand child] Whole
    phrase construct members = region (phrasePieces members) (Sequence construct)
    sequenceRegion members = enclosed OpenParenthesis CloseParenthesis (separated semicolon members)
    enclosed opening closing pieces = region ([delimiter opening] <> pieces <> [delimiter closing]) Whole
    operand = Operand . syntaxRegion
    delimiter = Lexeme . delimiterText
    semicolon = spaced SequentialOperator

symbol :: Operator -> Piece
symbol = Lexeme . sourceOperatorSpelling

spaced :: Operator -> [Piece]
spaced operator = [Layout Space, symbol operator, Layout Space]

separated :: [Piece] -> [Expression] -> [Piece]
separated _ [] = []
separated separator (first : remaining) =
  Operand (syntaxRegion first) : concatMap (\member -> separator <> [Operand (syntaxRegion member)]) remaining

phrasePieces :: [Expression] -> [Piece]
phrasePieces [] = []
phrasePieces (first : remaining) = piece first : go first remaining
  where
    piece LineBreak = Layout Break
    piece member = Operand (syntaxRegion member)
    go _ [] = []
    go previous (member : rest) = separator previous member <> [piece member] <> go member rest
    separator LineBreak _ = []
    separator _ LineBreak = []
    separator _ UnresolvedSyntaxLiteral {} = []
    separator _ _ = [Layout Space]

pieceWidth :: Piece -> Int
pieceWidth (Lexeme value) = length value
pieceWidth (Layout _) = 1
pieceWidth (Operand (SyntaxRegion _ width _ _ _)) = width

sourceCharacters :: SyntaxRegion -> [SourceCharacter]
sourceCharacters (SyntaxRegion _ _ _ _ characters) = characters

pieceCharacters :: Piece -> [SourceCharacter]
pieceCharacters (Lexeme value) = map Written value
pieceCharacters (Layout value) = [value]
pieceCharacters (Operand child) = sourceCharacters child

captureRegion :: SyntaxRegion -> Int -> Int -> Maybe Expression
captureRegion region start end = project region (start + leftSpace) (end - rightSpace)
  where
    selected = take (end - start) (drop start (sourceCharacters region))
    leftSpace = length (takeWhile spacing selected)
    rightSpace = length selected - length (dropWhileEnd spacing selected)
    spacing character = character == Space || character == Break

project :: SyntaxRegion -> Int -> Int -> Maybe Expression
project (SyntaxRegion expression width pieces composition _) start end
  | start >= end = Nothing
  | start == 0 && end == width = Just expression
  | otherwise = case composition of
      Whole -> Nothing
      _ -> gather 0 pieces >>= compose composition
  where
    gather _ [] = Just []
    gather offset (piece : remaining)
      | offset >= end = Just []
      | after <= start = gather after remaining
      | otherwise = (:) <$> takePiece offset after piece <*> gather after remaining
      where
        after = offset + pieceWidth piece
    takePiece offset after piece = case piece of
      Operand child -> Selected <$> project child (max 0 (start - offset)) (min end after - offset)
      Layout Break -> Just (Selected LineBreak)
      Layout _ -> Just Gap
      Lexeme _
        | start <= offset && end >= after -> Just Symbol
        | otherwise -> Nothing

data Selection = Selected Expression | Symbol | Gap

compose :: Composition -> [Selection] -> Maybe Expression
compose composition selected = case dropWhile isGap (dropWhileEnd isGap selected) of
  Selected first : rest
    | not (endsWithSymbol rest) -> case (composition, [value | Selected value <- rest]) of
        (_, []) -> Just first
        (Sequence construct, remaining) -> Just (construct (first : remaining))
        (Pair construct, [right]) -> Just (construct first right)
        _ -> Nothing
  _ -> Nothing
  where
    isGap Gap = True
    isGap _ = False
    endsWithSymbol values = case reverse values of
      Symbol : _ -> True
      _ -> False
