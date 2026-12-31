-- | Expression-block values, origins, closures, and block-scope views.
module Evaluation.Value.Block
  ( makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , makeExpressionBlockClosure
  , blockDeclarationsScope
  , blockResultScope
  , makeExpressionBlockOrigin
  , makeLiveExpressionBlock
  , makeClosedExpressionBlock
  , foldEvaluatedExpressionBlock
  , evaluatedExpressionBlockClosure
  , evaluatedExpressionBlockSource
  , evaluatedExpressionBlockInputs
  , evaluatedExpressionBlockProviders
  , expressionBlockTypeValue
  , interpretedExpressionBlock
  ) where

import DatraLanguage.AST (Expression)
import DatraLanguage.DependentDeclaration (BlockEntry)
import DatraTypes.ExpressionBlock (ExpressionBlock)
import Evaluation.Value.Semantics (ValueSemantics (..))
import Evaluation.Value.Types

makeExpressionBlockValue :: ExpressionBlock -> InterpretedValue
makeExpressionBlockValue block = makeEvaluatedExpressionBlockValue
  (makeClosedExpressionBlock block [] [])

makeExpressionBlockClosure
  :: ExpressionBlock
  -> [ScopedDependentDeclaration]
  -> [OpenedDeclarationProvider]
  -> EvaluatedExpressionBlockClosure
makeExpressionBlockClosure = EvaluatedExpressionBlockClosure

blockDeclarationsScope :: BlockScopes scope -> scope
blockDeclarationsScope (SharedBlockScope scope) = scope
blockDeclarationsScope (SplitBlockScopes declarationsScope _) = declarationsScope

blockResultScope :: BlockScopes scope -> scope
blockResultScope (SharedBlockScope scope) = scope
blockResultScope (SplitBlockScopes _ resultScope) = resultScope

makeExpressionBlockOrigin
  :: BlockScopes Scope
  -> [BlockEntry Expression]
  -> Expression
  -> EvaluatedExpressionBlockOrigin
makeExpressionBlockOrigin = EvaluatedExpressionBlockOrigin

makeLiveExpressionBlock
  :: EvaluatedExpressionBlockOrigin
  -> Maybe EvaluatedExpressionBlockClosure
  -> EvaluatedExpressionBlock
makeLiveExpressionBlock = LiveExpressionBlock

makeClosedExpressionBlock
  :: ExpressionBlock
  -> [ScopedDependentDeclaration]
  -> [OpenedDeclarationProvider]
  -> EvaluatedExpressionBlock
makeClosedExpressionBlock source inputs providers =
  ClosedExpressionBlock (EvaluatedExpressionBlockClosure source inputs providers)

foldEvaluatedExpressionBlock
  :: (EvaluatedExpressionBlockOrigin -> a)
  -> (EvaluatedExpressionBlockClosure -> a)
  -> EvaluatedExpressionBlock
  -> a
foldEvaluatedExpressionBlock onLive onClosed block = case block of
  LiveExpressionBlock origin _ -> onLive origin
  ClosedExpressionBlock closure -> onClosed closure

evaluatedExpressionBlockClosure
  :: EvaluatedExpressionBlock
  -> Maybe EvaluatedExpressionBlockClosure
evaluatedExpressionBlockClosure block = case block of
  LiveExpressionBlock _ closure -> closure
  ClosedExpressionBlock closure -> Just closure

evaluatedExpressionBlockSource :: EvaluatedExpressionBlock -> Maybe ExpressionBlock
evaluatedExpressionBlockSource =
  fmap blockClosureSource . evaluatedExpressionBlockClosure

evaluatedExpressionBlockInputs :: EvaluatedExpressionBlock -> [ScopedDependentDeclaration]
evaluatedExpressionBlockInputs =
  maybe [] blockClosureInputs . evaluatedExpressionBlockClosure

evaluatedExpressionBlockProviders :: EvaluatedExpressionBlock -> [OpenedDeclarationProvider]
evaluatedExpressionBlockProviders =
  maybe [] blockClosureProviders . evaluatedExpressionBlockClosure

makeEvaluatedExpressionBlockValue :: EvaluatedExpressionBlock -> InterpretedValue
makeEvaluatedExpressionBlockValue block = makeOpaqueSingletonValue
  (ExpressionBlockForm block)
  blockSemantics
  where
    blockSemantics = case evaluatedExpressionBlockClosure block of
      Nothing -> UnresolvedExpressionBlockSemantics
      Just closure -> ExpressionBlockSemantics
        (blockClosureSource closure)
        (equalityInputs closure)
    equalityInputs closure
      | null (blockClosureProviders closure) =
          traverse evaluatedInputSemantics (blockClosureInputs closure)
      | otherwise = Nothing

-- | The Datra value denoting the family of all closed expression blocks.
-- Source spelling is supplied only when the ordinary @_ExpressionBlock@
-- declaration applies the narrow @val@ capability.
expressionBlockTypeValue :: InterpretedValue
expressionBlockTypeValue = makeOpenTypeValue
  ExpressionBlockTypeForm
  ExpressionBlockTypeSemantics

interpretedExpressionBlock :: InterpretedValue -> Maybe EvaluatedExpressionBlock
interpretedExpressionBlock value = case valueSourceForm value of
  ExpressionBlockForm block -> Just block
  DependentDeclarationValueForm decl ->
    interpretedExpressionBlock (declarationEffectivePayload decl)
  _ -> Nothing
