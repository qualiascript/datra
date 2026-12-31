-- | Single hoisted authority for evaluating function-domain generic binder
-- names and traversing generic references with evaluated nested-generic
-- shadowing (covering dynamic, template, and multi-branch generic names).
module Evaluation.GenericNames
  ( prepareGenericBinders
  , collectGenericReferences
  , checkForwardGenericBoundReference
  ) where

import Data.List (find)
import Data.Monoid (First (..))
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , SimpleIdentifierString (..)
  , expressionChildren
  )
import DatraLanguage.Scoping (genericBinders, staticIdentifierNames)
import DatraLanguage.SlotIndex (indexedSlots)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , GenericBinderIndex
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Error
  ( InterpretingError (AmbiguousStringTemplate, ForwardGenericBoundReference)
  )
import Evaluation.Identifier
  ( binderNameDiagnosticLabel
  , binderNameMatchesReference
  , evaluateIdentifierHead
  )
import Evaluation.Value
  ( BinderName
  , InterpretedValue
  , NamedSlotBinding
  , makeBinderName
  , namedSlotBinder
  )

-- | Evaluate every generic introduction in a function domain once in telescope
-- order into its opaque 'NamedSlotBinding'.
prepareGenericBinders
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError [GenericBinder NamedSlotBinding]
prepareGenericBinders evaluate = traverse prepare . indexedSlots . genericBinders
  where
    prepare (slot, argument) = do
      mBinding <- evaluateIdentifierHead evaluate (genericArgumentName argument)
      binding <- maybe (Left AmbiguousStringTemplate) Right mBinding
      pure (GenericBinder slot argument binding)

-- | Single shared monoidal traversal tracking evaluated nested-function
-- generic binder shadowing. When a nested dynamic generic head depends on an
-- outer parameter not yet in scope, falls back to its static literal names.
foldGenericScoped
  :: Monoid m
  => (Expression -> Either InterpretingError InterpretedValue)
  -> ([BinderName] -> Expression -> Maybe m)
  -> Expression
  -> m
foldGenericScoped evaluate leaf = visit []
  where
    visit shadowed current
      | Just result <- leaf shadowed current = result
      | FunctionTypeExpression nestedDomain nestedCodomain <- current =
          let nextShadowed = nestedGenericBinderNames nestedDomain <> shadowed
          in visit nextShadowed nestedDomain <> visit nextShadowed nestedCodomain
      | otherwise = foldMap (visit shadowed) (expressionChildren current)

    nestedGenericBinderNames nestedDomain =
      concatMap binderNames (genericBinders nestedDomain)

    binderNames arg =
      case evaluateIdentifierHead evaluate (genericArgumentName arg) of
        Right (Just binding) -> [namedSlotBinder binding]
        _ ->
          [ makeBinderName (Strings.nonEmptyLangLiteral literal)
          | SimpleIdentifierString literal <- staticIdentifierNames (genericArgumentName arg)
          ]

isShadowed :: [BinderName] -> SimpleIdentifierString -> Bool
isShadowed shadowed name = any (`binderNameMatchesReference` name) shadowed

-- | Collect every enclosing 'GenericBinderIndex' referenced by an ordinary
-- domain expression (via either an inline 'GenericIntroductionExpression' or an
-- unshadowed 'IdentifierReference'), respecting evaluated nested generic
-- shadowing.
collectGenericReferences
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> [GenericBinder NamedSlotBinding]
  -> Expression
  -> Set GenericBinderIndex
collectGenericReferences evaluate generics = foldGenericScoped evaluate matchLeaf
  where
    matchLeaf _ (GenericIntroductionExpression intro) =
      Just $ maybe Set.empty (Set.singleton . genericBinderPosition)
        (find ((== intro) . genericBinderArgument) generics)
    matchLeaf shadowed (IdentifierReference name)
      | isShadowed shadowed name = Just Set.empty
      | otherwise =
          Just $ maybe Set.empty (Set.singleton . genericBinderPosition)
            (find ((`binderNameMatchesReference` name) . namedSlotBinder . genericBinderNames) generics)
    matchLeaf _ _ = Nothing

-- | Reject self or forward references in an ordered generic telescope.
-- Earlier binders are in scope; referencing the current or a later local
-- generic binder (when not shadowed by a nested function type's generic) fails
-- with 'ForwardGenericBoundReference'.
checkForwardGenericBoundReference
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> [GenericBinder NamedSlotBinding]
  -> Either InterpretingError ()
checkForwardGenericBoundReference evaluate = go
  where
    go [] = Right ()
    go remaining@(binder : later) =
      case genericArgumentBound (genericBinderArgument binder)
          >>= getFirst . foldGenericScoped evaluate (matchUnavailable remaining) of
        Just referenced ->
          Left (ForwardGenericBoundReference
            (binderNameDiagnosticLabel (namedSlotBinder (genericBinderNames binder)))
            referenced)
        Nothing -> go later

    matchUnavailable unavailable _ (GenericIntroductionExpression intro)
      | Just hit <- find ((== intro) . genericBinderArgument) unavailable =
          Just (First (Just (binderNameDiagnosticLabel (namedSlotBinder (genericBinderNames hit)))))
    matchUnavailable unavailable shadowed (IdentifierReference name@(SimpleIdentifierString text))
      | not (isShadowed shadowed name)
      , any ((`binderNameMatchesReference` name) . namedSlotBinder . genericBinderNames) unavailable =
          Just (First (Just (Strings.nonEmptyStringToText text)))
    matchUnavailable _ _ _ = Nothing
