-- | Shared 'GenericNameFamily' binder evaluation used by function preparation,
-- argument compilation, forward-reference validation, and closure analysis.
module Evaluation.GenericNames
  ( prepareGenericNameFamily
  , prepareGenericBindersWith
  , genericArgumentNameAccepts
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (evalStateT, state)
import Data.Char (ord)
import Data.List (find, nub)
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (genericArgumentName)
  , IdentifierExpression (..)
  , SimpleIdentifierString
  , simpleIdentifierStringText
  )
import DatraLanguage.Scoping (staticIdentifierNames)
import DatraTypes.FunctionType (GenericBinder (..), genericBinders)
import Evaluation.Construction (makeAsciiString)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error (InterpretingError (AmbiguousStringTemplate, InvalidAsciiStringCharacter))
import Evaluation.Specification.Composition (evaluatedStringNameImage)
import Evaluation.Specification.Decision (Decision (..), StringImage (..), mapDecision)
import Evaluation.Specification.String
  ( finiteStringFederationMembers
  , stringFederationRepresentative
  )
import Evaluation.Value (GenericNameFamily (..), InterpretedValue, genericNameMember)

-- | Evaluate a single generic binder's name expression into its semantic
-- 'GenericNameFamily'.
prepareGenericNameFamily
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> GenericArgument Expression
  -> Either InterpretingError GenericNameFamily
prepareGenericNameFamily evaluate argument = do
  let IdentifierExpressionBody name = genericArgumentName argument
  values <- evaluateNameParts name
  federation <- case traverse finiteStringFederationMembers values of
    Just parts -> traverse asciiStringChecked (nub (concat parts)) >>= unionNames
    Nothing -> unionNames values
  representative <- maybe (Left AmbiguousStringTemplate) Right
    (stringFederationRepresentative federation)
  let image = evaluatedStringNameImage federation
      names = image { selectStringImageMember = mapDecision (const ()) . selectStringImageMember image }
  case selectStringImageMember names representative of
    DecisionProved () -> pure (GenericNameFamily representative federation names)
    _ -> Left AmbiguousStringTemplate
  where
    evaluateNameParts expressionValue = case expressionValue of
      IdentifierExpression body -> evaluateNameParts body
      SyntaxBoundary body -> evaluateNameParts body
      EitherType left right -> (<>) <$> evaluateNameParts left <*> evaluateNameParts right
      _ -> pure <$> evaluate expressionValue

    asciiStringChecked value =
      case find ((>= 256) . ord) value of
        Just character -> Left (InvalidAsciiStringCharacter character)
        Nothing -> Right (makeAsciiString value)

    unionNames [] = Left AmbiguousStringTemplate
    unionNames (first : rest) = foldM makeEitherValue first rest

-- | Evaluate all generic binders of a function domain in left-to-right order,
-- assigning telescope positions monadically.
prepareGenericBindersWith
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError [GenericBinder GenericNameFamily]
prepareGenericBindersWith evaluate =
  (`evalStateT` 0) . traverse prepare . genericBinders
  where
    prepare argument = do
      position <- state (\current -> (current, current + 1))
      family <- lift (prepareGenericNameFamily evaluate argument)
      pure (GenericBinder position argument family)

-- | Decide whether a nested generic binder introduces @candidate@. Evaluates
-- the binder's 'GenericNameFamily' when possible, falling back conservatively
-- to its statically literal branches when evaluation depends on an unbound
-- outer generic.
genericArgumentNameAccepts
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> GenericArgument Expression
  -> SimpleIdentifierString
  -> Bool
genericArgumentNameAccepts evaluate argument candidate =
  case prepareGenericNameFamily evaluate argument of
    Right family -> genericNameMember (simpleIdentifierStringText candidate) family
    Left _ -> candidate `elem` staticIdentifierNames (genericArgumentName argument)
