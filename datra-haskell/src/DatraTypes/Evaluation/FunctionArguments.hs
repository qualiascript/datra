-- | Compile function parameter syntax into the shared, default-bearing
-- argument schema used by both function calls and overload operators.
module Evaluation.FunctionArguments
  ( compileParameters
  , compileParametersWithGenerics
  , compileDependentParameter
  , parameterBindings
  , parameterDomain
  , parameterPositionalDomain
  , prepareArguments
  , matchArguments
  , selectFunctionCandidate
  ) where

import DatraLanguage.AST
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , PreparedFunctionDomain (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , genericBinders
  , genericLiteralNames
  )
import Data.Foldable (toList, traverse_)
import Data.List (find)
import Evaluation.Error
  ( FunctionFailure (..)
  , InterpretingError (..)
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  )
import Evaluation.Overload
import Evaluation.Value (GenericNameFamily (..), InterpretedValue, genericNameMember)

compileParameters
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError ArgumentSchema
compileParameters evaluate expressionValue =
  compileParametersWithGenerics evaluate
    (PreparedFunctionDomain PreparedScalarFunctionDomain
      [PreparedOrdinaryFunctionDomainMember expressionValue])

compileParametersWithGenerics
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> PreparedFunctionDomain (GenericBinder GenericNameFamily, InterpretedValue)
  -> Either InterpretingError ArgumentSchema
compileParametersWithGenerics evaluate domain =
  case preparedFunctionDomainKind domain of
    PreparedArgumentFunctionDomain -> do
      traverse_ validateArgumentativeMember members
      unorderedArgumentSchema <$> traverse (compileMember False) members
    PreparedScalarFunctionDomain
      | [PreparedOrdinaryFunctionDomainMember expressionValue] <- members ->
          compileWith False expressionValue
    _ -> orderedArgumentSchema 2 <$> traverse (compileMember True) members
  where
    members = preparedFunctionDomainMembers domain
    generics = map fst (toList domain)
    inferenceBoundary = preparedFunctionDomainKind domain == PreparedArgumentFunctionDomain

    compileMember allowPrivateOptional member = case member of
      PreparedGenericFunctionDomainMember (binder, bound) ->
        pure (genericArgumentSlotSchema (genericArgumentBinder binder
          (genericArgumentOptional (genericBinderArgument binder) || not inferenceBoundary)) bound)
      PreparedOrdinaryFunctionDomainMember expressionValue ->
        compileWith allowPrivateOptional expressionValue

    compileWith allowPrivateOptional writtenValue =
      case writtenValue of
        parameter
          | Just (name, annotation, given) <- namedParameter parameter ->
              withEvidence <$> parameterSlot (Just name) False annotation given
        optional
          | Just (operation, _) <- optionalIdentifierExpression optional
          , Just (name, annotation, given) <- namedParameter operation -> do
              validateOptionalName allowPrivateOptional name True
              withEvidence <$> parameterSlot (Just name) True annotation given
        AtlasMap entries -> orderedArgumentSchema 2 <$> traverse (compileWith True) entries
        MapSequence entries -> orderedArgumentSchema 2 <$> traverse (compileWith True) entries
        ArgumentativeMap entries -> do
          traverse_ validateArgumentativeMapName entries
          unorderedArgumentSchema <$> traverse (compileWith False) entries
        _ -> do
          annotation <- evaluate writtenValue
          pure (withEvidence (argumentSchemaFromValue annotation))
      where
        withEvidence = genericEvidenceArgumentSchema (genericReferences writtenValue)
    genericReferences expressionValue = nubBinderIds (go expressionValue)
      where
        go = visit []
        visit shadowed current = case current of
          IdentifierReference name
            | name `notElem` shadowed -> maybe [] (pure . genericBinderPosition)
                (find (genericNameMember (simpleIdentifierStringText name) . genericBinderNames) generics)
          FunctionTypeExpression nestedDomain nestedCodomain ->
            let nested = concatMap genericLiteralNames (genericBinders nestedDomain)
                local = nested <> shadowed
            in visit local nestedDomain <> visit local nestedCodomain
          _ -> concatMap (visit shadowed) (expressionChildren current)
        nubBinderIds [] = []
        nubBinderIds (binderId : remaining) =
          binderId : nubBinderIds (filter (/= binderId) remaining)
    validateOptionalName allowPrivate name optional
      | optional && not allowPrivate && isPrivateIdentifier name =
          Left (PrivateParameterCannotBeOptional name)
      | otherwise = Right ()
    validateArgumentativeMember member = case member of
      PreparedGenericFunctionDomainMember (binder, _) ->
        validateOptionalName False
          (genericNameRepresentative (genericBinderNames binder))
          (genericArgumentOptional (genericBinderArgument binder))
      PreparedOrdinaryFunctionDomainMember expressionValue ->
        validateArgumentativeMapName expressionValue
    validateArgumentativeMapName member =
      case member of
        optional
          | Just (operation, _) <- optionalIdentifierExpression optional
          , Just (name, _, _) <- namedParameter operation
          , isPrivateIdentifier name ->
              Left (PrivateParameterCannotBeOptional name)
        _ -> Right ()
    parameterSlot name optional annotation given = do
      annotationValue <- evaluate annotation
      argumentSlotSchema name optional annotationValue
        <$> traverse evaluate given

    namedParameter value = case value of
      DependentArgument nameExpression (Just annotation)
        | Just (SimpleIdentifierString name) <-
            literalIdentifierName nameExpression ->
              Just (name, annotation, Nothing)
      MapSpecification given (DependentArgument nameExpression annotation)
        | Just (SimpleIdentifierString name) <-
            literalIdentifierName nameExpression ->
              Just (name, maybe given id annotation, Just given)
      _ -> Nothing

compileDependentParameter
  :: String
  -> Bool
  -> InterpretedValue
  -> ArgumentSchema
compileDependentParameter name optional target =
  preparedDependentSlotArgumentSchema optional
    (prepareDependentSlot (Just name) target)

parameterBindings :: ArgumentSchema -> [(String, InterpretedValue)]
parameterBindings = argumentSchemaBindings

-- | The callable type intentionally excludes defaults. Defaults are behavior
-- of the function value, while its body and signature see the annotation.
parameterDomain
  :: ArgumentSchema
  -> Either InterpretingError InterpretedValue
parameterDomain = argumentSchemaDomain

parameterPositionalDomain :: ArgumentSchema -> InterpretedValue
parameterPositionalDomain = argumentSchemaPositionalDomain

prepareArguments
  :: ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
prepareArguments schema input =
  fst <$> overloadArgumentSchemaComplete schema input

matchArguments
  :: ArgumentSchema
  -> InterpretedValue
  -> Either InterpretingError [(String, InterpretedValue)]
matchArguments schema input =
  snd <$> overloadArgumentSchemaComplete schema input

-- | Select one successfully prepared function alternative and normalize the
-- overload failures that are meaningful at the call boundary. Ordinary type
-- mismatches remain a single function-applicability error; ambiguity and an
-- explicit skip of a required argument retain their stronger diagnostics.
selectFunctionCandidate
  :: [(candidate, Either InterpretingError prepared)]
  -> Either InterpretingError (candidate, prepared)
selectFunctionCandidate preparations =
  case
      [ (candidate, prepared)
      | (candidate, Right prepared) <- preparations
      ] of
    [candidate] -> Right candidate
    [] -> Left (normalizedFailure preparations)
    _ -> Left (FunctionEvaluationFailed AmbiguousFunctionSumApplication)
  where
    normalizedFailure attempts
      | any isAmbiguous attempts = FunctionEvaluationFailed
          AmbiguousFunctionArgumentBindings
      | Just failure <- firstCompletionFailure attempts = failure
      | otherwise = FunctionEvaluationFailed
          NoApplicableFunctionAlternative

    isAmbiguous (_, Left (OverloadError failure)) =
      overloadFailureIsAmbiguous failure
    isAmbiguous _ = False

    firstCompletionFailure [] = Nothing
    firstCompletionFailure
        ((_, Left failure@(OverloadError overloadFailure)) : remaining) =
      case overloadFailure of
        OverloadSkippedRequiredSlot -> Just failure
        OverloadMissingRequiredSlot -> Just failure
        _ -> firstCompletionFailure remaining
    firstCompletionFailure (_ : remaining) =
      firstCompletionFailure remaining
