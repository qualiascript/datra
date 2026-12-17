-- | Compile function parameter syntax into the shared, default-bearing
-- argument schema used by both function calls and overload operators.
module Evaluation.FunctionArguments
  ( compileParameters
  , compileParametersWithGenerics
  , parameterBindings
  , parameterDomain
  , parameterPositionalDomain
  , prepareArguments
  , matchArguments
  , selectFunctionCandidate
  ) where

import Control.Applicative ((<|>))
import Control.Monad (when)
import Data.Foldable (toList)
import Data.List (find, nub)
import Data.Maybe (isNothing)
import DatraLanguage.AST
import DatraLanguage.Scoping
  ( dependentArgumentParts
  , domainGenericStaticNames
  )
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , PreparedFunctionDomain (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  )
import Evaluation.Error
  ( FunctionFailure (..)
  , InterpretingError (..)
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  )
import Evaluation.Identifier
  ( binderNameMatchesReference
  , evaluatedIdentifierNameAndUnderlying
  , makeBinderName
  , requirePublicOptionalBinder
  )
import Evaluation.Overload
import Evaluation.Value
  ( BinderName
  , InterpretedValue (interpretedScopeProtection)
  , MatchedNamedBinding
  )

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
  -> PreparedFunctionDomain (GenericBinder BinderName, InterpretedValue)
  -> Either InterpretingError ArgumentSchema
compileParametersWithGenerics evaluate domain =
  case preparedFunctionDomainKind domain of
    PreparedArgumentFunctionDomain ->
      unorderedArgumentSchema <$> traverse compileMember members
    PreparedScalarFunctionDomain
      | [PreparedOrdinaryFunctionDomainMember expressionValue] <- members ->
          compileWith expressionValue
    _ -> orderedArgumentSchema 2 <$> traverse compileMember members
  where
    members = preparedFunctionDomainMembers domain
    generics = map fst (toList domain)
    inferenceBoundary = preparedFunctionDomainKind domain == PreparedArgumentFunctionDomain

    compileMember member = case member of
      PreparedGenericFunctionDomainMember (binder, bound) -> do
        let isOptional = genericArgumentOptional (genericBinderArgument binder)
        when isOptional (requirePublicOptionalBinder (genericBinderNames binder))
        pure (genericArgumentSlotSchema (genericArgumentBinder binder
          (isOptional || not inferenceBoundary)) bound)
      PreparedOrdinaryFunctionDomainMember expressionValue ->
        compileWith expressionValue

    compileWith writtenValue =
      case writtenValue of
        parameter
          | Just (nameExpression, isOptional, annotation, given) <-
              dependentArgumentParts parameter
          , Just effective <- annotation <|> given -> do
              evaluatedType <- evaluate (DependentArgument nameExpression (Just effective))
              case evaluatedIdentifierNameAndUnderlying evaluatedType of
                Just (names, rawAnnotation) -> do
                  let binderName = makeBinderName names
                      annotationValue =
                        rawAnnotation
                          { interpretedScopeProtection =
                              interpretedScopeProtection rawAnnotation
                                <|> interpretedScopeProtection evaluatedType
                          }
                  when isOptional (requirePublicOptionalBinder binderName)
                  givenValue <- case annotation of
                    Just _ -> traverse evaluate given
                    Nothing -> pure (Just annotationValue)
                  pure (withEvidence
                    (argumentSlotSchemaWithExpression
                      (Just binderName) isOptional annotationValue effective givenValue))
                Nothing -> do
                  evaluated <-
                    if not isOptional && isNothing given
                      then pure evaluatedType
                      else evaluate parameter
                  pure (withEvidence (argumentSchemaFromValue evaluated))
        AtlasMap entries -> orderedArgumentSchema 2 <$> traverse compileWith entries
        MapSequence entries -> orderedArgumentSchema 2 <$> traverse compileWith entries
        ArgumentativeMap entries ->
          unorderedArgumentSchema <$> traverse compileWith entries
        _ -> do
          annotation <- evaluate writtenValue
          pure (withEvidence (argumentSchemaFromValue annotation))
      where
        withEvidence = genericEvidenceArgumentSchema (genericReferences writtenValue)

    genericReferences expressionValue = nub (go expressionValue)
      where
        go = visit []
        visit shadowed current = case current of
          IdentifierReference name
            | name `notElem` shadowed -> maybe [] (pure . genericBinderPosition)
                (find ((`binderNameMatchesReference` name) . genericBinderNames) generics)
          FunctionTypeExpression nestedDomain nestedCodomain ->
            let local = domainGenericStaticNames nestedDomain <> shadowed
            in visit local nestedDomain <> visit local nestedCodomain
          _ -> concatMap (visit shadowed) (expressionChildren current)

parameterBindings :: ArgumentSchema -> [(BinderName, InterpretedValue)]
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
  -> Either InterpretingError [MatchedNamedBinding]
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
