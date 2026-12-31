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

import Data.Foldable (toList)
import Data.Set qualified as Set
import DatraLanguage.AST
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , PreparedFunctionDomain (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  )
import Evaluation.Error
  ( CallPreparationFailure (..)
  , FunctionFailure (..)
  , InterpretingError (..)
  )
import Evaluation.GenericNames (collectGenericReferences)
import Evaluation.Overload
import Evaluation.Value
  ( BinderName
  , InterpretedValue
  , MatchedArgumentBindings
  , NamedSlotBinding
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
  -> PreparedFunctionDomain (GenericBinder NamedSlotBinding, InterpretedValue)
  -> Either InterpretingError ArgumentSchema
compileParametersWithGenerics evaluate domain =
  case preparedFunctionDomainKind domain of
    PreparedArgumentFunctionDomain ->
      unorderedArgumentSchema <$> traverse compileMember members
    PreparedConcatenatedFunctionDomain ->
      concatenatedArgumentSchema <$> traverse compileConcatMember members
    PreparedScalarFunctionDomain
      | [PreparedOrdinaryFunctionDomainMember expressionValue] <- members ->
          compileWith expressionValue
    _ -> orderedArgumentSchema <$> traverse compileMember members
  where
    members = preparedFunctionDomainMembers domain
    generics = map fst (toList domain)

    compileMember member = case member of
      PreparedGenericFunctionDomainMember (binder, bound) ->
        pure (genericArgumentSlotSchema
          (genericArgumentBinder (preparedFunctionDomainKind domain) binder)
          bound)
      PreparedOrdinaryFunctionDomainMember expressionValue ->
        compileWith expressionValue

    compileConcatMember member = case member of
      PreparedGenericFunctionDomainMember (binder, bound) ->
        pure (genericArgumentSlotSchema
          (genericArgumentBinder (preparedFunctionDomainKind domain) binder)
          bound)
      PreparedOrdinaryFunctionDomainMember expressionValue ->
        compileProjected expressionValue

    compileWith writtenValue =
      case writtenValue of
        DeclarationExpression declaration
          | Just (headExpr, body) <- unmodifiedDeclaration declaration -> do
              let (slotExpr, effective, evalGiven, evalFallback) =
                    case body of
                      DeclaredType ann -> (writtenValue, ann, const (pure Nothing), pure)
                      DeclaredValue val -> (writtenValue, val, pure . Just, pure)
                      DeclaredTypedValue ann val ->
                        ( DeclarationExpression (declareType headExpr ann)
                        , ann
                        , const (Just <$> evaluate val)
                        , const (evaluate writtenValue)
                        )
              evaluatedType <- evaluate slotExpr
              case extractSlotFromValue evaluatedType of
                Just (binding, annotationValue, _) -> do
                  givenValue <- evalGiven annotationValue
                  pure (withEvidence
                    (argumentSlotSchemaWithExpression
                      binding annotationValue effective givenValue))
                Nothing -> do
                  evaluated <- evalFallback evaluatedType
                  pure (withEvidence (argumentSchemaFromValue evaluated))
        AtlasMap entries -> orderedArgumentSchema <$> traverse compileWith entries
        ArgumentativeMap entries ->
          unorderedArgumentSchema <$> traverse compileWith entries
        MapConcatenation left right ->
          concatenatedArgumentSchema <$> traverse compileProjected [left, right]
        _ -> do
          annotation <- evaluate writtenValue
          pure (withEvidence (argumentSchemaFromValueWithExpression (Just writtenValue) annotation))
      where
        withEvidence =
          genericEvidenceArgumentSchema
            (Set.toList (collectGenericReferences evaluate generics writtenValue))

    compileProjected writtenValue = case writtenValue of
      DeclarationExpression {} -> compileWith writtenValue
      AtlasMap {} -> compileWith writtenValue
      ArgumentativeMap {} -> compileWith writtenValue
      MapConcatenation {} -> compileWith writtenValue
      _ -> do
        annotation <- evaluate writtenValue
        pure $
          genericEvidenceArgumentSchema
            (Set.toList (collectGenericReferences evaluate generics writtenValue))
            (projectedArgumentSchemaWithExpression (Just writtenValue) annotation)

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
  -> Either InterpretingError MatchedArgumentBindings
matchArguments schema input =
  snd <$> overloadArgumentSchemaComplete schema input

-- | Select one successfully prepared function alternative. Any hard failure
-- (lexical, shadowing, undecidability, private-name violation) aborts
-- immediately rather than being hidden behind a competing alternative. When no
-- alternative matches, ambiguity and required-slot completion failures take
-- precedence over generic 'NoApplicableFunctionAlternative'.
selectFunctionCandidate
  :: [(candidate, Either CallPreparationFailure prepared)]
  -> Either InterpretingError (candidate, prepared)
selectFunctionCandidate preparations =
  case [failure | (_, Left (CallHardFailure failure)) <- preparations] of
    failure : _ -> Left failure
    [] -> case [(candidate, prepared) | (candidate, Right prepared) <- preparations] of
      [candidate] -> Right candidate
      [] -> Left (normalizedFailure [err | (_, Left err) <- preparations])
      _ -> Left (FunctionEvaluationFailed AmbiguousFunctionSumApplication)
  where
    normalizedFailure failures
      | any isAmbiguous failures =
          FunctionEvaluationFailed AmbiguousFunctionArgumentBindings
      | failure : _ <- [f | CallAlternativeIncomplete f <- failures] =
          OverloadError failure
      | otherwise = FunctionEvaluationFailed NoApplicableFunctionAlternative

    isAmbiguous CallAlternativeAmbiguous = True
    isAmbiguous _ = False
