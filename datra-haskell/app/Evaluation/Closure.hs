-- | Pure structural closure collection over expressions and expression blocks.
-- Captures are executable Datra declarations, not snapshots of an ambient scope.
module Evaluation.Closure
  ( DependencyPath
  , CaptureScoping (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , DependencyLookup (..)
  , SelfClosureTarget (..)
  , Resolver (..)
  , BlockClosureTarget (..)
  , FunctionClosureTarget (..)
  , FunctionBlockClosure (..)
  , closeExpressionBlockWith
  , closeFunctionBlock
  ) where

import Control.Monad (unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.State.Strict (State, evalStateT, get, modify', put, runState, state)
import Data.List (findIndex)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isNothing)
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt, ContextualThis)
  , contextualAccessRole
  , contextualPrivateName
  , contextualSurfaceName
  )
import DatraLanguage.IdentifierExpression (mapIdentifierExpression)
import DatraLanguage.Scoping
  ( ChildScope (..)
  , declarationHasCaptures
  , declarationStaticNames
  , dependentArgumentParts
  , staticIdentifierNames
  , traverseScopedDeclaration
  , traverseScopedExpressionChildren
  )
import DatraTypes
  ( Decision (..)
  , EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue)
  , EvaluatedExpressionBlockClosure (..)
  , GenericNameFamily
  , InterpretedValue
  , NameDomain
  , SelfRecursion (..)
  , StringImage (..)
  , concatNameDomain
  , decideAny
  , decideNameDomainImageOverlap
  , decideNameDomainOverlap
  , evaluatedNameDomain
  , finiteNameDomainKeys
  , genericNameMember
  , literalNameDomain
  , makeBlockFunctionSource
  , makeExpressionBlock
  , mapDecision
  , selectNameDomainMember
  , selectStringImageMember
  , specifyValues
  , unionNameDomain
  , unknownNameDomain
  , valuedNaturalRangeValue
  )
import DatraTypes.Closure
import DatraTypes.FunctionType (functionTypeIdentifiers, traverseFunctionTypeGenerics)
import DatraTypes.Scope (DeclarationOccurrence, OpenedDeclarationProvider (..), ScopedDependentDeclaration (..))
import Evaluation.Declaration.Admission (DeclarationNameAlternative (..), DeclarationNameAlternatives (..))
import Evaluation.Scope (scopedDependentDeclarationEvaluatedImplementation)
import Numeric.Natural (Natural)

data SelfRecursionAnalysis
  = AnalyzedNonRecursive
  | AnalyzedSelfRecursive
  | AnalyzedSelfRecursionUndecidable (Maybe Expression)
  deriving (Eq, Show)

combineSelfRecursionAnalysis
  :: SelfRecursionAnalysis
  -> SelfRecursionAnalysis
  -> SelfRecursionAnalysis
combineSelfRecursionAnalysis AnalyzedSelfRecursive _ = AnalyzedSelfRecursive
combineSelfRecursionAnalysis _ AnalyzedSelfRecursive = AnalyzedSelfRecursive
combineSelfRecursionAnalysis u@(AnalyzedSelfRecursionUndecidable _) _ = u
combineSelfRecursionAnalysis _ u@(AnalyzedSelfRecursionUndecidable _) = u
combineSelfRecursionAnalysis AnalyzedNonRecursive AnalyzedNonRecursive = AnalyzedNonRecursive

data ContextualDepths = ContextualDepths !Natural !Natural

emptyContextualDepths :: ContextualDepths
emptyContextualDepths = ContextualDepths 0 0

contextualDepth :: ContextualRole -> ContextualDepths -> Natural
contextualDepth ContextualThis (ContextualDepths thisDepth _) = thisDepth
contextualDepth ContextualIt (ContextualDepths _ itDepth) = itDepth

pushContextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepths
pushContextualDepth ContextualThis (ContextualDepths thisDepth itDepth) =
  ContextualDepths (thisDepth + 1) itDepth
pushContextualDepth ContextualIt (ContextualDepths thisDepth itDepth) =
  ContextualDepths thisDepth (itDepth + 1)

data BoundName
  = LexicalBound String (Maybe InterpretedValue)
  | GenericNameBound GenericNameFamily (Maybe InterpretedValue)
  | NameDomainBound NameDomain
  | LocalDeclarationBranchBound (IdentifierExpression Expression)
  | DeclarationProviderBound

data ClosureEnv = ClosureEnv
  { envActive :: [DeclarationOccurrence]
  , envSelf :: Maybe SelfClosureTarget
  , envResolver :: Resolver
  , envBound :: [BoundName]
  , envContextualDepths :: ContextualDepths
  , envOpenedUnknownProvider :: Bool
  }

data ClosureState = ClosureState
  { closureSelfAnalysis :: SelfRecursionAnalysis
  , closureRequiresLiveScope :: Bool
  , closureCollected :: [(DeclarationOccurrence, DependentDeclaration Expression Expression)]
  , closureEvaluatedInputs :: [ScopedDependentDeclaration]
  , closureOpenedProviders :: [OpenedDeclarationProvider]
  }

emptyClosureState :: ClosureState
emptyClosureState = ClosureState AnalyzedNonRecursive False [] [] []

type CloseM = ReaderT ClosureEnv (State ClosureState)

closeFunctionBlock :: FunctionClosureTarget -> FunctionBlockClosure
closeFunctionBlock target =
  let ((closedDomain, closedCodomain, closedEntries, closedResult), finalState) =
        runState (runReaderT closeParts initialEnv) emptyClosureState
  in case closureSelfAnalysis finalState of
      AnalyzedSelfRecursionUndecidable offending ->
        UndecidableFunctionSelfRecursion offending
      AnalyzedSelfRecursive ->
        finish finalState closedDomain closedCodomain closedEntries closedResult SelfRecursive
      AnalyzedNonRecursive ->
        finish finalState closedDomain closedCodomain closedEntries closedResult NonRecursive
  where
    blockTarget = functionClosureBlock target
    initialEnv = ClosureEnv
      { envActive = []
      , envSelf = functionClosureSelf target
      , envResolver = functionClosureSignatureResolver target
      , envBound = []
      , envContextualDepths = emptyContextualDepths
      , envOpenedUnknownProvider = False
      }
    closeParts = do
      (closedDomain, closedCodomain, genericBound) <- closeFunctionSignature
        (functionClosureGenerics target)
        (functionClosureDomain target)
        (functionClosureCodomain target)
      let paramBound =
            [ LexicalBound name mVal
            | (name, mVal) <- functionClosureParameters target
            ]
      (closedEntries, closedResult) <- withBound (paramBound <> genericBound) $
        withContextual ContextualIt (closeBlock blockTarget)
      pure (closedDomain, closedCodomain, closedEntries, closedResult)

    finish finalState closedDomain closedCodomain closedEntries closedResult selfRec
      | closureRequiresLiveScope finalState || not (null (closureOpenedProviders finalState)) =
          UnresolvedFunctionBlock selfRec
      | otherwise =
          let closedBlock = makeExpressionBlock
                (map snd (closureCollected finalState))
                closedEntries
                closedResult
              closedSignature = FunctionTypeExpression closedDomain closedCodomain
              source = makeBlockFunctionSource selfRec closedSignature closedBlock
          in ClosedFunctionBlock source (closureEvaluatedInputs finalState)

closeExpressionBlockWith :: BlockClosureTarget -> Maybe EvaluatedExpressionBlockClosure
closeExpressionBlockWith target =
  let ((closedDeclarations, closedYielded), finalState) =
        runState (runReaderT (closeBlock target) initialEnv) emptyClosureState
  in if closureRequiresLiveScope finalState
      then Nothing
      else Just $ EvaluatedExpressionBlockClosure
        (makeExpressionBlock
          (map snd (closureCollected finalState))
          closedDeclarations
          closedYielded)
        (closureEvaluatedInputs finalState)
        (closureOpenedProviders finalState)
  where
    initialEnv = ClosureEnv
      { envActive = []
      , envSelf = Nothing
      , envResolver = blockClosureDeclarationsResolver target
      , envBound = []
      , envContextualDepths = emptyContextualDepths
      , envOpenedUnknownProvider = False
      }

-- | Close a function signature's generic telescope in runtime order: each
-- generic binder's name closes in the enclosing scope, its upper bound sees
-- strictly earlier generic binders, and ordinary domain annotations and
-- codomain see all generic binders (never ordinary parameter names).
closeFunctionSignature
  :: [(GenericNameFamily, Maybe InterpretedValue)]
  -> Expression
  -> Expression
  -> CloseM (Expression, Expression, [BoundName])
closeFunctionSignature preEvaluatedGenerics domain codomain = do
  enclosingBound <- asks envBound
  enclosingDepths <- asks envContextualDepths
  (closedDomain, closedCodomain, (fullBound, _)) <-
    evalStateT
      (traverseFunctionTypeGenerics
        extendGeneric
        applyChildScope
        visitInScope
        (enclosingBound, enclosingDepths)
        domain
        codomain)
      preEvaluatedGenerics
  let addedGenerics = take (length fullBound - length enclosingBound) fullBound
  pure (closedDomain, closedCodomain, addedGenerics)
  where
    extendGeneric arg (boundSoFar, depths) = do
      mPre <- state $ \remaining -> case remaining of
        (first : rest) -> (Just first, rest)
        [] -> (Nothing, [])
      case mPre of
        Just (family, mVal) ->
          pure (GenericNameBound family mVal : boundSoFar, depths)
        Nothing -> lift $ do
          resolver <- asks envResolver
          let IdentifierExpressionBody nameExpr = genericArgumentName arg
              mFamily = if exprMentionsBound nameExpr boundSoFar
                then Nothing
                else resolveGenericBinder resolver arg
              extra = case mFamily of
                Just family -> [GenericNameBound family Nothing]
                Nothing ->
                  [ LexicalBound (simpleIdentifierStringText s) Nothing
                  | s <- staticIdentifierNames (genericArgumentName arg)
                  ]
          pure (extra <> boundSoFar, depths)

    applyChildScope childScope (boundSoFar, depths) =
      ( childScopeBounds childScope <> boundSoFar
      , foldr pushContextualDepth depths (childScopeContextualRoles childScope)
      )

    visitInScope (boundNow, depthsNow) expr =
      lift $ local (\env -> env { envBound = boundNow, envContextualDepths = depthsNow })
        (closeExpr expr)

closeBlock
  :: BlockClosureTarget
  -> CloseM ([DependentDeclaration Expression Expression], Expression)
closeBlock target = do
  (closedItems, resultBound) <- withResolver (blockClosureDeclarationsResolver target) $
    withContextual ContextualThis $
      closeBlockItems (map BlockDecl (blockClosureDeclarations target))
  let closedEntries = [decl | BlockDecl decl <- closedItems]
  closedResult <- withResolver (blockClosureResultResolver target) $
    withContextual ContextualThis $
      withBound resultBound (closeExpr (blockClosureYielded target))
  pure (closedEntries, closedResult)

closeExpr :: Expression -> CloseM Expression
closeExpr expression
  -- 1. Static contextual accessor (_this d / _it d) checked before local shadowing.
  | Just (role, depth) <- contextualAccessRole expression = do
      depths <- asks envContextualDepths
      if depth < contextualDepth role depths
        then pure expression
        else do
          markRequiresLiveScope
          when (role == ContextualThis) (markUndecidableIfSelfInThisFrame expression)
          pure expression
  -- 2. Dynamic contextual accessor (_this k / _it k) checked before local shadowing.
  | FunctionApplication fn arg <- expression
  , Just role <- bareContextualPrivateRole fn = do
      closedArg <- closeExpr arg
      depths <- asks envContextualDepths
      let localDepth = contextualDepth role depths
      within <- depthProvedWithin localDepth arg
      unless within $ do
        markRequiresLiveScope
        when (role == ContextualThis) (markUndecidableIfSelfInThisFrame expression)
      pure (FunctionApplication fn closedArg)
  -- 3. Bare private contextual function (_this / _it) checked before local shadowing.
  | Just role <- bareContextualPrivateRole expression = do
      markRequiresLiveScope
      when (role == ContextualThis) (markUndecidableIfSelfInThisFrame expression)
      pure expression
  -- 4. Dynamic lookup (?operand): analyze via NameDomain and collect finite keys.
  | Lookup operand <- expression = closeLookup expression operand
  -- 5. Nested function block ((domain -> codomain) (do ...)): bind generics,
  --    ordinary parameters, ContextualIt, and ContextualThis without double-counting BlockCapture.
  | FunctionApplication sigExpr (DeclarationBranchApplication ref captures) <- expression
  , Just (domain, codomain, wrapSig) <- unwrapFunctionType sigExpr = do
      resolver <- asks envResolver
      if isExpressionBlockBranch resolver ref
        then closeNestedFunctionBlock domain codomain wrapSig ref captures
        else closeChildren expression
  -- 6. Nested FunctionTypeExpression: traverse generic telescope semantically.
  | FunctionTypeExpression domain codomain <- expression = do
      (closedDomain, closedCodomain, _) <- closeFunctionSignature [] domain codomain
      pure (FunctionTypeExpression closedDomain closedCodomain)
  -- 7. Static qualified path (M.f, M.N.f): capture only root, inspect tail lazily.
  | Just path@(_ :| tailNames) <- referencePath expression
  , not (null tailNames) = closeStaticPath expression path
  -- 8. Direct outer _this d . member: allow disjoint static member refutation.
  | ScopedExpression source body <- expression
  , Just (ContextualThis, depth) <- contextualAccessRole source
  , IdentifierReference (SimpleIdentifierString memberName) <- stripSyntaxBoundary body = do
      depths <- asks envContextualDepths
      let localDepth = contextualDepth ContextualThis depths
      if depth < localDepth
        then pure expression
        else do
          markRequiresLiveScope
          checkContextualThisMember expression (depth == localDepth) memberName
          pure expression
  -- 9. Dynamic provider static member ((getMod ()).f): do not outer-capture f.
  | ScopedExpression source body <- expression
  , IdentifierReference (SimpleIdentifierString memberName) <- stripSyntaxBoundary body = do
      closedSource <- closeExpr source
      checkDynamicScopedMember expression memberName
      pure (ScopedExpression closedSource body)
  -- 10. Compound ScopedExpression (M@body): preserve provider boundary.
  | ScopedExpression source body <- expression = do
      closedSource <- closeExpr source
      let isBranchBody = case stripSyntaxBoundary body of
            DeclarationBranchApplication {} -> True
            DeclarationBranchExpression {} -> True
            _ -> False
      closedBody <- local (\env -> env
        { envBound = DeclarationProviderBound : envBound env
        , envOpenedUnknownProvider = envOpenedUnknownProvider env || not isBranchBody
        }) (closeExpr body)
      pure (ScopedExpression closedSource closedBody)
  -- 11. Bare identifier reference: local explicit binding -> local contextual ->
  --     outer contextual -> free dependency resolution.
  | IdentifierReference (SimpleIdentifierString name) <- expression = do
      closeIdentifierReference expression name
      pure expression
  | otherwise = closeChildren expression

closeIdentifierReference :: Expression -> String -> CloseM ()
closeIdentifierReference expression name = do
  explicit <- isExplicitlyBound name
  unless explicit $ do
    localCtx <- isLocalContextualSurface name
    unless localCtx $ do
      resolver <- asks envResolver
      case resolveContextualRole resolver name of
        Just role -> do
          depths <- asks envContextualDepths
          when (contextualDepth role depths == 0) $ do
            markRequiresLiveScope
            when (role == ContextualThis) (markUndecidableIfSelfInThisFrame expression)
        Nothing -> resolveFreeName expression name

resolveFreeName :: Expression -> String -> CloseM ()
resolveFreeName expression name = do
  inUnknownProvider <- asks envOpenedUnknownProvider
  if inUnknownProvider
    then do
      markRequiresLiveScope
      checkSelectorAgainstSelf expression name
    else do
      resolver <- asks envResolver
      case resolveName resolver name of
        DependencyResolved (SourceDependency dependency) -> collectDependency dependency
        DependencyResolved (EvaluatedDependency dependency) -> retainEvaluatedDependency dependency
        DependencyResolved DefinitionReference -> pure ()
        DependencyAbsent -> pure ()
        DependencyDeferred -> do
          markRequiresLiveScope
          checkSelectorAgainstSelf expression name

closeStaticPath :: Expression -> DependencyPath -> CloseM Expression
closeStaticPath expression path@(rootName :| tailNames) = do
  let memberName = last tailNames
  explicitRoot <- isExplicitlyBound rootName
  localCtxRoot <- if explicitRoot then pure False else isLocalContextualSurface rootName
  if explicitRoot
    then checkDynamicScopedMember expression memberName
    else if localCtxRoot
      then do
        memberLocal <- isExplicitlyBound memberName
        unless memberLocal $ checkSelectorAgainstSelf expression memberName
      else do
        resolver <- asks envResolver
        case resolveContextualRole resolver rootName of
          Just role -> do
            markRequiresLiveScope
            if role == ContextualThis
              then checkContextualThisMember expression True memberName
              else checkSelectorAgainstSelf expression memberName
          Nothing -> do
            resolveFreeName expression rootName
            mSelf <- asks envSelf
            case mSelf of
              Nothing -> pure ()
              Just selfTarget -> case resolveStaticPath resolver path of
                DependencyResolved (SourceDependency dep) ->
                  when (dependencyKey dep == selfClosureOccurrence selfTarget)
                    (recordSelfAnalysis AnalyzedSelfRecursive)
                DependencyResolved (EvaluatedDependency scoped) ->
                  when (scopedDeclarationOccurrence scoped == selfClosureOccurrence selfTarget)
                    (recordSelfAnalysis AnalyzedSelfRecursive)
                DependencyResolved DefinitionReference -> pure ()
                DependencyAbsent -> pure ()
                DependencyDeferred ->
                  checkSelectorAgainstSelf expression memberName
  pure expression

closeLookup :: Expression -> Expression -> CloseM Expression
closeLookup expression operand = do
  closedOperand <- closeExpr operand
  queryDomain <- expressionNameDomain [] operand
  mSelf <- asks envSelf
  case mSelf of
    Just selfTarget | selfClosureInScope selfTarget -> do
      analysis <- analyzeLookupAgainstSelf expression queryDomain selfTarget
      recordSelfAnalysis analysis
    _ -> pure ()
  case finiteNameDomainKeys queryDomain of
    Just keys -> mapM_ resolveFiniteKey keys
    Nothing -> markRequiresLiveScope
  pure (Lookup closedOperand)
  where
    resolveFiniteKey key = do
      explicit <- isExplicitlyBound key
      unless explicit $ do
        localCtx <- isLocalContextualSurface key
        unless localCtx $ do
          resolver <- asks envResolver
          case resolveContextualRole resolver key of
            Just role -> do
              depths <- asks envContextualDepths
              when (contextualDepth role depths == 0) $ do
                markRequiresLiveScope
                when (role == ContextualThis) (markUndecidableIfSelfInThisFrame expression)
            Nothing -> resolveFreeName expression key

analyzeLookupAgainstSelf
  :: Expression
  -> NameDomain
  -> SelfClosureTarget
  -> CloseM SelfRecursionAnalysis
analyzeLookupAgainstSelf expression queryDomain selfTarget = do
  results <- traverse checkAlternative
    (declarationNameAlternativeEntries (selfClosureAlternatives selfTarget))
  pure (foldr combineSelfRecursionAnalysis AnalyzedNonRecursive results)
  where
    checkAlternative alt =
      case decideNameDomainOverlap queryDomain (nameAlternativeSkeleton alt) of
        DecisionRefuted -> pure AnalyzedNonRecursive
        DecisionProved witness
          | finiteNameDomainKeys (nameAlternativeSkeleton alt) == Just [witness] -> do
              shadowed <- isNameShadowedLocally witness
              if not shadowed
                then pure AnalyzedSelfRecursive
                else refineAlternative alt
        _ -> refineAlternative alt

    refineAlternative alt = case preparedNameImage alt of
      Left _ -> pure (AnalyzedSelfRecursionUndecidable (Just expression))
      Right image -> case decideNameDomainImageOverlap queryDomain image of
        DecisionRefuted -> pure AnalyzedNonRecursive
        DecisionProved (witness, (), _) -> do
          shadowed <- isNameShadowedLocally witness
          if not shadowed
            then pure AnalyzedSelfRecursive
            else checkUnshadowedOverlap image
        DecisionUndecidable -> checkUnshadowedOverlap image

    checkUnshadowedOverlap image =
      case (finiteNameDomainKeys queryDomain, finiteStringImageKeys image) of
        (Just queryKeys, _) -> do
          unshadowed <- filterM' (fmap not . isNameShadowedLocally) queryKeys
          pure $ foldr combineSelfRecursionAnalysis AnalyzedNonRecursive
            [ case selectStringImageMember image key of
                DecisionProved _ -> AnalyzedSelfRecursive
                DecisionRefuted -> AnalyzedNonRecursive
                DecisionUndecidable -> AnalyzedSelfRecursionUndecidable (Just expression)
            | key <- unshadowed
            ]
        (Nothing, Just selfKeys) -> do
          unshadowed <- filterM' (fmap not . isNameShadowedLocally) selfKeys
          pure $ foldr combineSelfRecursionAnalysis AnalyzedNonRecursive
            [ case selectNameDomainMember queryDomain key of
                DecisionProved () -> AnalyzedSelfRecursive
                DecisionRefuted -> AnalyzedNonRecursive
                DecisionUndecidable -> AnalyzedSelfRecursionUndecidable (Just expression)
            | key <- unshadowed
            ]
        (Nothing, Nothing) ->
          pure (AnalyzedSelfRecursionUndecidable (Just expression))

expressionNameDomain :: [DeclarationOccurrence] -> Expression -> CloseM NameDomain
expressionNameDomain visited expr = case expr of
  SyntaxBoundary inner -> expressionNameDomain visited inner
  AsciiStringLiteral literal -> pure (literalNameDomain literal)
  StringTemplate parts -> do
    partDomains <- traverse
      (\(StringTemplateInterpolation inner) -> expressionNameDomain visited inner)
      (NonEmpty.toList parts)
    pure (foldr concatNameDomain (literalNameDomain "") partDomains)
  MapConcatenation left right ->
    concatNameDomain
      <$> expressionNameDomain visited left
      <*> expressionNameDomain visited right
  EitherType left right ->
    unionNameDomain
      <$> expressionNameDomain visited left
      <*> expressionNameDomain visited right
  Conditional _ consequent alternative ->
    unionNameDomain
      <$> expressionNameDomain visited consequent
      <*> expressionNameDomain visited alternative
  IdentifierReference (SimpleIdentifierString name) -> do
    bound <- asks envBound
    case lookupBoundValue name bound of
      Just (Just val) -> pure (evaluatedNameDomain val)
      Just Nothing -> pure unknownNameDomain
      Nothing -> do
        explicit <- isExplicitlyBound name
        localCtx <- isLocalContextualSurface name
        if explicit || localCtx
          then pure unknownNameDomain
          else do
            resolver <- asks envResolver
            case resolveName resolver name of
              DependencyResolved (EvaluatedDependency scoped)
                | Just (InterpretedDependentDeclarationValue val) <-
                    scopedDependentDeclarationEvaluatedImplementation scoped ->
                    pure (evaluatedNameDomain val)
              DependencyResolved (SourceDependency dep)
                | not (declarationHasCaptures (dependentDeclarationHead (dependencyDeclaration dep)))
                , dependencyKey dep `notElem` visited ->
                    local (\env -> env
                      { envResolver = dependencyResolver dep
                      , envBound = []
                      , envContextualDepths = emptyContextualDepths
                      })
                      (expressionNameDomain (dependencyKey dep : visited)
                        (dependentDeclarationImplementation (dependencyDeclaration dep)))
              _ -> pure unknownNameDomain
  _ -> pure unknownNameDomain

closeNestedFunctionBlock
  :: Expression
  -> Expression
  -> (Expression -> Expression)
  -> DeclarationBranchReference Expression
  -> [Expression]
  -> CloseM Expression
closeNestedFunctionBlock domain codomain wrapSig ref captures = do
  (closedDomain, closedCodomain, genericBound) <- closeFunctionSignature [] domain codomain
  paramBounds <- resolveNestedParameterBounds domain
  closedRef <- closeProvider ref
  resolver <- asks envResolver
  when (isNothing (declarationReferenceProvider ref)) $ do
    localBranch <- isLocalBranchBound (declarationReferenceHead ref)
    unless localBranch $ resolveBranchForClosure (DeclarationBranchApplication ref captures) ref
  let classified = classifyBranchCaptures resolver ref captures
      hasBlockCapture = any ((== BlockCapture) . fst) classified
      closeBody = withBound (paramBounds <> genericBound) $
        withContextual ContextualIt $
          if hasBlockCapture
            then closeBranchCaptures classified
            else withContextual ContextualThis (closeBranchCaptures classified)
  closedCaptures <- closeBody
  pure (FunctionApplication
    (wrapSig (FunctionTypeExpression closedDomain closedCodomain))
    (DeclarationBranchApplication closedRef closedCaptures))

resolveNestedParameterBounds :: Expression -> CloseM [BoundName]
resolveNestedParameterBounds domain = do
  bound <- asks envBound
  resolver <- asks envResolver
  pure (concatMap (resolveOne bound resolver) (functionTypeIdentifiers domain))
  where
    resolveOne bound resolver paramExpr = case dependentArgumentParts paramExpr of
      Just (headExpr@(IdentifierExpressionBody nameExpr), _, mAnn, _) ->
        case literalIdentifierName headExpr of
          Just (SimpleIdentifierString name) ->
            let mVal = case mAnn of
                  Just ann | not (exprMentionsBound ann bound) -> evaluateStaticValue resolver ann
                  _ -> Nothing
            in [LexicalBound name mVal]
          Nothing ->
            let mDomain = if exprMentionsBound nameExpr bound
                  then Nothing
                  else resolveDependentIdentifierDomain resolver nameExpr
            in case mDomain of
              Just dom -> [NameDomainBound dom]
              Nothing ->
                [ LexicalBound (simpleIdentifierStringText s) Nothing
                | s <- staticIdentifierNames headExpr
                ]
      Nothing -> []

closeChildren :: Expression -> CloseM Expression
closeChildren expression = case expression of
  DeclarationBranchExpression reference -> do
    closedRef <- closeProvider reference
    when (isNothing (declarationReferenceProvider reference)) $ do
      localBranch <- isLocalBranchBound (declarationReferenceHead reference)
      unless localBranch $ resolveBranchForClosure expression reference
    pure (DeclarationBranchExpression closedRef)
  DeclarationBranchApplication reference captures -> do
    closedRef <- closeProvider reference
    when (isNothing (declarationReferenceProvider reference)) $ do
      localBranch <- isLocalBranchBound (declarationReferenceHead reference)
      unless localBranch $ resolveBranchForClosure expression reference
    resolver <- asks envResolver
    let classified = classifyBranchCaptures resolver reference captures
    closedCaptures <- closeBranchCaptures classified
    pure (DeclarationBranchApplication closedRef closedCaptures)
  _ -> traverseScopedExpressionChildren closeScopedChild expression

resolveBranchForClosure
  :: Expression
  -> DeclarationBranchReference Expression
  -> CloseM ()
resolveBranchForClosure expression reference = do
  resolver <- asks envResolver
  case resolveBranch resolver reference of
    DependencyResolved (SourceDependency dep) -> collectDependency dep
    DependencyResolved (EvaluatedDependency scoped) -> retainEvaluatedDependency scoped
    DependencyResolved DefinitionReference -> pure ()
    DependencyAbsent -> pure ()
    DependencyDeferred -> do
      markRequiresLiveScope
      mSelf <- asks envSelf
      when (maybe False selfClosureInScope mSelf)
        (recordSelfAnalysis (AnalyzedSelfRecursionUndecidable (Just expression)))

closeScopedChild :: ChildScope -> Expression -> CloseM Expression
closeScopedChild scope = withChildScope scope . closeExpr

withChildScope :: ChildScope -> CloseM a -> CloseM a
withChildScope scope =
  withBound (childScopeBounds scope)
    . flip (foldr withContextual) (childScopeContextualRoles scope)

childScopeBounds :: ChildScope -> [BoundName]
childScopeBounds scope =
  map (\s -> LexicalBound (simpleIdentifierStringText s) Nothing) (childScopeLexicalNames scope)
    <> [DeclarationProviderBound | childScopeOpensProvider scope]

closeProvider
  :: DeclarationBranchReference Expression
  -> CloseM (DeclarationBranchReference Expression)
closeProvider reference =
  (\source -> reference { declarationReferenceProvider = source })
    <$> traverse closeAddress (declarationReferenceProvider reference)
  where
    closeAddress (CallerProvider source) = CallerProvider <$> closeExpr source
    closeAddress address@(EnclosingProvider depth) = do
      bound <- asks envBound
      resolver <- asks envResolver
      let localDepth = fromIntegral (length [() | DeclarationProviderBound <- bound])
      case () of
        _ | depth >= localDepth
          , Just opened <- resolveOpenedDeclarationProvider resolver (depth - localDepth) -> do
              providers <- lift (closureOpenedProviders <$> get)
              case findIndex ((== openedDeclarationProviderIdentity opened) . openedDeclarationProviderIdentity) providers of
                Just slot -> pure (EnclosingProvider (localDepth + fromIntegral slot))
                Nothing -> do
                  lift (modify' (\st -> st { closureOpenedProviders = providers <> [opened] }))
                  pure (EnclosingProvider (localDepth + fromIntegral (length providers)))
          | otherwise -> pure address

data BlockItem
  = BlockDecl (DependentDeclaration Expression Expression)
  | BlockExpr Expression

toBlockItem :: Expression -> BlockItem
toBlockItem (DeclarationExpression decl) = BlockDecl decl
toBlockItem expr = BlockExpr expr

fromBlockItem :: BlockItem -> Expression
fromBlockItem (BlockDecl decl) = DeclarationExpression decl
fromBlockItem (BlockExpr expr) = expr

-- | Close block items with @let@ declarations visible across the block and
-- ordinary declarations visible to subsequent items. Tracks static names,
-- normalized declaration heads (for local templates/dynamic heads), and
-- resolved non-static zero-capture head domains.
closeBlockItems :: [BlockItem] -> CloseM ([BlockItem], [BoundName])
closeBlockItems items = do
  letBound <- concat <$> traverse boundOf
    [decl | BlockDecl decl <- items, dependentDeclarationIsLet decl]
  step letBound items
  where
    boundOf decl = do
      bound <- asks envBound
      resolver <- asks envResolver
      let headExpr = dependentDeclarationHead decl
          normalizedHead = mapIdentifierExpression normalizeExpression headExpr
          staticBounds =
            [ LexicalBound (simpleIdentifierStringText name) Nothing
            | name <- declarationStaticNames decl
            ]
          branchBound = LocalDeclarationBranchBound normalizedHead
          dynamicBounds
            | null staticBounds && not (declarationHasCaptures headExpr) =
                let IdentifierExpressionBody body = headExpr
                in if exprMentionsBound body bound
                  then []
                  else maybe [] (pure . NameDomainBound)
                    (resolveDependentIdentifierDomain resolver body)
            | otherwise = []
      pure (branchBound : staticBounds <> dynamicBounds)

    step introduced [] = pure ([], introduced)
    step introduced (item : rest) = case item of
      BlockDecl decl -> do
        closedDecl <- withBound introduced (closeDeclaration decl)
        declBounds <- if dependentDeclarationIsLet decl
          then pure []
          else withBound introduced (boundOf decl)
        let nextIntroduced = declBounds <> introduced
        (closedRest, finalIntroduced) <- step nextIntroduced rest
        pure (BlockDecl closedDecl : closedRest, finalIntroduced)
      BlockExpr expr -> do
        closedExpr <- withBound introduced (closeExpr expr)
        (closedRest, finalIntroduced) <- step introduced rest
        pure (BlockExpr closedExpr : closedRest, finalIntroduced)

closeBranchCaptures :: [(CaptureScoping, Expression)] -> CloseM [Expression]
closeBranchCaptures [] = pure []
closeBranchCaptures ((ExpressionCapture, capture) : rest) = do
  closedCapture <- closeExpr capture
  closedRest <- closeBranchCaptures rest
  pure (closedCapture : closedRest)
closeBranchCaptures ((BlockCapture, capture) : rest) = do
  (closedCapture, introduced) <- withContextual ContextualThis (closeBlockCapture capture)
  closedRest <- withContextual ContextualThis (withBound introduced (closeBranchCaptures rest))
  pure (closedCapture : closedRest)

closeBlockCapture :: Expression -> CloseM (Expression, [BoundName])
closeBlockCapture capture = case capture of
  DeclarationExpression decl -> do
    (closedItems, introduced) <- closeBlockItems [BlockDecl decl]
    case closedItems of
      [BlockDecl closedDecl] -> pure (DeclarationExpression closedDecl, introduced)
      _ -> pure (capture, introduced)
  MapSequence entries -> do
    (closedItems, introduced) <- closeBlockItems (map toBlockItem entries)
    pure (MapSequence (map fromBlockItem closedItems), introduced)
  AtlasMap entries -> do
    (closedItems, introduced) <- closeBlockItems (map toBlockItem entries)
    pure (AtlasMap (map fromBlockItem closedItems), introduced)
  SyntaxBoundary inner -> do
    (closedInner, introduced) <- closeBlockCapture inner
    pure (SyntaxBoundary closedInner, introduced)
  _ -> do
    closed <- closeExpr capture
    pure (closed, [])

closeDeclaration
  :: DependentDeclaration Expression Expression
  -> CloseM (DependentDeclaration Expression Expression)
closeDeclaration = traverseScopedDeclaration closeScopedChild

collectDependency :: Dependency -> CloseM ()
collectDependency dependency = do
  let key = dependencyKey dependency
  mSelf <- asks envSelf
  when (fmap selfClosureOccurrence mSelf == Just key)
    (recordSelfAnalysis AnalyzedSelfRecursive)
  active <- asks envActive
  unless (key `elem` active) $ do
    collected <- lift (closureCollected <$> get)
    unless (any ((== key) . fst) collected) $ do
      let declaration = dependencyDeclaration dependency
      lift (modify' (\st -> st { closureCollected = collected <> [(key, declaration)] }))
      closedDeclaration <- local (\env -> ClosureEnv
        { envActive = key : envActive env
        , envSelf = envSelf env
        , envResolver = dependencyResolver dependency
        , envBound = []
        , envContextualDepths = emptyContextualDepths
        , envOpenedUnknownProvider = False
        }) (closeDeclaration declaration)
      lift $ do
        st <- get
        put st
          { closureCollected =
              [ if existingKey == key then (existingKey, closedDeclaration) else entry
              | entry@(existingKey, _) <- closureCollected st
              ]
          }

retainEvaluatedDependency :: ScopedDependentDeclaration -> CloseM ()
retainEvaluatedDependency dependency = do
  mSelf <- asks envSelf
  when (fmap selfClosureOccurrence mSelf == Just (scopedDeclarationOccurrence dependency))
    (recordSelfAnalysis AnalyzedSelfRecursive)
  lift (modify' (\st -> st
    { closureEvaluatedInputs = retainEvaluatedInput dependency (closureEvaluatedInputs st) }))

retainEvaluatedInput :: ScopedDependentDeclaration -> [ScopedDependentDeclaration] -> [ScopedDependentDeclaration]
retainEvaluatedInput declaration captured
  | any ((== scopedDeclarationOccurrence declaration) . scopedDeclarationOccurrence) captured = captured
  | otherwise = captured <> [declaration]

recordSelfAnalysis :: SelfRecursionAnalysis -> CloseM ()
recordSelfAnalysis analysis =
  lift (modify' (\st -> st
    { closureSelfAnalysis = combineSelfRecursionAnalysis (closureSelfAnalysis st) analysis }))

markRequiresLiveScope :: CloseM ()
markRequiresLiveScope =
  lift (modify' (\st -> st { closureRequiresLiveScope = True }))

markUndecidableIfSelfInThisFrame :: Expression -> CloseM ()
markUndecidableIfSelfInThisFrame expression = do
  mSelf <- asks envSelf
  when (maybe False selfClosureInEnclosingThisFrame mSelf)
    (recordSelfAnalysis (AnalyzedSelfRecursionUndecidable (Just expression)))

checkContextualThisMember :: Expression -> Bool -> String -> CloseM ()
checkContextualThisMember expression isImmediateEnclosingFrame memberName = do
  mSelf <- asks envSelf
  case mSelf of
    Nothing -> pure ()
    Just selfTarget
      | not (selfClosureInScope selfTarget) && not (selfClosureInEnclosingThisFrame selfTarget) ->
          pure ()
      | otherwise -> case checkNameAgainstSelfTarget selfTarget memberName of
          DecisionRefuted -> pure ()
          DecisionProved ()
            | isImmediateEnclosingFrame && selfClosureInEnclosingThisFrame selfTarget ->
                recordSelfAnalysis AnalyzedSelfRecursive
          _ ->
            when (selfClosureInEnclosingThisFrame selfTarget || selfClosureInScope selfTarget)
              (recordSelfAnalysis (AnalyzedSelfRecursionUndecidable (Just expression)))

checkDynamicScopedMember :: Expression -> String -> CloseM ()
checkDynamicScopedMember expression memberName = do
  mSelf <- asks envSelf
  case mSelf of
    Nothing -> pure ()
    Just selfTarget
      | not (selfClosureInScope selfTarget) && not (selfClosureInEnclosingThisFrame selfTarget) ->
          pure ()
      | otherwise -> case checkNameAgainstSelfTarget selfTarget memberName of
          DecisionRefuted -> pure ()
          _ -> do
            markRequiresLiveScope
            recordSelfAnalysis (AnalyzedSelfRecursionUndecidable (Just expression))

checkSelectorAgainstSelf :: Expression -> String -> CloseM ()
checkSelectorAgainstSelf expression memberName = do
  mSelf <- asks envSelf
  case mSelf of
    Nothing -> pure ()
    Just selfTarget
      | not (selfClosureInScope selfTarget) && not (selfClosureInEnclosingThisFrame selfTarget) ->
          pure ()
      | otherwise -> case checkNameAgainstSelfTarget selfTarget memberName of
          DecisionRefuted -> pure ()
          _ -> recordSelfAnalysis (AnalyzedSelfRecursionUndecidable (Just expression))

checkNameAgainstSelfTarget :: SelfClosureTarget -> String -> Decision ()
checkNameAgainstSelfTarget selfTarget memberName =
  decideAny (map checkAlt (declarationNameAlternativeEntries (selfClosureAlternatives selfTarget)))
  where
    checkAlt alt = case selectNameDomainMember (nameAlternativeSkeleton alt) memberName of
      DecisionRefuted -> DecisionRefuted
      DecisionProved ()
        | finiteNameDomainKeys (nameAlternativeSkeleton alt) == Just [memberName] ->
            DecisionProved ()
      _ -> case preparedNameImage alt of
        Left _ -> DecisionUndecidable
        Right img -> mapDecision (const ()) (selectStringImageMember img memberName)

withBound :: [BoundName] -> CloseM a -> CloseM a
withBound [] = id
withBound names = local (\env -> env { envBound = names <> envBound env })

withResolver :: Resolver -> CloseM a -> CloseM a
withResolver resolver = local (\env -> env { envResolver = resolver })

withContextual :: ContextualRole -> CloseM a -> CloseM a
withContextual role = local (\env -> env
  { envContextualDepths = pushContextualDepth role (envContextualDepths env) })

isExplicitlyBound :: String -> CloseM Bool
isExplicitlyBound name = do
  bound <- asks envBound
  pure (isExplicitlyBoundIn name bound)

isExplicitlyBoundIn :: String -> [BoundName] -> Bool
isExplicitlyBoundIn name = any matches
  where
    matches (LexicalBound localName _) = name == localName
    matches (GenericNameBound names _) = genericNameMember name names
    matches (NameDomainBound domain) = selectNameDomainMember domain name == DecisionProved ()
    matches (LocalDeclarationBranchBound _) = False
    matches DeclarationProviderBound = False

isLocalContextualSurface :: String -> CloseM Bool
isLocalContextualSurface name = do
  depths <- asks envContextualDepths
  resolver <- asks envResolver
  let matchesRole role =
        contextualDepth role depths > 0
          && (name == contextualSurfaceName role || resolveContextualRole resolver name == Just role)
  pure (any matchesRole [minBound .. maxBound])

isNameShadowedLocally :: String -> CloseM Bool
isNameShadowedLocally name = do
  explicit <- isExplicitlyBound name
  if explicit then pure True else isLocalContextualSurface name

isLocalBranchBound :: IdentifierExpression Expression -> CloseM Bool
isLocalBranchBound headExpr = do
  bound <- asks envBound
  pure (any matches bound)
  where
    matches (LocalDeclarationBranchBound localHead) = localHead == normalized
    matches _ = False
    normalized = mapIdentifierExpression normalizeExpression headExpr

lookupBoundValue :: String -> [BoundName] -> Maybe (Maybe InterpretedValue)
lookupBoundValue _ [] = Nothing
lookupBoundValue name (entry : rest) = case entry of
  LexicalBound localName mVal | name == localName -> Just mVal
  GenericNameBound names mVal | genericNameMember name names -> Just mVal
  _ -> lookupBoundValue name rest

bareContextualPrivateRole :: Expression -> Maybe ContextualRole
bareContextualPrivateRole (SyntaxBoundary inner) = bareContextualPrivateRole inner
bareContextualPrivateRole (IdentifierReference (SimpleIdentifierString name))
  | name == contextualPrivateName ContextualThis = Just ContextualThis
  | name == contextualPrivateName ContextualIt = Just ContextualIt
bareContextualPrivateRole _ = Nothing

depthProvedWithin :: Natural -> Expression -> CloseM Bool
depthProvedWithin 0 _ = pure False
depthProvedWithin localDepth expr = case expr of
  SyntaxBoundary inner -> depthProvedWithin localDepth inner
  EllipsisNatural n -> pure (n < localDepth)
  Conditional _ consequent alternative ->
    (&&) <$> depthProvedWithin localDepth consequent <*> depthProvedWithin localDepth alternative
  IdentifierReference (SimpleIdentifierString name) -> do
    bound <- asks envBound
    case lookupBoundValue name bound of
      Just (Just val) -> pure (valueProvedWithinDepth localDepth val)
      Just Nothing -> pure False
      Nothing -> do
        resolver <- asks envResolver
        pure (maybe False (valueProvedWithinDepth localDepth) (evaluateStaticValue resolver expr))
  _ -> do
    bound <- asks envBound
    if exprMentionsBound expr bound
      then pure False
      else do
        resolver <- asks envResolver
        pure (maybe False (valueProvedWithinDepth localDepth) (evaluateStaticValue resolver expr))

valueProvedWithinDepth :: Natural -> InterpretedValue -> Bool
valueProvedWithinDepth 0 _ = False
valueProvedWithinDepth localDepth val =
  case valuedNaturalRangeValue 0 (localDepth - 1) of
    Right allowed -> either (const False) (const True) (specifyValues val allowed)
    Left _ -> False

exprMentionsBound :: Expression -> [BoundName] -> Bool
exprMentionsBound _ [] = False
exprMentionsBound expr bound = go expr
  where
    go (IdentifierReference (SimpleIdentifierString name)) = isExplicitlyBoundIn name bound
    go current = any go (expressionChildren current)

unwrapFunctionType :: Expression -> Maybe (Expression, Expression, Expression -> Expression)
unwrapFunctionType (FunctionTypeExpression domain codomain) =
  Just (domain, codomain, id)
unwrapFunctionType (SyntaxBoundary inner) =
  (\(d, c, w) -> (d, c, SyntaxBoundary . w)) <$> unwrapFunctionType inner
unwrapFunctionType _ = Nothing

referencePath :: Expression -> Maybe DependencyPath
referencePath (IdentifierReference (SimpleIdentifierString name)) =
  Just (name :| [])
referencePath (ScopedExpression source body)
  | IdentifierReference (SimpleIdentifierString name) <- stripSyntaxBoundary body =
      appendSegment name <$> referencePath source
  where
    appendSegment field (root :| rest) = root :| (rest <> [field])
referencePath _ = Nothing

filterM' :: Monad m => (a -> m Bool) -> [a] -> m [a]
filterM' _ [] = pure []
filterM' p (x : xs) = do
  keep <- p x
  rest <- filterM' p xs
  pure (if keep then x : rest else rest)
