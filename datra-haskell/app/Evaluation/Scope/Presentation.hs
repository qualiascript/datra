-- | Sole scope-indexed canonical presentation authority in @datra-runtime@.
--
-- Recovers canonical source presentations for evaluated values from the live
-- lexical 'Scope' using each non-@rule@ declaration's
-- 'DeclarationCanonicalEvidence' and 'presentCanonicalValue'. Keeps shadowing,
-- laziness, privacy, and @-Infinity@ negation rules in one module so callers
-- never add ad-hoc presentation fallbacks.
module Evaluation.Scope.Presentation
  ( presentValueInScope
  , canonicalValueTextInScope
  ) where

import Control.Applicative ((<|>))
import Data.List (partition)
import DatraLanguage.AST (SimpleIdentifierString (..))
import DatraLanguage.Cursor (Zipper (..), zipperPositions)
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraTypes
  ( Decision (DecisionProved)
  , DeclarationNameEvidence (..)
  , InterpretedValue
  , InterpretingError (TemporaryCanonicalPresentationUnavailable)
  , ValuePresentation (DeclarationPresentation)
  , isNegatedPositiveInfinity
  , negateValuePresentation
  , positiveInfinityValue
  , presentCanonicalValue
  , renderValuePresentation
  , selectValuePresentation
  )
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy (LocalDeclarationLayer)
  , DependentDeclarationLayer (..)
  , Scope (scopeDependentDeclarationLayers)
  , declarationGroupEntries
  )
import Evaluation.Scope
  ( declarationAcceptsName
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationIsCanonicalValue
  )

presentValueInScope
  :: Scope
  -> InterpretedValue
  -> Either InterpretingError ValuePresentation
presentValueInScope scope value = case selectValuePresentation value of
  Right presentation -> Right presentation
  Left unavailable@(TemporaryCanonicalPresentationUnavailable _) ->
    case recoverPresentationInScope scope value of
      Just presentation -> Right presentation
      Nothing -> Left unavailable
  Left failure -> Left failure

canonicalValueTextInScope
  :: Scope
  -> InterpretedValue
  -> Either InterpretingError String
canonicalValueTextInScope scope =
  fmap renderValuePresentation . presentValueInScope scope

recoverPresentationInScope :: Scope -> InterpretedValue -> Maybe ValuePresentation
recoverPresentationInScope scope value =
  recoverDirectInScope scope value <|> recoverNegatedInfinity
  where
    recoverNegatedInfinity
      | isNegatedPositiveInfinity value =
          negateValuePresentation <$> recoverDirectInScope scope positiveInfinityValue
      | otherwise = Nothing

recoverDirectInScope :: Scope -> InterpretedValue -> Maybe ValuePresentation
recoverDirectInScope scope value =
  foldr ((<|>) . recoverInLayer) Nothing (zipperPositions (scopeDependentDeclarationLayers scope))
  where
    recoverInLayer (Zipper innerLayersRev layer _) =
      let isLocal = dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer
          canonicalEntries =
            [ (scoped, admitted)
            | (scoped, admitted) <- declarationGroupEntries (dependentDeclarationLayerGroup layer)
            , scopedDependentDeclarationIsCanonicalValue scoped
            ]
          (literalEntries, parameterizedEntries) =
            partition (scopedDeclarationHasNoCaptures . fst) canonicalEntries
          tryEntry (_, admitted) = do
            evidence <- admitted
            canonical <- either (const Nothing) Just =<< declarationCanonicalEvidence evidence
            name <- case presentCanonicalValue canonical value of
              Right (DecisionProved recovered) -> Just recovered
              _ -> Nothing
            if (not isLocal && isPrivateIdentifier name)
                || any (layerBindsName name) innerLayersRev
              then Nothing
              else Just (DeclarationPresentation (SimpleIdentifierString name))
      in foldr ((<|>) . tryEntry) Nothing (literalEntries <> parameterizedEntries)

layerBindsName :: String -> DependentDeclarationLayer -> Bool
layerBindsName name layer =
  any entryBinds (declarationGroupEntries (dependentDeclarationLayerGroup layer))
  where
    entryBinds (scoped, admitted)
      | not (declarationAcceptsName name scoped) = False
      | otherwise = case admitted of
          Just evidence -> case declarationNameSelector evidence name of
            Right Nothing -> False
            _ -> True
          Nothing -> True
