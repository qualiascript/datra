-- | Sole scope-indexed canonical presentation authority in @datra-runtime@.
--
-- Supplies scope recovery (via each non-@rule@ declaration's
-- 'DeclarationCanonicalEvidence' and 'presentCanonicalValue') and algebraic
-- unary negation (via 'minusValue') to 'presentValueWith'. Keeps shadowing,
-- laziness, and privacy rules in one place with zero value-kind special cases.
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
  , InterpretingError
  , ValuePresentation (DeclarationPresentation)
  , compareIntegerLimitValues
  , minusValue
  , naturalValue
  , presentCanonicalValue
  , presentValueWith
  , renderValuePresentation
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
presentValueInScope scope =
  presentValueWith (recoverDirectInScope scope) tryNegatedPositive

canonicalValueTextInScope
  :: Scope
  -> InterpretedValue
  -> Either InterpretingError String
canonicalValueTextInScope scope =
  fmap renderValuePresentation . presentValueInScope scope

tryNegatedPositive :: InterpretedValue -> Maybe InterpretedValue
tryNegatedPositive value
  | compareIntegerLimitValues value (naturalValue 0) == Right LT =
      either (const Nothing) Just (minusValue value)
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
