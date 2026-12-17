-- | Sole scope-indexed canonical presentation authority in @datra-runtime@.
-- Plugs scope recovery ('DeclarationCanonicalEvidence' + 'presentCanonicalValue')
-- and algebraic unary negation ('minusValue') into 'presentValueWith'.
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
  ( Decision (DecisionProved), DeclarationNameEvidence (..), InterpretedValue
  , InterpretingError, ValuePresentation (DeclarationPresentation)
  , compareIntegerLimitValues, minusValue, naturalValue
  , presentCanonicalValue, presentValueWith, renderValuePresentation
  )
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy (LocalDeclarationLayer, StrictImport), DependentDeclarationLayer (..)
  , Scope (scopeDependentDeclarationLayers), declarationGroupEntries
  )
import Evaluation.Scope
  ( declarationAcceptsName, scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationIsCanonicalValue
  )

presentValueInScope :: Scope -> InterpretedValue -> Either InterpretingError ValuePresentation
presentValueInScope scope = presentValueWith (recoverDirectInScope scope) tryNegatedPositive
  where
    tryNegatedPositive value
      | compareIntegerLimitValues value (naturalValue 0) == Right LT =
          either (const Nothing) Just (minusValue value)
      | otherwise = Nothing

canonicalValueTextInScope :: Scope -> InterpretedValue -> Either InterpretingError String
canonicalValueTextInScope scope = fmap renderValuePresentation . presentValueInScope scope

recoverDirectInScope :: Scope -> InterpretedValue -> Maybe ValuePresentation
recoverDirectInScope scope value =
  foldr ((<|>) . recoverInLayer) Nothing (zipperPositions (scopeDependentDeclarationLayers scope))
  where
    recoverInLayer (Zipper innerLayersRev layer outerLayers) =
      let policy = dependentDeclarationLayerImportPolicy layer
          isLocal = policy == LocalDeclarationLayer
          conflictingLayers =
            innerLayersRev
              <> [peer | policy == StrictImport, peer <- outerLayers, dependentDeclarationLayerImportPolicy peer == StrictImport]
          (literalEntries, parameterizedEntries) = partition (scopedDeclarationHasNoCaptures . fst)
            [ entry
            | entry@(scoped, _) <- declarationGroupEntries (dependentDeclarationLayerGroup layer)
            , scopedDependentDeclarationIsCanonicalValue scoped
            ]
          tryEntry (_, admitted) = do
            canonical <- either (const Nothing) Just =<< declarationCanonicalEvidence =<< admitted
            DecisionProved name <- either (const Nothing) Just (presentCanonicalValue canonical value)
            if (not isLocal && isPrivateIdentifier name) || any (layerBindsName name) conflictingLayers
              then Nothing
              else Just (DeclarationPresentation (SimpleIdentifierString name))
      in foldr ((<|>) . tryEntry) Nothing (literalEntries <> parameterizedEntries)

layerBindsName :: String -> DependentDeclarationLayer -> Bool
layerBindsName name =
  any entryBinds . declarationGroupEntries . dependentDeclarationLayerGroup
  where
    entryBinds (scoped, admitted)
      | not (declarationAcceptsName name scoped) = False
      | Just evidence <- admitted, Right Nothing <- declarationNameSelector evidence name = False
      | otherwise = True
