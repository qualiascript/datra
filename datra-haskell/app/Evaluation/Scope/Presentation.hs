-- | Sole scope-indexed canonical presentation authority in @datra-runtime@.
-- Plugs scope recovery ('DeclarationCanonicalEvidence' + 'presentCanonicalValue')
-- and algebraic unary negation ('minusValue') into 'presentValueWith'.
module Evaluation.Scope.Presentation
  ( presentValueInScope
  , canonicalValueTextInScope
  ) where

import Control.Applicative ((<|>))
import Data.List (partition)
import Data.Maybe (isJust)
import DatraLanguage.AST (SimpleIdentifierString (..))
import DatraLanguage.Cursor (Zipper (..), zipperPositions)
import DatraTypes
  ( Decision (DecisionProved), DeclarationNameEvidence (..), InterpretedValue
  , InterpretingError, NamedNamespace (..), ValuePresentation (DeclarationPresentation)
  , compareIntegerLimitValues, minusValue, naturalValue
  , presentCanonicalValue, presentValueWith, renderValuePresentation
  )
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy (StrictImport), DependentDeclarationLayer (ImportedLayer)
  , DependentDeclarationLayerContent (..), Scope (scopeDependentDeclarationLayers)
  , declarationGroupEntries, layerContent, layerDeclarationGroup
  )
import Evaluation.Scope
  ( declarationAcceptsName, layerExposesName, scopedDeclarationHasNoCaptures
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
    isStrict (ImportedLayer StrictImport _) = True
    isStrict _ = False

    recoverInLayer (Zipper innerLayersRev layer outerLayers) =
      case layerDeclarationGroup layer of
        Nothing -> Nothing
        Just group ->
          let conflictingLayers =
                innerLayersRev
                  <> [peer | isStrict layer, peer <- outerLayers, isStrict peer]
              (literalEntries, parameterizedEntries) = partition (scopedDeclarationHasNoCaptures . fst)
                [ entry
                | entry@(scoped, _) <- declarationGroupEntries group
                , scopedDependentDeclarationIsCanonicalValue scoped
                ]
              tryEntry (_, admitted) = do
                canonical <- either (const Nothing) Just =<< declarationCanonicalEvidence =<< admitted
                DecisionProved name <- either (const Nothing) Just (presentCanonicalValue canonical value)
                if not (layerExposesName layer name) || any (layerBindsName name) conflictingLayers
                  then Nothing
                  else Just (DeclarationPresentation (SimpleIdentifierString name))
          in foldr ((<|>) . tryEntry) Nothing (literalEntries <> parameterizedEntries)

layerBindsName :: String -> DependentDeclarationLayer -> Bool
layerBindsName name layer
  | not (layerExposesName layer name) = False
  | otherwise = case layerContent layer of
      DeclarationGroupLayer group -> any entryBinds (declarationGroupEntries group)
      ValueNamespaceLayer ns -> either (const False) isJust (namedNamespaceSelectMember ns name)
  where
    entryBinds (scoped, admitted)
      | not (declarationAcceptsName name scoped) = False
      | Just evidence <- admitted, Right Nothing <- declarationNameSelector evidence name = False
      | otherwise = True
