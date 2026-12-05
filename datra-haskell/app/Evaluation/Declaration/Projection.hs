-- | Collection and ordinal views of retained declarations. A declaration
-- family owns its concrete name selection across all member declarations.
module Evaluation.Declaration.Projection
  ( DeclarationProjections (..)
  , declarationFamily
  , sourceDeclarationProjections
  , declarationDescriptorProjection
  ) where

import Data.List (foldl', genericDrop)
import Data.List.NonEmpty qualified as NonEmpty
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Declaration (PreparedDependentDeclaration (..))
import DatraTypes.Scope (ScopedDependentDeclaration)
import Evaluation.Expression.Template
  ( canonicalDeclarationDescriptorText
  , canonicalTemplateText
  , compileCaptureOrdinalFamily
  , templateCaptures
  )
import Evaluation.Scope (dependentDeclarationLayer)
import Evaluation.Scope.Lookup (selectDeclarationMemberInLayer)

data DeclarationProjections = DeclarationProjections
  { declarationCollectionProjection :: Either InterpretingError NamedMapOrdinalProjection
  , declarationOrdinalProjection :: Either InterpretingError NamedMapOrdinalProjection
  }

declarationFamily
  :: (ScopedDependentDeclaration -> String -> Either InterpretingError (Maybe (Either InterpretingError NamedMember)))
  -> (ScopedDependentDeclaration -> DeclarationProjections)
  -> [ScopedDependentDeclaration]
  -> DependentDeclarationFamily
declarationFamily select project entries = DependentDeclarationFamily entries
  (view <$ NonEmpty.nonEmpty entries)
  where
    projections = map project entries
    combined getProjection = appendProjections <$> traverse getProjection projections
    view = NamedMapView NamedMapProjection
      { namedProjectionCollection = combined declarationCollectionProjection
      , namedProjectionOrdinal = combined declarationOrdinalProjection
      , namedProjectionMemberByName = \name -> selectMember name >>= traverse snd
      , namedProjectionContainsName = fmap (maybe False (const True)) . selectMember
      }
    layer = dependentDeclarationLayer entries
    selectMember name = selectDeclarationMemberInLayer (`select` name) name layer

-- | Build a finite descriptor collection and an independent ordinal view.
-- Their shared branch preparation is demanded only by the view in use.
sourceDeclarationProjections
  :: Bool
  -> Either InterpretingError [PreparedDependentDeclaration]
  -> (String -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> (String -> PreparedDependentDeclaration -> [InterpretedValue] -> Either InterpretingError NamedMember)
  -> DeclarationProjections
sourceDeclarationProjections canonical prepared describe evaluateMember = DeclarationProjections
  { declarationCollectionProjection = if canonical
      then ordinal else (`declarationDescriptorProjection` describe) <$> prepared
  , declarationOrdinalProjection = ordinal
  }
  where
    ordinal = appendProjections <$> (prepared >>= traverse branchProjection)
    branchProjection branch = do
      let template = preparedDeclarationTemplate branch
      family <- compileCaptureOrdinalFamily (templateCaptures template)
      pure (NamedMapOrdinalProjection (ordinalIndexedProductOrderType family)
        (memberAt branch family))
    memberAt branch family position =
      traverse (evaluateAt branch) (ordinalIndexedProductValuesAt family position)
    evaluateAt branch values = do
      name <- canonicalTemplateText (preparedDeclarationTemplate branch) values
      evaluateMember name branch values

declarationDescriptorProjection
  :: [PreparedDependentDeclaration]
  -> (String -> PreparedDependentDeclaration -> Either InterpretingError NamedMember)
  -> NamedMapOrdinalProjection
declarationDescriptorProjection branches describe = NamedMapOrdinalProjection
  (finiteOrdinal (fromIntegral (length branches))) memberAt
  where
    memberAt position = case naturalAtOrdinal position of
      Just index | branch : _ <- genericDrop index branches -> do
        name <- canonicalDeclarationDescriptorText (preparedDeclarationTemplate branch)
        Just <$> describe name branch
      _ -> Right Nothing

appendProjections :: [NamedMapOrdinalProjection] -> NamedMapOrdinalProjection
appendProjections projections = case projections of
  [] -> NamedMapOrdinalProjection (finiteOrdinal 0) (const (Right Nothing))
  first : rest -> foldl' appendNamedMapOrdinals first rest
