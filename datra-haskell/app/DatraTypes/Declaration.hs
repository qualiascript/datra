module DatraTypes.Declaration
  ( PreparedDependentDeclaration (..)
  , PreparedDependentSlot (..)
  ) where

import DatraTypes

data PreparedDependentDeclaration = PreparedDependentDeclaration
  { preparedDeclarationCaptures :: [PreparedDependentSlot]
  , preparedDeclarationTemplate :: EvaluatedStringTemplate
  }
