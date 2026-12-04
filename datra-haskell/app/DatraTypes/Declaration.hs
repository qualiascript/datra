module DatraTypes.Declaration
  ( PreparedDependentDeclaration (..)
  , PreparedDependentSlot (..)
  , PreparedDependentDeclarationSelection (..)
  ) where

import DatraTypes

data PreparedDependentDeclaration = PreparedDependentDeclaration
  { preparedDeclarationCaptures :: [PreparedDependentSlot]
  , preparedDeclarationTemplate :: EvaluatedStringTemplate
  }

data PreparedDependentDeclarationSelection
  = PreparedDeclarationDescriptor PreparedDependentDeclaration
  | PreparedDeclarationConcrete
      PreparedDependentDeclaration
      [InterpretedValue]
