module DatraTypes.Declaration
  ( PreparedDependentDeclaration (..)
  , EvaluatedDeclarationCapture (..)
  , PreparedDependentDeclarationSelection (..)
  ) where

import DatraTypes

data PreparedDependentDeclaration = PreparedDependentDeclaration
  { preparedDeclarationCaptures :: [EvaluatedDeclarationCapture]
  , preparedDeclarationTemplate :: EvaluatedStringTemplate
  }

data PreparedDependentDeclarationSelection
  = PreparedDeclarationDescriptor PreparedDependentDeclaration
  | PreparedDeclarationConcrete
      PreparedDependentDeclaration
      [InterpretedValue]
