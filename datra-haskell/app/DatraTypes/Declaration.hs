module DatraTypes.Declaration
  ( PreparedDependentDeclaration (..)
  , PreparedDependentSlot (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes

data PreparedDependentDeclaration = PreparedDependentDeclaration
  { preparedDeclarationCaptures :: [PreparedDependentSlot]
  , preparedDeclarationTemplate :: EvaluatedStringTemplate
  , preparedDeclarationWrittenHead :: Expression
  , preparedDeclarationNameEvidence :: Either InterpretingError (StringImage [InterpretedValue])
  }
