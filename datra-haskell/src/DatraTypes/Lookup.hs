module DatraTypes.Lookup
  ( lookupKeyFieldName
  , lookupValueFieldName
  , lookupKeyFieldPosition
  , lookupValueFieldPosition
  ) where

import DatraLanguage.AST (SimpleIdentifierString (SimpleIdentifierString))
import Numeric.Natural (Natural)

lookupKeyFieldName :: SimpleIdentifierString
lookupKeyFieldName = SimpleIdentifierString "key"

lookupValueFieldName :: SimpleIdentifierString
lookupValueFieldName = SimpleIdentifierString "value"

lookupKeyFieldPosition :: Natural
lookupKeyFieldPosition = 0

lookupValueFieldPosition :: Natural
lookupValueFieldPosition = 1
