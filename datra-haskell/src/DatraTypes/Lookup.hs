module DatraTypes.Lookup
  ( lookupKeyFieldName
  , lookupValueFieldName
  ) where

import Data.Maybe (fromJust)
import DatraTypes.Strings qualified as Strings

lookupKeyFieldName :: Strings.NonEmptyDatraString
lookupKeyFieldName = fromJust (Strings.nonEmptyFromText "key")

lookupValueFieldName :: Strings.NonEmptyDatraString
lookupValueFieldName = fromJust (Strings.nonEmptyFromText "value")
