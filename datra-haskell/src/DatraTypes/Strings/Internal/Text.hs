-- | Immutable, validated nonempty Datra byte-string carrier.
--
-- Internal to @DatraTypes.Strings@ (hidden in Cabal @other-modules@) and the
-- SOLE module permitted to construct, inspect, index, or concatenate concrete
-- Datra bytes. Empty strings are represented strictly as @Nothing :: Maybe
-- NonEmptyDatraString@ (gaining 'Monoid' from @base@) and as 'emptyMapValue'
-- at the runtime value level.
module DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromCharString
  , nonEmptyFromText
  , fromByte
  , fromNonEmptyBytes
  , nonEmptyFromBytes
  , toBytes
  , nonEmptyStringToText
  , nonEmptyLength
  , isSingleByte
  , nonEmptyHeadByte
  , indexNonEmpty
  ) where

import Data.ByteString.Short (ShortByteString)
import Data.ByteString.Short qualified as SBS
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraTypes.Strings.Internal.Byte
  ( DatraByte (..)
  , datraByteFromChar
  , datraByteToChar
  )
import Numeric.Natural (Natural)

-- | Immutable, validated nonempty Datra byte sequence (@length >= 1@).
newtype NonEmptyDatraString = NonEmptyDatraString ShortByteString
  deriving (Eq, Ord, Show)

instance Semigroup NonEmptyDatraString where
  NonEmptyDatraString left <> NonEmptyDatraString right =
    NonEmptyDatraString (left <> right)

fromCharString :: String -> Either Char (Maybe NonEmptyDatraString)
fromCharString characters = nonEmptyFromBytes <$> traverse validateOne characters
  where
    validateOne character =
      maybe (Left character) Right (datraByteFromChar character)

nonEmptyFromText :: String -> Maybe NonEmptyDatraString
nonEmptyFromText characters = case fromCharString characters of
  Right (Just text) -> Just text
  _ -> Nothing

fromByte :: DatraByte -> NonEmptyDatraString
fromByte (DatraByte byte) = NonEmptyDatraString (SBS.singleton byte)

fromNonEmptyBytes :: NonEmpty DatraByte -> NonEmptyDatraString
fromNonEmptyBytes bytes =
  NonEmptyDatraString (SBS.pack (map datraByteWord8 (NonEmpty.toList bytes)))

nonEmptyFromBytes :: [DatraByte] -> Maybe NonEmptyDatraString
nonEmptyFromBytes = fmap fromNonEmptyBytes . NonEmpty.nonEmpty

toBytes :: NonEmptyDatraString -> [DatraByte]
toBytes (NonEmptyDatraString bytes) = map DatraByte (SBS.unpack bytes)

nonEmptyStringToText :: NonEmptyDatraString -> String
nonEmptyStringToText = map datraByteToChar . toBytes

nonEmptyLength :: NonEmptyDatraString -> Natural
nonEmptyLength (NonEmptyDatraString bytes) = fromIntegral (SBS.length bytes)

isSingleByte :: NonEmptyDatraString -> Maybe DatraByte
isSingleByte (NonEmptyDatraString bytes)
  | SBS.length bytes == 1 = Just (DatraByte (SBS.index bytes 0))
  | otherwise = Nothing

nonEmptyHeadByte :: NonEmptyDatraString -> DatraByte
nonEmptyHeadByte (NonEmptyDatraString bytes) = DatraByte (SBS.index bytes 0)

indexNonEmpty :: NonEmptyDatraString -> Natural -> Maybe DatraByte
indexNonEmpty (NonEmptyDatraString bytes) position
  | position < fromIntegral (SBS.length bytes) =
      Just (DatraByte (SBS.index bytes (fromIntegral position)))
  | otherwise = Nothing
