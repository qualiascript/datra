-- | Immutable, validated Datra byte-string carrier.
--
-- This module is internal to @DatraTypes.Strings@ (hidden in Cabal
-- @other-modules@) and is the ONLY module permitted to construct, inspect,
-- index, slice, or concatenate concrete Datra strings.
module DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString (..)
  , DatraString (..)
  , fromCharString
  , fromByte
  , fromNonEmptyBytes
  , fromBytes
  , nonEmptyFromBytes
  , toBytes
  , datraStringToBytes
  , toRawString
  , datraStringToRaw
  , nonEmptyLength
  , datraStringLength
  , isSingleByte
  , concatNonEmpty
  , concatDatraString
  , indexNonEmpty
  , sliceNonEmptyAtPositions
  , startsWithByte
  ) where

import Data.ByteString.Short (ShortByteString)
import Data.ByteString.Short qualified as SBS
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Word (Word8)
import DatraTypes.Strings.Internal.Byte
  ( DatraByte (..)
  , datraByteFromChar
  , datraByteToChar
  )
import Numeric.Natural (Natural)

-- | Immutable, validated nonempty Datra byte sequence (@length >= 1@).
--
-- Empty strings are represented as canonical empty maps (@()@) at the value
-- level and as 'EmptyDatraString' inside 'DatraString'.
newtype NonEmptyDatraString = NonEmptyDatraString
  { unNonEmptyDatraString :: ShortByteString
  }
  deriving (Eq, Ord, Show)

-- | Validated Datra byte sequence of length @>= 0@.
data DatraString
  = EmptyDatraString
  | NonEmptyDatraStringValue !NonEmptyDatraString
  deriving (Eq, Ord, Show)

fromCharString :: String -> Either Char DatraString
fromCharString characters = do
  bytes <- traverse validateOne characters
  pure (fromBytes bytes)
  where
    validateOne character =
      case datraByteFromChar character of
        Just byte -> Right byte
        Nothing -> Left character

fromByte :: DatraByte -> NonEmptyDatraString
fromByte (DatraByte byte) = NonEmptyDatraString (SBS.singleton byte)

fromNonEmptyBytes :: NonEmpty DatraByte -> NonEmptyDatraString
fromNonEmptyBytes bytes =
  NonEmptyDatraString (SBS.pack (map datraByteWord8 (NonEmpty.toList bytes)))

fromBytes :: [DatraByte] -> DatraString
fromBytes [] = EmptyDatraString
fromBytes bytes =
  NonEmptyDatraStringValue
    (NonEmptyDatraString (SBS.pack (map datraByteWord8 bytes)))

nonEmptyFromBytes :: [DatraByte] -> Maybe NonEmptyDatraString
nonEmptyFromBytes [] = Nothing
nonEmptyFromBytes bytes =
  Just (NonEmptyDatraString (SBS.pack (map datraByteWord8 bytes)))

toBytes :: NonEmptyDatraString -> [DatraByte]
toBytes (NonEmptyDatraString bytes) = map DatraByte (SBS.unpack bytes)

datraStringToBytes :: DatraString -> [DatraByte]
datraStringToBytes EmptyDatraString = []
datraStringToBytes (NonEmptyDatraStringValue text) = toBytes text

toRawString :: NonEmptyDatraString -> String
toRawString = map datraByteToChar . toBytes

datraStringToRaw :: DatraString -> String
datraStringToRaw EmptyDatraString = ""
datraStringToRaw (NonEmptyDatraStringValue text) = toRawString text

nonEmptyLength :: NonEmptyDatraString -> Natural
nonEmptyLength (NonEmptyDatraString bytes) = fromIntegral (SBS.length bytes)

datraStringLength :: DatraString -> Natural
datraStringLength EmptyDatraString = 0
datraStringLength (NonEmptyDatraStringValue text) = nonEmptyLength text

isSingleByte :: NonEmptyDatraString -> Maybe DatraByte
isSingleByte (NonEmptyDatraString bytes)
  | SBS.length bytes == 1 = Just (DatraByte (SBS.index bytes 0))
  | otherwise = Nothing

concatNonEmpty :: NonEmptyDatraString -> NonEmptyDatraString -> NonEmptyDatraString
concatNonEmpty (NonEmptyDatraString left) (NonEmptyDatraString right) =
  NonEmptyDatraString (left <> right)

concatDatraString :: DatraString -> DatraString -> DatraString
concatDatraString EmptyDatraString right = right
concatDatraString left EmptyDatraString = left
concatDatraString (NonEmptyDatraStringValue left) (NonEmptyDatraStringValue right) =
  NonEmptyDatraStringValue (concatNonEmpty left right)

indexNonEmpty :: NonEmptyDatraString -> Natural -> Maybe DatraByte
indexNonEmpty (NonEmptyDatraString bytes) position
  | position < fromIntegral (SBS.length bytes) =
      Just (DatraByte (SBS.index bytes (fromIntegral position)))
  | otherwise = Nothing

sliceNonEmptyAtPositions :: NonEmptyDatraString -> [Natural] -> Maybe DatraString
sliceNonEmptyAtPositions (NonEmptyDatraString bytes) positions = do
  selected <- traverse lookupByte positions
  pure (fromBytes selected)
  where
    len = fromIntegral (SBS.length bytes) :: Natural
    lookupByte :: Natural -> Maybe DatraByte
    lookupByte position
      | position < len = Just (DatraByte (SBS.index bytes (fromIntegral position)))
      | otherwise = Nothing

startsWithByte :: DatraByte -> NonEmptyDatraString -> Bool
startsWithByte (DatraByte target) (NonEmptyDatraString bytes) =
  SBS.length bytes > 0 && SBS.index bytes 0 == (target :: Word8)
