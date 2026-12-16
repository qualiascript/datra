-- | Immutable, validated Datra byte-string carrier.
--
-- This module is internal to @DatraTypes.Strings@ (hidden in Cabal
-- @other-modules@) and is the ONLY module permitted to construct, inspect,
-- index, or concatenate concrete Datra strings.
module DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString (..)
  , DatraString (..)
  , fromCharString
  , fromByte
  , fromNonEmptyBytes
  , fromBytes
  , toBytes
  , datraStringToBytes
  , nonEmptyStringToText
  , datraStringToText
  , nonEmptyLength
  , datraStringLength
  , isSingleByte
  , concatNonEmpty
  , concatDatraString
  , concatDatraStrings
  , indexNonEmpty
  ) where

import Data.ByteString.Short (ShortByteString)
import Data.ByteString.Short qualified as SBS
import Data.List (foldl')
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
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
fromCharString characters = fromBytes <$> traverse validateOne characters
  where
    validateOne character =
      maybe (Left character) Right (datraByteFromChar character)

fromByte :: DatraByte -> NonEmptyDatraString
fromByte (DatraByte byte) = NonEmptyDatraString (SBS.singleton byte)

fromNonEmptyBytes :: NonEmpty DatraByte -> NonEmptyDatraString
fromNonEmptyBytes bytes =
  NonEmptyDatraString (SBS.pack (map datraByteWord8 (NonEmpty.toList bytes)))

fromBytes :: [DatraByte] -> DatraString
fromBytes =
  maybe EmptyDatraString (NonEmptyDatraStringValue . fromNonEmptyBytes)
    . NonEmpty.nonEmpty

toBytes :: NonEmptyDatraString -> [DatraByte]
toBytes (NonEmptyDatraString bytes) = map DatraByte (SBS.unpack bytes)

datraStringToBytes :: DatraString -> [DatraByte]
datraStringToBytes EmptyDatraString = []
datraStringToBytes (NonEmptyDatraStringValue text) = toBytes text

nonEmptyStringToText :: NonEmptyDatraString -> String
nonEmptyStringToText = map datraByteToChar . toBytes

datraStringToText :: DatraString -> String
datraStringToText EmptyDatraString = ""
datraStringToText (NonEmptyDatraStringValue text) = nonEmptyStringToText text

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

concatDatraStrings :: [DatraString] -> DatraString
concatDatraStrings = foldl' concatDatraString EmptyDatraString

indexNonEmpty :: NonEmptyDatraString -> Natural -> Maybe DatraByte
indexNonEmpty (NonEmptyDatraString bytes) position
  | position < fromIntegral (SBS.length bytes) =
      Just (DatraByte (SBS.index bytes (fromIntegral position)))
  | otherwise = Nothing
