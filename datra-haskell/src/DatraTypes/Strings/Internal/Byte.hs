-- | Pure 8-bit Datra byte representation and 256-bit character-set algebra.
--
-- Internal to @DatraTypes.Strings@ (hidden in Cabal @other-modules@) and
-- 100% domain-agnostic: knows no Datra lexical characters or surface syntax.
module DatraTypes.Strings.Internal.Byte
  ( DatraByte (..)
  , isAsciiCharacter
  , isPrintableAsciiCharacter
  , datraByteFromChar
  , datraByteToChar
  , nextByte
  , prevByte
  , asciiCharByte
  , zeroByte
  , oneByte
  , nineByte
  , CharSet
  , emptyCharSet
  , allCharSet
  , singletonCharSet
  , charSetFromRange
  , charSetFromChars
  , asciiLowerCharSet
  , asciiUpperCharSet
  , asciiDigitCharSet
  , asciiNonZeroDigitCharSet
  , charSetMember
  , charSetUnion
  , charSetUnions
  , charSetNull
  , charSetSize
  , charSetMinByte
  , charSetToBytes
  , charSetMinterms
  ) where

import Data.Char (chr, ord)
import Data.IntSet (IntSet)
import Data.IntSet qualified as IntSet
import Data.Word (Word8)
import Numeric.Natural (Natural)

-- | A validated Datra character byte (@0..255@ by construction).
newtype DatraByte = DatraByte
  { datraByteWord8 :: Word8
  }
  deriving (Eq, Ord, Show)

isAsciiCharacter :: Char -> Bool
isAsciiCharacter character = ord character < 256

isPrintableAsciiCharacter :: Char -> Bool
isPrintableAsciiCharacter character =
  0x20 <= ord character && ord character <= 0x7e

datraByteFromChar :: Char -> Maybe DatraByte
datraByteFromChar character
  | isAsciiCharacter character = Just (DatraByte (fromIntegral (ord character)))
  | otherwise = Nothing

datraByteToChar :: DatraByte -> Char
datraByteToChar (DatraByte byte) = chr (fromIntegral byte)

nextByte :: DatraByte -> Maybe DatraByte
nextByte (DatraByte byte)
  | byte == maxBound = Nothing
  | otherwise = Just (DatraByte (succ byte))

prevByte :: DatraByte -> Maybe DatraByte
prevByte (DatraByte byte)
  | byte == minBound = Nothing
  | otherwise = Just (DatraByte (pred byte))

asciiCharByte :: Char -> DatraByte
asciiCharByte = DatraByte . fromIntegral . ord

zeroByte, oneByte, nineByte :: DatraByte
zeroByte = asciiCharByte '0'
oneByte = asciiCharByte '1'
nineByte = asciiCharByte '9'

-- | Exact set of 8-bit 'DatraByte' values (@0..255@).
newtype CharSet = CharSet IntSet
  deriving (Eq, Ord, Show)

emptyCharSet :: CharSet
emptyCharSet = CharSet IntSet.empty

allCharSet :: CharSet
allCharSet = CharSet (IntSet.fromList [0 .. 255])

singletonCharSet :: DatraByte -> CharSet
singletonCharSet (DatraByte byte) = CharSet (IntSet.singleton (fromIntegral byte))

charSetFromRange :: DatraByte -> DatraByte -> CharSet
charSetFromRange (DatraByte lo) (DatraByte hi) =
  CharSet (IntSet.fromList [fromIntegral lo .. fromIntegral hi])

charSetFromChars :: [Char] -> CharSet
charSetFromChars = charSetUnions . map (maybe emptyCharSet singletonCharSet . datraByteFromChar)

asciiLowerCharSet :: CharSet
asciiLowerCharSet = charSetFromChars ['a' .. 'z']

asciiUpperCharSet :: CharSet
asciiUpperCharSet = charSetFromChars ['A' .. 'Z']

asciiDigitCharSet :: CharSet
asciiDigitCharSet = charSetFromRange zeroByte nineByte

asciiNonZeroDigitCharSet :: CharSet
asciiNonZeroDigitCharSet = charSetFromRange oneByte nineByte

charSetMember :: DatraByte -> CharSet -> Bool
charSetMember (DatraByte byte) (CharSet s) = IntSet.member (fromIntegral byte) s

charSetUnion :: CharSet -> CharSet -> CharSet
charSetUnion (CharSet a) (CharSet b) = CharSet (IntSet.union a b)

charSetUnions :: [CharSet] -> CharSet
charSetUnions = foldl' charSetUnion emptyCharSet

charSetNull :: CharSet -> Bool
charSetNull (CharSet s) = IntSet.null s

charSetSize :: CharSet -> Natural
charSetSize (CharSet s) = fromIntegral (IntSet.size s)

charSetMinByte :: CharSet -> Maybe DatraByte
charSetMinByte (CharSet s) = DatraByte . fromIntegral <$> IntSet.lookupMin s

charSetToBytes :: CharSet -> [DatraByte]
charSetToBytes (CharSet s) = map (DatraByte . fromIntegral) (IntSet.toList s)

-- | Partition 'allCharSet' into pairwise-disjoint nonempty equivalence classes
-- (minterms) induced by the supplied character sets.
charSetMinterms :: [CharSet] -> [CharSet]
charSetMinterms = foldl' refine [allCharSet]
  where
    refine classes (CharSet target)
      | IntSet.null target = classes
      | otherwise = concatMap splitOne classes
      where
        splitOne (CharSet cls) =
          [ CharSet part
          | part <- [IntSet.intersection cls target, IntSet.difference cls target]
          , not (IntSet.null part)
          ]
