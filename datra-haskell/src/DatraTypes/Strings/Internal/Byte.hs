-- | Pure 8-bit Datra byte representation and 256-bit character-set algebra.
--
-- Internal to @DatraTypes.Strings@ (hidden in Cabal @other-modules@) and
-- 100% domain-agnostic: knows no Datra lexical characters or surface syntax.
module DatraTypes.Strings.Internal.Byte
  ( asciiCardinality
  , maxAsciiCode
  , isAsciiByte
  , DatraByte (..)
  , datraByteFromWord8
  , datraByteFromChar
  , datraByteToChar
  , datraByteFromNatural
  , CharSet (..)
  , emptyCharSet
  , allCharSet
  , singletonCharSet
  , charSetFromRange
  , charSetFromBytes
  , charSetMember
  , charSetUnion
  , charSetIntersection
  , charSetComplement
  , charSetDifference
  , charSetNull
  , charSetSize
  , charSetMinByte
  , charSetToBytes
  , charSetMinterms
  ) where

import Data.Bits
  ( bit
  , complement
  , countTrailingZeros
  , popCount
  , testBit
  , (.&.)
  , (.|.)
  )
import Data.Char (chr, ord)
import Data.List (foldl')
import Data.Word (Word64, Word8)
import DatraLanguage.Identifier (isAsciiCharacter)
import Numeric.Natural (Natural)

asciiCardinality :: Natural
asciiCardinality = 256

maxAsciiCode :: Word8
maxAsciiCode = 255

isAsciiByte :: Char -> Bool
isAsciiByte = isAsciiCharacter

-- | A validated Datra character byte (@0..255@ by construction).
newtype DatraByte = DatraByte
  { datraByteWord8 :: Word8
  }
  deriving (Eq, Ord, Show)

datraByteFromWord8 :: Word8 -> DatraByte
datraByteFromWord8 = DatraByte

datraByteFromChar :: Char -> Maybe DatraByte
datraByteFromChar character
  | isAsciiByte character = Just (DatraByte (fromIntegral (ord character)))
  | otherwise = Nothing

datraByteToChar :: DatraByte -> Char
datraByteToChar (DatraByte byte) = chr (fromIntegral byte)

datraByteFromNatural :: Natural -> Maybe DatraByte
datraByteFromNatural code
  | code < asciiCardinality = Just (DatraByte (fromIntegral code))
  | otherwise = Nothing

-- | Exact 256-bit set of 'DatraByte' values.
data CharSet = CharSet !Word64 !Word64 !Word64 !Word64
  deriving (Eq, Ord, Show)

emptyCharSet :: CharSet
emptyCharSet = CharSet 0 0 0 0

allCharSet :: CharSet
allCharSet =
  CharSet maxBound maxBound maxBound maxBound

singletonCharSet :: DatraByte -> CharSet
singletonCharSet (DatraByte byte) =
  let index = fromIntegral byte :: Int
      lane = index `div` 64
      offset = index `mod` 64
      mask = bit offset :: Word64
  in case lane of
      0 -> CharSet mask 0 0 0
      1 -> CharSet 0 mask 0 0
      2 -> CharSet 0 0 mask 0
      _ -> CharSet 0 0 0 mask

charSetFromRange :: DatraByte -> DatraByte -> CharSet
charSetFromRange (DatraByte lo) (DatraByte hi)
  | lo > hi = emptyCharSet
  | otherwise = charSetFromBytes [DatraByte byte | byte <- [lo .. hi]]

charSetFromBytes :: [DatraByte] -> CharSet
charSetFromBytes =
  foldl' (\acc byte -> charSetUnion acc (singletonCharSet byte)) emptyCharSet

charSetMember :: DatraByte -> CharSet -> Bool
charSetMember (DatraByte byte) (CharSet w0 w1 w2 w3) =
  let index = fromIntegral byte :: Int
      lane = index `div` 64
      offset = index `mod` 64
  in case lane of
      0 -> testBit w0 offset
      1 -> testBit w1 offset
      2 -> testBit w2 offset
      _ -> testBit w3 offset

charSetUnion :: CharSet -> CharSet -> CharSet
charSetUnion (CharSet a0 a1 a2 a3) (CharSet b0 b1 b2 b3) =
  CharSet (a0 .|. b0) (a1 .|. b1) (a2 .|. b2) (a3 .|. b3)

charSetIntersection :: CharSet -> CharSet -> CharSet
charSetIntersection (CharSet a0 a1 a2 a3) (CharSet b0 b1 b2 b3) =
  CharSet (a0 .&. b0) (a1 .&. b1) (a2 .&. b2) (a3 .&. b3)

charSetComplement :: CharSet -> CharSet
charSetComplement (CharSet w0 w1 w2 w3) =
  CharSet (complement w0) (complement w1) (complement w2) (complement w3)

charSetDifference :: CharSet -> CharSet -> CharSet
charSetDifference left right =
  charSetIntersection left (charSetComplement right)

charSetNull :: CharSet -> Bool
charSetNull (CharSet w0 w1 w2 w3) =
  w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0

charSetSize :: CharSet -> Natural
charSetSize (CharSet w0 w1 w2 w3) =
  fromIntegral (popCount w0 + popCount w1 + popCount w2 + popCount w3)

charSetMinByte :: CharSet -> Maybe DatraByte
charSetMinByte (CharSet w0 w1 w2 w3)
  | w0 /= 0 = Just (DatraByte (fromIntegral (countTrailingZeros w0)))
  | w1 /= 0 = Just (DatraByte (fromIntegral (64 + countTrailingZeros w1)))
  | w2 /= 0 = Just (DatraByte (fromIntegral (128 + countTrailingZeros w2)))
  | w3 /= 0 = Just (DatraByte (fromIntegral (192 + countTrailingZeros w3)))
  | otherwise = Nothing

charSetToBytes :: CharSet -> [DatraByte]
charSetToBytes (CharSet w0 w1 w2 w3) =
  laneBytes 0 w0 <> laneBytes 64 w1 <> laneBytes 128 w2 <> laneBytes 192 w3
  where
    laneBytes :: Int -> Word64 -> [DatraByte]
    laneBytes base word
      | word == 0 = []
      | otherwise =
          let offset = countTrailingZeros word
              cleared = word .&. (word - 1)
          in DatraByte (fromIntegral (base + offset)) : laneBytes base cleared

-- | Partition 'allCharSet' into pairwise-disjoint nonempty equivalence classes
-- (minterms) induced by the supplied character sets.
charSetMinterms :: [CharSet] -> [CharSet]
charSetMinterms = foldl' refine [allCharSet]
  where
    refine :: [CharSet] -> CharSet -> [CharSet]
    refine classes target
      | charSetNull target = classes
      | otherwise = concatMap splitOne classes
      where
        splitOne cls =
          let inside = charSetIntersection cls target
              outside = charSetDifference cls target
          in [part | part <- [inside, outside], not (charSetNull part)]
