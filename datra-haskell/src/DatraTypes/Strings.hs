-- | Public sealed facade for Datra strings, characters, and string federations.
--
-- Concrete string and byte constructors remain private to
-- @DatraTypes.Strings.Internal.*@ (hidden in Cabal @other-modules@): external
-- callers cannot unpack characters, slice strings directly, or construct
-- unvalidated strings.
module DatraTypes.Strings
  ( -- * Opaque types (constructors intentionally hidden)
    DatraByte
  , CharSet
  , NonEmptyDatraString
  , DatraString
  , RegularLang
  , StringLang
  , LangCardinality (..)
  , StringFederation
  , StringFederationOverlap (..)
    -- * Byte & character-set authority
  , asciiCardinality
  , maxAsciiCode
  , isAsciiByte
    -- * Validated string & federation constructors
  , emptyStringValue
  , stringValue
  , charTypeValue
  , naturalLiteralTypeValue
  , stringFederationValue
    -- * String-federation algebra & queries
  , stringLanguageOf
  , stringFederationOf
  , valueProducesStrings
  , isCharType
  , isNaturalLiteralType
  , stringFederationMember
  , stringFederationSubset
  , stringFederationOverlap
  , stringFederationCardinality
  , stringFederationFiniteKeys
  , stringFederationIsPrivate
  , langIsSubset
  , langEquals
  , langOverlapWitness
  , langIsPrivate
  , langCardinality
  , langUnambiguousConcat
    -- * Controlled boundary projections
  , valueDatraString
  , valueNonEmptyString
  , stringToSourceLiteral
  , datraStringToText
  , nonEmptyStringToText
  , stringToIdentifierName
  , declarationSkeletonFederation
  , finiteStringFederationMembers
  , stringFederationRepresentative
  , stringFederationDistinctMembers
  , decideStringFederationOverlap
  , checkDistinctPairs
  , requireDisjointImageOverlap
  , requireDisjointNameOverlap
  ) where

import DatraTypes.Strings.Internal.Byte
  ( CharSet
  , DatraByte
  , asciiCardinality
  , isAsciiByte
  , maxAsciiCode
  )
import DatraTypes.Strings.Internal.Lang
  ( LangCardinality (..)
  , RegularLang
  , StringFederation
  , StringLang
  , langCardinality
  , langEquals
  , langIsPrivate
  , langIsSubset
  , langOverlapWitness
  , langUnambiguousConcat
  , stringFederationCardinality
  , stringFederationFiniteKeys
  , stringFederationIsPrivate
  , stringFederationMember
  , stringFederationOverlap
  , stringFederationSubset
  )
import DatraTypes.Strings.Internal.Text
  ( DatraString
  , NonEmptyDatraString
  )
import DatraTypes.Strings.Value
  ( StringFederationOverlap (..)
  , charTypeValue
  , checkDistinctPairs
  , datraStringToText
  , decideStringFederationOverlap
  , declarationSkeletonFederation
  , emptyStringValue
  , finiteStringFederationMembers
  , isCharType
  , isNaturalLiteralType
  , naturalLiteralTypeValue
  , nonEmptyStringToText
  , requireDisjointImageOverlap
  , requireDisjointNameOverlap
  , stringFederationDistinctMembers
  , stringFederationOf
  , stringFederationRepresentative
  , stringFederationValue
  , stringLanguageOf
  , stringToIdentifierName
  , stringToSourceLiteral
  , stringValue
  , valueDatraString
  , valueNonEmptyString
  , valueProducesStrings
  )
