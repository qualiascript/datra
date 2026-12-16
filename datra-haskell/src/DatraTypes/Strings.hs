-- | Public sealed facade for the Datra string, character, string-federation,
-- and string-template subsystem.
--
-- All internal modules (@DatraTypes.Strings.Internal.*@ and
-- @DatraTypes.Strings.Value@) remain hidden in Cabal @other-modules@.
module DatraTypes.Strings
  ( -- * Opaque byte and string types
    DatraByte
  , asciiCardinality
  , isAsciiByte
  , datraByteFromChar
  , datraByteToChar
  , NonEmptyDatraString
  , DatraString
  , emptyDatraString
  , fromNonEmptyString
  , fromCharString
  , nonEmptyFromCharString
  , datraStringToChars
  , nonEmptyDatraStringToChars
  , datraStringLength
  , concatDatraString
  , concatDatraStrings
    -- * Regular string-language & federation algebra
  , StringLang
  , LangCardinality (..)
  , langEmpty
  , langEmptyString
  , langLiteral
  , langDatraString
  , langAnyChar
  , langStr
  , langInhabitedStr
  , langStartsWithByte
  , langConcat
  , langUnion
  , langRepeat
  , langOpaque
  , langMember
  , langOverlapWitness
  , langIsSubset
  , langEquals
  , langCardinality
  , langUnambiguousConcat
  , StringFederation
  , stringFederationLang
  , stringFederationEmpty
  , stringFederationLiteral
  , stringFederationUnion
  , stringFederationConcat
  , stringFederationMember
  , stringFederationSubset
  , stringFederationOverlap
  , stringFederationCardinality
  , stringFederationFiniteKeys
  , stringFederationSkeleton
    -- * Decimal authority
  , langNaturalLiteral
  , encodeNatural
  , encodeInteger
  , decodeCanonicalNatural
  , decodeCanonicalInteger
    -- * Runtime string values & host builtins
  , emptyMapValue
  , emptyStringValue
  , nonEmptyStringValue
  , datraStringValue
  , stringValue
  , valueDatraString
  , valueNonEmptyString
  , stringFederationValue
  , charTypeValue
  , naturalLiteralTypeValue
  , parseNaturalFunctionBody
  , isCharType
  , isNaturalLiteralType
  , stringLanguageOf
  , stringFederationOf
  , valueProducesStrings
  , tryConcatStringValues
  , accessStringValue
  , stringToSourceLiteral
  , datraStringToText
  , nonEmptyStringToText
  , stringToIdentifierName
  , declarationSkeletonFederation
    -- * Compiled string templates & bidirectional codecs
  , CompiledTemplateSegment (..)
  , CompiledTemplateEvidence (..)
  , CompiledStringTemplate
  , compiledTemplateSegments
  , compiledTemplateEvidence
  , TemplatePiece (..)
  , makeCompiledStringTemplate
  , compileStringTemplate
  , withCompiledTemplateEvidence
  , compiledTemplateHasCaptures
  , compiledTemplateCaptures
  , compiledTemplateStaticLiteral
  , compiledTemplateLang
  , compiledTemplateSkeleton
  , StringCodec
  , codecLanguage
  , codecDecode
  , codecOrdinal
  , codecInjective
  , codecForDomain
  , constantStringValue
  , encodeInterpolatedValue
  , canonicalTemplateText
  , canonicalTemplateDatraString
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateImage
  , provedStringTemplateValue
  ) where

import DatraTypes.Strings.Internal.Byte
  ( DatraByte
  , asciiCardinality
  , datraByteFromChar
  , datraByteToChar
  , isAsciiByte
  )
import DatraTypes.Strings.Internal.Codec
  ( StringCodec
  , canonicalTemplateDatraString
  , canonicalTemplateText
  , codecDecode
  , codecForDomain
  , codecInjective
  , codecLanguage
  , codecOrdinal
  , constantStringValue
  , encodeInterpolatedValue
  , prepareTemplateEvidence
  , prepareTemplateImage
  , provedStringTemplateValue
  , templateOrdinalFamily
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalInteger
  , decodeCanonicalNatural
  , encodeInteger
  , encodeNatural
  , langNaturalLiteral
  )
import DatraTypes.Strings.Internal.Lang
  ( LangCardinality (..)
  , StringFederation
  , StringLang
  , langAnyChar
  , langCardinality
  , langConcat
  , langDatraString
  , langEmpty
  , langEmptyString
  , langEquals
  , langInhabitedStr
  , langIsSubset
  , langLiteral
  , langMember
  , langOpaque
  , langOverlapWitness
  , langRepeat
  , langStartsWithByte
  , langStr
  , langUnambiguousConcat
  , langUnion
  , stringFederationCardinality
  , stringFederationConcat
  , stringFederationEmpty
  , stringFederationFiniteKeys
  , stringFederationLang
  , stringFederationLiteral
  , stringFederationMember
  , stringFederationOverlap
  , stringFederationSkeleton
  , stringFederationSubset
  , stringFederationUnion
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateEvidence (..)
  , CompiledTemplateSegment (..)
  , TemplatePiece (..)
  , compileStringTemplate
  , compiledTemplateCaptures
  , compiledTemplateEvidence
  , compiledTemplateHasCaptures
  , compiledTemplateLang
  , compiledTemplateSegments
  , compiledTemplateSkeleton
  , compiledTemplateStaticLiteral
  , makeCompiledStringTemplate
  , withCompiledTemplateEvidence
  )
import DatraTypes.Strings.Internal.Text
  ( DatraString
  , NonEmptyDatraString
  , concatDatraString
  , concatDatraStrings
  , datraStringLength
  , datraStringToChars
  , emptyDatraString
  , fromCharString
  , fromNonEmptyString
  , nonEmptyDatraStringToChars
  , nonEmptyFromCharString
  )
import DatraTypes.Strings.Value
  ( accessStringValue
  , charTypeValue
  , datraStringToText
  , datraStringValue
  , declarationSkeletonFederation
  , emptyMapValue
  , emptyStringValue
  , isCharType
  , isNaturalLiteralType
  , naturalLiteralTypeValue
  , nonEmptyStringToText
  , nonEmptyStringValue
  , parseNaturalFunctionBody
  , stringFederationOf
  , stringFederationValue
  , stringLanguageOf
  , stringToIdentifierName
  , stringToSourceLiteral
  , stringValue
  , tryConcatStringValues
  , valueDatraString
  , valueNonEmptyString
  , valueProducesStrings
  )
