-- | Public sealed facade for the Datra string, character, string-federation,
-- and string-template subsystem.
--
-- All internal modules (@DatraTypes.Strings.Internal.*@ and
-- @DatraTypes.Strings.Value@) remain hidden in Cabal @other-modules@.
module DatraTypes.Strings
  ( -- * Opaque byte and nonempty string types
    DatraByte
  , asciiCardinality
  , isAsciiByte
  , datraByteFromChar
  , datraByteToChar
  , NonEmptyDatraString
  , fromCharString
  , nonEmptyLength
  , nonEmptyStringToText
    -- * Regular string-language & federation algebra
  , StringLang
  , LangCardinality (..)
  , langEmpty
  , langEmptyString
  , langLiteral
  , langString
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
  , stringFederationLiteral
  , stringFederationMember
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
  , maybeStringValue
  , validateDatraString
  , stringValue
  , valueString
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
  , stringToIdentifierName
  , declarationSkeletonFederation
    -- * Compiled string templates & bidirectional codecs
  , CompiledTemplateSegment (..)
  , CompiledTemplateEvidence (..)
  , CompiledStringTemplate
  , CompiledTemplateResult (..)
  , compiledTemplateSegments
  , compiledTemplateEvidence
  , compiledTemplateResultSegments
  , TemplatePiece (..)
  , makeCompiledStringTemplate
  , compileStringTemplate
  , withCompiledTemplateEvidence
  , compiledTemplateCaptures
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
  , canonicalTemplateString
  , canonicalTemplateResultText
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
  , canonicalTemplateResultText
  , canonicalTemplateString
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
  , langString
  , langUnambiguousConcat
  , langUnion
  , stringFederationCardinality
  , stringFederationFiniteKeys
  , stringFederationLang
  , stringFederationLiteral
  , stringFederationMember
  , stringFederationOverlap
  , stringFederationSkeleton
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateEvidence (..)
  , CompiledTemplateResult (..)
  , CompiledTemplateSegment (..)
  , TemplatePiece (..)
  , compileStringTemplate
  , compiledTemplateCaptures
  , compiledTemplateEvidence
  , compiledTemplateLang
  , compiledTemplateResultSegments
  , compiledTemplateSegments
  , compiledTemplateSkeleton
  , makeCompiledStringTemplate
  , withCompiledTemplateEvidence
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromCharString
  , nonEmptyLength
  , nonEmptyStringToText
  )
import DatraTypes.Strings.Value
  ( accessStringValue
  , charTypeValue
  , declarationSkeletonFederation
  , emptyMapValue
  , emptyStringValue
  , isCharType
  , isNaturalLiteralType
  , maybeStringValue
  , naturalLiteralTypeValue
  , nonEmptyStringValue
  , parseNaturalFunctionBody
  , stringFederationOf
  , stringFederationValue
  , stringLanguageOf
  , stringToIdentifierName
  , stringToSourceLiteral
  , stringValue
  , tryConcatStringValues
  , validateDatraString
  , valueNonEmptyString
  , valueProducesStrings
  , valueString
  )
