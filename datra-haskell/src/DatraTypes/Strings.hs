-- | Sealed public facade for Datra's string, character, regular string-language,
-- and string-template subsystem.
--
-- All internal representations (@DatraTypes.Strings.Internal.*@ and
-- @DatraTypes.Strings.Value@) are hidden in Cabal @other-modules@. Concrete
-- strings ('NonEmptyDatraString') are immutable, validated by construction,
-- and indivisible outside this subsystem; empty strings are represented
-- strictly as @Nothing :: Maybe NonEmptyDatraString@ and 'emptyMapValue' at
-- runtime. Identifier and declaration name families are sealed as
-- 'NonEmptyStringLang' (proven inhabited and non-nullable).
module DatraTypes.Strings
  ( -- * Opaque nonempty byte string & controlled boundary projections
    NonEmptyDatraString
  , fromCharString
  , nonEmptyFromText
  , nonEmptyStringToText
  , encodeNatural
  , encodeInteger
  , decodeCanonicalNatural
  , decodeCanonicalInteger
    -- * Exact regular string languages & sealed non-empty name languages
  , StringLang
  , langEmpty
  , langIsEmpty
  , langUnion
  , langConcat
  , langLiteral
  , langString
  , langStr
  , langSingleLiteral
  , langMember
  , langOverlapWitness
  , langIsSubset
  , langInhabitation
  , langFiniteEnumeration
  , stringFederationLang
  , NonEmptyStringLang
  , nonEmptyStringLang
  , nonEmptyLangToLang
  , nonEmptyLangLiteral
  , nonEmptyLangSingleLiteral
  , nonEmptyLangUnion
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangIsSubset
  , nonEmptyLangInhabitation
  , nonEmptyLangFiniteKeys
  , nonEmptyLangRepresentative
  , NonEmptyStringFederation
  , nonEmptyFederationLang
  , nonEmptyFederationMember
    -- * Runtime string values & host builtins
  , emptyStringValue
  , nonEmptyStringValue
  , maybeStringValue
  , validateDatraString
  , validateNonEmptyDatraString
  , stringValue
  , stringLangValue
  , valueString
  , valueNonEmptyString
  , charTypeValue
  , naturalLiteralTypeValue
  , parseNaturalFunctionBody
  , stringLanguageOf
  , valueProducesStrings
  , decideStringElementsIn
  , declarationSkeletonLang
  , emptyIdentifierError
  , requireNonEmptyStringLang
    -- * Compiled string templates & semantic codecs
  , CompiledTemplateEvidence (..)
  , CompiledStringTemplate
  , CompiledTemplateResult (..)
  , TemplatePiece (..)
  , singletonCaptureTemplate
  , compileStringTemplate
  , constantStringValue
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateIdentifierImage
  , provedStringTemplateValue
  ) where

import DatraTypes.Strings.Internal.Codec
  ( constantStringValue
  , prepareTemplateEvidence
  , prepareTemplateIdentifierImage
  , provedStringTemplateValue
  , templateOrdinalFamily
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalInteger
  , decodeCanonicalNatural
  , encodeInteger
  , encodeNatural
  )
import DatraTypes.Strings.Internal.Lang
  ( NonEmptyStringFederation
  , NonEmptyStringLang
  , StringLang
  , langInhabitation
  , langConcat
  , langEmpty
  , langFiniteEnumeration
  , langIsEmpty
  , langIsSubset
  , langLiteral
  , langMember
  , langOverlapWitness
  , langSingleLiteral
  , langStr
  , langString
  , langUnion
  , nonEmptyFederationLang
  , nonEmptyFederationMember
  , nonEmptyLangInhabitation
  , nonEmptyLangFiniteKeys
  , nonEmptyLangIsSubset
  , nonEmptyLangLiteral
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangRepresentative
  , nonEmptyLangSingleLiteral
  , nonEmptyLangToLang
  , nonEmptyLangUnion
  , nonEmptyStringLang
  , stringFederationLang
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateEvidence (..)
  , CompiledTemplateResult (..)
  , TemplatePiece (..)
  , compileStringTemplate
  , singletonCaptureTemplate
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromCharString
  , nonEmptyFromText
  , nonEmptyStringToText
  )
import DatraTypes.Strings.Value
  ( charTypeValue
  , decideStringElementsIn
  , declarationSkeletonLang
  , emptyIdentifierError
  , requireNonEmptyStringLang
  , emptyStringValue
  , maybeStringValue
  , naturalLiteralTypeValue
  , nonEmptyStringValue
  , parseNaturalFunctionBody
  , stringLangValue
  , stringLanguageOf
  , stringValue
  , validateDatraString
  , validateNonEmptyDatraString
  , valueNonEmptyString
  , valueProducesStrings
  , valueString
  )
