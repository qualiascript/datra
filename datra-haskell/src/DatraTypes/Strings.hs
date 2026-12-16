-- | Sealed public facade for Datra's string, character, regular string-language,
-- and string-template subsystem.
--
-- All internal representations (@DatraTypes.Strings.Internal.*@ and
-- @DatraTypes.Strings.Value@) are hidden in Cabal @other-modules@. Concrete
-- strings ('NonEmptyDatraString') are immutable, validated by construction,
-- and indivisible outside this subsystem; empty strings are represented
-- strictly as @Nothing :: Maybe NonEmptyDatraString@ and 'emptyMapValue' at
-- runtime. Identifier and declaration name families are sealed as
-- 'NonEmptyStringLang' (proven to reject @""@).
module DatraTypes.Strings
  ( -- * Opaque nonempty byte string & controlled boundary projections
    NonEmptyDatraString
  , nonEmptyFromText
  , nonEmptyStringToText
    -- * Exact regular string languages & sealed non-empty name languages
  , StringLang
  , langEmptyString
  , langSingleLiteral
  , langMember
  , langOverlapWitness
  , langIsSubset
  , LangCardinality (..)
  , langCardinality
  , langFiniteKeys
  , NonEmptyStringLang
  , nonEmptyStringLang
  , nonEmptyLangToLang
  , nonEmptyLangLiteral
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangFiniteKeys
  , nonEmptyLangRepresentative
  , StringFederation (..)
  , stringFederationLiteral
  , stringFederationMember
    -- * Runtime string values & host builtins
  , emptyStringValue
  , nonEmptyStringValue
  , maybeStringValue
  , validateDatraString
  , validateNonEmptyDatraString
  , stringValue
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
    -- * Compiled string templates & semantic codecs
  , CompiledTemplateSegment (..)
  , CompiledTemplateEvidence (..)
  , CompiledStringTemplate
  , CompiledTemplateResult (..)
  , TemplatePiece (..)
  , compiledTemplateSegments
  , makeCompiledStringTemplate
  , singletonCaptureTemplate
  , compileStringTemplate
  , constantStringValue
  , canonicalTemplateText
  , canonicalTemplateResultText
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateIdentifierImage
  , provedStringTemplateValue
  ) where

import DatraTypes.Strings.Internal.Codec
  ( canonicalTemplateResultText
  , canonicalTemplateText
  , constantStringValue
  , prepareTemplateEvidence
  , prepareTemplateIdentifierImage
  , provedStringTemplateValue
  , templateOrdinalFamily
  )
import DatraTypes.Strings.Internal.Lang
  ( LangCardinality (..)
  , NonEmptyStringLang
  , StringFederation (..)
  , StringLang
  , langCardinality
  , langEmptyString
  , langFiniteKeys
  , langIsSubset
  , langMember
  , langOverlapWitness
  , langSingleLiteral
  , nonEmptyLangFiniteKeys
  , nonEmptyLangLiteral
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangRepresentative
  , nonEmptyLangToLang
  , nonEmptyStringLang
  , stringFederationLiteral
  , stringFederationMember
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledStringTemplate
  , CompiledTemplateEvidence (..)
  , CompiledTemplateResult (..)
  , CompiledTemplateSegment (..)
  , TemplatePiece (..)
  , compileStringTemplate
  , compiledTemplateSegments
  , makeCompiledStringTemplate
  , singletonCaptureTemplate
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyFromText
  , nonEmptyStringToText
  )
import DatraTypes.Strings.Value
  ( charTypeValue
  , decideStringElementsIn
  , declarationSkeletonLang
  , emptyIdentifierError
  , emptyStringValue
  , maybeStringValue
  , naturalLiteralTypeValue
  , nonEmptyStringValue
  , parseNaturalFunctionBody
  , stringLanguageOf
  , stringValue
  , validateDatraString
  , validateNonEmptyDatraString
  , valueNonEmptyString
  , valueProducesStrings
  , valueString
  )
