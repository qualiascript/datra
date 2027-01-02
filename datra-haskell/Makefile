.PHONY: check check-alignment check-types-focused coverage prepare-liquid-dependencies prepare-liquid-toolchain verify-liquid verify-liquid-focused verify-liquid-plan docker-images docker-development docker-prod

CABAL_PROJECT ?= cabal.project
CABAL := cabal --project-file=$(CABAL_PROJECT)
include ../scripts/liquid.mk
RUNTIME_BUILD_DIR ?= dist-runtime
RUNTIME_CABAL := $(CABAL) --builddir=$(RUNTIME_BUILD_DIR)
CORE_TEST_PATTERN ?=
MODULES ?=
BINDERS ?=
HEAP_LIMIT ?=
STACK_LIMIT ?=
MAX_CHECKS ?=
ifneq ($(wildcard ../.tools/z3-4.15.4/bin/z3),)
export PATH := $(abspath ../.tools/z3-4.15.4/bin):$(PATH)
endif

.DEFAULT_GOAL := docker-prod

check:
	cabal check
	$(RUNTIME_CABAL) build all --enable-tests -f-liquid -j1
	$(RUNTIME_CABAL) test all -f-liquid -j1 --test-show-details=direct

# Runtime validation for the Lean alignment goal excludes language tests.
check-alignment:
	cabal check
	$(RUNTIME_CABAL) test test:datra-core-test -f-liquid -j1 --test-show-details=direct $(if $(CORE_TEST_PATTERN),--test-option='--pattern=$(CORE_TEST_PATTERN)')

coverage:
	$(RUNTIME_CABAL) test all --enable-coverage -f-liquid -j1 --test-show-details=direct

prepare-liquid-dependencies prepare-liquid-toolchain:
	$(MAKE) -C .. $@

verify-liquid: $(if $(filter $(LIQUID_TOOLCHAIN_DIR)/cabal.project,$(abspath $(LIQUID_PROJECT))),prepare-liquid-dependencies)
	python3 ../scripts/check_solver.py
	$(LIQUID_CABAL) build lib:datra-haskell -fliquid -j1

# The driver checks only the selected modules' dependency closure and retains
# refinement-sensitive cache entries separately from Cabal's complete build.
# BINDERS narrows proof diagnostics without certifying the target module.
# The plan target reports cache misses without invoking the compiler.
# COMPACT_GC=1 requests in-place collection, 0 clears a remembered request.
# Leave it unset to reuse the setting from each successful export.
# STACK_LIMIT overrides the compiler stack cap; successful exports remember it.
# MAX_CHECKS yields between full modules with exit 2 while the selection is incomplete.
verify-liquid-focused verify-liquid-plan:
	CABAL_PROJECT="$(LIQUID_PROJECT)" python3 ../scripts/check_liquid_modules.py $(MODULES) $(if $(LIQUID_BUILD_DIR),--build-dir "$(LIQUID_BUILD_DIR)") $(if $(HEAP_LIMIT),--heap-limit $(HEAP_LIMIT)) $(if $(STACK_LIMIT),--stack-limit $(STACK_LIMIT)) $(if $(filter 1,$(COMPACT_GC)),--compact,$(if $(filter 0,$(COMPACT_GC)),--no-compact)) $(if $(MAX_CHECKS),--max-checks $(MAX_CHECKS)) $(foreach binder,$(BINDERS),--binder $(binder)) $(if $(filter verify-liquid-plan,$@),--dry-run)

# Check the current source closure without the proof plugin or proof-cache writes.
check-types-focused:
	CABAL_PROJECT="$(LIQUID_PROJECT)" python3 ../scripts/check_liquid_modules.py $(MODULES) $(if $(LIQUID_BUILD_DIR),--build-dir "$(LIQUID_BUILD_DIR)") $(if $(HEAP_LIMIT),--heap-limit $(HEAP_LIMIT)) $(if $(STACK_LIMIT),--stack-limit $(STACK_LIMIT)) --typecheck

docker-images: docker-development docker-prod

docker-development:
	docker build --target development --tag datra-haskell:development .

docker-prod:
	docker build --target prod --tag datra-haskell:prod .
