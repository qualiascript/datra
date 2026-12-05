.PHONY: check check-alignment check-types-focused coverage verify-liquid verify-liquid-focused verify-liquid-plan docker-images docker-development docker-prod

CABAL_PROJECT ?= cabal.project
CABAL := cabal --project-file=$(CABAL_PROJECT)
RUNTIME_BUILD_DIR ?= dist-runtime
RUNTIME_CABAL := $(CABAL) --builddir=$(RUNTIME_BUILD_DIR)
CORE_TEST_PATTERN ?=
MODULES ?=
BINDERS ?=
HEAP_LIMIT ?=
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

verify-liquid:
	python3 ../scripts/check_solver.py
	$(CABAL) build lib:datra-haskell -fliquid -j1

# The driver checks only the selected modules' dependency closure and retains
# refinement-sensitive cache entries separately from Cabal's complete build.
# BINDERS narrows proof diagnostics without certifying the target module.
# The plan target reports cache misses without invoking the compiler.
verify-liquid-focused verify-liquid-plan:
	python3 ../scripts/check_liquid_modules.py $(MODULES) $(if $(HEAP_LIMIT),--heap-limit $(HEAP_LIMIT)) $(foreach binder,$(BINDERS),--binder $(binder)) $(if $(filter verify-liquid-plan,$@),--dry-run)

# Check the current source closure without the proof plugin or proof-cache writes.
check-types-focused:
	python3 ../scripts/check_liquid_modules.py $(MODULES) $(if $(HEAP_LIMIT),--heap-limit $(HEAP_LIMIT)) --typecheck

docker-images: docker-development docker-prod

docker-development:
	docker build --target development --tag datra-haskell:development .

docker-prod:
	docker build --target prod --tag datra-haskell:prod .
