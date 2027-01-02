.PHONY: verify-formal verify-alignment verify-fixtures verify-proof-guards verify-proof-guards-plan typecheck-proof-guards prepare-liquid-dependencies prepare-liquid-toolchain preprint-full

ifneq ($(wildcard .elan/bin/lake),)
LAKE ?= $(CURDIR)/.elan/bin/lake
export ELAN_HOME := $(CURDIR)/.elan
else
LAKE ?= lake
endif
CABAL_PROJECT ?= cabal.project
export CABAL_PROJECT
include scripts/liquid.mk
ifneq ($(wildcard .tools/z3-4.15.4/bin/z3),)
export PATH := $(CURDIR)/.tools/z3-4.15.4/bin:$(PATH)
endif

verify-alignment:
	python3 scripts/check_alignment.py

verify-formal:
	python3 scripts/check_alignment.py --require-complete
	$(LAKE) build
	$(MAKE) -C datra-haskell verify-liquid
	$(MAKE) verify-proof-guards
	$(MAKE) -C datra-haskell check-alignment
	$(MAKE) verify-fixtures

verify-fixtures:
	python3 scripts/check_fixtures.py

# The checker's custom Setup rejects GHCRTS. Its pinned packages have their
# own compiler limits. Keep the caller's limits for the Datra library.
prepare-liquid-dependencies:
	python3 scripts/prepare_liquid_toolchain.py
	env -u GHCRTS $(LIQUID_CABAL) build lib:datra-haskell -fliquid -j1 --only-dependencies

# Focused checks need a configured library. A full build configures its own.
prepare-liquid-toolchain: prepare-liquid-dependencies
	$(LIQUID_CABAL) build lib:datra-haskell -fliquid -j1 --offline --only-configure

verify-proof-guards verify-proof-guards-plan typecheck-proof-guards:
	CABAL_PROJECT="$(LIQUID_PROJECT)" python3 scripts/check_proof_guards.py $(if $(LIQUID_BUILD_DIR),--build-dir "$(LIQUID_BUILD_DIR)") $(foreach client,$(GUARD_CLIENTS),--client '$(client)') $(if $(GUARD_FILTER),--filter '$(GUARD_FILTER)') $(if $(GUARD_INTERFACES),--interface-dir '$(GUARD_INTERFACES)') $(if $(GUARD_BATCH_SIZE),--batch-size '$(GUARD_BATCH_SIZE)') $(if $(filter 1,$(GUARD_FRESH)),--fresh) $(if $(filter verify-proof-guards-plan,$@),--dry-run) $(if $(filter typecheck-proof-guards,$@),--typecheck)

preprint-full:
	$(MAKE) -C datra-docs preprint_full

.PHONY: paper
paper:
	$(MAKE) -C datra-docs paper

.PHONY: paper-lean
paper-lean:
	python3 scripts/paper_lean.py
	$(LAKE) env lean datra-docs/DatraPaper.lean
