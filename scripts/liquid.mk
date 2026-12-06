# One proof-toolchain configuration for root and Haskell Make targets.
LIQUID_TOOLCHAIN_DIR := $(abspath $(dir $(lastword $(MAKEFILE_LIST)))/../.tools/liquid-toolchain)
LIQUID_PROJECT ?= $(LIQUID_TOOLCHAIN_DIR)/cabal.project
LIQUID_BUILD_DIR ?= $(if $(filter $(LIQUID_TOOLCHAIN_DIR)/cabal.project,$(abspath $(LIQUID_PROJECT))),$(LIQUID_TOOLCHAIN_DIR)/dist-newstyle)
LIQUID_CABAL = cabal --project-file="$(LIQUID_PROJECT)" $(if $(LIQUID_BUILD_DIR),--builddir="$(LIQUID_BUILD_DIR)")
export LIQUID_PROJECT LIQUID_BUILD_DIR
