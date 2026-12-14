#!/usr/bin/env bash
# Optional acceleration. Use the pinned Mathlib cache program through
# Lean's interpreter so that this step needs no native linker.
set -euo pipefail
cd "$(dirname "$0")"
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Ring.GeomSum \
  Mathlib.Data.Finset.Powerset Mathlib.RingTheory.PowerSeries.Inverse \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
