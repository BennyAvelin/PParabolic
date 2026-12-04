/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.Normed.Group.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny



@[expose] public section
open Filter
open scoped Topology

/-- A positive sequence converging to zero is at most one on an indexed tail. -/
theorem _root_.PParabolic.Obstacle.Internal.cData_c11_epsilon_small_tail
    (epsilon : ℕ → ℝ) (hepsilon_zero : Tendsto epsilon atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ k, epsilon (N + k) ≤ 1 := by
  have hsmallEvent : ∀ᶠ k in atTop, epsilon k < 1 :=
    hepsilon_zero.eventually (Iio_mem_nhds (α := ℝ) (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmallEvent
  exact ⟨N, fun k => (hN (N + k) (Nat.le_add_right N k)).le⟩
