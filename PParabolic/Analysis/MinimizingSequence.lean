/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
namespace Wiener
end Wiener


/-! Actual near-infimum sequences for real-valued functions. -/

@[expose] public section

open Filter
open scoped Topology

namespace Wiener

/-- The positive errors used for the Euler minimizing sequence. -/
noncomputable def _root_.PParabolic.Analysis.Internal.minimizingError (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem minimizingError_pos (k : ℕ) : 0 < PParabolic.Analysis.Internal.minimizingError k := by
  exact one_div_pos.mpr (by positivity)

theorem _root_.PParabolic.Analysis.Internal.minimizingError_le_one (k : ℕ) : PParabolic.Analysis.Internal.minimizingError k ≤ 1 := by
  apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
  exact le_add_of_nonneg_left (Nat.cast_nonneg k)

private theorem minimizingError_antitone : Antitone PParabolic.Analysis.Internal.minimizingError := by
  intro j k hjk
  have hc : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  exact one_div_le_one_div_of_le (by positivity)
    (by simpa only [add_comm] using add_le_add_right hc (1 : ℝ))

theorem _root_.PParabolic.Analysis.Internal.minimizingError_tendsto_zero : Tendsto PParabolic.Analysis.Internal.minimizingError atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A nonempty real-valued functional bounded below has an actual minimizing
sequence with the prescribed errors, and its values converge to its infimum. -/
theorem _root_.PParabolic.Analysis.Internal.exists_minimizing_sequence {α : Type*} [Nonempty α] (J : α → ℝ)
    (hJ : BddBelow (Set.range J)) :
    ∃ z : ℕ → α,
      (∀ k, sInf (Set.range J) ≤ J (z k) ∧
        J (z k) ≤ sInf (Set.range J) + PParabolic.Analysis.Internal.minimizingError k) ∧
      Tendsto (fun k => J (z k)) atTop (𝓝 (sInf (Set.range J))) := by
  classical
  have hex (k : ℕ) : ∃ z : α, J z < sInf (Set.range J) + PParabolic.Analysis.Internal.minimizingError k := by
    obtain ⟨a, ⟨z, hz⟩, ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty J)
      (lt_add_of_pos_right _ (Wiener.minimizingError_pos k))
    exact ⟨z, hz ▸ ha⟩
  choose z hz using hex
  have hlow (k : ℕ) : sInf (Set.range J) ≤ J (z k) :=
    csInf_le hJ (Set.mem_range_self _)
  refine ⟨z, fun k => ⟨hlow k, (hz k).le⟩, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add PParabolic.Analysis.Internal.minimizingError_tendsto_zero)
    hlow (fun k => (hz k).le)

end Wiener
