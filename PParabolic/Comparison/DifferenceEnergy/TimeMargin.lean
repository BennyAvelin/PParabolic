/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.Topology.Order.Compact
namespace Wiener
end Wiener

public section
noncomputable section
open Set
namespace Wiener

/-- The original compact time test supplies its own positive terminal margin and finite bound. -/
theorem _root_.PParabolic.Comparison.Internal.compact_time_test_margin {eta : ℝ → ℝ} {b T : ℝ} (hbt : b < T)
    (heta : Continuous eta) (hc : HasCompactSupport eta) (hs : tsupport eta ⊆ Ioo b T) :
    ∃ delta B : ℝ, 0 < delta ∧ 0 ≤ B ∧ (∀ t, |eta t| ≤ B) ∧
      ∀ h : ℝ, 0 < h → h < delta → tsupport eta ⊆ Ioo b (T-h) := by
  obtain ⟨B,hB⟩ := heta.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hB0 : 0 ≤ B := (norm_nonneg (eta 0)).trans (hB (mem_range_self 0))
  by_cases he : (tsupport eta).Nonempty
  · obtain ⟨s,hs0,hmax⟩ := hc.exists_isMaxOn he continuousOn_id
    have hsT := (hs hs0).2
    refine ⟨(T-s)/2,B,by linarith,hB0,fun t => by simpa only [Real.norm_eq_abs] using hB (mem_range_self t),?_⟩
    intro h hh hhd t ht
    exact ⟨(hs ht).1,by have hx : t ≤ s := hmax ht;linarith⟩
  · refine ⟨(T-b)/2,B,by linarith,hB0,fun t => by simpa only [Real.norm_eq_abs] using hB (mem_range_self t),?_⟩
    intro h hh hhd t ht
    exact False.elim (he ⟨t,ht⟩)
end Wiener
