/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

/-- Compact lower-bound step, allowing the source value +infinity. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound {n : ℕ} (p : PParabolic.Exponent)
    (U C : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ m : ℝ, ∀ z ∈ C, (m : EReal) < u z := by
  by_cases he : C.Nonempty
  · obtain ⟨z, hz, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn he hC (hu.1.mono hCU)
    obtain ⟨m, hm, hmu⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr (hu.2.1 z (hCU hz)))
    exact ⟨m, fun y hy => hmu.trans_le (hmin hy)⟩
  · exact ⟨0, fun z hz => (he ⟨z, hz⟩).elim⟩

/-- Minimum stability includes the original dense-finiteness condition. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.superparabolic_min_constant_and_compact_bounds {n : ℕ} (p : PParabolic.Exponent)
    (U C : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u) (hC : IsCompact C) (hCU : C ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h C) (hne : C.Nonempty) :
    ∃ m : ℝ, (∃ z ∈ C, h z = m) ∧ (∀ z ∈ C, h z ≤ m) ∧
      PParabolic.IsSuperparabolic p U (fun z => min (u z) (m : EReal)) ∧
      (∀ z, min (u z) (m : EReal) ≤ (m : EReal)) ∧
      (∃ l : ℝ, ∀ z ∈ C, (l : EReal) < min (u z) (m : EReal)) ∧
      (∀ z ∈ C, (h z : EReal) ≤ u z ↔
        (h z : EReal) ≤ min (u z) (m : EReal)) := by
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn hne hh
  let m := h z
  have hc : PParabolic.IsSuperparabolic p U (fun _ => (m : EReal)) := by
    refine ⟨continuousOn_const.lowerSemicontinuousOn, ?_, ?_, ?_⟩
    · intro y _hy
      exact EReal.coe_ne_bot m
    · intro y hy
      exact subset_closure ⟨hy, EReal.coe_ne_top m⟩
    · intro lo hi a b _hbox hab _hsub w hw hwp hbd y hy
      exact EReal.coe_le_coe_iff.mpr
        (PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant p lo hi a b m hab w hw hwp
          (fun q hq => EReal.coe_le_coe_iff.mp (hbd q hq)) y hy)
  have hmin := hu.min hc
  obtain ⟨l, hl⟩ := PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound p U C _ hmin hC hCU
  refine ⟨m, ⟨z, hz, rfl⟩, hmax, hmin, fun _ => min_le_right _ _, ⟨l, hl⟩, ?_⟩
  intro y hy
  exact ⟨fun hle => le_min hle (EReal.coe_le_coe_iff.mpr (hmax hy)),
    fun hle => hle.trans (min_le_left _ _)⟩
end Wiener.Comparison
