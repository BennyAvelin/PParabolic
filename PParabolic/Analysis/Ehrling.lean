/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener


/-!
# Generic Ehrling estimate

This is the standard compact-operator argument for the Ehrling estimate.
The maps are explicit: `J : V →L[ℝ] H` is compact and `I : H →L[ℝ] Y` is injective.
This module does not construct a compact embedding for any particular function space.
-/

@[expose] public section

open Filter Topology

namespace Wiener

/-- A compact map followed by an injective continuous linear map satisfies Ehrling's
estimate. The constant may depend on the spaces, maps, and `ε`, but is uniform in `v`.
No completeness or injectivity assumption on `J` is needed. -/
theorem _root_.PParabolic.Analysis.Internal.exists_ehrling_constant_of_isCompactOperator
    {V H Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : V →L[ℝ] H) (I : H →L[ℝ] Y)
    (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, ‖J v‖ ≤ ε * ‖v‖ + C * ‖I (J v)‖ := by
  classical
  by_contra h
  have hbad (n : ℕ) : ∃ v : V, ε * ‖v‖ + ((n : ℝ) + 1) * ‖I (J v)‖ < ‖J v‖ := by
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    by_contra hv
    push Not at hv
    exact h ⟨(n : ℝ) + 1, hn, hv⟩
  choose v hv using hbad
  have hpos (n : ℕ) : 0 < ‖J (v n)‖ := by
    have hnonneg : 0 ≤ ε * ‖v n‖ + ((n : ℝ) + 1) * ‖I (J (v n))‖ := by positivity
    exact lt_of_le_of_lt hnonneg (hv n)
  let w (n : ℕ) : V := (‖J (v n)‖)⁻¹ • v n
  have hnorm (n : ℕ) : ‖J (w n)‖ = 1 := by
    simp only [w, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos n)), inv_mul_cancel₀ (ne_of_gt (hpos n))]
  have hw_bound (n : ℕ) : ‖w n‖ ≤ 1 / ε := by
    have hn : 0 ≤ ((n : ℝ) + 1) * ‖I (J (v n))‖ := by positivity
    have hv_bound : ε * ‖v n‖ ≤ ‖J (v n)‖ := by linarith only [hv n, hn]
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n))]
    apply (le_div_iff₀ hε).2
    calc
      ‖J (v n)‖⁻¹ * ‖v n‖ * ε = ‖J (v n)‖⁻¹ * (ε * ‖v n‖) := by ring
      _ ≤ ‖J (v n)‖⁻¹ * ‖J (v n)‖ :=
        mul_le_mul_of_nonneg_left hv_bound (inv_nonneg.mpr (hpos n).le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (hpos n))
  have hw_small (n : ℕ) : ‖I (J (w n))‖ < 1 / ((n : ℝ) + 1) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hv_small : ((n : ℝ) + 1) * ‖I (J (v n))‖ < ‖J (v n)‖ := by
      have he : 0 ≤ ε * ‖v n‖ := by positivity
      linarith only [hv n, he]
    simp only [w, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos n))]
    apply (lt_div_iff₀ hn).2
    calc
      ‖J (v n)‖⁻¹ * ‖I (J (v n))‖ * ((n : ℝ) + 1) =
          ‖J (v n)‖⁻¹ * (((n : ℝ) + 1) * ‖I (J (v n))‖) := by ring
      _ < ‖J (v n)‖⁻¹ * ‖J (v n)‖ :=
        mul_lt_mul_of_pos_left hv_small (inv_pos.mpr (hpos n))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (hpos n))
  have hzero : Tendsto (fun n ↦ I (J (w n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hw_small n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hJ' : IsCompactOperator J.toLinearMap := hJ
  obtain ⟨K, hK, hJK⟩ := hJ'.image_closedBall_subset_compact (1 / ε)
  have hmem (n : ℕ) : J (w n) ∈ K :=
    hJK ⟨w n, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw_bound n, rfl⟩
  obtain ⟨a, _ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hIa : I a = 0 :=
    tendsto_nhds_unique (I.continuous.continuousAt.tendsto.comp hlim)
      (hzero.comp hφ.tendsto_atTop)
  have ha_zero : a = 0 := hI (hIa.trans (map_zero I).symm)
  have ha_norm : ‖a‖ = 1 := by
    apply tendsto_nhds_unique hlim.norm
    simpa only [Function.comp_def, hnorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  exact zero_ne_one (by simpa only [ha_zero, norm_zero] using ha_norm)

end Wiener
