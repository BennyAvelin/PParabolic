/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Piecewise affine temporal tests and their L1 limits. No temporal chain rule is used.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

/-- The literal nonnegative piecewise affine cutoff supported on `[s,t]`.
-/
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff (s t δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x-s)/δ) ((t-x)/δ)))

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_nonneg (s t δ x : ℝ) :
    0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ x := le_max_left _ _

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_le_one (s t δ x : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineTimeCutoff (s t δ : ℝ) :
    Continuous (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ) := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff
  fun_prop

private theorem lipschitz_affineTimeCutoff (s t δ : ℝ) :
    ∃ K : NNReal, LipschitzWith K (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ) := by
  let K : NNReal := ⟨|δ⁻¹|,abs_nonneg _⟩
  have hl : LipschitzWith K (fun x : ℝ => (x-s)/δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(x-s)/δ-(y-s)/δ| ≤ |δ⁻¹| * |x-y|
    rw [show (x-s)/δ-(y-s)/δ = (x-y)/δ by ring,abs_div,div_eq_mul_inv,abs_inv,mul_comm]
  have hr : LipschitzWith K (fun x : ℝ => (t-x)/δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(t-x)/δ-(t-y)/δ| ≤ |δ⁻¹| * |x-y|
    rw [show (t-x)/δ-(t-y)/δ = (y-x)/δ by ring,abs_div,abs_sub_comm y x,
      div_eq_mul_inv,abs_inv,mul_comm]
  exact ⟨max K K,((hl.min hr).const_min 1).const_max 0⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_le {s t δ x : ℝ} (hδ : 0 < δ)
    (hx : x ≤ s) : PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ x = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le))

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_ge {s t δ x : ℝ} (hδ : 0 < δ)
    (hx : t ≤ x) : PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ x = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le))

private theorem affineTimeCutoff_eq_one {s t δ x : ℝ} (hδ : 0 < δ)
    (hs : δ ≤ x-s) (ht : δ ≤ t-x) : PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ x = 1 := by
  have h₁ : 1 ≤ (x-s)/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hs)
  have h₂ : 1 ≤ (t-x)/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using ht)
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff, min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]

/-- Ordinary AC integration by parts for the actual piecewise affine cutoff.
This scalar calculus lemma does not assume or prove the PDE chain rule.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_integral_mul_deriv {b T : ℝ} (hbt : b < T)
    (s t δ : ℝ) (hδ : 0 < δ) (hbs : b ≤ s) (htT : t ≤ T)
    (Φ : ℝ → ℝ) (hΦ : AbsolutelyContinuousOnInterval Φ b T) :
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, deriv Φ τ.val * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, Φ τ.val * deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ) τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨K,hK⟩ := Wiener.Evolution.lipschitz_affineTimeCutoff s t δ
  have hχ : AbsolutelyContinuousOnInterval (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ) b T :=
    hK.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp := hΦ.integral_mul_deriv_eq_deriv_mul hχ
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_ge hδ htT,PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_le hδ hbs,
    mul_zero,mul_zero,sub_zero,zero_sub] at hp
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun x => deriv Φ x * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ x),
    PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun x => Φ x * deriv (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ) x),
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hbt.le,← intervalIntegral.integral_of_le hbt.le]
  linarith only [hp]

private theorem tendsto_affineTimeCutoff {ε : ℕ → ℝ}
    (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) (s t x : ℝ) :
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t (ε j) x) atTop
      (𝓝 ((Ioo s t).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ Ioo s t
  · rw [indicator_of_mem hx]
    have hsmall := hlim.eventually (gt_mem_nhds (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall] with j hj
    exact (affineTimeCutoff_eq_one (hε j)
      (hj.le.trans (min_le_left _ _)) (hj.le.trans (min_le_right _ _))).symm
  · rw [indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro j
    by_cases hs : s < x
    · have ht : t ≤ x := le_of_not_gt (fun ht => hx ⟨hs,ht⟩)
      exact (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_ge (hε j) ht).symm
    · exact (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_le (hε j) (le_of_not_gt hs)).symm

private theorem ae_time_val_ne {b T : ℝ} (r : ℝ) :
    ∀ᵐ τ : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, τ.val ≠ r := by
  rw [ae_iff]
  simp only [not_not]
  have hm : MeasurableSet {τ : PParabolic.FunctionSpaces.Evolution.Time b T | τ.val = r} :=
    measurableSet_eq_fun measurable_subtype_coe measurable_const
  change PParabolic.FunctionSpaces.Evolution.timeMeasure b T {τ : PParabolic.FunctionSpaces.Evolution.Time b T | τ.val = r} = 0
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T _ hm]
  apply le_antisymm _ bot_le
  calc
    volume ((Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) '' {τ | τ.val = r}) ≤ volume {r} :=
      measure_mono (by rintro _ ⟨τ,hτ,rfl⟩; exact hτ)
    _ = 0 := measure_singleton r

/-- Cutoff integrals converge for every genuine L1 profile, including signed
dual-forcing pairings. No sign or endpoint regularity of the profile is needed.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_affineTimeCutoff {b T : ℝ}
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    Tendsto (fun j => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, f τ * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j) τ.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j) τ.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hf.1.mul ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineTimeCutoff _ _ _).comp continuous_subtype_val).aestronglyMeasurable
  have hbnd (j : ℕ) : ∀ᵐ τ : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖f τ * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j) τ.val‖ ≤ ‖f τ‖ := by
    apply Eventually.of_forall
    intro τ
    rw [norm_mul, Real.norm_of_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_nonneg _ _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_le_one _ _ _ _)
  let A : Set (PParabolic.FunctionSpaces.Evolution.Time b T) := {τ | τ.val ∈ Ioo s.val t.val}
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_subtype_coe
  have hpoint : ∀ᵐ τ : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun j => f τ * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s.val t.val (ε j) τ.val) atTop
        (𝓝 (A.indicator f τ)) := by
    apply Eventually.of_forall
    intro τ
    have ht := (Wiener.Evolution.tendsto_affineTimeCutoff hε hlim s.val t.val τ.val).const_mul (f τ)
    by_cases hτ : τ.val ∈ Ioo s.val t.val
    · simpa only [indicator_of_mem hτ, indicator_of_mem (show τ ∈ A from hτ), mul_one] using ht
    · simpa only [indicator_of_notMem hτ, indicator_of_notMem (show τ ∉ A from hτ), mul_zero] using ht
  have hc := tendsto_integral_of_dominated_convergence (fun τ => ‖f τ‖) hm hf.norm hbnd hpoint
  have he : A.indicator f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator f := by
    filter_upwards [Wiener.Evolution.ae_time_val_ne (b := b) (T := T) t.val] with τ hτ
    have hmem : τ ∈ A ↔ τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t := by
      change (s.val < τ.val ∧ τ.val < t.val) ↔ (s.val < τ.val ∧ τ.val ≤ t.val)
      exact and_congr_right fun _ => (lt_iff_le_and_ne).trans
        (and_iff_left hτ)
    by_cases h : τ ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h)]
  rw [integral_congr_ae he, integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)] at hc
  exact hc

end Wiener.Evolution
end
