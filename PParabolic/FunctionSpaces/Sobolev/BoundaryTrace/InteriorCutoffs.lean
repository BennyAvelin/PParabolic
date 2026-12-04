/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Quantitative smooth interior cutoffs from original bounded open sets.

The indicator of points at coordinate distance greater than `2 * ε` from the actual
complement is convolved with the existing positive normalized kernel of radius `ε`.
Its support stays at distance at least `ε` from the complement, and its value is one
at distance greater than `3 * ε`. The physical Euclidean gradient estimate comes
from exact kernel scaling and the Bochner convolution derivative formula.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Convolution
namespace Wiener.BoundaryTrace

open SpatialLpMollification

private theorem raw_scale (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) :
    PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x = PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n ⟨1, zero_lt_one⟩ (r.val⁻¹ • x) := by
  unfold PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, one_pow, div_one]
  field_simp

private theorem raw_integral_scale (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    (∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x) = r.val ^ n * ∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n ⟨1, zero_lt_one⟩ x := by
  simp_rw [raw_scale n r]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ r.property.le]
  simp [PParabolic.Space]

private theorem kernel_scale (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r = fun x => (r.val ^ n)⁻¹ * PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨1, zero_lt_one⟩ (r.val⁻¹ • x) := by
  funext x
  unfold PParabolic.Analysis.Internal.SpatialLpMollification.kernel
  rw [raw_scale n r x, raw_integral_scale n r]
  ring

private theorem gradient_continuous {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient f) := by
  apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
  exact continuous_pi fun i => (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem gradient_compact {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hc : HasCompactSupport f) : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient f) := by
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro x hx
  by_contra hxt
  have hz : fderiv ℝ f x = 0 := by
    by_contra hn
    exact hxt (support_fderiv_subset ℝ hn)
  exact hx (by
    apply PiLp.ext
    intro i
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient, hz, PParabolic.HilbertVec.ofVec])

private theorem gradient_integrable {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    Integrable (PParabolic.FunctionSpaces.smoothSpatialGradient f) volume :=
  (gradient_continuous hf).integrable_of_hasCompactSupport (gradient_compact hc)

private theorem gradient_scale (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) x =
      ((r.val ^ n)⁻¹ * r.val⁻¹) •
        PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨1, zero_lt_one⟩) (r.val⁻¹ • x) := by
  have hd := ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n ⟨1, zero_lt_one⟩).differentiable (by simp)
    |>.differentiableAt.hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul r.val⁻¹)
  have hd' := hd.const_mul (r.val ^ n)⁻¹
  simp only [Function.comp_def, Pi.smul_apply, id_eq] at hd'
  rw [← kernel_scale n r] at hd'
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hd'.fderiv]
  simp [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.HilbertVec.ofVec, mul_assoc]

private theorem gradient_integral_scale (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    (∫ x : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) x‖) =
      (∫ x : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨1, zero_lt_one⟩) x‖) / r.val := by
  simp_rw [gradient_scale n r, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr (pow_pos r.property _)) (inv_pos.mpr r.property))]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : PParabolic.Space n => ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨1, zero_lt_one⟩) x‖) r.property.le]
  simp only [PParabolic.Space, Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  field_simp [r.property.ne']

/-- The genuine physical-gradient L1 bound for the existing normalized spatial kernel. -/
private theorem exists_kernel_gradient_integral_bound (n : ℕ) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
      Integrable (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r)) volume ∧
        (∫ x : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) x‖) ≤
          Cn / r.val := by
  let A := ∫ x : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n ⟨1, zero_lt_one⟩) x‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  refine ⟨A + 1, by positivity, fun r => ⟨?_, ?_⟩⟩
  · exact gradient_integrable (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r) (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r)
  · rw [gradient_integral_scale]
    exact div_le_div_of_nonneg_right (by dsimp [A]; linarith) r.property.le

private theorem gradient_convolution {n : ℕ} {f k : PParabolic.Space n → ℝ}
    (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hc : HasCompactSupport k) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x =
      ∫ y, f y • PParabolic.FunctionSpaces.smoothSpatialGradient k (x - y) := by
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf
    (hk.of_le (by simp)) x
  have hi := (gradient_compact hc).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hf
    (gradient_continuous hk) x
  apply PiLp.ext
  intro i
  change fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hf
    (hc.fderiv ℝ) (hk.continuous_fderiv (by simp))]
  have he := (PiLp.proj 2 (fun _ : Fin n => ℝ) i : PParabolic.HilbertVec n →L[ℝ] ℝ).integral_comp_comm hi
  change (∫ y, f y * fderiv ℝ k (x-y) (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  exact he

private theorem gradient_convolution_bound {n : ℕ} {f k : PParabolic.Space n → ℝ}
    (hf : LocallyIntegrable f volume) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k) (x : PParabolic.Space n) :
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x‖ ≤
      ∫ y, ‖PParabolic.FunctionSpaces.smoothSpatialGradient k y‖ := by
  rw [gradient_convolution hf hk hc x]
  calc
    _ ≤ ∫ y, ‖f y • PParabolic.FunctionSpaces.smoothSpatialGradient k (x-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖PParabolic.FunctionSpaces.smoothSpatialGradient k (x-y)‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((gradient_integrable hk hc).norm.comp_sub_left x)
      apply Filter.Eventually.of_forall
      intro y
      change ‖f y • PParabolic.FunctionSpaces.smoothSpatialGradient k (x-y)‖ ≤ ‖PParabolic.FunctionSpaces.smoothSpatialGradient k (x-y)‖
      rw [norm_smul, Real.norm_of_nonneg (h01 y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 y).2
    _ = _ := integral_sub_left_eq_self (fun y => ‖PParabolic.FunctionSpaces.smoothSpatialGradient k y‖) volume x

/-- Dimension-uniform quantitative cutoffs, with original D and epsilon supplied only later. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_quantitative_interior_cutoff (n : ℕ) (_hn : 2 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ D : Set (PParabolic.Space n), IsOpen D → Bornology.IsBounded D →
      ∀ ε : ℝ, 0 < ε → ∃ chi : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ D ∧
        (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧
        (∀ x ∈ D, 3 * ε < Metric.infDist x Dᶜ → chi x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cn / ε) ∧
        (∀ x, x ∉ D ∨ 3 * ε < Metric.infDist x Dᶜ → PParabolic.FunctionSpaces.smoothSpatialGradient chi x = 0) := by
  obtain ⟨Cn, hCn, hgrad⟩ := Wiener.BoundaryTrace.exists_kernel_gradient_integral_bound n
  refine ⟨Cn, hCn, fun D _hD hb ε hε => ?_⟩
  let r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius := ⟨ε, hε⟩
  let E : Set (PParabolic.Space n) := {x | 2 * ε < Metric.infDist x Dᶜ}
  let f : PParabolic.Space n → ℝ := E.indicator (fun _ => 1)
  let k := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  let chi := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k
  have hd : Continuous (fun x : PParabolic.Space n => Metric.infDist x Dᶜ) :=
    (Metric.lipschitz_infDist_pt Dᶜ).continuous
  have hE : IsOpen E := isOpen_lt continuous_const hd
  have hposD {x : PParabolic.Space n} (hx : 0 < Metric.infDist x Dᶜ) : x ∈ D := by
    by_contra hxD
    have hz := Metric.infDist_zero_of_mem (show x ∈ Dᶜ from hxD)
    linarith
  have hED : E ⊆ D := fun x hx => hposD (lt_trans (by positivity) hx)
  have hEb : Bornology.IsBounded E := hb.subset hED
  have hf : Integrable f volume :=
    (integrableOn_const (C := (1 : ℝ)) hEb.measure_lt_top.ne).integrable_indicator hE.measurableSet
  have hf01 (x : PParabolic.Space n) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [f, hx]
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hEb.isCompact_closure
    intro x hx
    apply subset_closure
    by_contra hxE
    exact hx (by simp [f, hxE])
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r
  have hkc : HasCompactSupport k := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hch : ContDiff ℝ (⊤ : ℕ∞) chi :=
    hkc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf.locallyIntegrable hk
  have hcc : HasCompactSupport chi := hfc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hkc
  have hki : Integrable k volume := hk.continuous.integrable_of_hasCompactSupport hkc
  have hchi01 (x : PParabolic.Space n) : 0 ≤ chi x ∧ chi x ≤ 1 := by
    change 0 ≤ ∫ y, f y * k (x-y) ∧ (∫ y, f y * k (x-y)) ≤ 1
    constructor
    · apply integral_nonneg
      intro y
      exact mul_nonneg (hf01 y).1 (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r _)
    · calc
        _ ≤ ∫ y, k (x-y) := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun y => mul_nonneg (hf01 y).1 (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r _))
            (hki.comp_sub_left x)
          exact Filter.Eventually.of_forall fun y =>
            mul_le_of_le_one_left (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r _) (hf01 y).2
        _ = 1 := by rw [integral_sub_left_eq_self]; exact PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  have hnorm {z : PParabolic.Space n} (hz : k z ≠ 0) : ‖z‖ ≤ ε :=
    PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hz
  have hcs : tsupport chi ⊆ {x | ε ≤ Metric.infDist x Dᶜ} := by
    apply closure_minimal
    · intro x hx
      change ε ≤ Metric.infDist x Dᶜ
      by_contra hxdeep
      have hxlt : Metric.infDist x Dᶜ < ε := lt_of_not_ge hxdeep
      apply hx
      change (∫ y, f y * k (x-y)) = 0
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy : y ∈ E
      · have hky : k (x-y) = 0 := by
          by_contra hne
          have hb := Metric.infDist_le_infDist_add_dist (s := Dᶜ) (x := y) (y := x)
          rw [dist_eq_norm, norm_sub_rev] at hb
          have := hnorm hne
          change 2 * ε < Metric.infDist y Dᶜ at hy
          linarith
        simp only [hky, mul_zero, Pi.zero_apply]
      · simp [f, hy]
    · exact isClosed_le continuous_const hd
  have hsupport : tsupport chi ⊆ D := fun x hx => hposD (lt_of_lt_of_le hε (hcs hx))
  have hplateau (x : PParabolic.Space n) (hx : 3 * ε < Metric.infDist x Dᶜ) : chi x = 1 := by
    change (∫ y, f y * k (x-y)) = 1
    calc
      _ = ∫ y, k (x-y) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro y
        by_cases hky : k (x-y) = 0
        · simp [hky]
        · have hb := Metric.infDist_le_infDist_add_dist (s := Dᶜ) (x := x) (y := y)
          rw [dist_eq_norm] at hb
          have hy : y ∈ E := by
            change 2 * ε < Metric.infDist y Dᶜ
            have := hnorm hky
            linarith
          simp [f, hy]
      _ = 1 := by rw [integral_sub_left_eq_self]; exact PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  refine ⟨chi, hch, hcc, hsupport, hchi01, fun x _ hx => hplateau x hx, ?_, ?_⟩
  · intro x
    exact (Wiener.BoundaryTrace.gradient_convolution_bound hf.locallyIntegrable hf01 hk hkc x).trans (hgrad r).2
  · intro x hx
    have hz : fderiv ℝ chi x = 0 := by
      rcases hx with hx | hx
      · have hxt : x ∉ tsupport chi := fun h => hx (hsupport h)
        by_contra hn
        exact hxt (support_fderiv_subset ℝ hn)
      · have he : chi =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hx] with y hy
          exact hplateau y hy
        rw [he.fderiv_eq]
        exact (hasFDerivAt_const (1 : ℝ) x).fderiv
    apply PiLp.ext
    intro i
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient, hz, PParabolic.HilbertVec.ofVec]

end Wiener.BoundaryTrace
end
