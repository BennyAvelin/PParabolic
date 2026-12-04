/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Mathlib's L¹ domain-translation action and Bochner integration APIs are used
under Apache-2.0. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.StrongTimeAveraging
end Wiener.Evolution.StrongTimeAveraging


/-! Strong L1 convergence of the literal uniform time-cell averages for arbitrary
Bochner integrable functions with values in a complete real normed space. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Evolution
namespace StrongTimeAveraging
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {b T : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Joint integrability for the actual shear `(x,r) ↦ (x+r,r)` on a finite
shift window. This supplies all Fubini uses in the cell-error estimate. -/
private theorem integrable_time_translation_difference {g : ℝ → E} (hg : Integrable g)
    (h : ℝ) : Integrable (fun z : ℝ × ℝ => ‖g (z.1 + z.2) - g z.1‖)
      (volume.prod (volume.restrict (Ioo (-h) h))) := by
  have hi := hg.comp_fst (volume.restrict (Ioo (-h) h))
  have ht := (measurePreserving_add_prod volume (volume.restrict (Ioo (-h) h))).integrable_comp_of_integrable hi
  exact (ht.sub hi).norm

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integral_pair_le_shift {g : ℝ → E} (hg : Integrable g)
    {a c h x : ℝ} (hh : c - a = h) (hx : x ∈ Ioc a c) :
    (∫ y in Ioc a c, ‖g x - g y‖) ≤
      ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖ := by
  have hi : IntegrableOn (fun r => ‖g (x + r) - g x‖) (Ioo (-h) h) :=
    ((hg.comp_add_left x).integrableOn.sub (integrable_const _)).norm
  have hs : (fun r => x + r) ⁻¹' Ioc a c ⊆ Ioo (-h) h := by
    intro r hr
    change a < x + r ∧ x + r ≤ c at hr
    exact ⟨by linarith only [hr.1, hx.2, hh], by linarith only [hr.2, hx.1, hh]⟩
  calc
    _ = ∫ r in (fun r => x + r) ⁻¹' Ioc a c, ‖g (x + r) - g x‖ := by
      simpa only [norm_sub_rev] using
        ((measurePreserving_add_left volume x).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft x).measurableEmbedding
          (fun y => ‖g y - g x‖) (Ioc a c)).symm
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hs)

/-- The genuine cell-average L¹ error is bounded by a common shift integral.
`g` is any integrable real-coordinate representation agreeing with `f` on
its exact carrier; its values elsewhere are used only in the upper bound. -/
private theorem integral_sub_uniformTimeAverageProfile_le_shift (hbt : b < T)
    {N : ℕ} (hN : 0 < N) {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {g : ℝ → E} (hg : Integrable g)
    (hgf : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, g t.val = f t) :
    (∫ t, ‖f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ∫ r in Ioo (-(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N),
        ∫ x, ‖g (x + r) - g x‖ := by
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN
  have hj := integrable_time_translation_difference hg h
  have hq := hj.integral_prod_left
  have hqt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ r in Ioo (-h) h,
      ‖g (t.val + r) - g t.val‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hi : Integrable (fun x : ℝ => ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖)
        (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
      rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
      exact hq.integrableOn
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp hi
  have hpoint (x : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ‖f x - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f x‖ ≤
        h⁻¹ * ∫ r in Ioo (-h) h, ‖g (x.val + r) - g x.val‖ := by
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x
    have hx := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN x
    change x ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) at hx
    calc
      _ ≤ h⁻¹ * ∫ y, ‖f x - f y‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) :=
        PParabolic.FunctionSpaces.Internal.Evolution.norm_sub_uniformTimeAverage_le hbt hN hf k x
      _ = h⁻¹ * ∫ y in Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc).val
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ).val, ‖g x.val - g y‖ := by
        congr 1
        rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by dsimp only; rw [hgf x, hgf y]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_pair_le_shift hg (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hN k) hx)
        (inv_nonneg.mpr hh.le)
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, h⁻¹ * (∫ r in Ioo (-h) h, ‖g (t.val + r) - g t.val‖) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      integral_mono (hf.sub (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hN _)).norm
        (hqt.const_mul _) hpoint
    _ = h⁻¹ * ∫ x in Ioo b T, ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖ := by
      rw [integral_const_mul]
      congr 1
      exact integral_subtype_comap (μ := (volume : Measure ℝ))
        (measurableSet_Ioo (a := b) (b := T))
        (fun x : ℝ => ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖)
    _ ≤ h⁻¹ * ∫ x, ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖ :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hq
        (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _))
        (inv_nonneg.mpr hh.le)
    _ = _ := by rw [integral_integral_swap hj]


  -- The zero extension permits real-coordinate measure transport; profiles
  -- and shifts remain on their source carriers.
private def timeZeroExtension (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (x : ℝ) : E :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeZeroExtension_val (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    timeZeroExtension f t.val = f t := by
  simp only [timeZeroExtension, dif_pos t.property]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeZeroExtension_of_not_mem (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) {x : ℝ}
    (hx : x ∉ Ioo b T) : timeZeroExtension f x = 0 := dif_neg hx

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_timeZeroExtension {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Integrable (timeZeroExtension f) := by
  have hi : IntegrableOn (timeZeroExtension f) (Ioo b T) := by
    unfold IntegrableOn
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, timeZeroExtension_val, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have heq : (Ioo b T).indicator (timeZeroExtension f) = timeZeroExtension f := by
    ext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, timeZeroExtension_of_not_mem f hx]
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi


omit [CompleteSpace E] in
/-- Every literal average is integrable, even when the input is not integrable. -/
private theorem integrable_average (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hN _

private theorem integral_eq_sum_cells (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∑ k : Fin N, ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := by
  rw [← setIntegral_univ, ← PParabolic.FunctionSpaces.Internal.Evolution.iUnion_uniformTime_cell hbt hN]
  exact integral_iUnion_fintype (fun _ => PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
    (PParabolic.FunctionSpaces.Internal.Evolution.pairwiseDisjoint_uniformTime_cell hbt hN) (fun _ => hf.integrableOn)

omit [CompleteSpace E] in
/-- Exact L1 contraction, with constant one, on the original time measure. -/
private theorem integral_norm_average_le (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN
  have hp (k : Fin N) : ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k‖ ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hh.le)
  change (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN (fun k => ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k‖) t
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile, smul_eq_mul, integral_eq_sum_cells hbt hN hf.norm]
  calc
    _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N * ∑ k : Fin N, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ *
        ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hp k) hh.le
    _ = _ := by rw [← Finset.mul_sum, mul_inv_cancel_left₀ hh.ne']

omit [CompleteSpace E] in
/-- Linearity for differences of integrable original profiles, pointwise in time. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.average_sub (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f g : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun t => f t - g t) =
      fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t := by
  funext t
  change _ • (∫ s, f s - g s ∂_) = _ • (∫ s, f s ∂_) - _ • (∫ s, g s ∂_)
  have hfi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).succ)) := hf.integrableOn
  have hgi : Integrable g (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).succ)) := hg.integrableOn
  rw [integral_sub hfi hgi, smul_sub]

omit [CompleteSpace E] in
/-- Difference contraction for the same literal averaging operator. -/
private theorem integral_norm_average_sub_le (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f g : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ∫ t, ‖f t - g t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have h := integral_norm_average_le hbt hN (hf.sub hg)
  change (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun s => f s - g s) t‖
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ _ at h
  rwa [PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.average_sub hbt hN hf hg] at h

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Actual L1 translation continuity at zero, at exponent one, with no target
separability assumption or finite-dimensionality hypothesis. -/
private theorem tendsto_integral_norm_translation_sub {g : ℝ → E} (hg : Integrable g) :
    Tendsto (fun r : ℝ => ∫ x, ‖g (x + r) - g x‖) (𝓝 0) (𝓝 0) := by
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let v : Lp E 1 (volume : Measure ℝ) := hg.toL1 g
  have hc : Continuous (fun r : ℝ => (DomAddAct.mk r) +ᵥ v) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have ht : Tendsto (fun r : ℝ => ‖((DomAddAct.mk r) +ᵥ v) - v‖) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.sub_apply, DomAddAct.mk_zero, zero_vadd, sub_self, norm_zero] using
      ((hc.sub (continuous_const (y := v))).norm).tendsto (0 : ℝ)
  have heq (r : ℝ) : ‖((DomAddAct.mk r) +ᵥ v) - v‖ = ∫ x, ‖g (x + r) - g x‖ := by
    have htr := hg.comp_add_left r
    change ‖(htr.sub hg).toL1 (fun x => g (r + x) - g x)‖ = _
    rw [L1.norm_of_fun_eq_integral_norm]
    simp only [add_comm r]
  simpa only [heq] using ht

/-- The original uniform mesh with `N=j+1` tends to zero. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ (b T : ℝ) :
    Tendsto (fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) atTop (𝓝 0) := by
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, div_eq_mul_inv, Function.comp_def, mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (T - b)

/-- Strong L1 approximation by the original means on the `j+1` uniform cells.
No uniform bound or finite-dimensionality of the target is assumed. -/
private theorem tendsto_integral_norm_average_sub (hbt : b < T)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun j : ℕ => ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos j) f t - f t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
  let g := timeZeroExtension f
  have hg : Integrable g := integrable_timeZeroExtension hf
  have ht := tendsto_integral_norm_translation_sub hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := Metric.tendsto_nhds_nhds.mp ht (ε / 4) (by positivity)
  filter_upwards [(PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ b T).eventually (gt_mem_nhds hδ)] with j hj
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (Nat.succ_pos j)
  have hall (r : ℝ) (hr : r ∈ Ioo (-h) h) :
      (∫ x, ‖g (x + r) - g x‖) ≤ ε / 4 := by
    have hrδ : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_trans (neg_lt_neg hj) hr.1, hr.2.trans hj⟩
    have hqr := hq hrδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hqr
    exact hqr.le
  have hjoint := (integrable_time_translation_difference hg h).integral_prod_right
  have herror : (∫ t, ‖f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos j) f t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ε / 2 := by
    calc
      _ ≤ h⁻¹ * ∫ r in Ioo (-h) h, ∫ x, ‖g (x + r) - g x‖ :=
        integral_sub_uniformTimeAverageProfile_le_shift hbt (Nat.succ_pos j) hf hg
          (timeZeroExtension_val f)
      _ ≤ h⁻¹ * ∫ _r in Ioo (-h) h, (ε / 4) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
        exact integral_mono_ae hjoint (integrable_const _) <|
          (ae_restrict_mem measurableSet_Ioo).mono fun r hr => hall r hr
      _ = ε / 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (show 0 ≤ h - -h by linarith only [hh]), smul_eq_mul]
        field_simp
        ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [norm_sub_rev] using herror.trans_lt (show ε / 2 < ε by linarith only [hε])

omit [CompleteSpace E] in
/-- A universal integrable bound for the actual averaging error. -/
private theorem integral_norm_average_error_le (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t - f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      2 * ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hi := integrable_average hbt hN f
  calc
    _ ≤ ∫ t, (‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ + ‖f t‖) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      integral_mono (hi.sub hf).norm (hi.norm.add hf.norm) (fun t => norm_sub_le _ _)
    _ = (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := integral_add hi.norm hf.norm
    _ ≤ _ := by linarith only [integral_norm_average_le hbt hN hf]

variable {α : Type*} [MeasurableSpace α]

/-- Literal cell averaging only in the second (time) variable; values at all
interior times use the source ceiling index. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E) (z : α × PParabolic.FunctionSpaces.Evolution.Time b T) : E :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun t => F (z.1, t)) z.2

omit [CompleteSpace E] [MeasurableSpace α] in
private theorem averageProduct_eq_sum_indicator (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN F = fun z =>
      ∑ k : Fin N, {w : α × PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN w.2 = k}.indicator
        (fun w => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN (fun t => F (w.1, t)) k) z := by
  classical
  funext z
  change PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN _ z.2 = _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator]
  rfl

omit [CompleteSpace E] in
/-- Product integrability, including joint AE strong measurability, follows from
actual Fubini for the finitely many literal cell integrals. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct (μ : Measure α) [SFinite μ]
    (hbt : b < T) {N : ℕ} (hN : 0 < N) {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN F) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  rw [Wiener.Evolution.StrongTimeAveraging.averageProduct_eq_sum_indicator]
  apply integrable_finsetSum
  intro k _
  have hc : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))) :=
    hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    infer_instance
  have ha : Integrable (fun y => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN (fun t => F (y, t)) k) μ :=
    hc.integral_prod_left.smul _
  exact (ha.comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).indicator
    ((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hN k).preimage measurable_snd)

omit [CompleteSpace E] in
/-- Joint AE strong measurability of the literal time-only average. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.aestronglyMeasurable_averageProduct (μ : Measure α) [SFinite μ]
    (hbt : b < T) {N : ℕ} (hN : 0 < N) {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    AEStronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN F) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt hN hF).aestronglyMeasurable

omit [CompleteSpace E] in
/-- Product L1 contraction with spatial coordinate first. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integral_norm_averageProduct_le (μ : Measure α) [SFinite μ]
    (hbt : b < T) {N : ℕ} (hN : 0 < N) {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN F z‖ ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤
      ∫ z, ‖F z‖ ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt hN hF
  rw [integral_prod _ hi.norm, integral_prod _ hF.norm]
  apply integral_mono_ae hi.integral_norm_prod_left hF.integral_norm_prod_left
  filter_upwards [hF.prod_right_ae] with y hy
  exact Wiener.Evolution.StrongTimeAveraging.integral_norm_average_le hbt hN hy

/-- Strong product L1 convergence for arbitrary integrable Banach-valued F.
The domination is exactly twice the section integral of the original norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_integral_norm_averageProduct_sub (μ : Measure α) [SFinite μ]
    (hbt : b < T) {F : α × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j : ℕ => ∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F z - F z‖
      ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  have hi (j : ℕ) := (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt (Nat.succ_pos j) hF).sub hF
  have hm (j : ℕ) := (hi j).norm.aestronglyMeasurable.integral_prod_right'
  have hb : Integrable (fun y => 2 * ∫ t, ‖F (y, t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) μ :=
    hF.integral_norm_prod_left.const_mul 2
  have hbound (j : ℕ) : ∀ᵐ y ∂μ,
      ‖∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F (y, t) - F (y, t)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T‖ ≤ 2 * ∫ t, ‖F (y, t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    filter_upwards [hF.prod_right_ae] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact Wiener.Evolution.StrongTimeAveraging.integral_norm_average_error_le hbt (Nat.succ_pos j) hy
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun j : ℕ => ∫ t,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F (y, t) - F (y, t)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hF.prod_right_ae] with y hy
    exact Wiener.Evolution.StrongTimeAveraging.tendsto_integral_norm_average_sub hbt hy
  have ht := tendsto_integral_of_dominated_convergence
    (fun y => 2 * ∫ t, ‖F (y, t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) hm hb hbound hlim
  have heq (j : ℕ) :
      (∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F z - F z‖
        ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) = ∫ y, ∫ t,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F (y, t) - F (y, t)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂μ := integral_prod _ (hi j).norm
  simp_rw [heq]
  simpa only [integral_zero, Pi.sub_apply] using ht

/-- The same convergence holds on the source space-time measure. Boundedness
gives finite spatial measure, including when the domain is empty. -/
private theorem tendsto_integral_norm_averageProduct_sub_spaceTime
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : Bornology.IsBounded D)
    (hbt : b < T) {F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hF : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    Tendsto (fun j : ℕ => ∫ z, ‖PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F z - F z‖
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) atTop (𝓝 0) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  exact PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_integral_norm_averageProduct_sub (PParabolic.FunctionSpaces.spatialMeasure D) hbt hF

end StrongTimeAveraging
end Wiener.Evolution
end
