/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.PrimitiveEnergy
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! L1-continuity of the actual primitive, used by genuinely variable cutoffs. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Time
variable {J G : ℝ → ℝ} {A : ℝ≥0}

private theorem norm_primitive_sub_le (hJ : ∀ s, HasDerivAt J (G s) s)
    (hm : Monotone G) (x y : ℝ) :
    ‖J x-J y‖ ≤ ‖x-y‖ * (‖G x‖ + ‖G y‖) := by
  have he := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm x y
  have hu := he.2.trans (le_abs_self (G x * (x-y)))
  have hl := (neg_le_neg he.1).trans (neg_le_abs (G y * (x-y)))
  rw [abs_mul] at hu hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith only [hu, hl,
    mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (G x)),
    mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (G y))]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The actual primitive as an L1 class. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G)
    (v : Lp ℝ 2 μ) : Lp ℝ 1 μ :=
  (memLp_one_iff_integrable.mpr (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_primitive hJ hG v)).toLp (fun x => J (v x))

private theorem coeFn_primitiveL1 (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G)
    (v : Lp ℝ 2 μ) : (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG v : α → ℝ) =ᵐ[μ] fun x => J (v x) :=
  (memLp_one_iff_integrable.mpr (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_primitive hJ hG v)).coeFn_toLp

omit [IsFiniteMeasure μ] in
private theorem integral_norm_mul_norm_le (x y : Lp ℝ 2 μ) :
    (∫ a, ‖x a‖ * ‖y a‖ ∂μ) ≤ ‖x‖ * ‖y‖ := by
  let nx := (Lp.memLp x).norm.toLp (fun a => ‖x a‖)
  let ny := (Lp.memLp y).norm.toLp (fun a => ‖y a‖)
  have hnx : ‖nx‖ = ‖x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable x), ← Lp.norm_def]
  have hny : ‖ny‖ = ‖y‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable y), ← Lp.norm_def]
  have he : (∫ a, ‖x a‖ * ‖y a‖ ∂μ) = inner ℝ nx ny := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp x).norm.coeFn_toLp, (Lp.memLp y).norm.coeFn_toLp]
      with a hx hy
    change nx a = ‖x a‖ at hx
    change ny a = ‖y a‖ at hy
    simp only [Real.inner_apply, hx, hy]
  rw [he, ← hnx, ← hny]
  exact real_inner_le_norm _ _

private theorem norm_primitiveL1_sub_le (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G) (x y : Lp ℝ 2 μ) :
    ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG y‖ ≤
      ‖x-y‖ * (‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG x‖ + ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG y‖) := by
  have hgx := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.memLp_primitiveSuperposition hG x
  have hgy := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.memLp_primitiveSuperposition hG y
  have hdiff := (Lp.memLp x).sub (Lp.memLp y)
  have h₁ : Integrable (fun a => ‖x a-y a‖ * ‖G (x a)‖) μ :=
    hdiff.norm.integrable_mul hgx.norm
  have h₂ : Integrable (fun a => ‖x a-y a‖ * ‖G (y a)‖) μ :=
    hdiff.norm.integrable_mul hgy.norm
  have hi : (∫ a, ‖x a-y a‖ * ‖G (x a)‖ ∂μ) ≤
      ‖x-y‖ * ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG x‖ := by
    convert integral_norm_mul_norm_le (x-y) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG x) using 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub x y, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.coeFn_primitiveSuperposition hG x] with a ha hb
    simp only [ha, hb, Pi.sub_apply]
  have hj : (∫ a, ‖x a-y a‖ * ‖G (y a)‖ ∂μ) ≤
      ‖x-y‖ * ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG y‖ := by
    convert integral_norm_mul_norm_le (x-y) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG y) using 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub x y, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.coeFn_primitiveSuperposition hG y] with a ha hb
    simp only [ha, hb, Pi.sub_apply]
  rw [L1.norm_eq_integral_norm]
  calc
    _ ≤ ∫ a, ‖x a-y a‖ * ‖G (x a)‖ + ‖x a-y a‖ * ‖G (y a)‖ ∂μ := by
      apply integral_mono_ae ((Lp.memLp (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG y)).integrable (by norm_num)).norm
        (h₁.add h₂)
      filter_upwards [Lp.coeFn_sub (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG x) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG y),
        coeFn_primitiveL1 hJ hG x, coeFn_primitiveL1 hJ hG y] with a ha hb hc
      simp only [Pi.add_apply]
      rw [ha, Pi.sub_apply, hb, hc]
      simpa only [mul_add] using norm_primitive_sub_le hJ hm (x a) (y a)
    _ = (∫ a, ‖x a-y a‖ * ‖G (x a)‖ ∂μ) +
        ∫ a, ‖x a-y a‖ * ‖G (y a)‖ ∂μ := integral_add h₁ h₂
    _ ≤ _ := by rw [mul_add]; exact add_le_add hi hj

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveL1 (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 (μ := μ) hJ hG) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (Wiener.LocalEnergy.Nonlinear.Time.norm_primitiveL1_sub_le hJ hG hm · v)
  have hc : Continuous (fun x : Lp ℝ 2 μ =>
      ‖x-v‖ * (‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG x‖ + ‖PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG v‖)) :=
    (continuous_id.sub continuous_const).norm.mul
      ((PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveSuperposition hG).norm.add continuous_const)
  simpa only [sub_self, norm_zero, zero_mul] using (hc.continuousAt (x := v)).tendsto

variable [TopologicalSpace α] [BorelSpace α]

/-- Pair the literal primitive with an arbitrary signed bounded continuous
spatial function. This also applies to the time derivative of a cutoff. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing : (α →ᵇ ℝ) →L[ℝ] Lp ℝ 1 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1).comp
    (BoundedContinuousFunction.toLp ∞ μ ℝ)

private theorem primitivePairing_apply (q : α →ᵇ ℝ) (v : Lp ℝ 1 μ) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing q v = ∫ a, q a * v a ∂μ := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ q] with a ha
  simp only [ContinuousLinearMap.mul_apply', ha]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing_primitiveL1 (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (q : α →ᵇ ℝ) (v : Lp ℝ 2 μ) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing q (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG v) = PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v := by
  rw [Wiener.LocalEnergy.Nonlinear.Time.primitivePairing_apply, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy]
  apply integral_congr_ae
  filter_upwards [Wiener.LocalEnergy.Nonlinear.Time.coeFn_primitiveL1 hJ hG v] with a ha
  rw [ha]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitivePairing_primitiveL1 (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G) :
    Continuous (fun z : (α →ᵇ ℝ) × Lp ℝ 2 μ => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy z.1 J z.2) := by
  simp_rw [← PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing_primitiveL1 hJ hG]
  exact (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing.continuous.comp continuous_fst).clm_apply
    ((PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveL1 hJ hG hm).comp continuous_snd)

end Wiener.LocalEnergy.Nonlinear.Time
end
