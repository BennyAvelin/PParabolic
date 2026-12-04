/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.WeightedEnergy
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! Literal convex primitive integrals on the original H carrier. Constants in
both the primitive and its derivative are retained. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Nonlinear.Time

variable {J G : ℝ → ℝ} {A : ℝ≥0}

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : Monotone G) (x y : ℝ) :
    G y * (x-y) ≤ J x - J y ∧ J x - J y ≤ G x * (x-y) := by
  have hc : ConvexOn ℝ univ J := Monotone.convexOn_univ_of_deriv
    (fun s => (hJ s).differentiableAt) (by
      have he : deriv J = G := funext fun s => (hJ s).deriv
      rw [he]
      exact hG)
  rcases lt_trichotomy y x with h | h | h
  · have h₁ := hc.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) h (hJ y)
    have h₂ := hc.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) h (hJ x)
    rw [slope_def_field] at h₁ h₂
    exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp h₁,
      (div_le_iff₀ (sub_pos.mpr h)).mp h₂⟩
  · subst x
    simp only [sub_self, mul_zero, le_refl, and_self]
  · have h₁ := hc.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) h (hJ x)
    have h₂ := hc.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) h (hJ y)
    rw [slope_def_field] at h₁ h₂
    have hl := (le_div_iff₀ (sub_pos.mpr h)).mp h₁
    have hu := (div_le_iff₀ (sub_pos.mpr h)).mp h₂
    constructor <;> linarith only [hl, hu]

private theorem norm_primitive_le (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (s : ℝ) :
    ‖J s‖ ≤ ‖J 0‖ + (‖G 0‖ + (A : ℝ) * ‖s‖) * ‖s‖ := by
  have hbound (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) s) :
      ‖G r‖ ≤ ‖G 0‖ + (A : ℝ) * ‖s‖ := by
    have hr' : ‖r‖ ≤ ‖s‖ := by
      rcases mem_uIcc.mp hr with hr | hr
      · rw [Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (hr.1.trans hr.2)]
        exact hr.2
      · rw [Real.norm_of_nonpos hr.2, Real.norm_of_nonpos (hr.1.trans hr.2)]
        exact neg_le_neg hr.1
    calc
      ‖G r‖ ≤ ‖G 0‖ + ‖G r - G 0‖ := norm_le_insert' _ _
      _ ≤ ‖G 0‖ + (A : ℝ) * ‖r - 0‖ := add_le_add_right (hG.norm_sub_le r 0) _
      _ ≤ _ := by simpa only [sub_zero] using
        add_le_add (le_refl ‖G 0‖) (mul_le_mul_of_nonneg_left hr' A.coe_nonneg)
  have hm := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hJ r).hasDerivWithinAt) hbound (left_mem_uIcc) (right_mem_uIcc)
  calc
    ‖J s‖ ≤ ‖J 0‖ + ‖J s - J 0‖ := norm_le_insert' _ _
    _ ≤ _ := by simpa only [sub_zero] using add_le_add (le_refl ‖J 0‖) hm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.lipschitz_centered (hG : LipschitzWith A G) :
    LipschitzWith A (fun s => G s - G 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_sub_right] using hG.dist_le_mul x y

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The literal localized primitive, with its value offset intact. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q : α → ℝ) (J : ℝ → ℝ) (v : Lp ℝ 2 μ) : ℝ :=
  ∫ x, q x * J (v x) ∂μ

/-- Superposition on H, restoring the constant removed by the Lp composition API. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition (hG : LipschitzWith A G) (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.lipschitz_centered hG).compLp (sub_self (G 0)) v +
    (memLp_const (μ := μ) (p := 2) (G 0)).toLp (fun _ => G 0)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.coeFn_primitiveSuperposition (hG : LipschitzWith A G) (v : Lp ℝ 2 μ) :
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG v : α → ℝ) =ᵐ[μ] fun x => G (v x) := by
  filter_upwards [Lp.coeFn_add ((PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.lipschitz_centered hG).compLp (sub_self (G 0)) v)
      ((memLp_const (μ := μ) (p := 2) (G 0)).toLp (fun _ => G 0)),
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.lipschitz_centered hG).coeFn_compLp (sub_self (G 0)) v,
    (memLp_const (μ := μ) (p := 2) (G 0)).coeFn_toLp] with x ha hb hc
  change _ at ha
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition]
  rw [ha, Pi.add_apply, hb, hc]
  dsimp only [Function.comp_apply]
  exact sub_add_cancel _ _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveSuperposition (hG : LipschitzWith A G) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition (μ := μ) hG) :=
  ((PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.lipschitz_centered hG).continuous_compLp (sub_self (G 0))).add continuous_const

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.memLp_primitiveSuperposition (hG : LipschitzWith A G) (v : Lp ℝ 2 μ) :
    MemLp (fun x => G (v x)) 2 μ :=
  (Lp.memLp (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG v)).ae_eq (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.coeFn_primitiveSuperposition hG v)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_primitive (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (v : Lp ℝ 2 μ) :
    Integrable (fun x => J (v x)) μ := by
  have hnorm : Integrable (fun x => ‖J 0‖ + (‖G 0‖ + (A : ℝ) * ‖v x‖) * ‖v x‖) μ :=
    (integrable_const _).add
      (((memLp_const ‖G 0‖).add ((Lp.memLp v).norm.const_mul (A : ℝ))).integrable_mul
        (Lp.memLp v).norm)
  exact hnorm.mono'
    ((show Continuous J from (show Differentiable ℝ J from
      fun s => (hJ s).differentiableAt).continuous).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun x => Wiener.LocalEnergy.Nonlinear.Time.norm_primitive_le hJ hG (v x))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (v : Lp ℝ 2 μ) :
    Integrable (fun x => q x * J (v x)) μ :=
  (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_primitive hJ hG v).norm.mono'
    (hq.aestronglyMeasurable.mul
      ((show Continuous J from (show Differentiable ℝ J from
        fun s => (hJ s).differentiableAt).continuous).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v)))
    (Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.LocalEnergy.norm_weight_mul_le q hq0 hq1 _ x)

/-- The exact H supporting inequalities for the actual nonlinear test values. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_sub_bounds (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (x y gx gy : Lp ℝ 2 μ)
    (hx : (gx : α → ℝ) =ᵐ[μ] fun a => q a * G (x a))
    (hy : (gy : α → ℝ) =ᵐ[μ] fun a => q a * G (y a)) :
    inner ℝ (x-y) gy ≤ PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J y ∧
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J y ≤ inner ℝ (x-y) gx := by
  have hix := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q hq hq0 hq1 x
  have hiy := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q hq hq0 hq1 y
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, ← integral_sub hix hiy,
    L2.inner_def, L2.inner_def]
  constructor
  · apply integral_mono_ae (L2.integrable_inner (x-y) gy) (hix.sub hiy)
    filter_upwards [Lp.coeFn_sub x y, hy] with a hsub hgy
    simp only [hsub, Pi.sub_apply, hgy, Real.inner_apply]
    have hh := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm (x a) (y a)).1
      (hq0 a)
    nlinarith only [hh]
  · apply integral_mono_ae (hix.sub hiy) (L2.integrable_inner (x-y) gx)
    filter_upwards [Lp.coeFn_sub x y, hx] with a hsub hgx
    simp only [hsub, Pi.sub_apply, hgx, Real.inner_apply]
    have hh := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm (x a) (y a)).2
      (hq0 a)
    nlinarith only [hh]

/-- H-continuity follows from the proved supporting inequalities and the
continuous nonlinear H gradient. No state bound is used. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (μ := μ) q J) := by
  let g : Lp ℝ 2 μ → Lp ℝ 2 μ := fun v =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q hq hq0 hq1 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG v)
  have hg : Continuous g := (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q hq hq0 hq1).continuous.comp
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveSuperposition hG)
  have hgv (v : Lp ℝ 2 μ) : (g v : α → ℝ) =ᵐ[μ] fun x => q x * G (v x) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.coeFn_weightedMul q hq hq0 hq1 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveSuperposition hG v),
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.coeFn_primitiveSuperposition hG v] with x h₁ h₂
    rw [h₁, h₂]
  apply continuous_iff_continuousAt.mpr
  intro v
  have hc₁ : Continuous (fun x : Lp ℝ 2 μ =>
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v + inner ℝ (x-v) (g v)) :=
    continuous_const.add ((continuous_id.sub continuous_const).inner continuous_const)
  have hc₂ : Continuous (fun x : Lp ℝ 2 μ =>
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v + inner ℝ (x-v) (g x)) :=
    continuous_const.add ((continuous_id.sub continuous_const).inner hg)
  have h₁ : Tendsto (fun x : Lp ℝ 2 μ =>
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v + inner ℝ (x-v) (g v)) (𝓝 v) (𝓝 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v)) := by
    simpa only [sub_self, inner_zero_left, add_zero] using
      (hc₁.continuousAt (x := v)).tendsto
  have h₂ : Tendsto (fun x : Lp ℝ 2 μ =>
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v + inner ℝ (x-v) (g x)) (𝓝 v) (𝓝 (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v)) := by
    simpa only [sub_self, inner_zero_left, add_zero] using
      (hc₂.continuousAt (x := v)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro x
    have hh := (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_sub_bounds hJ hG hm q hq hq0 hq1 x v (g x) (g v)
      (hgv x) (hgv v)).1
    linarith only [hh]
  · intro x
    have hh := (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_sub_bounds hJ hG hm q hq hq0 hq1 x v (g x) (g v)
      (hgv x) (hgv v)).2
    linarith only [hh]

end Wiener.LocalEnergy.Nonlinear.Time
end
