/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy


/-! Literal bounded nonnegative weighted signed quadratic energy. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The physical weighted signed square integral. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (q : α → ℝ) (v : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, q x * (v x)^2 ∂μ

omit [MeasurableSpace α] in
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.norm_weight_mul_le (q : α → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (v : ℝ) (x : α) :
    ‖q x * v‖ ≤ ‖v‖ := by
  rw [norm_mul, Real.norm_of_nonneg (hq0 x)]
  exact mul_le_of_le_one_left (norm_nonneg v) (hq1 x)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (v : Lp ℝ 2 μ) :
    MemLp (fun x => q x * v x) 2 μ :=
  (Lp.memLp v).mono (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.LocalEnergy.norm_weight_mul_le q hq0 hq1 (v x) x)

/-- Multiplication by the actual bounded weight, on L² equivalence classes. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun v := (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v).toLp (fun x => q x * v x)
      map_add' v w := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 (v+w)),
          MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v),
          MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 w),
          Lp.coeFn_add v w, Lp.coeFn_add
            ((PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v).toLp _) 
            ((PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 w).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, mul_add]
      map_smul' c v := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 (c • v)),
          MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v),
          Lp.coeFn_smul c v, Lp.coeFn_smul c
            ((PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v).toLp _)] with x h₁ h₂ h₃ h₄
        simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1 (fun v => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v)] with x hx
      change ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v).toLp _ x‖ ≤ ‖v x‖
      rw [hx]
      exact PParabolic.FunctionSpaces.Internal.LocalEnergy.norm_weight_mul_le q hq0 hq1 (v x) x)

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.coeFn_weightedMul (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (v : Lp ℝ 2 μ) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q hq hq0 hq1 v : α → ℝ) =ᵐ[μ] fun x => q x * v x :=
  MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.LocalEnergy.memLp_weight_mul q hq hq0 hq1 v)

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (v : Lp ℝ 2 μ) :
    Integrable (fun x => q x * (v x)^2) μ := by
  exact (Lp.memLp v).integrable_sq.mono'
    (hq.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).pow 2))
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hq0 x) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hq1 x))

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_eq_inner (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (v : Lp ℝ 2 μ) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q v = (1/2 : ℝ) * inner ℝ v (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q hq hq0 hq1 v) := by
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.coeFn_weightedMul q hq hq0 hq1 v] with x hx
  simp only [hx, Real.inner_apply]
  ring

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (μ := μ) q) := by
  have he : PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (μ := μ) q = fun v =>
      (1/2 : ℝ) * inner ℝ v (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q hq hq0 hq1 v) :=
    funext (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_eq_inner q hq hq0 hq1)
  rw [he]
  exact continuous_const.mul (continuous_id.inner (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedMul q hq hq0 hq1).continuous)

/-- The exact convex supporting inequalities use only the two weighted H values. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_sub_bounds (q : α → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (x y gx gy : Lp ℝ 2 μ)
    (hx : (gx : α → ℝ) =ᵐ[μ] fun a => q a * x a)
    (hy : (gy : α → ℝ) =ᵐ[μ] fun a => q a * y a) :
    inner ℝ (x-y) gy ≤ PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y ∧
      PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y ≤ inner ℝ (x-y) gx := by
  have hix := PParabolic.FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hq hq0 hq1 x
  have hiy := PParabolic.FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hq hq0 hq1 y
  have hi : Integrable (fun a => (1/2 : ℝ) * (q a * (x a)^2) -
      (1/2 : ℝ) * (q a * (y a)^2)) μ :=
    (hix.const_mul _).sub (hiy.const_mul _)
  have he : PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y =
      ∫ a, (1/2 : ℝ) * (q a * (x a)^2) - (1/2 : ℝ) * (q a * (y a)^2) ∂μ := by
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy, PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy, integral_sub (hix.const_mul _) (hiy.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [he, L2.inner_def, L2.inner_def]
  constructor
  · apply integral_mono_ae (L2.integrable_inner (x-y) gy) hi
    filter_upwards [Lp.coeFn_sub x y, hy] with a hsub hgy
    simp only [hsub, Pi.sub_apply, hgy, Real.inner_apply]
    nlinarith only [mul_nonneg (hq0 a) (sq_nonneg (x a-y a))]
  · apply integral_mono_ae hi (L2.integrable_inner (x-y) gx)
    filter_upwards [Lp.coeFn_sub x y, hx] with a hsub hgx
    simp only [hsub, Pi.sub_apply, hgx, Real.inner_apply]
    nlinarith only [mul_nonneg (hq0 a) (sq_nonneg (x a-y a))]

end Wiener.LocalEnergy
end
