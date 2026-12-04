/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Differentiation and canonical Gelfand commutation for literal kernel averages
The weak identity is used only for translated kernels supported inside that carrier. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Wiener.Evolution
variable {a₀ b₀ : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Integrability of the actual kernel integrand from raw Bochner integrability. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul {z : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → X}
    (hz : Integrable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) {k : ℝ → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k) (t : ℝ) :
    Integrable (fun s => k (t - s.val) • z s) (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hk
  exact hz.bdd_smul C
    (hk.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
    (Eventually.of_forall fun s => hC (t - s.val))

/-- The literal V-valued average has a strong derivative at every real time.
No derivative formula is assumed, and no extension of the raw profile is defined. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_kernel_average [CompleteSpace X] {z : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → X}
    (hz : Integrable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) {k : ℝ → ℝ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k) (t : ℝ) :
    HasDerivAt (fun r => ∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, k (r - s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)
      (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t - s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) t := by
  have hkd : Continuous (deriv k) := hk.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous hkd
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) (s := univ) (bound := fun s => C * ‖z s‖)
    (F' := fun r s => deriv k (r - s.val) • z s) (Filter.univ_mem) ?_
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hz hk.continuous hc t) ?_ ?_ (hz.norm.const_mul C) ?_).2
  · exact Eventually.of_forall fun r =>
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hz hk.continuous hc r).aestronglyMeasurable
  · exact (PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hz hkd hc.deriv t).aestronglyMeasurable
  · exact Eventually.of_forall fun s r _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · exact Eventually.of_forall fun s r _ => by
      simpa only [mul_one, Function.comp_apply, id_eq] using
        (((hk.differentiable (by simp)).differentiableAt.hasDerivAt).comp r
          ((hasDerivAt_id r).sub_const s.val)).smul_const (z s)

/-- Strict support margins put the translated test inside the original interval,
including when t is either endpoint of the inner closed interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tsupport_kernel_test_subset {a b R : ℝ} {k : ℝ → ℝ}
    (hR : tsupport k ⊆ Icc (-R) R) (ha : R < a - a₀) (hb : R < b₀ - b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    tsupport (fun s => k (t - s)) ⊆ Ioo a₀ b₀ := by
  intro s hs
  have hs' := hR ((tsupport_comp_subset_preimage k
    (continuous_const.sub continuous_id)) hs)
  change t - s ∈ Icc (-R) R at hs'
  constructor <;> linarith only [hs'.1, hs'.2, ht.1, ht.2, ha, hb]

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The original all-V weak identity gives exact canonical derivative commutation
for the actual V and V* averages at every inner closed time. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.gelfand_kernel_average_derivative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {z : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀ → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : Integrable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z s))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ s.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) =
        -(∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, d s v * φ s.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀))
    {k : ℝ → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k)
    {a b R : ℝ} (hR : tsupport k ⊆ Icc (-R) R)
    (ha : R < a - a₀) (hbmargin : R < b₀ - b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
        (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t.val - s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀)) =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, k (t.val - s.val) • d s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀ := by
  let L : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp).comp
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp)
  have hiz := PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hz (hk.continuous_deriv (by simp)) hc.deriv t.val
  have hid := PParabolic.FunctionSpaces.Internal.Evolution.integrable_kernel_smul hd hk.continuous hc t.val
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun s => k (t.val - s)) :=
    hk.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun s => k (t.val - s)) :=
    hc.comp_homeomorph (Homeomorph.subLeft t.val)
  have hφd (s : ℝ) : deriv (fun s => k (t.val - s)) s = -deriv k (t.val - s) := by
    have hcomp : HasDerivAt (fun r : ℝ => k (t.val - r))
        (deriv k (t.val - s) * (-1)) s :=
      ((hk.differentiable (by simp) (t.val - s)).hasDerivAt).comp s
        ((hasDerivAt_id s).const_sub t.val)
    rw [hcomp.deriv, mul_neg_one]
  ext v
  have hw := hweak v _ hφ hφc (PParabolic.FunctionSpaces.Internal.Evolution.tsupport_kernel_test_subset hR ha hbmargin t.property)
  simp_rw [hφd, mul_neg] at hw
  rw [integral_neg, neg_inj] at hw
  change L (∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, deriv k (t.val - s.val) • z s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀) v = _
  rw [← L.integral_comp_comm hiz, ContinuousLinearMap.integral_apply (L.integrable_comp hiz),
    ContinuousLinearMap.integral_apply hid]
  calc
    _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time a₀ b₀, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z s))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv k (t.val - s.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a₀ b₀ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        simp only [map_smul, smul_apply, smul_eq_mul,
          L, ContinuousLinearMap.comp_apply, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
          PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply, mul_comm]
    _ = _ := hw
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        simp only [smul_apply, smul_eq_mul, mul_comm]

end Wiener.Evolution
end
