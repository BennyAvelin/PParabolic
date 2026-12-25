/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
end Wiener.LocalEnergy.Weak.PrimitiveDifference


/-! Actual compact C1 cutoff difference quotients and their physical time
partial derivative. No smoothness above C1 is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
variable {n : ℕ}

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference (h : ℝ) (q : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  h⁻¹*(q (y.1,y.2-h)-q y)

/-- The scalar time-section derivative is the literal joint physical derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q)
    (x : PParabolic.Space n) (t : ℝ) :
    HasDerivAt (fun r => q (x,r)) (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) t := by
  have H := ((hq.differentiable one_ne_zero (x,t)).hasFDerivAt).comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
  exact H

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) :=
  (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasCompactSupport_timeDerivative {q : PParabolic.Space n × ℝ → ℝ}
    (hc : HasCompactSupport q) : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) :=
  hc.fderiv_apply ℝ (0,1)

/-- Compact C1 data themselves produce a global bound on the physical time
partial derivative. No derivative bound is supplied as a source premise. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.exists_bound_timeDerivative {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) :
    ∃ C : ℝ, 0≤C ∧ ∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y‖≤C := by
  obtain ⟨C, hC⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasCompactSupport_timeDerivative hc).exists_bound_of_continuous
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hq)
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

/-- The mean value theorem bounds all backward cutoff quotients by the actual
global bound on q_t. This helper will be consumed with the internally produced
compact-C1 bound. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.norm_backwardDifference_le {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q)
    {C : ℝ} (hC : ∀ y, ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y‖≤C)
    {h : ℝ} (hh : h≠0) (y : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y‖≤C := by
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun t => q (y.1,t))
    (f' := fun t => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (y.1,t))
    (fun t _ => (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hq y.1 t).hasDerivWithinAt)
    (fun t _ => hC (y.1,t)) convex_univ (mem_univ y.2) (mem_univ (y.2-h))
  have hn' : ‖q (y.1,y.2-h)-q y‖ ≤ C*‖h‖ := by
    simpa only [sub_sub_cancel_left, norm_neg, Prod.mk.eta] using hn
  calc
    ‖PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y‖ = ‖h‖⁻¹*‖q (y.1,y.2-h)-q y‖ := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference, norm_mul, norm_inv]
    _ ≤ ‖h‖⁻¹*(C*‖h‖) := mul_le_mul_of_nonneg_left hn' (inv_nonneg.mpr (norm_nonneg _))
    _ = C := by rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh), mul_one]

/-- The actual backward cutoff quotient tends pointwise to minus q_t. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.tendsto_backwardDifference {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q)
    (y : PParabolic.Space n × ℝ) :
    Tendsto (fun h => PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y) (𝓝[>] 0)
      (𝓝 (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y)) := by
  have H0 : HasDerivAt (fun r => q (y.1,r)) (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y)
      (((fun _ : ℝ => y.2) - (id : ℝ → ℝ)) (0 : ℝ)) := by
    simpa only [Pi.sub_apply, id_eq, sub_zero, Prod.mk.eta] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hq y.1 y.2
  have H := H0.comp 0 ((hasDerivAt_const 0 y.2).sub (hasDerivAt_id 0))
  have H' : HasDerivAt (fun h => q (y.1,y.2-h)) (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) 0 := by
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_zero, zero_sub,
      mul_neg, mul_one, Prod.mk.eta] using H
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference, zero_add, sub_zero, smul_eq_mul] using
    H'.tendsto_slope_zero_right

end Wiener.LocalEnergy.Weak.PrimitiveDifference
