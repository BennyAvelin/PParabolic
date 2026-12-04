/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.Equation.Weak.Basic.DownwardJump
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Scalar integration by parts for actual moving averages, with no derivative
or continuous representative of the unregularized scalar function. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace Wiener.LocalEnergy.Weak.AveragedResidual

/-- Actual compact smooth weights turn the averaged time term into a finite
forward difference, including for discontinuous original scalar functions. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_differenceQuotient_mul {f q : ℝ → ℝ} {a c h : ℝ}
    (hf : LocallyIntegrable f volume) (hh : 0<h)
    (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ Ioo a c) :
    (∫ t, h⁻¹*(f (t+h)-f t)*q t) =
      -(∫ t, PParabolic.Analysis.Internal.movingTimeAverage h f t * deriv q t) := by
  have hqAC := (hq.of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
    (a := a) (b := c)
  have hqa : q a = 0 := image_eq_zero_of_notMem_tsupport (fun ha => (hs ha).1.false)
  have hqc : q c = 0 := image_eq_zero_of_notMem_tsupport (fun hc => (hs hc).2.false)
  have hparts := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hf
    (contDiff_id : ContDiff ℝ 1 (fun s : ℝ => s)) hh hqAC
  simp only [deriv_id, id_eq, mul_one, hqa, hqc, mul_zero, sub_self, zero_sub] at hparts
  rw [intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      h⁻¹*(f (t+h)-f t)*q t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (subset_tsupport q
          (Function.mem_support.mpr (right_ne_zero_of_mul ht))))),
    intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      PParabolic.Analysis.Internal.movingTimeAverage h f t * deriv q t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (tsupport_deriv_subset
          (subset_tsupport (deriv q) (Function.mem_support.mpr (right_ne_zero_of_mul ht))))))] at hparts
  exact hparts

end Wiener.LocalEnergy.Weak.AveragedResidual
