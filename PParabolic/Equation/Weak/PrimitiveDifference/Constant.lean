/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
import PParabolic.Equation.Weak.Basic.DownwardJump
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
end Wiener.LocalEnergy.Weak.PrimitiveDifference


/-! Restoring an arbitrary additive primitive constant against a compact C1
joint test. Its full-time physical derivative integral vanishes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
variable {n : ℕ}

/-- The physical time derivative of a compact C1 joint cutoff is integrable
against an arbitrary restricted spatial Lebesgue measure and full real time. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (D : Set (PParabolic.Space n)) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) ((volume.restrict D).prod volume) := by
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) (volume.prod volume) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hq).integrable_of_hasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasCompactSupport_timeDerivative hc)
  exact hglobal.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- Compact C1 cutoffs have zero integral of their actual physical time
partial derivative. No boundedness or regularity of the spatial set is needed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_timeDerivative_eq_zero {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (D : Set (PParabolic.Space n)) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y ∂(volume.restrict D).prod volume) = 0 := by
  rw [integral_prod _ (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hq hc D)]
  have heq : (fun x : PParabolic.Space n => ∫ t, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t)) = fun _ => (0 : ℝ) := by
    funext x
    have hsec : ContDiff ℝ 1 (fun t => q (x,t)) :=
      hq.comp (contDiff_const.prodMk contDiff_id)
    have hcsec : HasCompactSupport (fun t => q (x,t)) := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hc x
    have hfi : Integrable (fun t => q (x,t)) volume :=
      hsec.continuous.integrable_of_hasCompactSupport hcsec
    have hdi : Integrable (deriv (fun t => q (x,t))) volume :=
      (hsec.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcsec.deriv
    have hz := integral_eq_zero_of_hasDerivAt_of_integrable
      (fun t => (hsec.differentiable one_ne_zero t).hasDerivAt) hdi hfi
    have hder (t : ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) = deriv (fun r => q (x,r)) t :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hq x t).deriv.symm
    simpa only [hder] using hz
  rw [heq, integral_zero]

/-- An arbitrary primitive constant vanishes against the actual cutoff time
partial derivative, so no J(0)=0 source premise is needed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero {q : PParabolic.Space n × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (D : Set (PParabolic.Space n)) (k : ℝ) :
    (∫ y, k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y ∂(volume.restrict D).prod volume) = 0 := by
  rw [integral_const_mul, PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_timeDerivative_eq_zero hq hc D, mul_zero]

end Wiener.LocalEnergy.Weak.PrimitiveDifference
