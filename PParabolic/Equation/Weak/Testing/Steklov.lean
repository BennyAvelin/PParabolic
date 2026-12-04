/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.MovingTimeAverages
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Forward Steklov averages of literal Bochner profiles. The original profile
may have time jumps: continuity and derivatives are asserted only for its
averages. No original time derivative or Hilbert-valued path is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem intervalIntegrable_of_locallyIntegrable {f : ℝ → X}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

omit [CompleteSpace X] in
/-- The forward average is an increment of the actual Bochner primitive. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment {f : ℝ → X}
    (hf : LocallyIntegrable f volume) {h : ℝ} (hh : 0 < h) (c t : ℝ) :
    PParabolic.Analysis.Internal.movingTimeAverage h f t =
      h⁻¹ • ((∫ s in c..t+h, f s) - ∫ s in c..t, f s) := by
  rw [intervalIntegral.integral_interval_sub_left
    (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf c (t+h))
    (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf c t)]
  rw [PParabolic.Analysis.Internal.movingTimeAverage, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_add_left, add_zero]

omit [CompleteSpace X] in
/-- The regularized profile is the primitive of its actual forward difference.
This is a time integration identity derived from the original Bochner data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_sub_eq_integral {f : ℝ → X}
    (hf : LocallyIntegrable f volume) {h : ℝ} (hh : 0 < h) (a t : ℝ) :
    PParabolic.Analysis.Internal.movingTimeAverage h f t - PParabolic.Analysis.Internal.movingTimeAverage h f a =
      h⁻¹ • ∫ r in a..t, (f (r+h) - f r) := by
  have hshift : IntervalIntegrable (fun r => f (r+h)) volume a t := by
    simpa only [add_sub_cancel_right] using
      (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf (a+h) (t+h)).comp_add_right h
  rw [intervalIntegral.integral_sub hshift
    (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf a t),
    intervalIntegral.integral_comp_add_right,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh 0 t,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh 0 a, ← smul_sub]
  rw [← intervalIntegral.integral_interval_sub_left
      (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf 0 (t+h))
      (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf 0 (a+h)),
    ← intervalIntegral.integral_interval_sub_left
      (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf 0 t)
      (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf 0 a)]
  congr 1
  abel

omit [CompleteSpace X] in
/-- Regularization produces a continuous Banach-valued profile, even when the
original bounded weak subsolution has downward time jumps. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_movingTimeAverage {f : ℝ → X}
    (hf : LocallyIntegrable f volume) {h : ℝ} (hh : 0 < h) :
    Continuous (PParabolic.Analysis.Internal.movingTimeAverage h f) := by
  have hP := intervalIntegral.continuous_primitive
    (Wiener.LocalEnergy.Weak.Testing.intervalIntegrable_of_locallyIntegrable hf) (0 : ℝ)
  have hc : Continuous (fun t => h⁻¹ •
      ((∫ s in (0 : ℝ)..t+h, f s) - ∫ s in (0 : ℝ)..t, f s)) :=
    ((hP.comp (continuous_id.add continuous_const)).sub hP).const_smul _
  exact hc.congr fun t => (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh 0 t).symm

/-- The time derivative belongs to the regularized profile. It is the literal
forward difference of the original profile, without assuming its differentiability. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage {f : ℝ → X}
    (hf : LocallyIntegrable f volume) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t ∂volume, HasDerivAt (PParabolic.Analysis.Internal.movingTimeAverage h f)
      (h⁻¹ • (f (t+h) - f t)) t := by
  have hP := LocallyIntegrable.ae_hasDerivAt_integral hf
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hP
  filter_upwards [hP, hshift] with t ht hth
  have hd : HasDerivAt (fun r => (∫ s in (0 : ℝ)..r+h, f s) -
      ∫ s in (0 : ℝ)..r, f s) (f (t+h) - f t) t := by
    simpa only [Function.comp_def, id_eq, one_smul, Pi.sub_apply] using
      ((hth 0).scomp t ((hasDerivAt_id t).add_const h)).fun_sub (ht 0)
  have hs := HasDerivAt.const_smul h⁻¹ hd
  have heq : (fun r => h⁻¹ • ((∫ s in (0 : ℝ)..r+h, f s) -
      ∫ s in (0 : ℝ)..r, f s)) = PParabolic.Analysis.Internal.movingTimeAverage h f :=
    funext fun r => (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh 0 r).symm
  exact heq ▸ hs

/-- Terminal-time convergence holds on one full-measure set for every positive
window tending to zero, including Banach-valued spatial Lp profiles. -/
private theorem ae_tendsto_movingTimeAverage {f : ℝ → X}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ t ∂volume, Tendsto (fun h => PParabolic.Analysis.Internal.movingTimeAverage h f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f t)) := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf] with t ht
  apply (ht 0).tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh 0 t).symm

/-- The source energy exponent alone supplies the preceding terminal passage. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) :
    ∀ᵐ t ∂volume, Tendsto (fun h => PParabolic.Analysis.Internal.movingTimeAverage h f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f t)) :=
  Wiener.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage (hf.locallyIntegrable Fact.out)

end Wiener.LocalEnergy.Weak.Testing
