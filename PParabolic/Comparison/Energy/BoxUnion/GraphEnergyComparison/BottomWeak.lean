/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
public import PParabolic.Analysis.Geometry.ComparisonTopology
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.Comparison
theorem _root_.PParabolic.Comparison.Internal.Comparison.bottom_power_barrier_weak_signs_full_range {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K)
    (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L) :
    PParabolic.IsWeakSupersolution p univ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    PParabolic.IsWeakSubsolution p univ (fun z => -PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) ∧
    Continuous (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L (x0,a) = 0 ∧
    (∀ z, a ≤ z.2 → 0 ≤ PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) := by
  have hL0 : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg (mul_nonneg hK (le_of_lt
      (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))) _)).trans hL
  have hs : PParabolic.IsWeakSupersolution p univ
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) := by
    obtain ⟨hS,hG⟩ := PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p univ
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L)
    refine ⟨hS, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L), hG, ?_⟩
    intro φ hφ
    rw [Measure.restrict_univ, PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p _ _
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L) x0 L
      ((K*(p.val/(p.val-1)))^(p.val-1))
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative p x0 a K L)
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK) φ.val φ.property.1 φ.property.2.1]
    exact mul_nonneg (sub_nonneg.mpr hL) (integral_nonneg hφ)
  refine ⟨hs, (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p univ _).mp hs,
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L).continuous, ?_,
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_nonneg p x0 a K L hK hL0⟩
  simp only [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, sub_self, PParabolic.Analysis.spatialLength_eq_norm]
  change K*‖(0 : PParabolic.HilbertVec n)‖^(p.val/(p.val-1))+L*0 = 0
  rw [norm_zero, Real.zero_rpow
    (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)).ne', mul_zero, mul_zero, add_zero]

end Wiener.Comparison
end
