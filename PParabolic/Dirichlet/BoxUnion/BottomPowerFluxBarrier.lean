/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.bottom_barrier_full_range {n : ℕ} (p : PParabolic.Exponent)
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


/-- The actual spatial flux is affine and has the stated divergence, at the centre too. -/
private theorem bottom_barrier_flux_divergence {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K) (t : ℝ) (x : PParabolic.Space n) :
    ∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) (y,t)) i)
        x (PParabolic.FunctionSpaces.Internal.basisVec i) = (n : ℝ) * (K * (p.val / (p.val - 1))) ^ (p.val - 1) := by
  let c : ℝ := (K * (p.val / (p.val - 1))) ^ (p.val - 1)
  have hf (i : Fin n) : (fun y : PParabolic.Space n =>
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) (y,t)) i) =
      fun y => c * (y i - x0 i) := by
    funext y
    rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK]
    rfl
  have hd (i : Fin n) : fderiv ℝ (fun y : PParabolic.Space n => c * (y i - x0 i)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = c := by
    have hh := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x)).sub_const (x0 i)).const_mul c
    change HasFDerivAt (fun y : PParabolic.Space n => c * (y i - x0 i))
      (c • ContinuousLinearMap.proj i) x at hh
    rw [hh.fderiv]
    change c * PParabolic.FunctionSpaces.Internal.basisVec i i = c
    simp [PParabolic.FunctionSpaces.Internal.basisVec_apply]
  simp_rw [hf, hd]
  simp [c]

/-- The radial flux and the full weak barrier calculation, including the centre. -/
private theorem bottom_barrier_power_flux_full_range {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K)
    (hL : (n : ℝ) * (K * (p.val / (p.val - 1))) ^ (p.val - 1) ≤ L) :
    ContDiff ℝ 1 (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z =
      (K * (p.val / (p.val - 1)) * ‖PParabolic.HilbertVec.ofVec (z.1 - x0)‖ ^
        (p.val / (p.val - 1) - 2)) • PParabolic.HilbertVec.ofVec (z.1 - x0)) ∧
    (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z) =
      (K * (p.val / (p.val - 1))) ^ (p.val - 1) • PParabolic.HilbertVec.ofVec (z.1 - x0)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space n × ℝ =>
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z)) ∧
    (∀ t x, ∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) (y,t)) i)
        x (PParabolic.FunctionSpaces.Internal.basisVec i) = (n : ℝ) * (K * (p.val / (p.val - 1))) ^ (p.val - 1)) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L)) φ z) =
        (L - (n : ℝ) * (K * (p.val / (p.val - 1))) ^ (p.val - 1)) * ∫ z, φ z) ∧
    PParabolic.IsWeakSupersolution p univ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    PParabolic.IsWeakSubsolution p univ (fun z => -PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) ∧
    Continuous (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L (x0, a) = 0 ∧
    (∀ z, a ≤ z.2 → 0 ≤ PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) := by
  refine ⟨PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L,
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient p x0 a K L,
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK, ?_, bottom_barrier_flux_divergence p x0 a K L hK, ?_,
    PParabolic.Dirichlet.Internal.Comparison.bottom_barrier_full_range p x0 a K L hK hL⟩
  · have hf : (fun z : PParabolic.Space n × ℝ =>
        PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z)) =
        fun z => (K * (p.val / (p.val - 1))) ^ (p.val - 1) • PParabolic.HilbertVec.ofVec (z.1 - x0) := by
      funext z
      exact PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK z
    rw [hf]
    exact ((PParabolic.HilbertVec.ofVecL n).contDiff.comp (contDiff_fst.sub contDiff_const)).const_smul _
  · intro φ hφ hc
    exact PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p _ _
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L) x0 L _
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative p x0 a K L)
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK) φ hφ hc

end Wiener.Comparison
