/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Tests
public import PParabolic.Equation.Scaling.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Intrinsic affine transport of the literal raw weak parabolic equation and inequality. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Wiener.LocalEnergy.Scaling
variable {n : ℕ}

private theorem intrinsic_flux_coefficient (p : PParabolic.Exponent) {R T K : ℝ}
    (hR : 0 < R) (hK : 0 < K)
    (hscale : T * K ^ (p.val - 2) / R ^ p.val = 1) :
    (R / K) ^ (p.val - 1) = (T / K) * R⁻¹ := by
  have hpowR : R ^ (p.val - 1) = R ^ p.val / R := by
    rw [Real.rpow_sub hR, Real.rpow_one]
  have hpowK : K ^ (p.val - 1) = K ^ (p.val - 2) * K := by
    calc
      _ = K ^ ((p.val - 2) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hK, Real.rpow_one]
  have hs : T * K ^ (p.val - 2) = R ^ p.val :=
    (div_eq_one_iff_eq (Real.rpow_pos_of_pos hR p.val).ne').1 hscale
  rw [Real.div_rpow hR.le hK.le, hpowR, hpowK, ← hs]
  field_simp [(Real.rpow_pos_of_pos hK (p.val - 2)).ne', hK.ne', hR.ne']

/-- The actual transformed integrand is a positive constant times the physical test integrand. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled (p : PParabolic.Exponent) (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T K : ℝ} (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T * K ^ (p.val - 2) / R ^ p.val = 1)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) φ z =
      (T / K) * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ)
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z) := by
  have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest x0 t0 R T hφ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)
  have hg := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest x0 t0 R T hφ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)
  rw [PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply x0 t0 hR hT] at ht hg
  unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
  rw [ht, hg]
  change -(K⁻¹ * u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
    inner ℝ (PParabolic.Equation.pFlux p ((R/K) • g (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (div_pos hR hK), real_inner_smul_left,
    real_inner_smul_right, Wiener.LocalEnergy.Scaling.intrinsic_flux_coefficient p hR hK hscale]
  field_simp

/-- Exact integral transport for original raw data and actual transformed tests. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_weakIntegrand_scaled (p : PParabolic.Exponent) (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T K : ℝ} (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T * K ^ (p.val - 2) / R ^ p.val = 1)
    (D : Set (PParabolic.Space n)) (b c : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) φ z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)) =
    ((T / K) * (R ^ n * T)⁻¹) *
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
  simp_rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p x0 t0 hR hT hK hscale u g hφ]
  rw [integral_const_mul]
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime x0 t0 hR hT D (Ioo b c)
    (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv t0 hT] at hi
  change (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ)
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z)
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)) =
      (R ^ n * T)⁻¹ * ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ) z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c at hi
  rw [hi]
  ring

/-- A raw local weak subsolution remains a subsolution in intrinsic affine coordinates. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSubsolution_scaled {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b c : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b c u g)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T * K ^ (p.val - 2) / R ^ p.val = 1) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p ((fun y => x0 + R • y) ⁻¹' D)
      ((b - t0) / T) ((c - t0) / T)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) := by
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Scaling.hasLocalEnergy_scaled hD h.toHasLocalEnergy x0 t0 hR hT hK, ?_⟩
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c) :=
    ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ, PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem x0 t0 hR hT D b c φ⟩
  have hψ : ∀ z, 0 ≤ ψ.val z := fun z => hφ _
  have hs := h.inequality ψ hψ
  change (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
    (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) φ z
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)) ≤ 0
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_weakIntegrand_scaled p x0 t0 hR hT hK hscale D b c u g φ.property.1]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_pos hT hK).le (inv_pos.mpr (mul_pos (pow_pos hR n) hT)).le) hs

/-- A raw local weak solution remains a solution in intrinsic affine coordinates. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSolution_scaled {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b c : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b c u g)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T * K ^ (p.val - 2) / R ^ p.val = 1) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p ((fun y => x0 + R • y) ⁻¹' D)
      ((b - t0) / T) ((c - t0) / T)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) := by
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Scaling.hasLocalEnergy_scaled hD h.toHasLocalEnergy x0 t0 hR hT hK, ?_⟩
  intro φ
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c) :=
    ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ, PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem x0 t0 hR hT D b c φ⟩
  change (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
    (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) φ z
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)) = 0
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_weakIntegrand_scaled p x0 t0 hR hT hK hscale D b c u g φ.property.1]
  rw [show (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ) z
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) = 0 from h.equation ψ, mul_zero]

end Wiener.LocalEnergy.Scaling
