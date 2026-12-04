/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Radius
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moments
namespace Wiener
end Wiener


/-! # Fixed-exponent parabolic Sobolev estimates -/

public section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Wiener

/-- Assuming almost every time slice has the stated Sobolev representation and
the lower moment is finite, the parabolic Sobolev estimate holds on physical
balls with the stated radius power. The exponent is finite for both `p < n`
and `p ≥ n`. -/
private theorem exists_moser_parabolic_radius_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ (d : ℝ), 0 < d → ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
    (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      f t =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))) →
    essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ν ≠ ⊤ →
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^
      (p.val + d * ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p))
      ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ∂ν) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal R ^
        (p.val - (n : ℝ) * ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p)) *
      (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d
        ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ν) ^
        ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p) *
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ∂ν) := by
  obtain ⟨hκ, hr, hrp, hrn, hq⟩ := PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p
  let r : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p, (zero_le_one.trans hr)⟩
  let q : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val,
    mul_nonneg (zero_lt_one.trans hκ).le p.pos.le⟩
  have hr' : 1 ≤ r := by exact_mod_cast hr
  have hqp : p.val < (q : ℝ) := by
    change p.val < PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val
    nlinarith only [hκ, p.pos]
  obtain ⟨C, hC, hineq⟩ := PParabolic.FunctionSpaces.Internal.exists_physical_ball_parabolic_sobolev_constant hn p r q hr' hrp hrn hq hqp
  have hθ : 1 - p.val / (q : ℝ) =
      (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p := by
    change 1 - p.val / (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val) = _
    field_simp [p.pos.ne', (zero_lt_one.trans hκ).ne']
  refine ⟨C, hC, ?_⟩
  intro x0 R hR d hd ν f g hslices hM
  simpa only [hθ] using hineq x0 R hR d hd ν f g hslices hM

/-- Assuming almost every time slice has the stated Sobolev representation and
the lower moment is finite, on physical balls of radius at most two the radius
factor is bounded by a constant independent of the ball and slices. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_moser_parabolic_sobolev_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R → R ≤ 2 →
    ∀ (d : ℝ), 0 < d → ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
    (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      f t =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))) →
    essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ν ≠ ⊤ →
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^
      (p.val + d * ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p))
      ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ∂ν) ≤
      (C : ℝ≥0∞) *
      (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d
        ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ν) ^
        ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p) *
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ∂ν) := by
  obtain ⟨A, hA, hineq⟩ := Wiener.exists_moser_parabolic_radius_constant hn p
  let a : ℝ := p.val - (n : ℝ) * ((PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p - 1) / PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p)
  have ha : 0 ≤ a := PParabolic.FunctionSpaces.Internal.moserSobolev_radius_exponent_nonneg hn p
  let C : ℝ≥0 := A * (2 : ℝ≥0) ^ a + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x0 R hR hR2 d hd ν f g hslices hM
  have h := hineq x0 R hR d hd ν f g hslices hM
  have hRpow : ENNReal.ofReal R ^ a ≤ ENNReal.ofReal 2 ^ a :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hR2) ha
  have hC : (A : ℝ≥0∞) * ENNReal.ofReal 2 ^ a ≤ (C : ℝ≥0∞) := by
    have hc : A * (2 : ℝ≥0) ^ a ≤ C := le_add_of_nonneg_right zero_le_one
    have he : ((A * (2 : ℝ≥0) ^ a : ℝ≥0) : ℝ≥0∞) =
        (A : ℝ≥0∞) * ENNReal.ofReal 2 ^ a := by
      rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ ha]
      norm_num
    rw [← he]
    exact ENNReal.coe_le_coe.mpr hc
  exact h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hRpow |>.trans hC) le_rfl) le_rfl)

end Wiener
