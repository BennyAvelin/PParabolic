/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Parabolic
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Exponents
namespace Wiener
end Wiener


/-! # Sobolev constants for two Moser estimates -/

public section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Wiener

/-- A fixed finite Sobolev exponent and positive constant work on every physical
ball, including when `p ≥ n`; both are independent of the ball and function. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_moser_sobolev_constant {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    1 < PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p ∧
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ (-1 / (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val)) *
        eLpNorm u.toW1pFunction.toFun (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val))
          (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal R *
        (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ (-1 / p.val) *
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R))) := by
  obtain ⟨hκ, hr, hrp, hrn, hq⟩ := PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p
  let r : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p, (zero_le_one.trans hr)⟩
  let q : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val,
    mul_nonneg (zero_lt_one.trans hκ).le p.pos.le⟩
  have hr' : 1 ≤ r := by exact_mod_cast hr
  obtain ⟨C, hC, hineq⟩ := PParabolic.FunctionSpaces.Internal.exists_physical_ball_sobolev_average_constant hn p r q hr' hrp hrn hq
  refine ⟨hκ, C, hC, ?_⟩
  intro x0 R hR u
  have hqR : (q : ℝ) = PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val := rfl
  have hqE : (q : ℝ≥0∞) = ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val) := by
    rw [ENNReal.coe_nnreal_eq, hqR]
  simpa only [hqR, hqE] using hineq x0 R hR u

/-- Assuming almost every time slice belongs to `W10pFunction` and the essential
lower moment is finite, the critical parabolic Sobolev estimate holds with a
constant independent of the domain, time measure, lower moment exponent, and
functions. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_critical_parabolic_sobolev_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), Bornology.IsBounded D →
    ∀ (d : ℝ), 0 < d → ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
    (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))) →
    essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤ →
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂volume.restrict D ∂ν) ≤
      (C : ℝ≥0∞) *
      (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^ (p.val / (n : ℝ)) *
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) := by
  obtain ⟨hκ, hr, hrp, hrn, hq⟩ := PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p
  let r : ℝ≥0 := ⟨p.val, p.pos.le⟩
  let q : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val,
    mul_nonneg (zero_lt_one.trans hκ).le p.pos.le⟩
  have hqp : p.val < (q : ℝ) := by
    change p.val < PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val
    nlinarith only [hκ, p.pos]
  have hq' : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    change (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val)⁻¹ = p.val⁻¹ - (n : ℝ)⁻¹
    simpa only [PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent, if_pos hpn] using hq
  have hθ : 1 - p.val / (q : ℝ) = p.val / (n : ℝ) := by
    have hcancel : p.val / (q : ℝ) = (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p)⁻¹ := by
      change p.val / (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val) = (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p)⁻¹
      field_simp [p.pos.ne', (zero_lt_one.trans hκ).ne']
    rw [hcancel]
    exact PParabolic.FunctionSpaces.Internal.moserSobolevKappa_theta_critical hn p hpn
  let C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) p.val * n
  let C : ℝ≥0 := C₀ ^ p.val + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D hD d hd ν f g hslices hM
  have h := PParabolic.FunctionSpaces.Internal.parabolic_sobolev hD p r q (by exact_mod_cast p.one_lt.le) le_rfl hpn hq'
    hqp d hd ν f g hslices hM
  rw [hθ] at h
  have hexp : p.val + d * (p.val / (n : ℝ)) = p.val + p.val * d / (n : ℝ) := by ring
  rw [hexp] at h
  have hC : (C₀ : ℝ≥0∞) ^ p.val ≤ (C : ℝ≥0∞) := by
    rw [← ENNReal.coe_rpow_of_nonneg _ p.pos.le]
    exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)
  have h' : (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + p.val * d / (n : ℝ)) ∂volume.restrict D ∂ν) ≤
      (C₀ : ℝ≥0∞) ^ p.val *
        (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^ (p.val / (n : ℝ)) *
        (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) := by
    have hrR : (r : ℝ) = p.val := rfl
    simpa only [hrR, sub_self, ENNReal.rpow_zero, mul_one, C₀, ENNReal.coe_mul,
      ENNReal.coe_natCast] using h
  exact h'.trans (mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl)

/-- Physical unit-ball form with a dimension/exponent-only constant. -/
private theorem exists_moser_unit_sobolev_constant {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.euclideanBall (n := n) 1) p.q,
      eLpNorm u.toW1pFunction.toFun (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val))
        (volume.restrict (PParabolic.euclideanBall 1)) ≤
      (C : ℝ≥0∞) * eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
        (volume.restrict (PParabolic.euclideanBall 1)) := by
  obtain ⟨hκ, hr, hrp, hrn, hq⟩ := PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p
  let r : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevGradientExponent n p, (zero_le_one.trans hr)⟩
  let q : ℝ≥0 := ⟨PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val,
    mul_nonneg (zero_lt_one.trans hκ).le p.pos.le⟩
  have hr' : 1 ≤ r := by exact_mod_cast hr
  obtain ⟨C, hC, hineq⟩ := PParabolic.FunctionSpaces.Internal.exists_physical_ball_sobolev_constant hn p r q hr' hrp hrn hq
  refine ⟨C, hC, ?_⟩
  have hineq0 := hineq (0 : PParabolic.Space n) 1 zero_lt_one
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hineq0
  intro u
  have h := hineq0 u
  have hqE : (q : ℝ≥0∞) = ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p * p.val) := by
    rw [ENNReal.coe_nnreal_eq]
    rfl
  simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, hqE, ENNReal.ofReal_one,
    ENNReal.one_rpow, mul_one] using h

end Wiener
