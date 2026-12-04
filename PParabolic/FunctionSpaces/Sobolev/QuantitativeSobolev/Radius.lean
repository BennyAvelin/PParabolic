/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
namespace Wiener
end Wiener


/-! # Physical radius scaling in parabolic Sobolev interpolation -/

public section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Wiener

private theorem parabolic_radius_coefficient
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (r q : ℝ≥0)
    (hr : 1 ≤ r) (hrp : (r : ℝ) ≤ p.val)
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R →
      (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ (1 / (r : ℝ) - 1 / p.val)) ^ p.val ≤
      (C : ℝ≥0∞) * ENNReal.ofReal R ^ (p.val - (n : ℝ) * (1 - p.val / (q : ℝ))) := by
  let a : ℝ := 1 / (r : ℝ) - 1 / p.val
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)) hrp)
  have hna : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
  let A : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) * n *
    (2 : ℝ≥0) ^ ((n : ℝ) * a)
  let C : ℝ≥0 := A ^ p.val + 1
  refine ⟨C, by dsimp [C]; positivity, fun x0 R hR => ?_⟩
  have hA : (A : ℝ≥0∞) =
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
        ENNReal.ofReal 2 ^ ((n : ℝ) * a) := by
    simp only [A, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_rpow_of_nonneg _ hna]
    norm_num
  have hB :
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n) *
        volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ^ a ≤
      (A : ℝ≥0∞) * ENNReal.ofReal R ^ ((n : ℝ) * a) := by
    rw [hA]
    simpa only [mul_assoc] using mul_le_mul'
      (le_refl ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) (r : ℝ) : ℝ≥0∞) * n))
      (PParabolic.FunctionSpaces.Internal.volume_quantitativePhysicalBall_rpow_le x0 hR a ha)
  have hC : (A : ℝ≥0∞) ^ p.val ≤ (C : ℝ≥0∞) := by
    rw [← ENNReal.coe_rpow_of_nonneg _ p.pos.le]
    exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)
  have hexp : ((n : ℝ) * a) * p.val = p.val - (n : ℝ) * (1 - p.val / (q : ℝ)) := by
    have he := PParabolic.FunctionSpaces.Internal.sobolev_radius_exponent hn p r q hq
    change _ = _
    calc
      ((n : ℝ) * a) * p.val = (1 + (n : ℝ) / (q : ℝ) - (n : ℝ) / p.val) * p.val := by rw [he]
      _ = _ := by field_simp [p.pos.ne']; ring
  calc
    _ ≤ ((A : ℝ≥0∞) * ENNReal.ofReal R ^ ((n : ℝ) * a)) ^ p.val :=
      ENNReal.rpow_le_rpow hB p.pos.le
    _ = (A : ℝ≥0∞) ^ p.val * ENNReal.ofReal R ^ (p.val - (n : ℝ) * (1 - p.val / (q : ℝ))) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ← ENNReal.rpow_mul, hexp]
    _ ≤ _ := mul_le_mul' hC le_rfl

/-- Full radius form of the parabolic inequality. The exponent is zero in the
critical case and retains the physical scaling in every noncritical case. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_physical_ball_parabolic_sobolev_constant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (r q : ℝ≥0)
    (hr : 1 ≤ r) (hrp : (r : ℝ) ≤ p.val) (hrn : (r : ℝ) < (n : ℝ))
    (hq : (q : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹) (hqp : p.val < (q : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (R : ℝ), 0 < R →
    ∀ (d : ℝ), 0 < d → ∀ (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n),
    (∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) p.q,
      f t =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x))) →
    essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ν ≠ ⊤ →
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val + d * (1 - p.val / (q : ℝ)))
      ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ∂ν) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal R ^ (p.val - (n : ℝ) * (1 - p.val / (q : ℝ))) *
      (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d
        ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) ν) ^ (1 - p.val / (q : ℝ)) *
      (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ∂ν) := by
  obtain ⟨C, hC, hcoef⟩ := Wiener.parabolic_radius_coefficient hn p r q hr hrp hq
  refine ⟨C, hC, ?_⟩
  intro x0 R hR d hd ν f g hslices hM
  exact (PParabolic.FunctionSpaces.Internal.parabolic_sobolev (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 R) p r q hr hrp hrn hq hqp
    d hd ν f g hslices hM).trans (mul_le_mul' (mul_le_mul' (hcoef x0 R hR) le_rfl) le_rfl)

end Wiener
