/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerEstimates
public import PParabolic.Equation.Operator.Euler.FluxPairing
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Scalar absorption for the literal real-power cutoff error, in the full p>1 range. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.LocalEnergy.Caccioppoli

/-- The constant is chosen using p alone, before all nonnegative factors. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_cutoff_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g v c d θ : ℝ,
      0 ≤ g → 0 ≤ v → 0 ≤ c → 0 ≤ d → 0 ≤ θ →
      p.val * v * g ^ (p.val - 1) * c ^ (p.val - 1) * d * θ ^ p.val ≤
        (1 / 2 : ℝ) * g ^ p.val * c ^ p.val * θ ^ p.val +
          C * v ^ p.val * d ^ p.val * θ ^ p.val := by
  have hc : p.val.HolderConjugate p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  let q : PParabolic.Exponent := ⟨p.conjugate, hc.symm.lt⟩
  have hq : q.conjugate = p.val := hc.symm.conjugate_eq.symm
  have hexp : (p.val - 1) * q.val = p.val := hc.sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.exists_scaled_young_constant q p.val p.pos.le
  refine ⟨C, hC, ?_⟩
  intro g v c d θ hg hv hc₀ hd hθ
  have h := hY (v * d) ((g * c) ^ (p.val - 1))
    (mul_nonneg hv hd) (Real.rpow_nonneg (mul_nonneg hg hc₀) _)
  rw [hq, ← Real.rpow_mul (mul_nonneg hg hc₀), hexp,
    Real.mul_rpow hg hc₀, Real.mul_rpow hv hd,
    Real.mul_rpow hg hc₀] at h
  have ht := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hθ p.val)
  calc
    _ = ((v * d) * p.val * (g ^ (p.val - 1) * c ^ (p.val - 1))) *
        θ ^ p.val := by ring
    _ ≤ ((1 / 2 : ℝ) * (g ^ p.val * c ^ p.val) +
        C * (v ^ p.val * d ^ p.val)) * θ ^ p.val := ht
    _ = _ := by ring

/-- The actual Euclidean flux error obeys the same bound, including g=0 and
cutoff=0. Neither the dimension nor any norm bound enters the constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_flux_cutoff_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a d : PParabolic.HilbertVec n) (v c θ : ℝ),
      0 ≤ c → 0 ≤ θ →
      |θ ^ p.val * (p.val * c ^ (p.val - 1) * v) * inner ℝ (PParabolic.Equation.pFlux p a) d| ≤
        (1 / 2 : ℝ) * ‖a‖ ^ p.val * c ^ p.val * θ ^ p.val +
          C * |v| ^ p.val * ‖d‖ ^ p.val * θ ^ p.val := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_cutoff_young_constant p
  refine ⟨C, hC, ?_⟩
  intro n a d v c θ hc hθ
  have hi : |inner ℝ (PParabolic.Equation.pFlux p a) d| ≤ ‖a‖ ^ (p.val - 1) * ‖d‖ := by
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using abs_real_inner_le_norm (PParabolic.Equation.pFlux p a) d
  have hcoeff : 0 ≤ θ ^ p.val * (p.val * c ^ (p.val - 1)) :=
    mul_nonneg (Real.rpow_nonneg hθ _) (mul_nonneg p.pos.le (Real.rpow_nonneg hc _))
  calc
    _ = (θ ^ p.val * (p.val * c ^ (p.val - 1))) * |v| *
        |inner ℝ (PParabolic.Equation.pFlux p a) d| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hθ _), abs_of_pos p.pos,
        abs_of_nonneg (Real.rpow_nonneg hc _)]
      ring
    _ ≤ (θ ^ p.val * (p.val * c ^ (p.val - 1))) * |v| *
        (‖a‖ ^ (p.val - 1) * ‖d‖) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg hcoeff (abs_nonneg v))
    _ = p.val * |v| * ‖a‖ ^ (p.val - 1) * c ^ (p.val - 1) * ‖d‖ *
        θ ^ p.val := by ring
    _ ≤ _ := hY ‖a‖ |v| c ‖d‖ θ (norm_nonneg _) (abs_nonneg _) hc (norm_nonneg _) hθ

end Wiener.LocalEnergy.Caccioppoli
