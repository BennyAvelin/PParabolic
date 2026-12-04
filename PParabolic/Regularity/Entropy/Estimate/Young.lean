/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerEstimates
public import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Height-independent absorption of the actual entropy flux error. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- The constant precedes all entropy-curvature, state, gradient and weight
values. The strictly positive weight case is separated from cutoff zeros. -/
private theorem exists_weighted_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b g d w : ℝ),
      0 < a → 0 ≤ b → 0 ≤ g → 0 ≤ d → 0 < w →
      b * g ^ (p.val - 1) * d ≤
        (1 / 2 : ℝ) * a * g ^ p.val * w +
          C * (b ^ p.val / a ^ (p.val - 1)) * d ^ p.val / w ^ (p.val - 1) := by
  have hc := Real.HolderConjugate.conjExponent p.one_lt
  let q : PParabolic.Exponent := ⟨p.conjugate, hc.symm.lt⟩
  have hq : q.conjugate = p.val := hc.symm.conjugate_eq.symm
  have hqe : (p.val - 1) * q.val = p.val := hc.sub_one_mul_conj
  have hqe' : (1 / q.val) * p.val = p.val - 1 := by
    calc
      (1 / q.val) * p.val = p.val / q.val := by ring
      _ = p.val - 1 := (div_eq_iff q.pos.ne').mpr hqe.symm
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.exists_scaled_young_constant q 1 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro a b g d w ha hb hg hd hw
  have haw : 0 < a * w := mul_pos ha hw
  have hr : 0 < (a * w) ^ (1 / q.val) := Real.rpow_pos_of_pos haw _
  have h := hY (b * d / (a * w) ^ (1 / q.val))
    (g ^ (p.val - 1) * (a * w) ^ (1 / q.val))
    (div_nonneg (mul_nonneg hb hd) hr.le)
    (mul_nonneg (Real.rpow_nonneg hg _) hr.le)
  have hleft : b * d / (a * w) ^ (1 / q.val) * 1 *
      (g ^ (p.val - 1) * (a * w) ^ (1 / q.val)) = b * g ^ (p.val - 1) * d := by
    field_simp
  have hmain : (g ^ (p.val - 1) * (a * w) ^ (1 / q.val)) ^ q.val =
      a * g ^ p.val * w := by
    rw [Real.mul_rpow (Real.rpow_nonneg hg _) hr.le,
      ← Real.rpow_mul hg, hqe, ← Real.rpow_mul haw.le,
      one_div_mul_cancel q.pos.ne', Real.rpow_one]
    ring
  have herr : (b * d / (a * w) ^ (1 / q.val)) ^ p.val =
      (b ^ p.val / a ^ (p.val - 1)) * d ^ p.val / w ^ (p.val - 1) := by
    rw [Real.div_rpow (mul_nonneg hb hd) hr.le, Real.mul_rpow hb hd,
      ← Real.rpow_mul haw.le, hqe', Real.mul_rpow ha.le hw.le]
    ring
  rw [hleft, hmain, hq, herr] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- The vector error uses the actual Euclidean p-flux, with no gradient bound
and no solution-height constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_flux_entropy_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (v d : PParabolic.HilbertVec n) (a b w : ℝ),
      0 < a → 0 < w →
      |b * inner ℝ (PParabolic.Equation.pFlux p v) d| ≤
        (1 / 2 : ℝ) * a * ‖v‖ ^ p.val * w +
          C * (|b| ^ p.val / a ^ (p.val - 1)) * ‖d‖ ^ p.val / w ^ (p.val - 1) := by
  obtain ⟨C, hC, hY⟩ := Wiener.LocalEnergy.Entropy.Estimate.exists_weighted_young_constant p
  refine ⟨C, hC, ?_⟩
  intro n v d a b w ha hw
  have hinner : |inner ℝ (PParabolic.Equation.pFlux p v) d| ≤ ‖v‖ ^ (p.val - 1) * ‖d‖ := by
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using abs_real_inner_le_norm (PParabolic.Equation.pFlux p v) d
  calc
    |b * inner ℝ (PParabolic.Equation.pFlux p v) d| = |b| * |inner ℝ (PParabolic.Equation.pFlux p v) d| := abs_mul _ _
    _ ≤ |b| * (‖v‖ ^ (p.val - 1) * ‖d‖) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = |b| * ‖v‖ ^ (p.val - 1) * ‖d‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := hY a |b| ‖v‖ ‖d‖ w ha (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) hw

end Wiener.LocalEnergy.Entropy.Estimate
