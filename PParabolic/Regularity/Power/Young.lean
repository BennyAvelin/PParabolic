/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Young
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Power-test Young absorption with the epsilon dependence kept explicit. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Power

/-- The scalar cutoff error is absorbed with a constant chosen before epsilon
and the state. No state bound enters this constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps v g c d : ℝ,
      0 < eps → 0 < v → 0 ≤ g → 0 ≤ c → 0 ≤ d →
      p.val * v ^ eps * g ^ (p.val - 1) * c ^ (p.val - 1) * d ≤
        (eps / 2) * v ^ (eps - 1) * g ^ p.val * c ^ p.val +
          C * eps ^ (1 - p.val) * v ^ (p.val - 1 + eps) * d ^ p.val := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_cutoff_young_constant p
  refine ⟨C, hC, ?_⟩
  intro eps v g c d heps hv hg hc hd
  have h := hY g v c (d / eps) 1 hg hv.le hc (div_nonneg hd heps.le) zero_le_one
  simp only [Real.one_rpow, mul_one] at h
  have hm := mul_le_mul_of_nonneg_left h
    (mul_nonneg heps.le (Real.rpow_nonneg hv.le (eps - 1)))
  have hvpow : v ^ (eps - 1) * v = v ^ eps := by
    calc
      _ = v ^ (eps - 1) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = v ^ (eps - 1 + 1) := (Real.rpow_add hv _ _).symm
      _ = _ := by congr 1; ring
  have hvexp : v ^ (eps - 1) * v ^ p.val = v ^ (p.val - 1 + eps) := by
    rw [← Real.rpow_add hv]
    congr 1
    ring
  have heexp : eps / eps ^ p.val = eps ^ (1 - p.val) := by
    rw [Real.rpow_sub heps, Real.rpow_one]
  have hleft : eps * v ^ (eps - 1) *
      (p.val * v * g ^ (p.val - 1) * c ^ (p.val - 1) * (d / eps)) =
      p.val * v ^ eps * g ^ (p.val - 1) * c ^ (p.val - 1) * d := by
    rw [← hvpow]
    field_simp
  have hright : eps * v ^ (eps - 1) *
      ((1 / 2 : ℝ) * g ^ p.val * c ^ p.val + C * v ^ p.val * (d / eps) ^ p.val) =
      (eps / 2) * v ^ (eps - 1) * g ^ p.val * c ^ p.val +
        C * eps ^ (1 - p.val) * v ^ (p.val - 1 + eps) * d ^ p.val := by
    rw [Real.div_rpow hd heps.le]
    calc
      _ = (eps / 2) * v ^ (eps - 1) * g ^ p.val * c ^ p.val +
          C * (eps / eps ^ p.val) * (v ^ (eps - 1) * v ^ p.val) * d ^ p.val := by
        ring
      _ = _ := by rw [hvexp, heexp]
  rw [hleft, hright] at hm
  exact hm

/-- The estimate for the physical Euclidean flux, including zero gradient and
zero cutoff. This is the cross term in the nonlinear energy test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_cutoff_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a d : PParabolic.HilbertVec n) (eps v c : ℝ),
      0 < eps → 0 < v → 0 ≤ c →
      |(p.val * c ^ (p.val - 1) * v ^ eps) * inner ℝ (PParabolic.Equation.pFlux p a) d| ≤
        (eps / 2) * v ^ (eps - 1) * ‖a‖ ^ p.val * c ^ p.val +
          C * eps ^ (1 - p.val) * v ^ (p.val - 1 + eps) * ‖d‖ ^ p.val := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_young_constant p
  refine ⟨C, hC, ?_⟩
  intro n a d eps v c heps hv hc
  have hcoeff : 0 ≤ p.val * c ^ (p.val - 1) * v ^ eps :=
    mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hc _)) (Real.rpow_nonneg hv.le _)
  have hi : |inner ℝ (PParabolic.Equation.pFlux p a) d| ≤ ‖a‖ ^ (p.val - 1) * ‖d‖ := by
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using abs_real_inner_le_norm (PParabolic.Equation.pFlux p a) d
  calc
    _ = (p.val * c ^ (p.val - 1) * v ^ eps) * |inner ℝ (PParabolic.Equation.pFlux p a) d| := by
      rw [abs_mul, abs_of_nonneg hcoeff]
    _ ≤ (p.val * c ^ (p.val - 1) * v ^ eps) * (‖a‖ ^ (p.val - 1) * ‖d‖) :=
      mul_le_mul_of_nonneg_left hi hcoeff
    _ = p.val * v ^ eps * ‖a‖ ^ (p.val - 1) * c ^ (p.val - 1) * ‖d‖ := by ring
    _ ≤ _ := hY eps v ‖a‖ c ‖d‖ heps hv (norm_nonneg _) hc (norm_nonneg _)

/-- Coercivity of the limiting nonlinear flux pairing. The two summands in the
test gradient have the stated power and cutoff coefficients; the principal
term retains epsilon/2 after absorption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_lower_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a d : PParabolic.HilbertVec n) (eps v c : ℝ),
      0 < eps → 0 < v → 0 ≤ c →
      (eps / 2) * v ^ (eps - 1) * ‖a‖ ^ p.val * c ^ p.val -
          C * eps ^ (1 - p.val) * v ^ (p.val - 1 + eps) * ‖d‖ ^ p.val ≤
        inner ℝ (PParabolic.Equation.pFlux p a)
          ((eps * v ^ (eps - 1) * c ^ p.val) • a +
            (p.val * c ^ (p.val - 1) * v ^ eps) • d) := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_cutoff_young_constant p
  refine ⟨C, hC, ?_⟩
  intro n a d eps v c heps hv hc
  have h := hY n a d eps v c heps hv hc
  have hneg := neg_abs_le ((p.val * c ^ (p.val - 1) * v ^ eps) *
    inner ℝ (PParabolic.Equation.pFlux p a) d)
  have hself : inner ℝ (PParabolic.Equation.pFlux p a) a = ‖a‖ ^ p.val := by
    rw [real_inner_comm, PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hself]
  linarith only [h, hneg]

end Wiener.LocalEnergy.Power
