/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.Regularity.Singular.Mass.Persistence
public import PParabolic.Regularity.Singular.Mass.Extinction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/- Mass persistence and extinction for singular solutions under the stated
initial-data assumptions. -/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution

/-- Singular solutions satisfy mass persistence and extinction bounds with common scale constants. -/
theorem _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.exists_mass_extinction_constants
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpHigh : p.val < 2) :
    let hp : PParabolic.IsEnergyExponent n p := by
      have hnum : 0 < 2 * (n : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      exact (div_lt_div_of_pos_left hnum (by positivity) (by linarith)).trans hpLow
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (R : ℝ), 0 < R → ∃ χ : PParabolic.Space n → ℝ,
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.euclideanBall (4 * R) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (7 * R / 2), χ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C / R) ∧
        ∀ (T : ℝ) (hT : 0 < T) (a : ℝ)
          (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R)))
          (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6 * R)) 0 T),
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
            0 ≤ u0 x ∧ u0 x ≤ a) →
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
            x ∉ PParabolic.euclideanBall R → u0 x = 0) →
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
            (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) hp hT u0 (fun _ _ _ => 0) u →
          0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
          let m := ∫ x in PParabolic.euclideanBall R, u0 x
          let scale := R ^ (p.val - (n : ℝ) * (2 - p.val)) * m ^ (2 - p.val)
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ c * scale →
            m / 2 ≤ ∫ x in PParabolic.euclideanBall (6 * R), u t x * χ x) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, C * scale ≤ t.val → u t = 0)
 := by
  dsimp only
  have hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    have hnum : 0 < 2*(n:ℝ) := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      positivity
    exact (div_lt_div_of_pos_left hnum (by positivity) (by linarith)).trans hpLow
  obtain ⟨c,K,hc,hK,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_persistence_constants n hn p hpLow hpHigh
  obtain ⟨D,_hD,hext⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_extinction_time_constant n hn p hpLow hpHigh
  refine ⟨c,max K D,hc,hK.trans_le (le_max_left _ _),?_⟩
  intro R hR
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1,hgrad,hpers⟩ := hpersist R hR
  refine ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1,?_,?_⟩
  · intro x
    exact (hgrad x).trans (div_le_div_of_nonneg_right (le_max_left _ _) hR.le)
  · intro T hT a u0 u hb hs hu hm
    constructor
    · exact hpers hp T hT a u0 u hb hs hu hm
    · intro t ht
      apply hext R hR hp T hT a u0 u hb hs hu hm t
      exact (mul_le_mul_of_nonneg_right (le_max_right K D)
        (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hm.le _))).trans ht

end Wiener.LocalEnergy.Singular
