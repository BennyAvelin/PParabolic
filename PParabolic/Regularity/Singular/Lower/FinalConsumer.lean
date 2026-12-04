/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Normalized
public import PParabolic.Regularity.Singular.Normalized.OriginalData

/- Lower estimates for singular solutions with the original input data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

private theorem energy_lower_original_consumer :
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (_hpHigh : p.val < 2),
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R T M : ℝ) (_hR : 0 < R) (hT : 0 < T)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6 * R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6 * R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6 * R)),
        0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6 * R)),
        x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
        (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        t.val ≤ cStar * R ^ (p.val - (n : ℝ) * (2 - p.val)) *
          (∫ x in PParabolic.euclideanBall R, u0 x) ^ (2 - p.val) →
        ((c * (t.val / R ^ p.val) ^ (1 / (2 - p.val)) : ℝ) : EReal) ≤
          essInf (fun x => (u t x : EReal)) (volume.restrict (PParabolic.euclideanBall R)) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants

private theorem normalized_positivity_original_consumer :
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (_hpHigh : p.val < 2),
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧
    ∀ (T M : ℝ) (hT6 : 6 < T)
      (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
      (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T)
      (Z : PParabolic.Space n × ℝ → ℝ),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64),
        x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (lt_trans (by norm_num : (0 : ℝ) < 6) hT6) z0 (fun _ _ _ => 0) z →
      AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior z t : PParabolic.Space n → ℝ)) →
      m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
      ∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T,
        y.val.1 ∈ PParabolic.euclideanBall 2 → y.val.2 ∈ Icc (5/4 : ℝ) 5 →
        ((2 * c1 : ℝ) : EReal) ≤
          PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y := by
  exact PParabolic.positivity_of_mass_singular

private theorem normalized_positivity_without_raw_input_consumer
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧
    ∀ (T M : ℝ) (hT6 : 6 < T) (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
      (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (lt_trans (by norm_num : (0:ℝ)<6) hT6) z0 (fun _ _ _ => 0) z →
      m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
      ∃ Z : PParabolic.Space n × ℝ → ℝ,
        AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
            (z.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T,
          (0 : EReal) ≤ PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y ∧
          PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y ≤ (M : EReal)) ∧
        (∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T,
          y.val.1 ∈ PParabolic.euclideanBall 2 → y.val.2 ∈ Icc (5/4:ℝ) 5 →
          ((2*c1:ℝ) : EReal) ≤ PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_normalized_positivity_from_original_data n hn p hpLow hpHigh

end Wiener.LocalEnergy.Singular.Lower
