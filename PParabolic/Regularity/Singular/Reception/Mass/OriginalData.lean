/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Reception.Mass
import PParabolic.Regularity.Singular.Reception.Mass.Order

/-! Original bounded forced energy data produce the receiving representative internally. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open LocalEnergy.Singular.Lower

private theorem exists_earlier_mass_from_original_data :
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2),
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧ c1 ≤ 1 ∧
    ∀ (F M : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1),
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        0 ≤ f y ∧ f y ≤ F) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8 : ℝ) ∧
          y.2 ∈ Icc (-33/8 : ℝ) (-15/8 : ℝ)} → f y = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (by norm_num : (-5 : ℝ) < 1) 0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x ∧ u t x ≤ M) →
      ∃ U : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (u.interior t : PParabolic.Space n → ℝ)) ∧
      ∀ (eta : ℝ), 0 < eta → eta < 1/4 →
      (∃ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1,
        y.val.1 ∈ PParabolic.euclideanBall 2 ∧ y.val.2 = -eta ∧
        PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y < (c1 : EReal)) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-9/2 : ℝ) (-3/2 : ℝ) →
        (∫ x in PParabolic.euclideanBall 2, u t x) ≤ m0 := by
  intro n hn p hpLow hpHigh
  obtain ⟨m0,c1,hm0,hc1,hc1one,hmain⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_earlier_mass_constants n hn p hpLow hpHigh
  refine ⟨m0,c1,hm0,hc1,hc1one,?_⟩
  intro F M f u hf hfb hfs hu hub
  obtain ⟨U,hU,hs⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_representative_of_evolution_solution hu
  exact ⟨U,hU,hs,hmain F M f u U hf hfb hfs hu hub hU hs⟩

end Wiener.Reception.Singular
