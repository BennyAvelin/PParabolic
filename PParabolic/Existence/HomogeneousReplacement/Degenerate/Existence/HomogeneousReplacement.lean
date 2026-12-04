/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Existence.ShiftedSolution
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullGradient
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullLift
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullComparison
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.OrderConsumer
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Construction
end Wiener.Replacement.Construction


/-! Ordinary construction of the homogeneous replacement.
 -/

public section
open MeasureTheory Wiener Wiener.Evolution Wiener.Replacement
noncomputable section
namespace Wiener.Replacement.Construction

theorem _root_.PParabolic.Existence.Internal.Replacement.Construction.homogeneous_replacement
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T) :
    let D := PParabolic.euclideanBall (n := n) (4 * R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4 * R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4 * R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
          ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
            ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
              PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) ∧
        (∀ w : PParabolic.FunctionSpaces.Evolution.HPath D b T,
          (w (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp w u ∧
            ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
              ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
                PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp w z d ∧
                PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) → w = v) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior v t x ≤ U (x, t)) := by
  have _hR := hR
  dsimp only
  intro u U f _ _ hU hUn hf hfn hu
  obtain ⟨z, d, huz, huPDE⟩ := hu
  obtain ⟨a, ha⟩ := PParabolic.FunctionSpaces.Internal.Replacement.exists_full_joint_gradient (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4 * R)) z huz.1
  obtain ⟨Z, w, e, hw, he, hJ, hderiv, hzero, hshift⟩ :=
    PParabolic.Existence.Internal.Replacement.Construction.exists_shifted_solution (hn := hn) (ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4 * R))
      (hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4 * R)) hp2 hbt
      (fun xt => a xt) (Lp.memLp a) f hf
  have hshift' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4 * R))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4 * R)),
      e t v + (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x) - PParabolic.Equation.pFlux p ((z t).val.snd x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (4 * R))) =
        -(∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (4 * R))) := by
    filter_upwards [hshift, ha] with t ht hat
    intro v
    have hflux : (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (a (x, t) + (w t).gradientLp x) - PParabolic.Equation.pFlux p (a (x, t)))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (4 * R))) =
        ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((z t).val.snd x + (w t).gradientLp x) - PParabolic.Equation.pFlux p ((z t).val.snd x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (4 * R)) := by
      apply integral_congr_ae
      filter_upwards [hat] with x hx
      rw [hx]
    have h := ht v
    rw [hflux] at h
    exact h
  have hv := PParabolic.Existence.Internal.Replacement.homogeneous_candidate_of_shifted_solution (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
    hbt huz huPDE hw he hJ hderiv hzero hshift'
  refine ⟨u + Z, hv, ?_, ?_⟩
  · intro v hv'
    exact PParabolic.Existence.Internal.Replacement.homogeneous_candidate_eq (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hbt u (u + Z) v hv hv'
  · exact PParabolic.Existence.Internal.Replacement.homogeneous_candidate_order_original hn p _ _ (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
      hbt u (u + Z) U f hU hUn hfn ⟨z, d, huz, huPDE⟩ hv

end Wiener.Replacement.Construction
