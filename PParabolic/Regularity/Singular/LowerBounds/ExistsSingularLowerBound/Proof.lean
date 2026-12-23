/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Regularity.Singular.Lower.Extension
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.EvolutionRepresentative
public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Regularity.Singular.LowerBounds.ExistsSingularLowerBound.PointwiseLowerBound

/-! Proof module for `PParabolic.exists_singular_lower_bound`. -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Internal.TierA

/-- In dimension at least two and the singular Wiener range, the homogeneous Cauchy–Dirichlet
solution for nonnegative bounded initial data supported in the inner ball with positive mass has
the pointwise short-time lower bound for its continuous representative, with the constants of
the energy estimate. -/
theorem exists_singular_lower_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R T M : ℝ) (_hR : 0 < R) (hT : 0 < T)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.IsCauchyDirichletSolution hn p
        (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (PParabolic.euclideanBall (6*R) ×ˢ Ioc 0 T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
            (u t : PParabolic.Space n → ℝ)) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
          t.val ≤ cStar * R^(p.val-(n:ℝ)*(2-p.val)) *
            (∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val) →
          ∀ x ∈ PParabolic.euclideanBall R,
            c*(t.val/R^p.val)^(1/(2-p.val)) ≤ U (x,t.val) := by
  exact PParabolic.Internal.TierA.ExistsSingularLowerBound.pointwise_singular_lower_bound_of_slice_bound
    (n := n) hn p hpLow hpHigh

end PParabolic.Internal.TierA
