/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Comparison estimates for the Dirichlet problem. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Elliptic.EllipticBoundaryCaps
import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Obstacle.Resolutivity.Dirichlet.PoissonCapacityBound.PositiveCap
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set MeasureTheory Wiener Wiener.Comparison

namespace Wiener.Resolutivity.Dirichlet

/-- The continuous Poisson cap in the full exponent range, with positivity
for nonnegative boundary data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_poisson_cap {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧
      ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧
      ((∀ x ∈ frontier D, 0 ≤ g x) →
        (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x)) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_positive_cap hn p D hD hDb hDl g hg

end Wiener.Resolutivity.Dirichlet
end
