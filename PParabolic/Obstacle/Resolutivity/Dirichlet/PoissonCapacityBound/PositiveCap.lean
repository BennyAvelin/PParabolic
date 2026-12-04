/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Positive capacity estimate for the comparison problem. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Elliptic.EllipticBoundaryCaps
import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
import PParabolic.Obstacle.Resolutivity.Dirichlet.PoissonCapacityBound.Boundary
import PParabolic.Obstacle.Resolutivity.Dirichlet.UsePoissonNonnegative
import PParabolic.Obstacle.Resolutivity.Dirichlet.UsePoissonPositive
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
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
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_positive_cap {n : ℕ} (hn : 2 ≤ n)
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
  obtain ⟨b,v,htrace,heq,hva,hcont,hvboundary,_hdisplay,_hpacket⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_continuous_boundary hn p D hD hDb hDl g hg
  have hnonnegative (hb : ∀ x ∈ frontier D, 0 ≤ g x) :
      ∀ x ∈ closure D, 0 ≤ v x :=
    PParabolic.Dirichlet.Internal.Comparison.poisson_extension_nonnegative_on_closure
      p D hD hDb hDl g b heq v hva hcont hvboundary hb
  have hpositive (hb : ∀ x ∈ frontier D, 0 ≤ g x) :
      ∀ x ∈ D, 0 < v x :=
    PParabolic.Dirichlet.Internal.Comparison.poisson_extension_strictly_positive
      hn p D hD hDb hDl g b heq v hva hcont hvboundary hb
  exact ⟨b,v,htrace,heq,hva,hcont,hvboundary,fun hb =>
    ⟨hnonnegative hb,hpositive hb⟩⟩

end Wiener.Resolutivity.Dirichlet
end
