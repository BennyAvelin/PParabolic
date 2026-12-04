/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Elliptic.EllipticBoundaryCaps
import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import PParabolic.Obstacle.Resolutivity.Dirichlet.PoissonCapacityBound.Boundary
public section
noncomputable section

open Set MeasureTheory Wiener Wiener.Comparison

namespace Wiener.Resolutivity.Dirichlet

/-- Apply the nonnegative comparison theorem to the actual minimizer and
continuous boundary extension constructed for this datum. -/
private theorem db_use_poisson_nonnegative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hboundary : ∀ x ∈ frontier D, 0 ≤ g x) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧
      ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧
      (∀ x ∈ closure D, 0 ≤ v x) := by
  obtain ⟨b,v,htrace,heq,hva,hcont,hvboundary,_hdisplay,_hpacket⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_continuous_boundary hn p D hD hDb hDl g hg
  have hnonnegative := PParabolic.Dirichlet.Internal.Comparison.poisson_extension_nonnegative_on_closure
    p D hD hDb hDl g b heq v hva hcont hvboundary hboundary
  exact ⟨b,v,htrace,heq,hva,hcont,hvboundary,hnonnegative⟩

end Wiener.Resolutivity.Dirichlet
end
