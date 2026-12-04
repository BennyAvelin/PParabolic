/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Elliptic.PoissonTimeData
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped Topology ContDiff
namespace Wiener.Comparison

/-- Smooth boundary data on a bounded Lipschitz domain admit a weak Poisson
solution with the prescribed affine trace, together with uniqueness and bounds. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.poisson_minimizer_prelim {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      (∀ w : PParabolic.FunctionSpaces.W1pFunction D p.q,
        PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g w →
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl w →
        w.toFun =ᵐ[volume.restrict D] b.toFun) ∧
      ∃ m M R : ℝ, 0 < R ∧ closure D ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall 0 R ∧
        (∀ x ∈ frontier D, m ≤ g x ∧ g x ≤ M) ∧
        (∀ᵐ x ∂volume.restrict D,
          m ≤ b.toFun x ∧ b.toFun x ≤ M +
            ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
              (R^(p.val/(p.val-1))-PParabolic.spatialLength x^(p.val/(p.val-1)))) ∧
        MemLp b.toFun 2 (volume.restrict D) := by
  obtain ⟨⟨b, htrace, heq, _hmin, huniq⟩, _hcomparison⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_poisson_minimizer_and_comparison hn p D hD hDb hDl g hg
  obtain ⟨m, M, R, hR, hball, hgBounds, hbBounds, hmemLp⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_bounded_from_original_data hn p D hD hDb hDl g hg b htrace heq
  exact ⟨b, htrace, heq, huniq,
    ⟨m, M, R, hR, hball, hgBounds, hbBounds, hmemLp⟩⟩

end Wiener.Comparison
end
