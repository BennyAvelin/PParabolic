/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.ContinuousDirichlet.PoissonBase
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Comparison
open scoped Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The variational solution for the given smooth datum, with an actual uniform bound. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.poisson_minimizer_for_datum {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M := by
  obtain ⟨b, ht, he, _, m, M, R, hR, _, _, hbounds, _⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_minimizer_prelim hn p D hD hDb hDl g hg
  let q : ℝ := p.val/(p.val-1)
  let c : ℝ := (1/(n:ℝ))^(1/(p.val-1))/q
  have hq : 0 < q := by dsimp [q]; exact div_pos (lt_trans zero_lt_one p.one_lt) (sub_pos.mpr p.one_lt)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) hq.le
  refine ⟨b, ht, he, max 0 (max (-m) (M+c*R^q)), le_max_left _ _, ?_⟩
  filter_upwards [hbounds] with x hx
  have hpow : 0 ≤ PParabolic.spatialLength x ^ q := Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _
  have hub : b.toFun x ≤ M+c*R^q := by
    have hh : c * PParabolic.spatialLength x ^ q ≥ 0 := mul_nonneg hc hpow
    dsimp [c, q] at hh ⊢
    nlinarith [hx.2]
  apply abs_le.mpr
  constructor
  · have hh : -m ≤ max 0 (max (-m) (M+c*R^q)) := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [hx.1]
  · exact hub.trans (le_trans (le_max_right _ _) (le_max_right _ _))
end Wiener.Resolutivity.Dirichlet
