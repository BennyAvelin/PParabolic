/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Monotone.BrouwerUse
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open Metric Set
open scoped Topology

namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_uniformly_bounded_stationary_galerkin_zeros
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (B : V → StrongDual ℝ V) (f : StrongDual ℝ V)
    (hB : Continuous B)
    (hCoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ v : V, R ≤ ‖v‖ → M ≤ (B v) v / ‖v‖) :
    ∃ x : ℕ → V, ∃ E : ℕ → Submodule ℝ V,
      DenseRange x ∧ Monotone E ∧
      (∀ j, E j = Submodule.span ℝ (Set.range fun k : Fin j => x k)) ∧
      (∀ j, FiniteDimensional ℝ (E j)) ∧
      Dense ((⨆ j, E j : Submodule ℝ V) : Set V) ∧
      ∃ R : ℝ, 0 < R ∧
        (∀ v : V, R ≤ ‖v‖ → 0 ≤ (B v - f) v) ∧
        ∃ S : ℝ, 0 < S ∧
        (∀ v : V, S ≤ ‖v‖ → 0 < (B v - f) v) ∧
        (∀ j, ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))) ≃L[ℝ] E j,
          ∃ r : ℝ, 0 < r ∧
            (∀ ξ, ξ ∈ sphere 0 r → R ≤ ‖(L ξ : V)‖) ∧
            ∃ Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))) →
                EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))),
          (∀ ξ η, inner ℝ (Φ ξ) η =
            (B ((L ξ : E j) : V) - f) ((L η : E j) : V)) ∧
              ContinuousOn Φ (closedBall 0 r) ∧
              (∀ ξ ∈ sphere 0 r, 0 ≤ inner ℝ (Φ ξ) ξ) ∧
              ∃ ξ ∈ closedBall 0 r, Φ ξ = 0 ∧
                (∀ v : E j, (B ((L ξ : E j) : V) - f) v = 0) ∧
                (Module.finrank ℝ (E j) = 0 → ξ = 0) ∧
                ‖((L ξ : E j) : V)‖ ≤ S) := by
  classical
  obtain ⟨x, E, _R₀, hx, hmono, hspan, hfinite, hdense, _hR₀pos,
    _hpair₀, _hcoords₀⟩ := PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_dense_spans B f hCoercive
  have hgal := PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_galerkin_zeros B f hB hCoercive x E
    hx hmono hspan hfinite hdense
  rcases hgal with ⟨hx', hmono', hspan', hfinite', hdense', R, hR,
    hpair, hsolutions⟩
  obtain ⟨S, hS, hSquot⟩ := hCoercive (‖f‖ + 1)
  have hstrict : ∀ v : V, S ≤ ‖v‖ → 0 < (B v - f) v := by
    intro v hv
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hS hv
    have hquot := hSquot v hv
    have hmul : (‖f‖ + 1) * ‖v‖ ≤ (B v) v :=
      (le_div_iff₀ hvpos).mp hquot
    have hfupper : f v ≤ ‖f‖ * ‖v‖ :=
      (le_abs_self (f v)).trans ((f : V →L[ℝ] ℝ).le_opNorm v)
    have hresidual : ‖v‖ ≤ (B v - f) v := by
      change ‖v‖ ≤ (B v) v - f v
      linarith only [hmul, hfupper]
    exact lt_of_lt_of_le hvpos hresidual
  refine ⟨x, E, hx', hmono', hspan', hfinite', hdense', R, hR, hpair,
    S, hS, hstrict, ?_⟩
  intro j
  obtain ⟨L, r, hr, hlarge, Φ, hformula, hcontinuous, hangle,
      ξ, hξball, hΦzero, hgalerkin, hdimzero⟩ := hsolutions j
  let u : V := ((L ξ : E j) : V)
  have hgalerkin_u : (B u - f) u = 0 := by
    dsimp [u]
    exact hgalerkin (L ξ)
  have hnorm : ‖u‖ ≤ S := by
    by_contra hnot
    have hlarge_u : S ≤ ‖u‖ := le_of_lt (lt_of_not_ge hnot)
    have hpositive := hstrict u hlarge_u
    rw [hgalerkin_u] at hpositive
    exact (lt_irrefl 0 hpositive)
  exact ⟨L, r, hr, hlarge, Φ, hformula, hcontinuous, hangle,
    ξ, hξball, hΦzero, hgalerkin, hdimzero, hnorm⟩

end Wiener.Resolutivity.Obstacle

end
