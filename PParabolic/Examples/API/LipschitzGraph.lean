/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.Roots.LipschitzGraphRegularDegenerate
public import PParabolic.Examples.Roots.LipschitzGraphRegularSingular
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Boundary regularity at the origin of local space-time Lipschitz graphs. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- A local Lipschitz graph with time exponent strictly above `1 / p` has a regular origin
in the degenerate range. -/
theorem lipschitzGraph_regular_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n)
    (Θ : Set (Space n × ℝ)) (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ)
    (O : Space n ≃ₗ[ℝ] Space n) (hO : ∀ x, spatialLength (O x) = spatialLength x)
    (ρ T M γ : ℝ) (hρ : 0 < ρ) (hT : 0 < T) (hM : 0 ≤ M) (hγ : 1 / p.val < γ) (hγ1 : γ ≤ 1)
    (f : Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hfmod : ∀ x' y' : Space (n - 1), ∀ t τ : ℝ, spatialLength x' < ρ → spatialLength y' < ρ →
      |t| < T → |τ| < T → |f x' t - f y' τ| ≤ M * (spatialLength (x' - y') + |t - τ| ^ γ))
    (hgraph : ∀ (x : Space n) (t : ℝ), spatialLength x < ρ → |t| < T →
      ((O x, t) ∈ Θ ↔ f (fun i => x (Fin.castLE (Nat.sub_le n 1) i)) t < x ⟨n - 1, by omega⟩)) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩ := by
  exact Internal.Legacy.Examples.lipschitz_graph_regular_degenerate hn p hp hpn Θ hΘo hΘb
    hzero O hO ρ T M γ hρ hT hM hγ hγ1 f hf0 hfmod hgraph

/-- A local Lipschitz graph with time exponent at least `1 / p` has a regular origin
in the singular Wiener range. -/
theorem lipschitzGraph_regular_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (Space n × ℝ)) (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ)
    (O : Space n ≃ₗ[ℝ] Space n) (hO : ∀ x, spatialLength (O x) = spatialLength x)
    (ρ T M γ : ℝ) (hρ : 0 < ρ) (hT : 0 < T) (hM : 0 ≤ M) (hγ : 1 / p.val ≤ γ) (hγ1 : γ ≤ 1)
    (f : Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hfmod : ∀ x' y' : Space (n - 1), ∀ t τ : ℝ, spatialLength x' < ρ → spatialLength y' < ρ →
      |t| < T → |τ| < T → |f x' t - f y' τ| ≤ M * (spatialLength (x' - y') + |t - τ| ^ γ))
    (hgraph : ∀ (x : Space n) (t : ℝ), spatialLength x < ρ → |t| < T →
      ((O x, t) ∈ Θ ↔ f (fun i => x (Fin.castLE (Nat.sub_le n 1) i)) t < x ⟨n - 1, by omega⟩)) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩ := by
  exact Internal.Legacy.Examples.lipschitz_graph_regular_singular hn p hp Θ hΘo hΘb
    hzero O hO ρ T M γ hρ hT hM hγ hγ1 f hf0 hfmod hgraph

end PParabolic.Examples
