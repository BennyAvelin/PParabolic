/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.Lipschitz.Geometry
import PParabolic.Examples.Lipschitz.LipschitzApplications
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- The paper's Lipschitz-graph example (`eq:g-lipschitz-graph`,
`eq:g-lipschitz-modulus`, Proposition `prop:g-lipschitz-series`(i) and its
regularity statement), with `cor:intrinsic-wiener-intro`.
A local `Lip(1,γ)` graph with `γ > 1/p` (in particular `Lip(1,1/2)`) gives a regular origin.
-/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.lipschitz_graph_regular_degenerate {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (ρ T M γ : ℝ) (hρ : 0 < ρ) (hT : 0 < T) (hM : 0 ≤ M) (hγ : 1 / p.val < γ) (hγ1 : γ ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hfmod : ∀ x' y' : PParabolic.Space (n - 1), ∀ t τ : ℝ, PParabolic.spatialLength x' < ρ → PParabolic.spatialLength y' < ρ →
      |t| < T → |τ| < T → |f x' t - f y' τ| ≤ M * (PParabolic.spatialLength (x' - y') + |t - τ| ^ γ))
    (hgraph : ∀ (x : PParabolic.Space n) (t : ℝ), PParabolic.spatialLength x < ρ → |t| < T →
      ((O x, t) ∈ Θ ↔ f (fun i => x (Fin.castLE (Nat.sub_le n 1) i)) t < x ⟨n - 1, by omega⟩)) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
  have hmod' : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ T M γ f := hfmod
  have hgraph' : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O ρ T f := hgraph
  exact PParabolic.Examples.Internal.Examples.lipschitz_graph_regular_degenerate_via_intrinsic hn p hp hpn Θ hΘo hΘb hzero
    O hO ρ T M γ hρ hT hM hγ hγ1 f hf0 hmod' hgraph' 

end Wiener.Examples
