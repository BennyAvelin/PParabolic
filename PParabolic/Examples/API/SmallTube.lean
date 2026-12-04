/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.API.TubeDomains
public import PParabolic.Examples.Roots.SmallTubeRegularityDegenerate
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Regularity and geometric properties of tubes with a radius below the intrinsic scale. -/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- A bounded tube whose radius is below the intrinsic scale is regular at the origin. -/
theorem smallTube_regular_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (smallTubeDomain (n := n) ζ)) :
    let Θ : Set (Space n × ℝ) := smallTubeDomain (n := n) ζ
    ∀ z : frontier Θ, (z : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ z := by
  exact (Internal.Legacy.Examples.small_tube_regular_degenerate hn p hp hpn ζ
    hζpos hζc hζo hb).2.2

/-- A tube with a continuous positive radius is open. -/
theorem isOpen_smallTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (smallTubeDomain (n := n) ζ)) :
    let Θ : Set (Space n × ℝ) := smallTubeDomain (n := n) ζ
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.small_tube_regular_degenerate hn p hp hpn ζ
    hζpos hζc hζo hb).1

/-- The origin lies on the boundary of a tube whose radius is below the intrinsic scale. -/
theorem zero_mem_frontier_smallTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, 0 < ζ t) (hζc : ContinuousOn ζ (Set.Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (smallTubeDomain (n := n) ζ)) :
    let Θ : Set (Space n × ℝ) := smallTubeDomain (n := n) ζ
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.small_tube_regular_degenerate hn p hp hpn ζ
    hζpos hζc hζo hb).2.1

end PParabolic.Examples
