/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Examples.API.TubeDomains
public import PParabolic.Examples.Roots.LogarithmicTubeRegularity
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Regularity and geometric properties of logarithmically shrinking tubes. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- The logarithmically shrinking tube is regular at the origin. -/
theorem logTube_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ := by
  exact (Internal.Legacy.Examples.log_tube_regular hn p hp hpn γ hγ).2.2.2

/-- The logarithmically shrinking tube is open. -/
theorem isOpen_logarithmicTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.log_tube_regular hn p hp hpn γ hγ).1

/-- The logarithmically shrinking tube is bounded. -/
theorem isBounded_logarithmicTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.log_tube_regular hn p hp hpn γ hγ).2.1

/-- The origin lies on the boundary of the logarithmically shrinking tube. -/
theorem zero_mem_frontier_logarithmicTubeDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (Space n × ℝ) :=
      logarithmicTubeDomain (n := n) p γ
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.log_tube_regular hn p hp hpn γ hγ).2.2.1

end PParabolic.Examples
