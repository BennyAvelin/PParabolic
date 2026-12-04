/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Examples.Flat.Domains
public import PParabolic.Examples.Roots.InitialBottomRegularity
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Regularity and geometric properties of the initial bottom cylinder. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- The initial bottom cylinder is regular at the origin. -/
theorem initialBottom_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ := by
  exact (Internal.Legacy.Examples.initial_bottom_regular hn p hp hpn).2.2.2

/-- The initial bottom cylinder is open. -/
theorem isOpen_initialBottomCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.initial_bottom_regular hn p hp hpn).1

/-- The initial bottom cylinder is bounded. -/
theorem isBounded_initialBottomCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.initial_bottom_regular hn p hp hpn).2.1

/-- The origin lies on the boundary of the initial bottom cylinder. -/
theorem zero_mem_frontier_initialBottomCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := initialBottomCylinder (n := n)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.initial_bottom_regular hn p hp hpn).2.2.1

end PParabolic.Examples
