/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.Roots.SodaCanRegularity
public import PParabolic.Examples.SodaCan.Irregular
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Geometry and the boundary regularity classification of cusp domains. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- The cusp domain is open for positive shape parameters. -/
theorem isOpen_cuspDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.soda_can_regularity hn p hp hpn l θ hl hθ).1

/-- The cusp domain is bounded for positive shape parameters. -/
theorem isBounded_cuspDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.soda_can_regularity hn p hp hpn l θ hl hθ).2.1

/-- The origin lies on the boundary of the cusp domain. -/
theorem zero_mem_frontier_cuspDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.soda_can_regularity hn p hp hpn l θ hl hθ).2.2.1

/-- The origin of the cusp domain is regular exactly when its spatial exponent is at least `p`. -/
theorem cuspDomain_regular_iff {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.cuspDomain (n := n) l θ)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → (IsRegularBoundaryPoint p Θ ζ ↔ p.val ≤ l) := by
  exact (Internal.Legacy.Examples.soda_can_regularity hn p hp hpn l θ hl hθ).2.2.2

end PParabolic.Examples
