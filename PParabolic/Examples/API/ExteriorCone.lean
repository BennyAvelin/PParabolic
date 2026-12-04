/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Examples.Flat.Domains
public import PParabolic.Examples.Roots.ExteriorConeRegularity
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Regularity and geometric properties of cylinders with an exterior spatial cone. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- An exterior circular cone makes the origin regular for the associated cylinder. -/
theorem exteriorCone_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ := by
  exact (Internal.Legacy.Examples.exterior_cone_regular hn p hp hpn D hDo hDb hD0
    e he α r₀ hα hα2 hr₀ hcone).2.2.2

/-- The cylinder associated with an exterior cone domain is open. -/
theorem isOpen_exteriorConeCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.exterior_cone_regular hn p hp hpn D hDo hDb hD0
    e he α r₀ hα hα2 hr₀ hcone).1

/-- The cylinder associated with an exterior cone domain is bounded. -/
theorem isBounded_exteriorConeCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.exterior_cone_regular hn p hp hpn D hDo hDb hD0
    e he α r₀ hα hα2 hr₀ hcone).2.1

/-- The origin lies on the boundary of the exterior cone cylinder. -/
theorem zero_mem_frontier_exteriorConeCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : Space n) ∈ frontier D)
    (e : Space n) (he : spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : Space n, spatialLength x < r₀ →
      Real.cos α * spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (Space n × ℝ) := exteriorConeCylinder D
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.exterior_cone_regular hn p hp hpn D hDo hDb hD0
    e he α r₀ hα hα2 hr₀ hcone).2.2.1

end PParabolic.Examples
