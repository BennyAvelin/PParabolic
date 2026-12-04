/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Topology.Constructions.SumProd
public import PParabolic.Supersolutions.ConstantFutureExtension
import Mathlib.Tactic.NormNum

/-! Geometry of the full and past stationary cylinders. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.Boundary

/-- The full stationary cylinder over a spatial set, with time interval `(-1, 1)`. -/
def stationaryUnitCylinder {n : ℕ} (D : Set (PParabolic.Space n)) :
    Set (PParabolic.Space n × ℝ) := D ×ˢ Set.Ioo (-1 : ℝ) 1

/-- The past portion of the stationary unit cylinder over a spatial set. -/
def stationaryPastUnitCylinder {n : ℕ} (D : Set (PParabolic.Space n)) :
    Set (PParabolic.Space n × ℝ) := D ×ˢ Set.Ioo (-1 : ℝ) 0

/--
If `D` is open and bounded and
`0 ∈ frontier D`, the full and past stationary unit cylinders over `D` are
open, bounded and nonempty. The point `(0, 0)` lies in both frontiers, and the
past cylinder is the negative-time part of the full cylinder.
-/
theorem stationary_unit_cylinder_geometry {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D) :
    IsOpen (stationaryUnitCylinder D) ∧
      Bornology.IsBounded (stationaryUnitCylinder D) ∧
      (stationaryUnitCylinder D).Nonempty ∧
      ((0 : PParabolic.Space n), (0 : ℝ)) ∈ frontier (stationaryUnitCylinder D) ∧
      IsOpen (stationaryPastUnitCylinder D) ∧
      Bornology.IsBounded (stationaryPastUnitCylinder D) ∧
      (stationaryPastUnitCylinder D).Nonempty ∧
      ((0 : PParabolic.Space n), (0 : ℝ)) ∈ frontier (stationaryPastUnitCylinder D) ∧
      stationaryPastUnitCylinder D =
        PParabolic.Supersolutions.Internal.Comparison.negativeTimePart
          (stationaryUnitCylinder D) := by
  have hDne : D.Nonempty := by
    by_contra hne
    have hEmpty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hEmpty] at h0
  have hfullOpen : IsOpen (stationaryUnitCylinder D) := by
    dsimp [stationaryUnitCylinder]
    exact hD.prod isOpen_Ioo
  have hfullBounded : Bornology.IsBounded (stationaryUnitCylinder D) := by
    dsimp [stationaryUnitCylinder]
    exact hDb.prod (Metric.isBounded_Ioo (-1 : ℝ) 1)
  have hfullNonempty : (stationaryUnitCylinder D).Nonempty := by
    rcases hDne with ⟨x, hx⟩
    refine ⟨(x, 0), hx, ?_⟩
    norm_num [stationaryUnitCylinder]
  have hfullFrontier :
      ((0 : PParabolic.Space n), (0 : ℝ)) ∈ frontier (stationaryUnitCylinder D) := by
    rw [stationaryUnitCylinder, frontier_prod_eq]
    exact Or.inr ⟨h0, subset_closure (by norm_num :
      (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)⟩
  have hpastOpen : IsOpen (stationaryPastUnitCylinder D) := by
    dsimp [stationaryPastUnitCylinder]
    exact hD.prod isOpen_Ioo
  have hpastBounded : Bornology.IsBounded (stationaryPastUnitCylinder D) := by
    dsimp [stationaryPastUnitCylinder]
    exact hDb.prod (Metric.isBounded_Ioo (-1 : ℝ) 0)
  have hpastNonempty : (stationaryPastUnitCylinder D).Nonempty := by
    rcases hDne with ⟨x, hx⟩
    refine ⟨(x, (-1 / 2 : ℝ)), hx, ?_⟩
    norm_num [stationaryPastUnitCylinder]
  have hpastFrontier :
      ((0 : PParabolic.Space n), (0 : ℝ)) ∈ frontier (stationaryPastUnitCylinder D) := by
    rw [stationaryPastUnitCylinder, frontier_prod_eq]
    refine Or.inr ⟨h0, ?_⟩
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  have hpastEq : stationaryPastUnitCylinder D =
      PParabolic.Supersolutions.Internal.Comparison.negativeTimePart
        (stationaryUnitCylinder D) := by
    ext ⟨x, t⟩
    simp only [stationaryPastUnitCylinder, stationaryUnitCylinder,
      PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      Set.mem_prod, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hlow, ht⟩
      exact ⟨⟨hx, hlow, lt_trans ht zero_lt_one⟩, ht⟩
    · rintro ⟨⟨hx, hlow, _⟩, ht⟩
      exact ⟨hx, hlow, ht⟩
  exact ⟨hfullOpen, hfullBounded, hfullNonempty, hfullFrontier,
    hpastOpen, hpastBounded, hpastNonempty, hpastFrontier, hpastEq⟩

end PParabolic.Boundary
