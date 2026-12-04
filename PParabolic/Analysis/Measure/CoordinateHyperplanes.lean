/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Spatial and space-time coordinate hyperplanes have zero volume. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open Set MeasureTheory Filter
open scoped Topology ENNReal
private theorem volume_spatial_coordinate_hyperplane {n : ℕ} (j : Fin n) (c : ℝ) :
    (volume : Measure (PParabolic.Space n)) {x | x j = c} = 0 := by
  classical
  let s : Fin n → Set ℝ := fun i => if i = j then {c} else Set.univ
  have hs : {x : PParabolic.Space n | x j = c} = Set.univ.pi s := by
    ext x
    simp [s, Set.mem_pi]
  rw [hs, volume_pi_pi]
  change ∏ i : Fin n, volume (s i) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [s])

/-- A spatial coordinate hyperplane, extended through time, has zero
space-time volume. -/
theorem volume_spacetime_coordinate_hyperplane {n : ℕ} (j : Fin n) (c : ℝ) :
    (volume : Measure (PParabolic.Space n × ℝ)) {y | y.1 j = c} = 0 := by
  have hplane := volume_spatial_coordinate_hyperplane j c
  rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ]
  rw [show {y : PParabolic.Space n × ℝ | y.1 j = c} =
      {x : PParabolic.Space n | x j = c} ×ˢ (Set.univ : Set ℝ) by
    ext ⟨x, t⟩
    simp]
  rw [Measure.prod_prod, hplane]
  simp
end PParabolic.Analysis

end
