/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.OrderClosed

/-! Almost everywhere order extends pointwise for continuous functions on opens. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open MeasureTheory Set Filter
open scoped ENNReal Topology
open PParabolic.FunctionSpaces
/-- Continuous functions ordered almost everywhere on an open spatial set are
ordered at every point of that set. -/
theorem leOn_of_continuousOn_of_ae_le
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {f g : PParabolic.Space n → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (h : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f x ≤ g x) :
    ∀ x ∈ D, f x ≤ g x := by
  have hmax : (fun x => max (f x) (g x)) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] g := by
    filter_upwards [h] with x hx
    exact max_eq_right hx
  have hpair : ContinuousOn (fun x => (f x, g x)) D := hf.prodMk hg
  have hmaxcont : ContinuousOn (fun x => max (f x) (g x)) D := by
    have hmaxPair : ContinuousOn (fun p : ℝ × ℝ => max p.1 p.2) Set.univ :=
      continuous_max.continuousOn
    refine hmaxPair.comp hpair ?_
    intro x hx
    exact Set.mem_univ _
  have hEq := Measure.eqOn_open_of_ae_eq hmax hD hmaxcont hg
  intro x hx
  exact (max_eq_right_iff).mp (hEq hx)

/-- A second formulation of pointwise order from almost everywhere order for
continuous functions on an open spatial set. -/
theorem continuousOn_le_of_ae_le_space {n : ℕ}
    {D : Set (Space n)} (hD : IsOpen D)
    (f g : Space n → ℝ) (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hfg : f ≤ᵐ[spatialMeasure D] g) : ∀ x ∈ D, f x ≤ g x := by
  let q : Space n → ℝ := fun x => max (f x - g x) 0
  have hqae : q =ᵐ[volume.restrict D] fun _ => 0 := by
    filter_upwards [hfg] with x hfg
    dsimp [q]
    exact max_eq_right (sub_nonpos.mpr hfg)
  have hqcont : ContinuousOn q D := by
    change ContinuousOn (fun x => max (f x - g x) 0) D
    exact (continuous_id.max continuous_const).continuousOn.comp
      (hf.sub hg) (fun _ _ => Set.mem_univ _)
  have hqzero := Measure.eqOn_open_of_ae_eq hqae hD hqcont continuousOn_const
  intro x hx
  have hqz : max (f x - g x) 0 = 0 := hqzero hx
  have hle := le_max_left (f x - g x) 0
  rw [hqz] at hle
  linarith
end PParabolic.Analysis

end
