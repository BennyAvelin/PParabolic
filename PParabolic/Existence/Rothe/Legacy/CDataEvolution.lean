/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Data
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle
namespace Wiener.Resolutivity.Obstacle.CData
end Wiener.Resolutivity.Obstacle.CData


/-!
# The obstacle data as evolution data

`CData.toEvolutionData` presents the shifted regularized obstacle problem as `EvolutionData`:
the field is `CData.F`, the penalty coefficient is the positive part of the obstacle residual, and
the growth and coercivity constants come from `shiftedFlux_pointwise_bounds` and a bound for the
smooth background on the closed cylinder. The coercion makes the domain, cylinder, carriers and
field of `↑d` definitionally those of `d`.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Resolutivity.Obstacle

open Wiener.Existence.Rothe

def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c (p : PParabolic.Exponent) : ℝ :=
  Classical.choose (PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p)
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_C (p : PParabolic.Exponent) : ℝ :=
  Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ G B : ℝ, 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p ∧ 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_C p ∧ 0 ≤ G ∧ 0 ≤ B ∧
      (∀ y : d.Q, ∀ z, ‖d.F y z‖ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_C p * (G + ‖z‖) ^ (p.val - 1)) ∧
      (∀ y : d.Q, ∀ z, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p * ‖z‖ ^ p.val -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_C p * B ≤ inner ℝ (d.F y z) z) := by
  have hs : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hr := d.delta_range
    rw [if_pos hp] at hr
    exact hr.1
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    simpa [not_le_of_gt hp] using d.delta_range
  let c := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p
  let C := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_C p
  have hb := Classical.choose_spec (Classical.choose_spec (PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p))
  have hc : 0 < c := hb.1
  have hC : 0 < C := hb.2.1
  have h := hb.2.2 (n := n)
  have ha : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  obtain ⟨M, hM, hb⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) ha.norm
  refine ⟨M + (d.delta : ℝ), M ^ p.val + (d.delta : ℝ) ^ p.val,
    hc, hC, by positivity, by positivity, ?_, ?_⟩
  · intro y z
    have hbound : ‖d.a y‖ ≤ M := by
      simpa [PParabolic.ShiftedObstacleData.a] using hb y.val (subset_closure y.property)
    have hpt := (h d.dimension_pos d.delta hs hd (d.a y) z z).2.2.1
    change ‖d.F y z‖ ≤ _ at hpt
    apply hpt.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (by positivity) _ (sub_pos.mpr p.one_lt).le
    linarith
  · intro y z
    have hbound : ‖d.a y‖ ≤ M := by
      simpa [PParabolic.ShiftedObstacleData.a] using hb y.val (subset_closure y.property)
    have hpt := (h d.dimension_pos d.delta hs hd (d.a y) z z).2.1
    change c * ‖z‖ ^ p.val - C * (‖d.a y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤
      inner ℝ (d.F y z) z at hpt
    change c * ‖z‖ ^ p.val - C * (M ^ p.val + (d.delta : ℝ) ^ p.val) ≤ _
    have hpw := Real.rpow_le_rpow (norm_nonneg (d.a y)) hbound p.pos.le
    nlinarith

noncomputable def _root_.PParabolic.ShiftedObstacleData.toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.RotheData n p := by
  let h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_bounds d
  let c := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p
  let C := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_C p
  let G := Classical.choose h
  let B := Classical.choose (Classical.choose_spec h)
  have hb := Classical.choose_spec (Classical.choose_spec h)
  have hs : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hr := d.delta_range
    rw [if_pos hp] at hr
    exact hr.1
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    simpa [not_le_of_gt hp] using d.delta_range
  have ha : Continuous (fun y : d.Q => d.a y) := by
    exact (d.aExtension_smooth.continuousOn.mono
      (fun y hy => d.aNeighborhood_contains_closedCylinder (subset_closure hy))).domRestrict
  refine {
    dimension_pos := d.dimension_pos
    center := d.center
    radius := d.radius
    radius_pos := d.radius_pos
    T := d.T
    T_pos := d.T_pos
    psiExtension := d.psiExtension
    psi_measurable := d.psiExtension_smooth.continuous.aestronglyMeasurable
    q := d.q
    coefficient := fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
    coefficient_nonneg := fun _ => le_max_right _ _
    coefficient_memLp := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp d).1.pos_part
    F := d.F
    F_measurable := ?_
    F_continuous := ?_
    F_monotone := ?_
    c := c, C := C, G := G, B := B
    c_pos := hb.1
    C_pos := hb.2.1
    G_nonneg := hb.2.2.1
    B_nonneg := hb.2.2.2.1
    F_growth := Filter.Eventually.of_forall hb.2.2.2.2.1
    F_coercive := Filter.Eventually.of_forall hb.2.2.2.2.2 }
  · intro z
    exact ((PParabolic.Existence.Internal.shiftedFlux_continuity p d.delta d.a ha).1 z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall ((PParabolic.Existence.Internal.shiftedFlux_continuity p d.delta d.a ha).2.1)
  · apply Filter.Eventually.of_forall
    intro y z w
    by_cases he : z = w
    · subst w
      simp
    · exact (PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta hs hd (d.a y) z w he).le

instance _root_.PParabolic.Existence.Internal.instCDataEvolution285a1eee {n : ℕ} {p : PParabolic.Exponent} : CoeOut (PParabolic.ShiftedObstacleData n p) (PParabolic.RotheData n p) :=
  ⟨PParabolic.ShiftedObstacleData.toEvolutionData⟩


theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_Q {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).Q = d.Q := rfl
theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_V {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).V = d.V := rfl
theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_F {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).F = d.F := rfl

/-- On the cylinder, the zero extension of the adapted field agrees with the
literal shifted flux, simultaneously for every vector input. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.fullF_toEvolutionData_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      ∀ z : PParabolic.HilbertVec n,
        PParabolic.RotheData.fullF (↑d : PParabolic.RotheData n p) y z =
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z := by
  let dE : PParabolic.RotheData n p := ↑d
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ dE.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hself] with y hy
  intro z
  rw [PParabolic.RotheData.fullF, dif_pos hy]
  rfl

end Wiener.Resolutivity.Obstacle
