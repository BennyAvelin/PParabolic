/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgePointwise
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- A measurable full-measure time domain carrying the common-time witness. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeSet {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Set ℝ :=
  (toMeasurable (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d)ᶜ)ᶜ

abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  {t : ℝ // t ∈ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeSet d}

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Measure (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) :=
  (PParabolic.FunctionSpaces.timeMeasure d.T).comap Subtype.val

private theorem rotheSourceGoodTimeSet_measurable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSet (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeSet d) :=
  (measurableSet_toMeasurable _ _).compl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) : t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d := by
  by_contra ht
  exact t.property (subset_toMeasurable (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d)ᶜ ht)

private theorem rotheSourceGoodTimeSet_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeSet d := by
  apply ae_iff.mpr
  have hset : {t : ℝ | t ∉ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeSet d} =
      toMeasurable (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d)ᶜ := by
    ext t
    simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeSet, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
  rw [hset, measure_toMeasurable]
  exact ae_iff.mp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurePreserving (Subtype.val : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d → ℝ)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  exact (map_comap_subtype_coe (Wiener.Resolutivity.Obstacle.rotheSourceGoodTimeSet_measurable d)
    (PParabolic.FunctionSpaces.timeMeasure d.T)).trans
      (Measure.restrict_eq_self_of_ae_mem (Wiener.Resolutivity.Obstacle.rotheSourceGoodTimeSet_ae d))

instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) := by
  have hm := congrArg (fun m : Measure ℝ => m Set.univ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d).map_eq
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at hm
  simp only [Set.preimage_univ] at hm
  refine ⟨?_⟩
  rw [hm]
  simpa only [PParabolic.FunctionSpaces.timeMeasure, Measure.restrict_apply_univ] using
    (measure_Ioo_lt_top (μ := (volume : Measure ℝ)) (a := 0) (b := d.T))

/-- The source kernel is defined only on times with their source validity witness. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (t : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) (v : d.V) : StrongDual ℝ d.V :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime d epsilon he t.val (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid d t) v

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    AEStronglyMeasurable (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t v)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) := by
  have hrep := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d).quasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v)
  have hm := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aestronglyMeasurable d epsilon he v).comp_measurePreserving
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d)
  apply hm.congr
  filter_upwards [hrep] with t ht
  exact (ht (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid d t)).symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) :
    Continuous (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime_continuous d epsilon he t.val
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid d t)

private theorem rotheGoodTimeExponentRatio {p : PParabolic.Exponent} :
    (p.q / p.dual.q).toReal = p.val - 1 := by
  rw [ENNReal.toReal_div, PParabolic.Exponent.q_toReal, PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val]
  unfold PParabolic.Exponent.conjugate
  have hp : p.val ≠ 0 := p.pos.ne'
  have hp1 : p.val - 1 ≠ 0 := (sub_pos.mpr p.one_lt).ne'
  field_simp

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d, ∀ v : d.V,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t v‖ ≤ |M| +
        M * ‖v‖ ^ (p.q / p.dual.q).toReal := by
  obtain ⟨M, hM, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_uniform_growth d epsilon he
  refine ⟨M, hM, ?_⟩
  have hgood := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d).quasiMeasurePreserving.ae hbound
  filter_upwards [hgood] with t ht
  intro v
  have hv := ht (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid d t) v
  change ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t.val
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid d t) v‖ ≤ _
  rw [Wiener.Resolutivity.Obstacle.rotheGoodTimeExponentRatio, abs_of_nonneg hM]
  calc
    _ ≤ M * (1 + ‖v‖ ^ (p.val - 1)) := hv
    _ = M + M * ‖v‖ ^ (p.val - 1) := by ring


end Wiener.Resolutivity.Obstacle
end
