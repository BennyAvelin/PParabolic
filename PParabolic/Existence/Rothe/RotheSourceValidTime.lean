/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgePointwise
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Full-measure source times with their common-good-time witnesses. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Wiener.Existence.Rothe

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V := by
  infer_instance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V := by
  infer_instance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- A measurable full-measure time domain carrying the common-time witness. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeSet {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : Set ℝ :=
  (toMeasurable (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)ᶜ)ᶜ

abbrev _root_.PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  {t : ℝ // t ∈ PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeSet d}

def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Measure (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) :=
  (PParabolic.FunctionSpaces.timeMeasure d.T).comap Subtype.val

private theorem rotheSourceGoodTimeSet_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : MeasurableSet (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeSet d) :=
  (measurableSet_toMeasurable _ _).compl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (t : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) : t.val ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d := by
  by_contra ht
  exact t.property (subset_toMeasurable (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)ᶜ ht)

private theorem rotheSourceGoodTimeSet_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeSet d := by
  apply ae_iff.mpr
  have hset : {t : ℝ | t ∉ PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeSet d} =
      toMeasurable (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)ᶜ := by
    ext t
    simp only [PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeSet, Set.mem_ofPred_eq,
      Set.mem_compl_iff, not_not]
  rw [hset, measure_toMeasurable]
  exact ae_iff.mp (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    MeasurePreserving (Subtype.val : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d → ℝ)
      (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  exact (map_comap_subtype_coe (Wiener.Existence.Rothe.rotheSourceGoodTimeSet_measurable d)
    (PParabolic.FunctionSpaces.timeMeasure d.T)).trans
      (Measure.restrict_eq_self_of_ae_mem (Wiener.Existence.Rothe.rotheSourceGoodTimeSet_ae d))

scoped instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsFiniteMeasure (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) := by
  have hm := congrArg (fun m : Measure ℝ => m Set.univ)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d).map_eq
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at hm
  simp only [Set.preimage_univ] at hm
  refine ⟨?_⟩
  rw [hm]
  simpa only [PParabolic.FunctionSpaces.timeMeasure, Measure.restrict_apply_univ] using
    (measure_Ioo_lt_top (μ := (volume : Measure ℝ)) (a := 0) (b := d.T))

/-- The source kernel on times with their common-good-time witness. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (t : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) (v : d.V) : StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime d epsilon he t.val (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid d t) v

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    AEStronglyMeasurable (fun t => PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t v)
      (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) := by
  have hrep := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d).quasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v)
  have hm := (PParabolic.Existence.Internal.Existence.Rothe.eulerB_aestronglyMeasurable d epsilon he v).comp_measurePreserving
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d)
  apply hm.congr
  filter_upwards [hrep] with t ht
  exact (ht (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid d t)).symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (t : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) : Continuous (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t) :=
  PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime_continuous d epsilon he t.val
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid d t)

private theorem rotheGoodTimeExponentRatio {p : PParabolic.Exponent} :
    (p.q / p.dual.q).toReal = p.val - 1 := by
  rw [ENNReal.toReal_div, PParabolic.Exponent.q_toReal, PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val]
  unfold PParabolic.Exponent.conjugate
  have hp : p.val ≠ 0 := p.pos.ne'
  have hp1 : p.val - 1 ≠ 0 := (sub_pos.mpr p.one_lt).ne'
  field_simp

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d, ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t v‖ ≤ |M| +
        M * ‖v‖ ^ (p.q / p.dual.q).toReal := by
  obtain ⟨M, hM, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth d epsilon he
  refine ⟨M, hM, ?_⟩
  have hgood := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d).quasiMeasurePreserving.ae hbound
  filter_upwards [hgood] with t ht
  intro v
  have hv := ht (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid d t) v
  change ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t.val
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid d t) v‖ ≤ _ at hv
  rw [Wiener.Existence.Rothe.rotheGoodTimeExponentRatio, abs_of_nonneg hM]
  calc
    _ ≤ M * (1 + ‖v‖ ^ (p.val - 1)) := hv
    _ = M + M * ‖v‖ ^ (p.val - 1) := by ring

end Wiener.Existence.Rothe
end
