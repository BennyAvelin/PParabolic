/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.MixedGraphTruncation
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LevelTestGraphNormed {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LevelTestGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

/-- The positive part above a nonnegative level is a source time-graph class. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_test_exists {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : d.X) (epsilon : ℝ) (he : 0 ≤ epsilon) :
    ∃ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LevelTestGraphNormed p hD
  let _ : NormedSpace ℝ d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LevelTestGraphSpace p hD
  let part : d.V → d.V := fun a =>
    PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p hD ⟨epsilon, he⟩ (-a)
  have hcont : Continuous part := by
    change Continuous ((fun x : Set.Ici (0 : ℝ) × d.V =>
      PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p hD x.1 x.2) ∘
      (fun a : d.V => (⟨epsilon, he⟩, -a)))
    exact (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_continuous d.dimension_pos p hD
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)).comp (continuous_const.prodMk continuous_neg)
  have hsm := hcont.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ‖part (z.val t)‖ ≤ ‖z.val t‖ := by
    filter_upwards [] with t
    calc
      ‖part (z.val t)‖ ≤ ‖-z t‖ :=
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec d.dimension_pos p hD ⟨epsilon, he⟩ (-z.val t)).2.2.2
      _ = ‖z.val t‖ := norm_neg _
  have hm : MemLp (fun t => part (z.val t)) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    (Lp.memLp z).of_le hsm hbound
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

/-- Restrict the same time-graph test to an initial interval. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_localized_test_exists {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.X) (t : ℝ) : ∃ w : d.X,
      ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0 := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LevelTestGraphNormed p hD
  let _ : NormedSpace ℝ d.V := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LevelTestGraphSpace p hD
  let f : ℝ → d.V := (Ioo 0 t).indicator (fun s => v.val s)
  have hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    (Lp.memLp v).indicator measurableSet_Ioo.nullMeasurableSet
  refine ⟨hf.toLp f, ?_⟩
  filter_upwards [hf.coeFn_toLp] with s hs
  exact hs.trans (Set.indicator_apply _ _ _)

private theorem c9_scalar_level_identity (a b e : ℝ) (hb : b = -a) :
    max (-e - b) 0 = max (a - e) 0 := by
  rw [hb]
  congr 1
  ring

private theorem c9_vector_level_identity {n : ℕ} (a b e : ℝ) (A B : PParabolic.HilbertVec n)
    (hb : b = -a) (hB : B = -A) :
    (if b < -e then -B else 0) = if e < a then A else 0 := by
  rw [hb, hB]
  simp only [neg_lt_neg_iff, neg_neg]

/-- Spatial values of the fixed time-graph level test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_test_values {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z v : d.X) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max ((z.val t).val.snd x - epsilon) 0 := by
  filter_upwards [hv] with t ht
  have hs := (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t)).2.1
  have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (-z.val t).val.snd x = -(z.val t).val.snd x := Lp.coeFn_neg _
  filter_upwards [hs, hn] with x hx hnx
  calc
    _ = (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t)).val.fst.val.fst x :=
      congrArg (fun a : d.V => a.val.fst.val.fst x) ht
    _ = max (-epsilon - (-z.val t).val.snd x) 0 := hx
    _ = max ((z.val t).val.snd x - epsilon) 0 := Wiener.Resolutivity.Obstacle.c9_scalar_level_identity _ _ _ hnx

/-- Spatial gradients of the fixed time-graph level test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_test_gradients {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z v : d.X) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.snd x = if epsilon < (z.val t).val.snd x then
        (z.val t).val.fst.val.snd x else 0 := by
  filter_upwards [hv] with t ht
  have hs := (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t)).2.2.1
  have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (-z.val t).val.snd x = -(z.val t).val.snd x := Lp.coeFn_neg _
  have hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (-z.val t).val.fst.val.snd x = -(z.val t).val.fst.val.snd x := Lp.coeFn_neg _
  filter_upwards [hs, hn, hg] with x hx hnx hng
  calc
    _ = (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-z.val t)).val.fst.val.snd x :=
      congrArg (fun a : d.V => a.val.fst.val.snd x) ht
    _ = (if (-z.val t).val.snd x < -epsilon then -(-z.val t).val.fst.val.snd x else 0) := hx
    _ = _ := Wiener.Resolutivity.Obstacle.c9_vector_level_identity _ _ _ _ _ hnx hng

end Wiener.Resolutivity.Obstacle
end
