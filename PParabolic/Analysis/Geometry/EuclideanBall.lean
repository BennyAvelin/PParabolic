/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Function.UnifTight



/-! Literal Euclidean balls in coordinate space. -/
@[expose] public section
noncomputable section
namespace Wiener
open PParabolic MeasureTheory
/-- The ball uses Euclidean spatial length, rather than the coordinate maximum norm. -/
def _root_.PParabolic.euclideanBall {n : ℕ} (r : ℝ) : Set (PParabolic.Space n) := {x | PParabolic.spatialLength x < r}

/-- Euclidean balls defined with spatial length are open. -/
theorem _root_.PParabolic.Analysis.isOpen_euclideanBall {n : ℕ} (r : ℝ) : IsOpen (PParabolic.euclideanBall (n := n) r) := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact isOpen_Iio.preimage hc

/-- Euclidean balls defined with spatial length are bounded. -/
theorem _root_.PParabolic.Analysis.isBounded_euclideanBall {n : ℕ} (r : ℝ) :
    Bornology.IsBounded (PParabolic.euclideanBall (n := n) r) := by
  have he : PParabolic.euclideanBall (n := n) r =
      (PParabolic.HilbertVec.continuousLinearEquivVec n) '' Metric.ball 0 r := by
    ext x
    simp only [PParabolic.euclideanBall, Set.mem_ofPred_eq, Set.mem_image, Metric.mem_ball,
      dist_zero_right]
    constructor
    · intro hx
      exact ⟨PParabolic.HilbertVec.ofVec x, (PParabolic.Analysis.spatialLength_eq_norm x).symm ▸ hx,
        PParabolic.HilbertVec.toVec_ofVec x⟩
    · rintro ⟨y, hy, rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) < r
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec] using hy
  rw [he]
  exact (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.lipschitz.isBounded_image
    Metric.isBounded_ball

private theorem c10sLowerCutoff_sphere_null {n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (x₀ : Space n) :
    volume {x : Space n | spatialLength (x - x₀) = ρ} = 0 := by
  let hhaar : (volume : Measure (Space n)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  letI := hhaar
  let S : Set (Space n) := {x | spatialLength x = ρ}
  have hm := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    ((Metric.isClosed_sphere : IsClosed
      (Metric.sphere (0 : HilbertVec n) ρ)).measurableSet.nullMeasurableSet)
  have he : S = HilbertVec.ofVec ⁻¹' Metric.sphere (0 : HilbertVec n) ρ := by
    ext x
    simp [S, Analysis.spatialLength_eq_norm]
  have hS : volume S = 0 := by
    rw [he]
    exact hm.trans (Measure.addHaar_sphere_of_ne_zero volume 0 hρ.ne')
  have hshift : {x : Space n | spatialLength (x - x₀) = ρ} =
      (fun x : Space n => x + -x₀) ⁻¹' S := by
    ext x
    simp [S, sub_eq_add_neg]
  rw [hshift, MeasureTheory.measure_preimage_add_right volume (-x₀) S, hS]

/-- Every level set of distance from a fixed point has zero spatial volume in
dimension at least two. -/
theorem _root_.PParabolic.Analysis.volume_spatialLength_levelSet_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Space n) (ρ : ℝ) :
    volume {x : Space n | spatialLength (x - x₀) = ρ} = 0 := by
  rcases lt_trichotomy ρ 0 with hneg | hzero | hpos
  · have hempty : {x : Space n | spatialLength (x - x₀) = ρ} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hnonneg : 0 ≤ spatialLength (x - x₀) := by
        rw [Analysis.spatialLength_eq_norm]
        exact norm_nonneg _
      linarith
    rw [hempty]
    exact measure_empty
  · have hset : {x : Space n | spatialLength (x - x₀) = ρ} = {x₀} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hzero]
      rw [Analysis.spatialLength_eq_norm, norm_eq_zero]
      constructor
      · intro hx
        have hvec : HilbertVec.ofVec x = HilbertVec.ofVec x₀ := sub_eq_zero.mp hx
        have h := congrArg HilbertVec.toVec hvec
        simpa using h
      · rintro rfl
        simp
    rw [hset]
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    simp
  · exact c10sLowerCutoff_sphere_null hpos x₀

/-- Multiplication by four preserves positivity. -/
theorem _root_.PParabolic.Analysis.Internal.four_mul_pos {R : ℝ} (hR : 0 < R) : 0 < 4 * R := by linarith

/-- An exponent above two lies above the spatial Sobolev threshold in the
stated dimension. -/
theorem _root_.PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt {n : ℕ} (_hn : 2 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 < p.val) : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply lt_trans _ hp
  apply (div_lt_iff₀ (by linarith : 0 < (n : ℝ) + 2)).2
  linarith
end Wiener
end

namespace PParabolic.Analysis
open Set MeasureTheory Filter
open Classical
open scoped ENNReal Topology NNReal
open scoped ENNReal Topology
/-- The Hilbert-vector distance agrees with spatial length in coordinates. -/
theorem dist_ofVec_eq_spatialLength {n : ℕ} (x y : Space n) :
    dist (HilbertVec.ofVec x) (HilbertVec.ofVec y) = spatialLength (x - y) := by
  rw [dist_eq_norm]
  have hsub : HilbertVec.ofVec x - HilbertVec.ofVec y = HilbertVec.ofVec (x - y) := by
    simpa only [HilbertVec.ofVecL_apply] using (map_sub (HilbertVec.ofVecL n) x y).symm
  rw [hsub]
  exact (Analysis.spatialLength_eq_norm (x - y)).symm

/-- The frontier of the coordinate image of a closed Hilbert ball is the
corresponding spatial-length level set. -/
theorem frontier_closedBall_image_toVec {n : ℕ} (hn : 2 ≤ n)
    (x₀ : Space n) (ρ : ℝ)
    (x : Space n) :
    x ∈ frontier (HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ) ↔
      spatialLength (x - x₀) = ρ := by
  let e := (HilbertVec.continuousLinearEquivVec n).toHomeomorph
  let center := HilbertVec.ofVec x₀
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hF : HilbertVec.toVec '' Metric.closedBall center ρ =
      e '' Metric.closedBall center ρ := rfl
  rw [hF, ← e.image_frontier, frontier_closedBall' center ρ]
  simp only [Set.mem_image, Metric.mem_sphere]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = HilbertVec.ofVec x := by
      calc
        y = HilbertVec.ofVec (HilbertVec.toVec y) := (HilbertVec.ofVec_toVec y).symm
        _ = HilbertVec.ofVec x := congrArg HilbertVec.ofVec hxy
    have hd : dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) = ρ := by
      simpa [hyx, center] using hy
    rw [PParabolic.Analysis.dist_ofVec_eq_spatialLength] at hd
    exact hd
  · intro hx
    refine ⟨HilbertVec.ofVec x, ?_, ?_⟩
    · simpa [center, PParabolic.Analysis.dist_ofVec_eq_spatialLength] using hx
    · exact HilbertVec.toVec_ofVec x

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): The translated Euclidean sphere
in coordinate space is null. -/
theorem volume_spatialLength_eq_zero {n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (x0 : Space n) :
    volume {x : Space n | spatialLength (x - x0) = ρ} = 0 := by
  let hhaar : (volume : Measure (Space n)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  letI := hhaar
  let S : Set (Space n) := {x | spatialLength x = ρ}
  have hm := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    ((Metric.isClosed_sphere : IsClosed
      (Metric.sphere (0 : HilbertVec n) ρ)).measurableSet.nullMeasurableSet)
  have he : S = HilbertVec.ofVec ⁻¹' Metric.sphere (0 : HilbertVec n) ρ := by
    ext x
    simp [S, Analysis.spatialLength_eq_norm]
  have hS : volume S = 0 := by
    rw [he]
    exact hm.trans (Measure.addHaar_sphere_of_ne_zero volume 0 hρ.ne')
  have hshift : {x : Space n | spatialLength (x - x0) = ρ} =
      (fun x : Space n => x + -x0) ⁻¹' S := by
    ext x
    simp [S, sub_eq_add_neg]
  rw [hshift, MeasureTheory.measure_preimage_add_right volume (-x0) S, hS]

/-- Singletons have zero spatial volume in dimension at least two. -/
theorem volume_singleton_space {n : ℕ} (hn : 2 ≤ n) (x0 : Space n) :
    volume ({x0} : Set (Space n)) = 0 := by
  let hnonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  letI := hnonempty
  simp

/-- (manuscript, `sec:preliminaries`): Every positive-radius Euclidean ball
is connected, including in dimension zero. -/
theorem isConnected_euclideanBall {n : ℕ} (R : ℝ) (hR : 0 < R) :
    IsConnected (PParabolic.euclideanBall (n := n) R) := by
  have hBallNonempty : (Metric.ball (0 : PParabolic.HilbertVec n) R).Nonempty := by
    refine ⟨0, ?_⟩
    simpa only [Metric.mem_ball, dist_self] using hR
  have hBallConnected : IsConnected (Metric.ball (0 : PParabolic.HilbertVec n) R) :=
    (convex_ball (0 : PParabolic.HilbertVec n) R).isConnected hBallNonempty
  have hBallImage : PParabolic.euclideanBall (n := n) R =
      (PParabolic.HilbertVec.continuousLinearEquivVec n) ''
        Metric.ball (0 : PParabolic.HilbertVec n) R := by
    ext x
    simp only [PParabolic.euclideanBall, Set.mem_ofPred_eq, Set.mem_image,
      Metric.mem_ball, dist_zero_right]
    constructor
    · intro hx
      exact ⟨PParabolic.HilbertVec.ofVec x,
        (PParabolic.Analysis.spatialLength_eq_norm x).symm ▸ hx,
        PParabolic.HilbertVec.toVec_ofVec x⟩
    · rintro ⟨y, hy, rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) < R
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVec_toVec] using hy
  rw [hBallImage]
  exact hBallConnected.image _
    (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.continuousOn
end PParabolic.Analysis
