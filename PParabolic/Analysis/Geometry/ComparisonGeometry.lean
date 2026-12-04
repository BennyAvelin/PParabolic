/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.LiminfLimsup

/-! Coordinate box and compact-enclosure geometry for comparison cylinders. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- Coordinate spatial box with open time interval. -/
@[expose] def _root_.PParabolic.Analysis.Comparison.comparisonBox {n : ℕ} (a b : PParabolic.Space n) (s t : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {z | (∀ i, a i < z.1 i ∧ z.1 i < b i) ∧ s < z.2 ∧ z.2 < t}

@[expose] def _root_.PParabolic.Analysis.Comparison.spatialBox {n : ℕ} (a b : PParabolic.Space n) : Set (PParabolic.Space n) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

/-- The literal closure/frontier formula also covers empty spatial boxes. -/
@[expose] def _root_.PParabolic.Analysis.Comparison.comparisonBoundary {n : ℕ} (a b : PParabolic.Space n) (s t : ℝ) : Set (PParabolic.Space n × ℝ) :=
  (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s}) ∪ (frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t)

/-- True Euclidean distance in space-time, independent of the product maximum metric. -/
@[expose] def _root_.PParabolic.Analysis.Internal.Comparison.spaceTimeBall {n : ℕ} (z : PParabolic.Space n × ℝ) (ρ : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {y | Real.sqrt (PParabolic.spatialLength (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) < ρ}

@[expose] def _root_.PParabolic.Analysis.Comparison.continuationCylinder {n : ℕ} (R b : ℝ) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.euclideanBall R ×ˢ Ioi b

@[expose] def _root_.PParabolic.Analysis.Comparison.IsBalayageObstacle {n : ℕ} (R b : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ ψ z) ∧ BddAbove (Set.range ψ) ∧ HasCompactSupport ψ ∧
    tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b

@[expose] def _root_.PParabolic.Analysis.Internal.Comparison.ballInfimum {n : ℕ} (u : PParabolic.Space n × ℝ → EReal)
    (z : PParabolic.Space n × ℝ) (ρ : ℝ) : EReal :=
  ⨅ y : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ, u y

@[expose] def _root_.PParabolic.Analysis.Comparison.lowerRegularization {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) : EReal :=
  ⨆ ρ : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U}, PParabolic.Analysis.Internal.Comparison.ballInfimum u z ρ


namespace PParabolic.Analysis.Comparison

/-- Points in the closure of an open spatial box satisfy each coordinate bound. -/
theorem coordinate_bounds_of_mem_closure_spatialBox {n : ℕ}
    (lo hi : PParabolic.Space n) (j : Fin n) {x : PParabolic.Space n}
    (hx : x ∈ closure (spatialBox lo hi)) :
    lo j ≤ x j ∧ x j ≤ hi j := by
  have hclosed : IsClosed
      ((fun y : PParabolic.Space n => y j) ⁻¹' Set.Icc (lo j) (hi j)) :=
    isClosed_Icc.preimage (continuous_apply j)
  have hsub : spatialBox lo hi ⊆
      (fun y : PParabolic.Space n => y j) ⁻¹' Set.Icc (lo j) (hi j) := by
    intro y hy
    exact ⟨(hy j).1.le, (hy j).2.le⟩
  have hmem := closure_minimal hsub hclosed hx
  simpa only [Set.mem_preimage, Set.mem_Icc] using hmem

/-- The comparison box is the product of its spatial box and open time interval. -/
theorem comparisonBox_eq_prod_Ioo {n : ℕ}
    (lo hi : PParabolic.Space n) (s T : ℝ) :
    comparisonBox lo hi s T = spatialBox lo hi ×ˢ Ioo s T := by
  ext z
  rfl

/-- The spatial box is the coordinatewise product of open intervals. -/
theorem spatialBox_eq_pi {n : ℕ} (a b : PParabolic.Space n) :
    spatialBox a b = Set.univ.pi (fun i => Set.Ioo (a i) (b i)) := by
  ext x
  simp [spatialBox, Set.mem_pi]

/-- A real number between two absolute-value bounds has the same bound. -/
theorem abs_le_of_abs_le_endpoints {a b x M : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hax : a ≤ x) (hxb : x ≤ b) :
    |x| ≤ M := by
  rw [abs_le] at ha hb ⊢
  exact ⟨ha.1.trans hax, hxb.trans hb.2⟩

/-- The comparison box is the corresponding spacetime cylinder. -/
theorem comparisonBox_eq_spaceTimeCylinder {n : ℕ}
    (lo hi : PParabolic.Space n) (a b : ℝ) :
    comparisonBox lo hi a b = PParabolic.spaceTimeCylinder (spatialBox lo hi) a b := by
  ext ⟨x, τ⟩
  simp [comparisonBox, spatialBox, PParabolic.spaceTimeCylinder]

/-- Compact spacetime sets and one prescribed point fit in a spatial and time window. -/
theorem exists_spatial_and_time_bounds_of_isCompact {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (z : PParabolic.Space n × ℝ) :
    ∃ (r₀ bStar tStar : ℝ), 0 < r₀ ∧
      ∀ y ∈ K ∪ {z}, PParabolic.spatialLength y.1 < r₀ ∧ bStar < y.2 ∧ y.2 < tStar := by
  let S : Set (PParabolic.Space n × ℝ) := K ∪ {z}
  have hS : IsCompact S := hK.union isCompact_singleton
  have hlengthCont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hspaceCont : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) :=
    hlengthCont.comp continuous_fst
  have htimeCont : Continuous (fun y : PParabolic.Space n × ℝ => y.2) := continuous_snd
  have hspace : IsCompact ((fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) '' S) :=
    hS.image hspaceCont
  have htime : IsCompact ((fun y : PParabolic.Space n × ℝ => y.2) '' S) :=
    hS.image htimeCont
  obtain ⟨R, hR⟩ := bddAbove_def.mp hspace.bddAbove
  obtain ⟨b, hb⟩ := bddBelow_def.mp htime.bddBelow
  obtain ⟨t, ht⟩ := bddAbove_def.mp htime.bddAbove
  refine ⟨max R 0 + 1, b - 1, t + 1, by positivity, ?_⟩
  intro y hy
  have hyS : y ∈ S := hy
  have hspaceBound : PParabolic.spatialLength y.1 ≤ R := hR _ ⟨y, hyS, rfl⟩
  have htimeLower : b ≤ y.2 := hb _ ⟨y, hyS, rfl⟩
  have htimeUpper : y.2 ≤ t := ht _ ⟨y, hyS, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have hRmax : R ≤ max R 0 := le_max_left R 0
    linarith
  · linarith
  · linarith

end PParabolic.Analysis.Comparison
