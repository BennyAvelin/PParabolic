/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Euclidean local boundary graphs and finite boundary surface measure. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.BoundaryTrace

/-- The actual Euclidean graph over the plane normal to `e`, translated by `x`. -/
def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap {n : ℕ} (x e : PParabolic.HilbertVec n) (g : PParabolic.HilbertVec n → ℝ)
    (u : (ℝ ∙ e)ᗮ) : PParabolic.HilbertVec n := x + (u : PParabolic.HilbertVec n) + g u • e

theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap {n : ℕ} (x : PParabolic.HilbertVec n) {e : PParabolic.HilbertVec n}
    (he : ‖e‖ = 1) {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) :
    LipschitzWith (1 + K) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g)  := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  have hval : dist (u : PParabolic.HilbertVec n) (v : PParabolic.HilbertVec n) = dist u v := rfl
  calc
    dist (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g v)
        ≤ dist (x + (u : PParabolic.HilbertVec n)) (x + (v : PParabolic.HilbertVec n)) +
          dist (g u • e) (g v • e) := dist_add_add_le _ _ _ _
    _ = dist u v + dist (g u) (g v) := by
      rw [dist_add_left, dist_eq_norm (g u • e), ← sub_smul, norm_smul, he,
        mul_one, ← dist_eq_norm, hval]
    _ ≤ dist u v + K * dist u v := add_le_add le_rfl (show dist (g u) (g v) ≤ K * dist u v from hg.dist_le_mul u v)
    _ = ((1 + K : ℝ≥0) : ℝ) * dist u v := by
      rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]


theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.finrank_normalPlane {n : ℕ} (hn : 2 ≤ n) {e : PParabolic.HilbertVec n}
    (he : ‖e‖ = 1) : Module.finrank ℝ (ℝ ∙ e)ᗮ = n - 1  := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  have hdim := (ℝ ∙ e).finrank_add_finrank_orthogonal
  simp only [finrank_span_singleton he0, finrank_euclideanSpace_fin] at hdim
  omega


private theorem hausdorffMeasure_graphMap_closedBall_lt_top {n : ℕ} (hn : 2 ≤ n)
    (x : PParabolic.HilbertVec n) {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) (R : ℝ) :
    Measure.hausdorffMeasure ((n : ℝ) - 1)
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g '' Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R) < ⊤  := by
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hdim : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) = (n : ℝ) - 1 := by
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.finrank_normalPlane hn he, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hball : Measure.hausdorffMeasure ((n : ℝ) - 1)
      (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R) < ⊤ := by
    rw [← hdim]
    exact (isCompact_closedBall (0 : (ℝ ∙ e)ᗮ) R).measure_lt_top
  exact ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap x he hg).hausdorffMeasure_image_le hd _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hball)


theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.frontier_eq_graph_of_chart {n : ℕ} {D : Set (PParabolic.Space n)} {x : PParabolic.Space n}
    {r : ℝ} {e : PParabolic.HilbertVec n} {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ}
    (hg : LipschitzWith K g)
    (hchart : ∀ z : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (z - x)‖ < r →
      (z ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (z - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (z - x))))
    {y : PParabolic.Space n} (hy : y ∈ frontier D)
    (hyr : ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r) :
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) =
      inner ℝ e (PParabolic.HilbertVec.ofVec (y - x))  := by
  let z : PParabolic.Space n → PParabolic.HilbertVec n := fun w => PParabolic.HilbertVec.ofVec (w - x)
  have hz : Continuous z := (PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_id.sub continuous_const)
  let a : PParabolic.Space n → ℝ := fun w => g (PParabolic.Analysis.Internal.tangentialPart e (z w))
  let b : PParabolic.Space n → ℝ := fun w => inner ℝ e (z w)
  have hb : Continuous b := continuous_const.inner hz
  have ha : Continuous a := hg.continuous.comp
    (hz.sub (hb.smul continuous_const))
  have hU : IsOpen {w | ‖z w‖ < r} := isOpen_lt hz.norm continuous_const
  apply le_antisymm
  · by_contra h
    have hlt : b y < a y := lt_of_not_ge h
    have hmem : {w | ‖z w‖ < r} ∩ {w | b w < a w} ∈ 𝓝 y :=
      (hU.inter (isOpen_lt hb ha)).mem_nhds ⟨hyr, hlt⟩
    have hcompl : Dᶜ ∈ 𝓝 y := Filter.mem_of_superset hmem (by
      intro w hw hwD
      exact (not_lt_of_gt hw.2) ((hchart w hw.1).mp hwD))
    have hf : y ∈ frontier Dᶜ := by rwa [frontier_compl]
    exact hf.2 (mem_interior_iff_mem_nhds.mpr hcompl)
  · by_contra h
    have hlt : a y < b y := lt_of_not_ge h
    have hmem : {w | ‖z w‖ < r} ∩ {w | a w < b w} ∈ 𝓝 y :=
      (hU.inter (isOpen_lt ha hb)).mem_nhds ⟨hyr, hlt⟩
    have hD : D ∈ 𝓝 y := Filter.mem_of_superset hmem (by
      intro w hw
      exact (hchart w hw.1).mpr hw.2)
    exact hy.2 (mem_interior_iff_mem_nhds.mpr hD)


theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.frontier_subset_graphMap_of_chart {n : ℕ} {D : Set (PParabolic.Space n)} {x : PParabolic.Space n}
    {r : ℝ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (hchart : ∀ z : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (z - x)‖ < r →
      (z ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (z - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (z - x)))) :
    PParabolic.HilbertVec.ofVec '' (frontier D ∩ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r}) ⊆
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g '' Metric.closedBall (0 : (ℝ ∙ e)ᗮ) (2 * r)  := by
  rintro _ ⟨y, ⟨hy, hyr⟩, rfl⟩
  let z := PParabolic.HilbertVec.ofVec (y - x)
  let u : (ℝ ∙ e)ᗮ := ⟨PParabolic.Analysis.Internal.tangentialPart e z,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (PParabolic.Analysis.Internal.inner_tangentialPart he z)⟩
  refine ⟨u, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    change ‖PParabolic.Analysis.Internal.tangentialPart e z‖ ≤ 2 * r
    have hi : ‖inner ℝ e z‖ ≤ ‖z‖ := by
      simpa only [he, one_mul] using norm_inner_le_norm e z
    calc
      ‖PParabolic.Analysis.Internal.tangentialPart e z‖ ≤ ‖z‖ + ‖inner ℝ e z • e‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖inner ℝ e z‖ := by rw [norm_smul, he, mul_one]
      _ ≤ ‖z‖ + ‖z‖ := add_le_add le_rfl hi
      _ = 2 * ‖z‖ := (two_mul _).symm
      _ ≤ 2 * r := mul_le_mul_of_nonneg_left hyr.le (by norm_num)
  · change PParabolic.HilbertVec.ofVec x + PParabolic.Analysis.Internal.tangentialPart e z +
      g (PParabolic.Analysis.Internal.tangentialPart e z) • e = PParabolic.HilbertVec.ofVec y
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.frontier_eq_graph_of_chart hg hchart hy hyr, PParabolic.Analysis.Internal.tangentialPart,
      ← add_sub_assoc, sub_add_cancel]
    change PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y - x) = PParabolic.HilbertVec.ofVecL n y
    rw [← map_add, add_sub_cancel]


private theorem hausdorffMeasure_local_frontier_lt_top {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} {x : PParabolic.Space n} {r : ℝ}
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (hchart : ∀ z : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (z - x)‖ < r →
      (z ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (z - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (z - x)))) :
    Measure.hausdorffMeasure ((n : ℝ) - 1)
      (PParabolic.HilbertVec.ofVec '' (frontier D ∩ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r})) < ⊤  := by
  exact (measure_mono (PParabolic.FunctionSpaces.Internal.BoundaryTrace.frontier_subset_graphMap_of_chart he hg hchart)).trans_lt
    (hausdorffMeasure_graphMap_closedBall_lt_top hn (PParabolic.HilbertVec.ofVec x) he hg (2 * r))


/-- A bounded open Lipschitz domain has finite Euclidean codimension-one
Hausdorff measure on its actual transported topological boundary. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.hausdorffMeasure_frontier_lt_top {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) :
    Measure.hausdorffMeasure ((n : ℝ) - 1) (PParabolic.HilbertVec.ofVec '' frontier D) < ⊤  := by
  have hfront : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hDbdd.closure.subset (by rw [hDopen.frontier_eq]; exact sdiff_subset))
  have hcompact : IsCompact (PParabolic.HilbertVec.ofVec '' frontier D) :=
    hfront.image (PParabolic.HilbertVec.ofVecL n).continuous
  apply hcompact.measure_lt_top_of_nhdsWithin
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, e, he, K, g, hg, _hg0, hchart⟩ := hDlip x hx
  refine ⟨PParabolic.HilbertVec.ofVec '' (frontier D ∩ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r}),
    ?_, Wiener.BoundaryTrace.hausdorffMeasure_local_frontier_lt_top hn he hg hchart⟩
  have hball : Metric.ball (PParabolic.HilbertVec.ofVec x) r ∈ 𝓝 (PParabolic.HilbertVec.ofVec x) :=
    Metric.ball_mem_nhds _ hr
  apply Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds hball) self_mem_nhdsWithin)
  rintro _ ⟨hzball, y, hy, rfl⟩
  refine ⟨y, ⟨hy, ?_⟩, rfl⟩
  change ‖PParabolic.HilbertVec.ofVecL n y - PParabolic.HilbertVec.ofVecL n x‖ < r at hzball
  rwa [← map_sub] at hzball


end Wiener.BoundaryTrace
end
