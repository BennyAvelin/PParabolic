/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SpatialLpMollification
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import PParabolic.Analysis.SmoothApproximation.UniformConvolution
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution Pointwise
namespace Wiener

def _root_.PParabolic.Analysis.Internal.bga8DilationForApproximation {n : ℕ} (x0 : PParabolic.Space n) (a : ℝ) (x : PParabolic.Space n) : PParabolic.Space n :=
  x0 + a • (x - x0)

theorem _root_.PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_centeredDilation_of_continuousOn
    {n : ℕ} {q : ℝ≥0∞} {U K : Set (PParabolic.Space n)} {f : PParabolic.Space n → ℝ}
    (x0 : PParabolic.Space n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : MemLp f q volume) (hfc : ContinuousOn f U)
    {r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius}
    (hr : Tendsto (fun k => (r k).val) atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1))
    (hmap : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x ∈ U) :
    TendstoUniformlyOn
      (fun k x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f
        (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x))
      f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  let C : Set (PParabolic.Space n) := Metric.closedBall (0 : PParabolic.Space n) (η / 2) + K
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact (isCompact_closedBall (0 : PParabolic.Space n) (η / 2)).add hK
  have hηhalf : η / 2 ≤ η := by linarith [hη]
  have hCsubset : C ⊆ U := by
    rintro x ⟨y, hy, z, hz, rfl⟩
    apply hηU
    rw [Metric.mem_cthickening_iff]
    calc
      Metric.infEDist (y + z) K ≤ edist (y + z) z :=
        Metric.infEDist_le_edist_of_mem hz
      _ = ENNReal.ofReal ‖y‖ := by simp [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by
        simpa [dist_zero_right] using (Metric.mem_closedBall.mp hy).trans hηhalf)
  have huc : UniformContinuousOn f C :=
    hCcompact.uniformContinuousOn_of_continuous (hfc.mono hCsubset)
  obtain ⟨δ, hδ, hδf⟩ :=
    (Metric.uniformContinuousOn_iff.mp huc) (ε / 2) (half_pos hε)
  obtain ⟨B₀, hKB₀⟩ := hK.isBounded.subset_closedBall x0
  let B : ℝ := max B₀ 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hKB (x : PParabolic.Space n) (hx : x ∈ K) : dist x x0 ≤ B := by
    have h := Metric.mem_closedBall.mp (hKB₀ hx)
    dsimp [B]
    exact h.trans (le_max_left _ _)
  let τ : ℝ := min (δ / (2 * B)) (η / (4 * B))
  have hτ : 0 < τ := by
    dsimp [τ]
    exact lt_min (div_pos hδ (by positivity)) (div_pos hη (by positivity))
  have haNear : ∀ᶠ k : ℕ in atTop, |a k - 1| < τ := by
    have hball := ha.eventually (Metric.ball_mem_nhds 1 hτ)
    filter_upwards [hball] with k hk
    simpa [Real.dist_eq] using Metric.mem_ball.mp hk
  have hconv : TendstoUniformlyOn
      (fun k x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x) f atTop C :=
    PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_of_continuousOn hf hU hCcompact hCsubset hfc hr
  have hconvNear : ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ C, dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x) (f x) < ε / 2 := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv
    filter_upwards [hconv (ε / 2) (half_pos hε)] with k hk
    intro x hx
    simpa only [dist_comm] using hk x hx
  filter_upwards [haNear, hconvNear, hmap] with k hk hs hm
  intro x hxK
  have hsub : PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x - x =
      (a k - 1) • (x - x0) := by
    ext i
    simp [PParabolic.Analysis.Internal.bga8DilationForApproximation]
    ring
  have hdist : dist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) x =
      |a k - 1| * dist x x0 := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hnearη : dist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) x < η / 2 := by
    rw [hdist]
    have hsmall : |a k - 1| < η / (4 * B) := lt_of_lt_of_le hk (min_le_right _ _)
    have hdistx := hKB x hxK
    calc
      |a k - 1| * dist x x0 ≤ |a k - 1| * B :=
        mul_le_mul_of_nonneg_left hdistx (abs_nonneg _)
      _ < (η / (4 * B)) * B := mul_lt_mul_of_pos_right hsmall hBpos
      _ < η / 2 := by
        field_simp [ne_of_gt hBpos]
        linarith
  have hDxC : PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x ∈ C := by
    refine ⟨PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x - x, ?_, x, hxK, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [dist_eq_norm] using hnearη.le
    · simp
  have hclose : dist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) x < δ := by
    rw [hdist]
    have hsmall : |a k - 1| < δ / (2 * B) := lt_of_lt_of_le hk (min_le_left _ _)
    have hdistx := hKB x hxK
    calc
      |a k - 1| * dist x x0 ≤ |a k - 1| * B :=
        mul_le_mul_of_nonneg_left hdistx (abs_nonneg _)
      _ < (δ / (2 * B)) * B := mul_lt_mul_of_pos_right hsmall hBpos
      _ < δ := by field_simp [ne_of_gt hBpos]; linarith
  have hcontinuity :
      dist (f (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x)) (f x) < ε / 2 := by
    apply hδf (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) hDxC x ?_ hclose
    exact ⟨0, Metric.mem_closedBall.mpr (by simp; positivity), x, hxK, by simp⟩
  have hmollify := hs (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) hDxC
  have hcontinuity' : dist (f x)
      (f (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x)) < ε / 2 := by
    simpa only [dist_comm] using hcontinuity
  have hmollify' : dist (f (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x))
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f
        (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x)) < ε / 2 := by
    simpa only [dist_comm] using hmollify
  calc
    dist (f x) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f
        (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x)) ≤
        dist (f x) (f (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x)) +
          dist (f (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x))
            (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f
              (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x)) := dist_triangle _ _ _
    _ < ε := by linarith [hmollify, hcontinuity]

end Wiener
end
