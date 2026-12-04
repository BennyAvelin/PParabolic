/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SpatialLpMollification
public import Mathlib.Analysis.Convolution
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution Pointwise
namespace Wiener

theorem _root_.PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_of_continuousOn
    {m : ℕ} {q : ℝ≥0∞} {f : PParabolic.Space m → ℝ}
    (hf : MemLp f q volume) {U K : Set (PParabolic.Space m)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hfc : ContinuousOn f U)
    {r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius}
    (hr : Tendsto (fun k => (r k).val) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun k x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x)
      f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  let C : Set (PParabolic.Space m) := Metric.closedBall (0 : PParabolic.Space m) (η / 2) + K
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact (isCompact_closedBall (0 : PParabolic.Space m) (η / 2)).add hK
  have hηhalf : η / 2 ≤ η := by nlinarith [hη]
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
  obtain ⟨δ, hδ, hδf⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε / 2) (half_pos hε)
  let s : ℝ := min (η / 2) δ
  have hs : 0 < s := by dsimp [s]; exact lt_min (by linarith) hδ
  have hrsmall : ∀ᶠ k : ℕ in atTop, (r k).val < s :=
    hr.eventually (gt_mem_nhds hs)
  filter_upwards [hrsmall] with k hk
  intro x hxK
  have hxC : x ∈ C := by
    refine ⟨0, Metric.mem_closedBall.mpr (by simp; positivity), x, hxK, by simp⟩
  have hkernel : Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.kernel m (r k)) ⊆
      Metric.ball (0 : PParabolic.Space m) s := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hy).trans_lt hk
  have hlocal : ∀ y ∈ Metric.ball x s, dist (f y) (f x) ≤ ε / 2 := by
    intro y hy
    have hyC : y ∈ C := by
      refine ⟨y - x, ?_, x, hxK, by simp⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy' := Metric.mem_ball.mp hy
      have hnorm : ‖y - x‖ = dist y x := by rw [dist_eq_norm, norm_sub_rev]
      rw [hnorm]
      exact (hy'.le.trans (min_le_left _ _))
    have hdist : dist x y < δ := by
      have := Metric.mem_ball.mp hy
      exact (dist_comm y x ▸ this).trans_le (min_le_right _ _)
    have h := hδf x hxC y hyC hdist
    exact (dist_comm (f x) (f y) ▸ h).le
  have hconv := dist_convolution_le (μ := volume)
    (f := PParabolic.Analysis.Internal.SpatialLpMollification.kernel m (r k)) (x₀ := x) (R := s) (ε := ε / 2)
    (z₀ := f x) (by linarith) hkernel
    (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg m (r k))
    (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel m (r k)) hf.aestronglyMeasurable hlocal
  have hconv' : dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x) (f x) ≤ ε / 2 := by
    simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.smooth] using hconv
  calc
    dist (f x) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x) =
        dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x) (f x) := dist_comm _ _
    _ < ε := hconv'.trans_lt (half_lt_self hε)

end Wiener
end
