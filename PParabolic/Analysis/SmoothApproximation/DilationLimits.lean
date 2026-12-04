/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
public import PParabolic.Analysis.SmoothApproximation.DilationL1
public import PParabolic.Analysis.SmoothApproximation.Dilation
public import PParabolic.Analysis.SmoothApproximation.InwardLocalUniform
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_scaled_centered_dilation_approximation {d : ℕ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (x0 : PParabolic.Space d) {f : PParabolic.Space d → ℝ}
    {v : ℕ → PParabolic.Space d → ℝ} (hf : MemLp f q volume) (hv : ∀ k, MemLp (v k) q volume)
    (hlim : Tendsto (fun k => eLpNorm (fun x => v k x-f x) q volume) atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : ∀ k, 1 ≤ a k) (halim : Tendsto a atTop (𝓝 1))
    (hdil : Tendsto (fun k => eLpNorm (fun x => f (x0+a k • (x-x0))-f x) q volume)
      atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => v k (x0+a k • (x-x0))-f x) q volume) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun x => a k*v k (x0+a k • (x-x0))-f x) q volume) atTop (𝓝 0) := by
  have ha0 (k : ℕ) : 0 < a k := lt_of_lt_of_le zero_lt_one (ha k)
  have hvm (k : ℕ) : AEStronglyMeasurable (fun x => v k (x0+a k • (x-x0))) volume :=
    PParabolic.Analysis.Internal.aestronglyMeasurable_centered_dilation (hv k).1 x0 (ha0 k)
  have hfm (k : ℕ) : AEStronglyMeasurable (fun x => f (x0+a k • (x-x0))) volume :=
    PParabolic.Analysis.Internal.aestronglyMeasurable_centered_dilation hf.1 x0 (ha0 k)
  have hcomp : Tendsto (fun k => eLpNorm
      (fun x => v k (x0+a k • (x-x0))-f x) q volume) atTop (𝓝 0) := by
    apply PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error hq hlim
      (fun k => (hvm k).sub (hfm k)) (fun k => (hfm k).sub hf.1) ?_ hdil
    intro k
    exact PParabolic.Analysis.Internal.eLpNorm_centered_dilation_le x0 ((hv k).sub hf) (ha k)
  refine ⟨hcomp,?_⟩
  have hanorm : Tendsto (fun k => ‖a k‖ₑ) atTop (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => ‖t‖ₑ) := by fun_prop
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp halim
  have hadiff : Tendsto (fun k => ‖(a k-1 : ℝ)‖ₑ) atTop (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => ‖t‖ₑ) := by fun_prop
    have ht : Tendsto (fun k => a k-1) atTop (𝓝 0) := by simpa using halim.sub_const 1
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp ht
  have hfirst : Tendsto (fun k => ‖a k‖ₑ *
      eLpNorm (fun x => v k (x0+a k • (x-x0))-f x) q volume) atTop (𝓝 0) := by
    have hp := Filter.Tendsto.prodMk_nhds hanorm hcomp
    simpa [Function.comp_def] using (ENNReal.tendsto_mul (a := 1) (b := 0)
      (Or.inl (by norm_num)) (Or.inr (by norm_num))).comp hp
  have hsecond : Tendsto (fun k => ‖(a k-1 : ℝ)‖ₑ*eLpNorm f q volume) atTop (𝓝 0) := by
    have hp := Filter.Tendsto.prodMk_nhds hadiff
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => eLpNorm f q volume) atTop (𝓝 (eLpNorm f q volume)))
    simpa [Function.comp_def] using (ENNReal.tendsto_mul (a := 0) (b := eLpNorm f q volume)
      (Or.inr hf.eLpNorm_ne_top) (Or.inr (by simp))).comp hp
  have hsum : Tendsto (fun k => ‖a k‖ₑ *
      eLpNorm (fun x => v k (x0+a k • (x-x0))-f x) q volume +
        ‖(a k-1 : ℝ)‖ₑ*eLpNorm f q volume) atTop (𝓝 0) := by
    simpa only [add_zero] using hfirst.add hsecond
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro k
  have he : (fun x => a k*v k (x0+a k • (x-x0))-f x) =
      a k • (fun x => v k (x0+a k • (x-x0))-f x) + (a k-1) • f := by
    funext x
    change a k*v k (x0+a k • (x-x0))-f x =
      a k*(v k (x0+a k • (x-x0))-f x)+(a k-1)*f x
    ring
  dsimp only
  rw [he]
  calc
    _ ≤ eLpNorm (a k • (fun x => v k (x0+a k • (x-x0))-f x)) q volume +
          eLpNorm ((a k-1) • f) q volume :=
      eLpNorm_add_le (((hvm k).sub hf.1).const_smul (a k)) (hf.1.const_smul (a k-1)) hq
    _ = _ := by rw [eLpNorm_const_smul,eLpNorm_const_smul]

theorem _root_.PParabolic.Analysis.Internal.eventually_centered_dilation_maps_compact_into_open {d : ℕ}
    (x0 : PParabolic.Space d) {U K : Set (PParabolic.Space d)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) :
    ∀ᶠ k in atTop, ∀ x ∈ K, PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x ∈ U := by
  obtain ⟨η,hη,hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨B0,hB0⟩ := hK.isBounded.subset_closedBall x0
  let B := max B0 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound (x : PParabolic.Space d) (hx : x ∈ K) : dist x x0 ≤ B :=
    (Metric.mem_closedBall.mp (hB0 hx)).trans (le_max_left _ _)
  have htau : 0 < η/(2*B) := by positivity
  have hnear : ∀ᶠ k in atTop, |a k-1| < η/(2*B) := by
    filter_upwards [ha.eventually (Metric.ball_mem_nhds 1 htau)] with k hk
    simpa only [Real.dist_eq] using Metric.mem_ball.mp hk
  filter_upwards [hnear] with k hk
  intro x hx
  have hsub : PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x-x = (a k-1) • (x-x0) := by
    ext i
    simp only [PParabolic.Analysis.Internal.bga8DilationForApproximation,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hsmall : dist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) x < η := by
    rw [dist_eq_norm,hsub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
    calc
      _ ≤ |a k-1| *B := mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg _)
      _ < (η/(2*B))*B := mul_lt_mul_of_pos_right hk hB
      _ < η := by field_simp [hB.ne']; linarith only [hη]
  apply hηU
  rw [Metric.mem_cthickening_iff]
  calc
    Metric.infEDist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) K ≤
        edist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) x := Metric.infEDist_le_edist_of_mem hx
    _ = ENNReal.ofReal (dist (PParabolic.Analysis.Internal.bga8DilationForApproximation x0 (a k) x) x) := by rw [edist_dist]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsmall.le

theorem _root_.PParabolic.Analysis.Internal.tendstoUniformlyOn_mul_of_tendsto_one {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : ContinuousOn f K)
    {u : ℕ → α → ℝ} (hu : TendstoUniformlyOn u f atTop K)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    TendstoUniformlyOn (fun k x => a k*u k x) f atTop K := by
  obtain ⟨C0,hC0⟩ := hK.exists_bound_of_continuousOn hf
  let C := max C0 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hfb (x : α) (hx : x ∈ K) : |f x| ≤ C :=
    (show |f x| ≤ C0 by simpa only [Real.norm_eq_abs] using hC0 x hx).trans (le_max_left _ _)
  have han : Tendsto (fun k => |a k|) atTop (𝓝 1) := by simpa only [Real.norm_eq_abs,norm_one] using ha.norm
  have had : Tendsto (fun k => |a k-1|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,norm_zero] using (show Tendsto (fun k => a k-1) atTop (𝓝 0) by simpa using ha.sub_const 1).norm
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  have hεC : 0 < ε/(2*(C+1)) := by positivity
  filter_upwards [hu (ε/4) (by positivity),han.eventually_lt_const (by norm_num : (1:ℝ)<2),
    had.eventually_lt_const hεC] with k hk hka hkd
  intro x hx
  have hux : |u k x-f x| < ε/4 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hk x hx
  have heq : a k*u k x-f x = a k*(u k x-f x)+(a k-1)*f x := by ring
  have hnorm : |a k*u k x-f x| < ε := by
    rw [heq]
    calc
      _ ≤ |a k*(u k x-f x)|+|(a k-1)*f x| := abs_add_le _ _
      _ = |a k| *|u k x-f x|+|a k-1| *|f x| := by rw [abs_mul,abs_mul]
      _ ≤ |a k| *|u k x-f x|+|a k-1| *C :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hfb x hx) (abs_nonneg _))
      _ < 2*(ε/4)+(ε/(2*(C+1)))*C := by
        apply add_lt_add
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hux.le (abs_nonneg _)) (mul_lt_mul_of_pos_right hka (by positivity))
        · exact mul_lt_mul_of_pos_right hkd hC
      _ < ε := by
        have hfrac : ε*C/(C+1) < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hε])
        have he : 2*(ε/4)+(ε/(2*(C+1)))*C = (ε+ε*C/(C+1))/2 := by field_simp; ring
        rw [he]
        exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [hfrac])
  simpa only [Real.dist_eq,abs_sub_comm] using hnorm

end Wiener
end
