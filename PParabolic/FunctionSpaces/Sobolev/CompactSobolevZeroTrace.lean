/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import Mathlib.Topology.MetricSpace.Thickening
namespace Wiener
end Wiener
namespace Wiener.CompactSobolev
end Wiener.CompactSobolev
namespace Wiener.SobolevClass
end Wiener.SobolevClass


/-! Full Sobolev functions with compact interior almost-everywhere support
belong to the genuine smooth-approximation-defined zero-trace carrier.
The approximants are literal spatial mollifications of a zero extension. -/

public section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal Topology Convolution

noncomputable section

namespace Wiener
namespace CompactSobolev

/-- Smoothing increases support by at most the literal kernel radius. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening {n : ℕ} {f : PParabolic.Space n → ℝ}
    {K : Set (PParabolic.Space n)} (hs : support f ⊆ K) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) ⊆ Metric.cthickening r.val K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  change x ∈ support (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume] f) at hx
  obtain ⟨y, hy, s, hs', rfl⟩ := support_convolution_subset_swap (lsmul ℝ ℝ) hx
  apply Metric.mem_cthickening_of_dist_le (y + s) y r.val K (hs hy)
  simpa only [dist_eq_norm, add_sub_cancel_left] using
    PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hs'

/-- Compact interior AE support yields actual global smooth compact
approximants, with the original value and gradient representatives retained.
Neither boundedness of the ambient domain nor boundary regularity is needed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hu : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x = 0) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q, w.toW1pFunction = u := by
  let F : PParabolic.Space n → ℝ := K.indicator u.toFun
  let G : PParabolic.Space n → PParabolic.Space n := fun x i => D.indicator (fun y => u.grad y i) x
  have hF : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      (u.memLp.mono_measure (Measure.restrict_mono hKD le_rfl))
  have hG (i : Fin n) : MemLp (fun x => G x i) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (u.gradMemLp i)
  have hFzero : F =ᵐ[volume] D.indicator u.toFun := by
    have h := (ae_restrict_iff' ho.measurableSet).1 hu
    filter_upwards [h] with x hx
    dsimp only [F]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, indicator_of_mem (hKD hxK)]
    · rw [indicator_of_notMem hxK]
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, hx hxD hxK]
      · rw [indicator_of_notMem hxD]
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ F G :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p ho hK hKD u hu))
      (hFzero.symm.filter_mono (ae_mono Measure.restrict_le_self))
      (fun _ => EventuallyEq.rfl))
  have hFs : support F ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (indicator_of_notMem hxK _)
  have hFc : HasCompactSupport F := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact notMem_support.mp (fun hy => hx (hFs hy))
  have hFu : F =ᵐ[volume.restrict D] u.toFun := by
    filter_upwards [hFzero.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem ho.measurableSet] with x hx hxD
    exact hx.trans (indicator_of_mem hxD _)
  have hGu (i : Fin n) : (fun x => G x i) =ᵐ[volume.restrict D] (fun x => u.grad x i) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hxD
    exact indicator_of_mem hxD _
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open ho hKD
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun k =>
    ⟨min δ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val,
      lt_min hδ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property⟩
  have hr : Tendsto (fun k => (r k).val) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).min
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    simpa only [min_eq_right hδ.le] using ht
  let a : ℕ → PParabolic.Space n → ℝ := fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F
  have ha (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hF _
  have hac (k : ℕ) : HasCompactSupport (a k) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k)).convolution (lsmul ℝ ℝ) hFc
  have has (k : ℕ) : tsupport (a k) ⊆ D :=
    (PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening hFs (r k)).trans
      ((Metric.cthickening_mono (min_le_left _ _) K).trans hbuffer)
  have hconv {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume) :
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x - f x) p.q volume)
        atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hf
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (r k)) hr
      (fun k _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hx)
  have hval : Tendsto (fun k => eLpNorm (fun x => a k x - u.toFun x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm (fun x => a k x - F x)
        p.q (volume.restrict D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv hF)
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hFu)
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (fun y => G y i) x - G x i)
        p.q (volume.restrict D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv (hG i))
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hGu i] with x hx
    rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hF (hweak i), hx]
  exact ⟨{ toW1pFunction := u
           approx := a
           approx_smooth := ha
           approx_hasCompactSupport := hac
           approx_support_subset := has
           tendsto_approx := hval
           tendsto_approx_grad := hgrad }, rfl⟩

end CompactSobolev

/-- A full Sobolev class with compact interior AE support belongs to the
literal smooth-approximation-defined zero-trace graph, with its original
scalar value and Euclidean-gradient AE classes unchanged. -/
theorem _root_.PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support
    {n : ℕ} (p : PParabolic.Exponent) {D K : Set (PParabolic.Space n)} (ho : IsOpen D)
    (z : PParabolic.Sobolev p ho) (hK : IsCompact K) (hKD : K ⊆ D)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ K → z.val.fst x = 0) :
    z.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho := by
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := z.val.fst
      grad := fun x i => z.val.snd x i
      memLp := Lp.memLp z.val.fst
      gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
      hasWeakGradient := z.property }
  obtain ⟨w, hw⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p ho hK hKD u hz
  refine ⟨w, ?_, ?_⟩
  · rw [hw]
  · rw [hw]

/-- The same result as a genuine zero-trace class with equality of the entire
original scalar/Euclidean-gradient pair. -/
theorem _root_.PParabolic.Sobolev.exists_zeroTraceClass_of_compact_ae_support
    {n : ℕ} (p : PParabolic.Exponent) {D K : Set (PParabolic.Space n)} (ho : IsOpen D)
    (z : PParabolic.Sobolev p ho) (hK : IsCompact K) (hKD : K ⊆ D)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ K → z.val.fst x = 0) :
    ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p ho, w.val = z.val :=
  ⟨⟨z.val, PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support p ho z hK hKD hz⟩, rfl⟩

/-- Actual globally smooth compactly supported approximants converge in the
scalar and physical Euclidean-gradient Lp seminorms to the original AE classes. -/
private theorem SobolevClass.exists_smooth_approximation_of_compact_ae_support
    {n : ℕ} (p : PParabolic.Exponent) {D K : Set (PParabolic.Space n)} (ho : IsOpen D)
    (z : PParabolic.Sobolev p ho) (hK : IsCompact K) (hKD : K ⊆ D)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ K → z.val.fst x = 0) :
    ∃ a : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k)) ∧
      (∀ k, HasCompactSupport (a k)) ∧ (∀ k, tsupport (a k) ⊆ D) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x - z.val.fst x)
        p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (a k) x - z.val.snd x)
        p.q (volume.restrict D)) atTop (𝓝 0) := by
  obtain ⟨w, hwv, hwg⟩ := PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support
    p ho z hK hKD hz
  refine ⟨w.approx, w.approx_smooth, w.approx_hasCompactSupport,
    w.approx_support_subset, ?_, ?_⟩
  · apply w.tendsto_approx.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hwv.symm)
  · apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (w.approx_smooth k)
        (w.approx_hasCompactSupport k)).sub (Lp.memLp z.val.snd)).aestronglyMeasurable)
    intro i
    apply (w.tendsto_approx_grad i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hwg] with x hx
    change fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - w.grad x i =
      fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - z.val.snd x i
    rw [hx]

end Wiener
