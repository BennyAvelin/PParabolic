/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter Function ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener

/-- A nonnegative compact interior Sobolev value has simultaneous positive smooth L2/gradient-Lp approximants. -/
theorem _root_.PParabolic.Comparison.Internal.exists_nonneg_smooth_mixed_approx_compact {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (hu2 : MemLp u.toFun 2 (volume.restrict D))
    (hu0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (huK : ∀ᵐ x ∂volume.restrict D, x ∉ K → u x = 0) :
    ∃ a : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ D ∧ ∀ x, 0 ≤ a k x) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) 2 (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i)
          p.q (volume.restrict D)) atTop (𝓝 0)) := by
  let F : PParabolic.Space n → ℝ := K.indicator (fun x => max (u x) 0)
  let G : PParabolic.Space n → PParabolic.Space n := fun x i => D.indicator (fun y => u.grad y i) x
  have hmax : (fun x => max (u x) 0) =ᵐ[volume.restrict D] u.toFun :=
    hu0.mono fun _ hx => max_eq_left hx
  have hFp : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
      (((memLp_congr_ae hmax).mpr u.memLp).mono_measure (Measure.restrict_mono hKD le_rfl))
  have hF2 : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
      (((memLp_congr_ae hmax).mpr hu2).mono_measure (Measure.restrict_mono hKD le_rfl))
  have hG (i : Fin n) : MemLp (fun x => G x i) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr (u.gradMemLp i)
  have hFzero : F =ᵐ[volume] D.indicator u.toFun := by
    filter_upwards [(ae_restrict_iff' hD.measurableSet).mp huK,
      (ae_restrict_iff' hD.measurableSet).mp hu0] with x hx hx0
    by_cases hxD : x ∈ D
    · by_cases hxK : x ∈ K
      · simp only [F,indicator_of_mem hxK,indicator_of_mem hxD,max_eq_left (hx0 hxD)]
      · simp only [F,indicator_of_notMem hxK,indicator_of_mem hxD,hx hxD hxK]
    · have hxK : x ∉ K := fun h => hxD (hKD h)
      simp only [F,indicator_of_notMem hxK,indicator_of_notMem hxD]
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ F G :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p hD hK hKD u huK))
      (hFzero.symm.filter_mono (ae_mono Measure.restrict_le_self))
      (fun _ => EventuallyEq.rfl))
  have hFs : support F ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (indicator_of_notMem hxK _)
  have hFc : HasCompactSupport F := HasCompactSupport.intro hK
    (fun x hx => notMem_support.mp (fun hy => hx (hFs hy)))
  have hFu : F =ᵐ[volume.restrict D] u.toFun := by
    filter_upwards [hFzero.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hD.measurableSet] with x hx hxD
    exact hx.trans (indicator_of_mem hxD _)
  have hGu (i : Fin n) : (fun x => G x i) =ᵐ[volume.restrict D] (fun x => u.grad x i) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
    exact indicator_of_mem hxD _
  obtain ⟨δ,hδ,hbuffer⟩ := hK.exists_cthickening_subset_open hD hKD
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun k =>
    ⟨min δ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val,
      lt_min hδ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property⟩
  have hr : Tendsto (fun k => (r k).val) atTop (𝓝 0) := by
    simpa only [min_eq_right hδ.le] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).min
        PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
  let a : ℕ → PParabolic.Space n → ℝ := fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F
  have hconv (q : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : MemLp f q.q volume) :
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f x-f x) q.q volume) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub q hf
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (r k)) hr
      (fun k _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hx)
  refine ⟨a,?_,?_,?_,?_⟩
  · intro k
    refine ⟨PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hFp _,
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k)).convolution (lsmul ℝ ℝ) hFc,
      (PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening hFs (r k)).trans
        ((Metric.cthickening_mono (min_le_left _ _) K).trans hbuffer),?_⟩
    intro x
    apply integral_nonneg
    intro y
    exact mul_nonneg (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r k) y)
      (indicator_nonneg (fun _ _ => le_max_right _ _) _)
  · let q : PParabolic.Exponent := ⟨2,by norm_num⟩
    have ht := hconv q (by simpa only [q,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using hF2)
    have htD := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ D)
    apply htD.congr
    intro k
    simp only [q,PParabolic.Exponent.q,ENNReal.ofReal_ofNat]
    apply eLpNorm_congr_ae
    filter_upwards [hFu] with x hx
    change PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) F x-F x = a k x-u x
    rw [hx]
  · have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv p hFp)
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ D)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hFu] with x hx
    rw [hx]
  · intro i
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv p (hG i))
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ D)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hGu i] with x hx
    rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hFp (hweak i),hx]
end Wiener
