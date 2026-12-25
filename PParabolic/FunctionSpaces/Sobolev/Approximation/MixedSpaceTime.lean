/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.Density.Convolution

import PParabolic.Analysis.TestFunctions.ProductCutoffs
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Analysis.SmoothCompactApproximation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedZeroTrace
import PParabolic.Equation.Analysis.SmoothApproximation.JointTimeDerivative
import PParabolic.Analysis.SmoothApproximation.InwardLocalUniform
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Mixed space-time approximation for Sobolev slices and weak time derivatives. -/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace PParabolic.FunctionSpaces

private theorem compact_interior_mollification {n : ℕ} (p : PParabolic.Exponent)
    {U K : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (F : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → ℝ)
    (hFsupp : Function.support F ⊆ K)
    (hF : MemLp F p.q volume) (hF2 : MemLp F 2 volume)
    (hG : MemLp G p.q volume) (hH : MemLp H 1 volume)
    (hspace : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient F G)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, F z * fderiv ℝ φ z (0,1)) = -(∫ z, H z * φ z))
    (hFcont : ContinuousOn F U) :
    ∃ L : Set (PParabolic.Space n × ℝ),
      ∃ a : ℕ → PParabolic.Space n × ℝ → ℝ,
        IsCompact L ∧ L ⊆ U ∧
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
          tsupport (a k) ⊆ L) ∧
        Tendsto (fun k => eLpNorm (fun z => a k z - F z) p.q volume) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm
          (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a k) z - G z)
          p.q volume) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (a k) z (0,1) - H z) 1 volume)
          atTop (𝓝 0) ∧
        ∀ W : Set (PParabolic.Space n × ℝ), IsCompact W → W ⊆ U →
          TendstoUniformlyOn a F atTop W := by
  classical
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  have hKc : IsCompact (e '' K) := hK.image e.continuous
  have hΩ : IsOpen (e '' interior L) := e.toHomeomorph.isOpenMap _ isOpen_interior
  obtain ⟨δ,hδ,hδΩ⟩ := hKc.exists_cthickening_subset_open hΩ (image_mono hKL)
  have hδU : Metric.cthickening δ (e '' K) ⊆ e '' U :=
    hδΩ.trans (image_mono (interior_subset.trans hLU))
  let a : ℕ → PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence F δ hδ
  have ha (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_contDiff_compact
      p K F hK hFsupp hF δ hδ k
  have hasupp (k : ℕ) : tsupport (a k) ⊆ L :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_support
      (interior L) K isOpen_interior hK hKL F hFsupp δ hδ hδΩ k).trans interior_subset
  let fc : PParabolic.Space (n+1) → ℝ := fun y => F (e.symm y)
  let gc : PParabolic.Space (n+1) → PParabolic.HilbertVec n := fun y => G (e.symm y)
  let hc : PParabolic.Space (n+1) → ℝ := fun y => H (e.symm y)
  have hfcm : MemLp fc p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hF
  have hgcm : MemLp gc p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hG
  have hhcm : MemLp hc 1 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hH
  have hr : Tendsto
      (fun k => (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k).val)
      atTop (𝓝 0) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius_tendsto δ hδ
  have hgradFormula (k : ℕ) (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a k) z =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)
          gc (e z) := by
    change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) fc (e y)) z = _
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback
      p hF2 hG hspace (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) z
  have htimeFormula (k : ℕ) (z : PParabolic.Space n × ℝ) :
      fderiv ℝ (a k) z (0,1) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)
          hc (e z) := by
    simpa only [a, PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hc, e,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using
      PParabolic.Equation.Internal.testTimeDerivative_jointSmooth_of_distributional_identity
        p hF htime
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) z
  have hvalue : Tendsto (fun k => eLpNorm (fun z => a k z - F z) p.q volume) atTop (𝓝 0) := by
    simpa only [a] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_tendsto_value
        p hF δ hδ
  have hgradC : Tendsto (fun k => eLpNorm
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc y - gc y)
      p.q volume) atTop (𝓝 0) := by
    apply PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hgcm
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)) hr
      (fun k _y hy => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hy)
  have hgrad : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a k) z - G z)
      p.q volume) atTop (𝓝 0) := by
    apply hgradC.congr
    intro k
    have hm := PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgcm
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := p.q) (hm.aestronglyMeasurable.sub hgcm.aestronglyMeasurable)
    change eLpNorm
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc (e z) - gc (e z))
      p.q volume = _ at he
    have hEq : (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (a k) z - G z) =
        fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) gc (e z) - gc (e z) := by
      funext z
      rw [hgradFormula]
      simp [gc, e]
    rw [hEq]
    exact he.symm
  have htimeC : Tendsto (fun k => eLpNorm
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hc y - hc y)
      1 volume) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub_l1 hhcm
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)) hr
      (fun k _y hy => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hy)
  have htime' : Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (a k) z (0,1) - H z) 1 volume)
      atTop (𝓝 0) := by
    apply htimeC.congr
    intro k
    have hm := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hhcm
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := 1) (hm.aestronglyMeasurable.sub hhcm.aestronglyMeasurable)
    change eLpNorm
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hc (e z) - hc (e z))
      1 volume = _ at he
    have hEq : (fun z => fderiv ℝ (a k) z (0,1) - H z) =
        fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hc (e z) - hc (e z) := by
      funext z
      rw [htimeFormula]
      simp [hc, e]
    rw [hEq]
    exact he.symm
  have hUc : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hFccont : ContinuousOn fc (e '' U) := by
    exact hFcont.comp e.symm.continuous.continuousOn (by
      intro y hy
      rcases hy with ⟨z,hz,rfl⟩
      simpa only [e.symm_apply_apply] using hz)
  refine ⟨L,a,hL,hLU,?_,hvalue,hgrad,htime',?_⟩
  · intro k
    exact ⟨(ha k).1,(ha k).2,hasupp k⟩
  · intro W hW hWU
    have hWc : IsCompact (e '' W) := hW.image e.continuous
    have hWcU : e '' W ⊆ e '' U := image_mono hWU
    have hunifC : TendstoUniformlyOn
        (fun k y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) fc y)
        fc atTop (e '' W) :=
      PParabolic.Analysis.Internal.tendstoUniformlyOn_smooth_of_continuousOn hfcm hUc hWc hWcU
        hFccont hr
    have hunif : TendstoUniformlyOn a F atTop W := by
      rw [Metric.tendstoUniformlyOn_iff] at hunifC ⊢
      intro ε hε
      filter_upwards [hunifC ε hε] with k hk
      intro z hz
      have hz' : e z ∈ e '' W := ⟨z,hz,rfl⟩
      have he := hk (e z) hz'
      simpa only [a, PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth, fc, e,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he
    exact hunif
private theorem remainder_slice_w10p {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toW1pFunction.toFun = (fun x => (1 - η x) * u.toW1pFunction.toFun x) ∧
      w.toW1pFunction.grad = (fun x i =>
        (1 - η x) * u.toW1pFunction.grad x i -
          u.toW1pFunction.toFun x * fderiv ℝ η x
            (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  let z := PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul
    p hD u.toW1pFunction η hη hηc
  have hz : ∀ᵐ x ∂volume.restrict D, x ∉ tsupport η → z.toFun x = 0 := by
    filter_upwards [] with x hx
    change η x * u.toW1pFunction.toFun x = 0
    rw [image_eq_zero_of_notMem_tsupport hx]
    simp
  obtain ⟨v, hv⟩ :=
    PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
      p hD hηc hηD z hz
  obtain ⟨w, hw, hgw⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub hD p u v
  refine ⟨w, ?_, ?_⟩
  · rw [hw, hv]
    funext x
    simp [z, PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul]
    ring
  · rw [hgw, hv]
    funext x
    funext i
    simp [z, PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul]
    ring
private theorem interior_slice_w10p {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toW1pFunction.toFun = (fun x => η x * u.toW1pFunction.toFun x) ∧
      w.toW1pFunction.grad = (fun x i =>
        η x * u.toW1pFunction.grad x i +
          u.toW1pFunction.toFun x * fderiv ℝ η x
            (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  let z := PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul
    p hD u.toW1pFunction η hη hηc
  have hz : ∀ᵐ x ∂volume.restrict D, x ∉ tsupport η → z.toFun x = 0 := by
    filter_upwards [] with x hx
    change η x * u.toW1pFunction.toFun x = 0
    rw [image_eq_zero_of_notMem_tsupport hx]
    simp
  obtain ⟨w, hw⟩ :=
    PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
      p hD hηc hηD z hz
  refine ⟨w, ?_, ?_⟩
  · rw [hw]
    rfl
  · rw [hw]
    rfl
private theorem remainder_mixed_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : MemLp h 2 (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    (hη01 : ∀ x, η x ∈ Icc 0 1)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    ∃ a c : ℝ, ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
      b < a ∧ a < c ∧ c < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D ×ˢ Icc a c) ∧
      Tendsto (fun k => eLpNorm (fun z => v k z - (1 - η z.1) * f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) -
          ((1 - η z.1) * g z i - f z * fderiv ℝ η z.1
            (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (v k) z (0,1) -
        (1 - η z.1) * h z) 1 (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict U
  let χ : PParabolic.Space n × ℝ → ℝ := fun z => 1 - η z.1
  let F : PParabolic.Space n × ℝ → ℝ := fun z => χ z * f z
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.HilbertVec.ofVec (fun i => χ z * g z i - f z *
      fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
  let H : PParabolic.Space n × ℝ → ℝ := fun z => χ z * h z
  have hUbd : Bornology.IsBounded U := hDb.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUbd.measure_lt_top.ne
  have hχcont : Continuous χ := (continuous_const.sub (hη.continuous.comp continuous_fst))
  have hχ01 (z : PParabolic.Space n × ℝ) : χ z ∈ Icc 0 1 := by
    constructor <;> dsimp [χ] <;> have := hη01 z.1 <;> simp only [Set.mem_Icc] at this <;> linarith
  have hχtop : MemLp χ ∞ μ := memLp_top_of_bound hχcont.aestronglyMeasurable.restrict 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
      exact (hχ01 z).2)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hF : MemLp F p.q μ := by
    have ht : MemLp (fun z => χ z * f z) p.q μ :=
      hχtop.fun_mul hf
    simpa only [F] using ht
  have hh1 : Integrable h μ := by
    exact memLp_one_iff_integrable.mp (hh.mono_exponent (by norm_num))
  have hH : Integrable H μ := by
    have htmp : Integrable (fun z => h z * χ z) μ := hh1.mul_bdd
      hχcont.aestronglyMeasurable.restrict (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
        exact (hχ01 z).2)
    simpa only [H, χ, mul_comm] using htmp
  have hG : MemLp G p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    let d : PParabolic.Space n → ℝ := fun x =>
      fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hdcont : Continuous d :=
      (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdc : HasCompactSupport d := hηc.fderiv_apply ℝ
      (PParabolic.FunctionSpaces.Internal.basisVec i)
    obtain ⟨C,hC⟩ := hdcont.norm.bddAbove_range_of_hasCompactSupport hdc.norm
    have hdtop : MemLp (fun z : PParabolic.Space n × ℝ => d z.1) ∞ μ :=
      memLp_top_of_bound ((hdcont.comp continuous_fst).aestronglyMeasurable.restrict) (C+1)
        (Eventually.of_forall fun z => by
          have hb := hC (mem_range_self z.1)
          change ‖d z.1‖ ≤ C + 1
          linarith)
    have hgχ : MemLp (fun z => χ z * g z i) p.q μ := by
      have ht : MemLp (fun z => χ z • g z i) p.q μ :=
        hχtop.smul (hg.eval_piLp i)
      simpa only [smul_eq_mul] using ht
    have hfd : MemLp (fun z => f z * d z.1) p.q μ := by
      simpa only [mul_comm] using hdtop.fun_mul hf
    change MemLp (fun z => χ z * g z i - f z * d z.1) p.q μ
    exact hgχ.sub hfd
  have hbound : ∀ᵐ z ∂μ, |F z| ≤ M := by
    filter_upwards [hfM] with z hz
    have hχz := hχ01 z
    simpa only [F, χ, abs_mul, abs_of_nonneg hχz.1] using
      (mul_le_mul_of_nonneg_right hχz.2 (abs_nonneg (f z))).trans (by simpa using hz)
  obtain ⟨a,c,hba,hac,hcT,hfs⟩ := htsupport
  have hFs : ∀ᵐ z ∂μ, z.2 ∉ Icc a c → F z = 0 := by
    filter_upwards [hfs] with z hz hztime
    simp only [F, χ, hz hztime, mul_zero]
  have hSlices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => F (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hs := (ae_restrict_iff' measurableSet_Ioo).mp hslices
    filter_upwards [hs] with t ht
    intro htI
    obtain ⟨u,hu,hgu⟩ := ht htI
    obtain ⟨w,hwv,hwg⟩ := remainder_slice_w10p p hD η hη hηc hηD u
    refine ⟨w, ?_, ?_⟩
    · filter_upwards [hu] with x hx
      change χ (x,t) * f (x,t) = w.toW1pFunction.toFun x
      rw [hx,hwv]
    · filter_upwards [hu,hgu] with x hx hgx
      apply PiLp.ext
      intro i
      change χ (x,t) * g (x,t) i - f (x,t) *
        fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hgx, hx, hwg]
  have htimeF : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ z, F z * fderiv ℝ φ z (0,1) ∂μ) = -(∫ z, H z * φ z ∂μ) := by
    intro φ hφ hcφ hsφ
    simpa only [F, H, χ, U, μ] using
      PParabolic.Analysis.spaceCutoff_time_identity η hη htime φ hφ hcφ hsφ
  obtain ⟨a',c',v,hba',hac',hcT',hv,hvf,hvg,hvh,_⟩ :=
    PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation
      p hD hDb b T hbt F G H M hM hF hG hH hbound hSlices
      ⟨a,c,hba,hac,hcT,hFs⟩ htimeF
  refine ⟨a',c',v,hba',hac',hcT',?_,?_,?_,hvh⟩
  · intro k
    exact ⟨(hv k).1,(hv k).2.1,(hv k).2.2.1⟩
  · simpa only [F,χ,μ,U] using hvf
  · intro i
    simpa only [G,χ,μ,U] using hvg i
private theorem continuous_zero_off_time_slab {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : ContinuousOn f U)
    {a c : ℝ}
    (hzero : ∀ᵐ z ∂volume.restrict U, z.2 ∉ Icc a c → f z = 0) :
    ∀ z ∈ U, z.2 ∉ Icc a c → f z = 0 := by
  let V := U \ (Set.univ ×ˢ Icc a c)
  have hV : IsOpen V := hU.inter (isClosed_univ.prod isClosed_Icc).isOpen_compl
  have hae : f =ᵐ[volume.restrict V] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset : V ⊆ U) hzero,
      ae_restrict_mem hV.measurableSet] with z hz hzV
    exact hz (fun hzc => hzV.2 ⟨mem_univ _,hzc⟩)
  have heq : EqOn f (fun _ => (0 : ℝ)) V :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae hV (hf.mono (sdiff_subset)) continuousOn_const
  intro z hzU hzt
  exact heq ⟨hzU,fun hzI => hzt hzI.2⟩
private theorem interior_mixed_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (_hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : MemLp h 2 (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
        z.2 ∉ Icc a c → f z = 0)
    (hfcont : ContinuousOn f (D ×ˢ Ioo b T))
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0,1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T)))
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    (hη01 : ∀ x, η x ∈ Icc 0 1) :
    ∃ L : Set (PParabolic.Space n × ℝ),
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        IsCompact L ∧ L ⊆ D ×ˢ Ioo b T ∧
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
          tsupport (v k) ⊆ L) ∧
        Tendsto (fun k => eLpNorm
          (fun z => v k z - η z.1 * f z) p.q
          (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
        (∀ i : Fin n, Tendsto (fun k => eLpNorm
          (fun z => fderiv ℝ (v k) z
            (PParabolic.FunctionSpaces.Internal.basisVec i,0) -
            (η z.1 * g z i + f z * fderiv ℝ η z.1
              (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q
          (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
        Tendsto (fun k => eLpNorm
          (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k) z -
            PParabolic.HilbertVec.ofVec (fun i =>
              η z.1 * g z i + f z * fderiv ℝ η z.1
                (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q
          (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm
          (fun z => fderiv ℝ (v k) z (0,1) - η z.1 * h z) 1
          (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
        ∀ W : Set (PParabolic.Space n × ℝ), IsCompact W →
          W ⊆ D ×ˢ Ioo b T → TendstoUniformlyOn v
            (fun z => η z.1 * f z) atTop W := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict U
  let F₀ : PParabolic.Space n × ℝ → ℝ := fun z => η z.1 * f z
  let G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.HilbertVec.ofVec (fun i => η z.1 * g z i + f z *
      fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
  let H₀ : PParabolic.Space n × ℝ → ℝ := fun z => η z.1 * h z
  obtain ⟨a,c,hba,hac,hcT,hfs⟩ := htsupport
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hUbd : Bornology.IsBounded U := hDb.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUbd.measure_lt_top.ne
  let χ : PParabolic.Space n × ℝ → ℝ := fun z => η z.1
  have hχcont : Continuous χ := hη.continuous.comp continuous_fst
  have hχ01 (z : PParabolic.Space n × ℝ) : χ z ∈ Icc 0 1 := hη01 z.1
  have hχtop : MemLp χ ∞ μ := memLp_top_of_bound
    hχcont.aestronglyMeasurable.restrict 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
      exact (hχ01 z).2)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hF₀mem : MemLp F₀ p.q μ := by
    have ht : MemLp (fun z => χ z * f z) p.q μ :=
      hχtop.fun_mul hf
    simpa only [F₀,χ] using ht
  have hηderivtop (i : Fin n) : MemLp
      (fun z : PParabolic.Space n × ℝ =>
        fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) ∞ μ := by
    let d : PParabolic.Space n → ℝ := fun x =>
      fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hdcont : Continuous d :=
      (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdc : HasCompactSupport d := hηc.fderiv_apply ℝ
      (PParabolic.FunctionSpaces.Internal.basisVec i)
    obtain ⟨C,hC⟩ := hdcont.norm.bddAbove_range_of_hasCompactSupport hdc.norm
    apply memLp_top_of_bound
      ((hdcont.comp continuous_fst).aestronglyMeasurable.restrict) (C+1)
    exact Eventually.of_forall fun z => by
      have hb := hC (mem_range_self z.1)
      change ‖d z.1‖ ≤ C+1
      linarith
  have hG₀mem : MemLp G₀ p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    have hηg : MemLp (fun z => η z.1 * g z i) p.q μ := by
      have ht : MemLp (fun z => χ z • g z i) p.q μ :=
        hχtop.smul (hg.eval_piLp i)
      simpa only [smul_eq_mul,χ] using ht
    have hfd' : MemLp (fun z =>
        fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) * f z) p.q μ :=
      (hηderivtop i).fun_mul hf
    have hfd : MemLp (fun z => f z *
        fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ := by
      simpa only [mul_comm] using hfd'
    change MemLp (fun z => η z.1 * g z i + f z *
      fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q μ
    exact hηg.add hfd
  have hh₁ : Integrable h μ :=
    memLp_one_iff_integrable.mp (hh.mono_exponent (by norm_num))
  have hH₀ : Integrable H₀ μ := by
    have ht := hh₁.mul_bdd hχcont.aestronglyMeasurable.restrict
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
        exact (hχ01 z).2)
    simpa only [H₀,χ,mul_comm] using ht
  let K : Set (PParabolic.Space n × ℝ) := tsupport η ×ˢ Icc a c
  have hK : IsCompact K := hηc.prod isCompact_Icc
  have hKU : K ⊆ U := by
    intro z hz
    exact ⟨hηD hz.1,⟨hba.trans_le hz.2.1,hz.2.2.trans_lt hcT⟩⟩
  have hzero := continuous_zero_off_time_slab hU hfcont hfs
  let F : PParabolic.Space n × ℝ → ℝ := K.indicator F₀
  have hFeq (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : F z = F₀ z := by
    by_cases ht : z.2 ∈ Icc a c
    · by_cases hx : z.1 ∈ tsupport η
      · exact indicator_of_mem (show z ∈ K from ⟨hx,ht⟩) _
      · have hηz : η z.1 = 0 := image_eq_zero_of_notMem_tsupport hx
        have hnot : z ∉ K := fun hk => hx hk.1
        rw [show F z = 0 from indicator_of_notMem hnot _]
        simp [F₀,hηz]
    · have hfz := hzero z hz ht
      have hzK : z ∉ K := fun hk => ht hk.2
      simp [F,F₀,K,indicator_of_notMem hzK,hfz]
  have hFae : F =ᵐ[volume] U.indicator F₀ := by
    filter_upwards [] with z
    by_cases hz : z ∈ U
    · simp only [indicator_of_mem hz]
      exact hFeq z hz
    · have hzK : z ∉ K := fun hk => hz (hKU hk)
      simp only [F,K,indicator_of_notMem hzK,U,indicator_of_notMem hz]
  have hFmem : MemLp F p.q volume :=
    (memLp_congr_ae hFae).2 ((memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hF₀mem)
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hF₀measK : AEStronglyMeasurable F₀ (volume.restrict K) :=
    hF₀mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hF₀boundK : ∀ᵐ z ∂volume.restrict K, ‖F₀ z‖ ≤ M := by
    have hb := ae_restrict_of_ae_restrict_of_subset hKU hfM
    filter_upwards [hb] with z hz
    change ‖η z.1 * f z‖ ≤ M
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hη01 z.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg (f z)) (hη01 z.1).2).trans hz
  have hF₀two : MemLp F₀ 2 (volume.restrict K) :=
    (memLp_top_of_bound hF₀measK M hF₀boundK).mono_exponent (by norm_num)
  have hF2 : MemLp F 2 volume := by
    simpa only [F] using
      ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hF₀two)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := U.indicator G₀
  have hGmem : MemLp G p.q volume :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hG₀mem
  have hHmem : MemLp (U.indicator H₀) 1 volume := memLp_one_iff_integrable.mpr
    ((integrable_indicator_iff hU.measurableSet).2 hH₀)
  have hF₀strip : ∀ᵐ z ∂μ, z.2 ∉ Icc a c → F₀ z = 0 := by
    filter_upwards [hfs] with z hz hztime
    simp [F₀,hz hztime]
  have hSlices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => F₀ (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => G₀ (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hs := (ae_restrict_iff' measurableSet_Ioo).mp hslices
    filter_upwards [hs] with t ht
    intro htI
    obtain ⟨u,hu,hgu⟩ := ht htI
    obtain ⟨w,hwv,hwg⟩ := interior_slice_w10p p hD η hη hηc hηD u
    refine ⟨w,?_,?_⟩
    · filter_upwards [hu] with x hx
      change η x * f (x,t) = w.toW1pFunction.toFun x
      rw [hx,hwv]
    · filter_upwards [hu,hgu] with x hx hgx
      apply PiLp.ext
      intro i
      change η x * g (x,t) i + f (x,t) *
        fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hgx,hx,hwg]
  have hspace₀ := PParabolic.Equation.Internal.spatial_distribution_zeroExtension_of_zeroTrace_slices
    p hD b T hF₀mem hG₀mem hSlices
  have hspace : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient F G := by
    intro i φ hφ hcφ
    calc
      (∫ z, F z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
          ∫ z, U.indicator F₀ z * fderiv ℝ φ z
            (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
        apply integral_congr_ae
        filter_upwards [hFae] with z hz
        rw [hz]
      _ = -(∫ z, U.indicator G₀ z i * φ z) := hspace₀ i φ hφ hcφ
      _ = -(∫ z, G z i * φ z) := by rfl
  have hξ : ContDiff ℝ (⊤ : ℕ∞) (fun x => 1-η x) := contDiff_const.sub hη
  have htime₀ : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ z, F₀ z * fderiv ℝ φ z (0,1) ∂μ) =
        -(∫ z, H₀ z * φ z ∂μ) := by
    intro φ hφ hcφ hsφ
    have he := PParabolic.Analysis.spaceCutoff_time_identity (fun x => 1-η x) hξ htime φ hφ hcφ hsφ
    calc
      (∫ z, F₀ z * fderiv ℝ φ z (0,1) ∂μ) =
          ∫ z, ((1-(1-η z.1))*f z) * fderiv ℝ φ z (0,1)
            ∂volume.restrict U := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [F₀,μ,U]
        ring
      _ = -(∫ z, ((1-(1-η z.1))*h z)*φ z
            ∂volume.restrict U) := he
      _ = -(∫ z, H₀ z * φ z ∂μ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [H₀,μ,U]
        ring
  have htimeGlobal₀ := PParabolic.Equation.Internal.compact_time_weak_derivative_zeroExtension
    p hD b T a c hba hac.le hcT hF₀mem hH₀ hF₀strip htime₀
  have htimeGlobal : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, F z * fderiv ℝ φ z (0,1)) =
        -(∫ z, U.indicator H₀ z * φ z) := by
    intro φ hφ hcφ
    calc
      (∫ z, F z * fderiv ℝ φ z (0,1)) =
          ∫ z, U.indicator F₀ z * fderiv ℝ φ z (0,1) := by
        apply integral_congr_ae
        filter_upwards [hFae] with z hz
        rw [hz]
      _ = -(∫ z, U.indicator H₀ z * φ z) := htimeGlobal₀ φ hφ hcφ
  have hF₀cont : ContinuousOn F₀ U :=
    (hη.continuous.comp continuous_fst).continuousOn.mul hfcont
  have hFcont : ContinuousOn F U := by
    apply hF₀cont.congr
    intro z hz
    exact hFeq z hz
  have hFsupp : Function.support F ⊆ K := by
    intro z hz
    by_contra hzk
    exact hz (indicator_of_notMem hzk _)
  obtain ⟨L,v,hL,hLU,hv,hvf,hvg,hvh,hunif⟩ :=
    compact_interior_mollification p hU hK hKU F G (U.indicator H₀)
      hFsupp hFmem hF2 hGmem hHmem hspace htimeGlobal hFcont
  have hFlocal : F =ᵐ[μ] F₀ := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hFeq z hz
  have hGlocal : G =ᵐ[μ] G₀ := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simp only [G,indicator_of_mem hz]
  have hHlocal : U.indicator H₀ =ᵐ[μ] H₀ := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simp only [indicator_of_mem hz]
  have hvalue : Tendsto (fun k => eLpNorm
      (fun z => v k z-F₀ z) p.q μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm (fun z => v k z-F z) p.q μ)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvf
        (fun _ => zero_le)
      exact fun k => eLpNorm_restrict_le _ _ _ _
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hFlocal)
  have hgrad : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k) z -
        G₀ z) p.q μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k) z -
          G z) p.q μ) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvg
        (fun _ => zero_le)
      exact fun k => eLpNorm_restrict_le _ _ _ _
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hGlocal)
  have htime' : Tendsto (fun k => eLpNorm
      (fun z => fderiv ℝ (v k) z (0,1)-H₀ z) 1 μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (0,1)-U.indicator H₀ z) 1 μ)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvh
        (fun _ => zero_le)
      exact fun k => eLpNorm_restrict_le _ _ _ _
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hHlocal)
  refine ⟨L,v,hL,hLU,hv,hvalue,?_,hgrad,htime',?_⟩
  · intro i
    have hle (k : ℕ) : eLpNorm
        (fun z => fderiv ℝ (v k) z
          (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G₀ z i) p.q μ ≤
        eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (v k) z-G₀ z) p.q μ := by
      have hvG : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k)) p.q μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
          (hv k).1 (hv k).2.1 p.q μ
      apply eLpNorm_mono (((hvG.sub hG₀mem).eval_piLp i).aestronglyMeasurable)
      intro z
      exact PiLp.norm_apply_le
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k) z-G₀ z) i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => zero_le) hle
  · intro W hW hWU
    have hu := hunif W hW hWU
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with k hk
    intro z hz
    have heq := hFeq z (hWU hz)
    simpa only [heq] using hk z hz
private theorem mixed_derivatives_zero_off_time_slab {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b T a c : ℝ)
    (hba : b < a) (hac : a < c) (hcT : c < T)
    {f : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {h : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : MemLp h 2 (volume.restrict (D ×ˢ Ioo b T)))
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hfs : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
      z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0,1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → g z = 0) ∧
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → h z = 0) := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict U
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hUbd : Bornology.IsBounded U := hDb.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUbd.measure_lt_top.ne
  let F := U.indicator f
  let G := U.indicator g
  let H := U.indicator h
  have hFmem : MemLp F p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hf
  have hGmem : MemLp G p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hg
  have hHmem : MemLp H 1 volume := memLp_one_iff_integrable.mpr
    ((integrable_indicator_iff hU.measurableSet).2
      (memLp_one_iff_integrable.mp (hh.mono_exponent (by norm_num))))
  have hFs : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → F z = 0 := by
    have hs := (ae_restrict_iff' hU.measurableSet).mp hfs
    filter_upwards [hs] with z hz hztime
    by_cases hzU : z ∈ U
    · rw [show F z = f z from indicator_of_mem hzU _]
      exact hz hzU hztime
    · exact indicator_of_notMem hzU _
  have hspace := PParabolic.Equation.Internal.spatial_distribution_zeroExtension_of_zeroTrace_slices
    p hD b T hf hg hslices
  have htimeGlobal := PParabolic.Equation.Internal.compact_time_weak_derivative_zeroExtension
    p hD b T a c hba hac.le hcT hf
    (memLp_one_iff_integrable.mp (hh.mono_exponent (by norm_num))) hfs htime
  have hGzero (i : Fin n) : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → G z i = 0 := by
    have hFs' : ∀ᵐ z ∂volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ)),
        z ∉ Set.univ ×ˢ Icc a c → F z = 0 := by
      simp only [Measure.restrict_univ]
      filter_upwards [hFs] with z hz hzt
      exact hz (fun ht => hzt ⟨mem_univ _,ht⟩)
    have he := PParabolic.Analysis.Internal.weak_directional_derivative_zero_off_closed
      isOpen_univ (isClosed_univ.prod isClosed_Icc)
      (PParabolic.FunctionSpaces.Internal.basisVec i,0) hFs'
      (((hGmem.eval_piLp i).locallyIntegrable Fact.out).locallyIntegrableOn univ)
      (by
        intro φ hφ hcφ _
        simpa only [Measure.restrict_univ] using hspace i φ hφ hcφ)
    simp only [Measure.restrict_univ] at he
    filter_upwards [he] with z hz ht
    exact hz (fun hzK => ht hzK.2)
  have hGzero' : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → G z = 0 := by
    filter_upwards [Filter.eventually_all.2 hGzero] with z hz hzt
    apply PiLp.ext
    intro i
    exact hz i hzt
  have hHzero : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → H z = 0 := by
    have hHs' : ∀ᵐ z ∂volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ)),
        z ∉ Set.univ ×ˢ Icc a c → F z = 0 := by
      simp only [Measure.restrict_univ]
      filter_upwards [hFs] with z hz hzt
      exact hz (fun ht => hzt ⟨mem_univ _,ht⟩)
    have hHloc : LocallyIntegrableOn H Set.univ volume := by
      exact ((hHmem.locallyIntegrable
        (by norm_num : 1 ≤ (1 : ℝ≥0∞))).locallyIntegrableOn Set.univ)
    have he := PParabolic.Analysis.Internal.weak_directional_derivative_zero_off_closed
      (U := Set.univ) (K := Set.univ ×ˢ Icc a c) isOpen_univ
      (isClosed_univ.prod isClosed_Icc) (f := F) (d := H) (0,1) hHs'
      hHloc
      (by
        intro φ hφ hcφ _
        simpa only [Measure.restrict_univ] using htimeGlobal φ hφ hcφ)
    simp only [Measure.restrict_univ] at he
    filter_upwards [he] with z hz ht
    exact hz (fun hzK => ht hzK.2)
  constructor
  · have hloc : ∀ᵐ z ∂μ, z.2 ∉ Icc a c → G z = 0 :=
      ae_restrict_of_ae hGzero'
    filter_upwards [hloc,ae_restrict_mem hU.measurableSet] with z hz hzU hztime
    have hgz := hz hztime
    rwa [show G z = g z from indicator_of_mem hzU _] at hgz
  · have hloc : ∀ᵐ z ∂μ, z.2 ∉ Icc a c → H z = 0 :=
      ae_restrict_of_ae hHzero
    filter_upwards [hloc,ae_restrict_mem hU.measurableSet] with z hz hzU hztime
    have hhz := hz hztime
    rwa [show H z = h z from indicator_of_mem hzU _] at hhz
/-- The mixed approximation on a general bounded open spatial domain, with
one common compact time slab and one sequence converging in all requested
norms and locally uniformly. -/
theorem exists_smooth_mixed_space_time_approximation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : MemLp h 2 (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
        (fun x => g (x,t)) =ᵐ[volume.restrict D]
          fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T),
        z.2 ∉ Icc a c → f z = 0)
    (hfcont : ContinuousOn f (D ×ˢ Ioo b T))
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1)
        ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    ∃ a c : ℝ, ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
      b < a ∧ a < c ∧ c < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D ×ˢ Icc a c) ∧
      Tendsto (fun k => eLpNorm (fun z => v k z - f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
          - g z i) p.q (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v k) z - g z)
        p.q (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (0, 1) - h z) 1
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
        K ⊆ D ×ˢ Ioo b T → TendstoUniformlyOn v f atTop K := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict U
  have hUbd : Bornology.IsBounded U := hDb.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUbd.measure_lt_top.ne
  have hU : IsOpen U := hD.prod isOpen_Ioo
  obtain ⟨a₀,c₀,hba₀,ha₀c₀,hc₀T,hfs⟩ := htsupport
  have hfzero := continuous_zero_off_time_slab hU hfcont hfs
  obtain ⟨hgzero,hhzero⟩ := mixed_derivatives_zero_off_time_slab
    p hD hDb b T a₀ c₀ hba₀ ha₀c₀ hc₀T hf hg hh hslices hfs htime
  let A : ℝ := (b + a₀) / 2
  let C : ℝ := (c₀ + T) / 2
  have hbA : b < A := by dsimp [A]; linarith
  have hAa : A < a₀ := by dsimp [A]; linarith
  have hcC : c₀ < C := by dsimp [C]; linarith
  have hCT : C < T := by dsimp [C]; linarith
  have htimeSlab : Icc a₀ c₀ ⊆ Ioo A C := by
    intro t ht
    exact ⟨hAa.trans_le ht.1, ht.2.trans_lt hcC⟩
  obtain ⟨θ,hθ,hθc,hθsupp,hθ01,hθone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      isCompact_Icc isOpen_Ioo htimeSlab
  have hθval (t : ℝ) (ht : t ∈ Icc a₀ c₀) : θ t = 1 :=
    hθone.self_of_nhdsSet t ht
  have hθder (t : ℝ) (ht : t ∈ Icc a₀ c₀) : fderiv ℝ θ t 1 = 0 := by
    have hnear : θ =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) :=
      hθone.filter_mono (nhds_le_nhdsSet ht)
    rw [hnear.fderiv_eq]
    simp
  let K := PParabolic.Analysis.openCompactExhaustion U hU
  let W (j : ℕ) : Set (PParabolic.Space n × ℝ) := Subtype.val '' K j
  have hWcompact (j : ℕ) : IsCompact (W j) :=
    (K.isCompact j).image continuous_subtype_val
  have hWU (j : ℕ) : W j ⊆ U := by
    rintro z ⟨z',hz',rfl⟩
    exact z'.property
  let X (j : ℕ) : Set (PParabolic.Space n) := Prod.fst '' W j
  have hXcompact (j : ℕ) : IsCompact (X j) :=
    (hWcompact j).image continuous_fst
  have hXD (j : ℕ) : X j ⊆ D := by
    rintro x ⟨z,hz,rfl⟩
    exact (hWU j hz).1
  choose η η' hη hηc hηD hη' hη'c hη'D hηrange hη'range hsupp hηone hη'one using
    fun j => PParabolic.Analysis.exists_nested_spatial_cutoffs hD (hXcompact j) (hXD j)
  choose L u hLc hLU hu huval coordU ugrad uhtime uunif using
    fun j => interior_mixed_approximation p hD hDb b T hbt f g h M hM hf hg hh
      hfM hslices ⟨a₀,c₀,hba₀,ha₀c₀,hc₀T,hfs⟩ hfcont htime
      (η j) (hη j) (hηc j) (hηD j)
      (hηrange j)
  choose ar cr r hrba hrac hrcT hr hrval coordR rtime using
    fun j => remainder_mixed_approximation p hD hDb b T hbt f g h M hM hf hg hh
      hfM hslices ⟨a₀,c₀,hba₀,ha₀c₀,hc₀T,hfs⟩
      (η j) (hη j) (hηc j) (hηD j)
      (hηrange j)
      htime
  let θlift : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2
  let χ (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => 1 - η' j z.1
  let raw (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z =>
    u j k z + χ j z * r j k z
  let vStage (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z =>
    θlift z * raw j k z
  let I (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => η j z.1 * f z
  let GI (j : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    η j z.1 * g z i + f z *
      fderiv ℝ (η j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)
  let HI (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => η j z.1 * h z
  let R (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => (1 - η j z.1) * f z
  let GR (j : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    (1 - η j z.1) * g z i - f z *
      fderiv ℝ (η j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)
  let HR (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => (1 - η j z.1) * h z
  let mθ : PParabolic.Space n × ℝ → ℝ := θlift
  let mθχ (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * χ j z
  let eIval (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => u j k z - I j z
  let eRval (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => r j k z - R j z
  let vVal1 (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => mθ z * eIval j k z
  let vVal2 (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => mθχ j z * eRval j k z
  let eUgrad (j k : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    fderiv ℝ (u j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - GI j i z
  let eRgrad (j k : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    fderiv ℝ (r j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - GR j i z
  let mG1 (j : ℕ) : PParabolic.Space n × ℝ → ℝ := mθ
  let mG2 (j : ℕ) : PParabolic.Space n × ℝ → ℝ := mθχ j
  let mG3 (j : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    -(θ z.2 * fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
  let vGrad1 (j k : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    mG1 j z * eUgrad j k i z
  let vGrad2 (j k : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    mG2 j z * eRgrad j k i z
  let vGrad3 (j k : ℕ) (i : Fin n) : PParabolic.Space n × ℝ → ℝ := fun z =>
    mG3 j i z * eRval j k z
  have hθlift : ContDiff ℝ (⊤ : ℕ∞) θlift := hθ.comp contDiff_snd
  have hθliftSupport : tsupport θlift ⊆ Set.univ ×ˢ Icc A C := by
    have hpre : tsupport θlift ⊆ Prod.snd ⁻¹' tsupport θ :=
      tsupport_comp_subset_preimage θ continuous_snd
    intro z hz
    have ht := hθsupp (hpre hz)
    exact ⟨mem_univ _, ⟨ht.1.le, ht.2.le⟩⟩
  have hIplusR (j : ℕ) (z : PParabolic.Space n × ℝ) : I j z + R j z = f z := by
    simp only [I, R]
    ring
  have hthetaI (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      θlift z * I j z = I j z := by
    by_cases ht : z.2 ∈ Icc a₀ c₀
    · simp [θlift, I, hθval z.2 ht]
    · have hfz := hfzero z hz ht
      simp [θlift, I, hfz]
  have hthetaR (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      θlift z * χ j z * R j z = R j z := by
    have hchi : χ j z * R j z = R j z := by
      simpa only [χ, R] using
        PParabolic.Analysis.one_sub_mul_eq_of_tsupport_subset (η j) (η' j) (hsupp j)
          (fun x => f (x, z.2)) z.1
    by_cases ht : z.2 ∈ Icc a₀ c₀
    · simp [hchi, θlift, hθval z.2 ht]
    · have hfz := hfzero z hz ht
      simp [R, hfz]
  have hbaseValue (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      θlift z * I j z + θlift z * χ j z * R j z = f z := by
    rw [hthetaI j z hz, hthetaR j z hz, hIplusR]
  have hstageSmooth (j k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (vStage j k) := by
    dsimp [vStage, θlift, raw, χ]
    exact hθlift.mul ((hu j k).1.add
      ((contDiff_const.sub ((hη' j).comp contDiff_fst)).mul (hr j k).1))
  have hstageCompact (j k : ℕ) : HasCompactSupport (vStage j k) := by
    dsimp [vStage, θlift, raw, χ]
    exact ((hu j k).2.1.add ((hr j k).2.1).mul_left).mul_left
  have hrawSpaceSupport (j k : ℕ) :
      tsupport (raw j k) ⊆ D ×ˢ Set.univ := by
    have hsum := tsupport_add (u j k) (fun z => χ j z * r j k z)
    intro z hz
    rcases hsum hz with hzu | hzr
    · exact ⟨(hLU j ((hu j k).2.2 hzu)).1, mem_univ _⟩
    · have hrz := tsupport_mul_subset_right hzr
      exact ⟨((hr j k).2.2 hrz).1, mem_univ _⟩
  have hstageSupport (j k : ℕ) : tsupport (vStage j k) ⊆ D ×ˢ Icc A C := by
    intro z hz
    have hzt := hθliftSupport (tsupport_mul_subset_left hz)
    have hzx := hrawSpaceSupport j k (tsupport_mul_subset_right hz)
    exact ⟨hzx.1, hzt.2⟩
  have hstageUniform (j : ℕ) :
      TendstoUniformlyOn (vStage j) f atTop (W j) := by
    have hu := uunif j (W j) (hWcompact j) (hWU j)
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with k hk
    intro z hz
    have hzU : z ∈ U := hWU j hz
    have hx : z.1 ∈ X j := ⟨z, hz, rfl⟩
    have hηz : η j z.1 = 1 := (hηone j).self_of_nhdsSet z.1 hx
    have hη'z : η' j z.1 = 1 := (hη'one j).self_of_nhdsSet z.1 hx
    have hraw : raw j k z = u j k z := by simp [raw, χ, hη'z]
    have hθIval : θ z.2 * I j z = f z := by
      by_cases ht : z.2 ∈ Icc a₀ c₀
      · simp [I, hηz, hθval z.2 ht]
      · have hfz := hfzero z hzU ht
        simp [I, hfz]
    have heq : f z - vStage j k z = θ z.2 * (I j z - u j k z) := by
      dsimp [vStage, θlift]
      rw [hraw]
      calc
        f z - θ z.2 * u j k z = θ z.2 * I j z - θ z.2 * u j k z := by rw [hθIval]
        _ = θ z.2 * (I j z - u j k z) := by ring
    calc
      dist (f z) (vStage j k z) = ‖f z - vStage j k z‖ := by rw [dist_eq_norm]
      _ = |θ z.2| * dist (u j k z) (I j z) := by
        rw [heq, norm_mul, Real.norm_eq_abs, dist_eq_norm, norm_sub_rev]
      _ ≤ dist (u j k z) (I j z) := by
        apply mul_le_of_le_one_left (dist_nonneg)
        rw [abs_of_nonneg (hθ01 z.2).1]
        exact (hθ01 z.2).2
      _ < ε := by simpa [dist_comm] using hk z hz
  have hχrange (j : ℕ) (z : PParabolic.Space n × ℝ) : χ j z ∈ Icc 0 1 := by
    constructor <;> dsimp [χ] <;> have hx := hη'range j z.1 <;>
      simp only [Set.mem_Icc] at hx <;> linarith
  have hmθbound (z : PParabolic.Space n × ℝ) : |mθ z| ≤ 1 := by
    dsimp [mθ, θlift]
    rw [abs_of_nonneg (hθ01 z.2).1]
    exact (hθ01 z.2).2
  have hmθχbound (j : ℕ) (z : PParabolic.Space n × ℝ) : |mθχ j z| ≤ 1 := by
    dsimp [mθχ]
    rw [abs_mul, abs_of_nonneg (hθ01 z.2).1, abs_of_nonneg (hχrange j z).1]
    calc
      θ z.2 * χ j z ≤ θ z.2 * 1 :=
        mul_le_mul_of_nonneg_left (hχrange j z).2 (hθ01 z.2).1
      _ = θ z.2 := by ring
      _ ≤ 1 := (hθ01 z.2).2
  have hηdcont (j : ℕ) (i : Fin n) :
      Continuous (fun z : PParabolic.Space n × ℝ =>
        fderiv ℝ (η j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    exact ((hη j).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp continuous_fst
  have hη'dcont (j : ℕ) (i : Fin n) :
      Continuous (fun z : PParabolic.Space n × ℝ =>
        fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    exact ((hη' j).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp continuous_fst
  have hImeas (j : ℕ) : AEStronglyMeasurable (I j) μ := by
    exact (((hη j).continuous.comp continuous_fst).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  have hRmeas (j : ℕ) : AEStronglyMeasurable (R j) μ := by
    exact ((continuous_const.sub ((hη j).continuous.comp continuous_fst)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  have hHImeas (j : ℕ) : AEStronglyMeasurable (HI j) μ := by
    exact (((hη j).continuous.comp continuous_fst).aestronglyMeasurable.mul hh.aestronglyMeasurable)
  have hHRmeas (j : ℕ) : AEStronglyMeasurable (HR j) μ := by
    exact ((continuous_const.sub ((hη j).continuous.comp continuous_fst)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
  have hGImeas (j : ℕ) (i : Fin n) : AEStronglyMeasurable (GI j i) μ := by
    exact (((hη j).continuous.comp continuous_fst).aestronglyMeasurable.mul (hg.eval_piLp i).aestronglyMeasurable).add
      (hf.aestronglyMeasurable.mul (hηdcont j i).aestronglyMeasurable)
  have hGRmeas (j : ℕ) (i : Fin n) : AEStronglyMeasurable (GR j i) μ := by
    exact ((continuous_const.sub ((hη j).continuous.comp continuous_fst)).aestronglyMeasurable.mul
        (hg.eval_piLp i).aestronglyMeasurable).sub (hf.aestronglyMeasurable.mul (hηdcont j i).aestronglyMeasurable)
  have hIerrMeas (j k : ℕ) : AEStronglyMeasurable (eIval j k) μ := by
    exact ((hu j k).1.continuous.aestronglyMeasurable.restrict).sub (hImeas j)
  have hRerrMeas (j k : ℕ) : AEStronglyMeasurable (eRval j k) μ := by
    exact ((hr j k).1.continuous.aestronglyMeasurable.restrict).sub (hRmeas j)
  have hvVal1Meas (j k : ℕ) : AEStronglyMeasurable (vVal1 j k) μ := by
    exact hθlift.continuous.aestronglyMeasurable.restrict |>.mul (hIerrMeas j k)
  have hvVal2Meas (j k : ℕ) : AEStronglyMeasurable (vVal2 j k) μ := by
    have hcont : Continuous (mθχ j) := by
      dsimp [mθχ, χ]
      exact (hθ.continuous.comp continuous_snd).mul
        ((continuous_const.sub ((hη' j).continuous.comp continuous_fst)))
    exact hcont.aestronglyMeasurable.restrict |>.mul (hRerrMeas j k)
  have hvVal1 (j : ℕ) :
      Tendsto (fun k => eLpNorm (vVal1 j k) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul mθ 1 (by norm_num) hmθbound
      (hvVal1Meas j)
    simpa [eIval, I, μ] using huval j
  have hvVal2 (j : ℕ) :
      Tendsto (fun k => eLpNorm (vVal2 j k) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mθχ j) 1 (by norm_num) (hmθχbound j)
      (hvVal2Meas j)
    simpa [eRval, R, μ] using hrval j
  have hstageValueEq (j k : ℕ) :
      (fun z => vStage j k z - f z) =ᵐ[μ] (fun z => vVal1 j k z + vVal2 j k z) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hzU
    change θlift z * (u j k z + χ j z * r j k z) - f z =
      θlift z * (u j k z - I j z) + θ z.2 * χ j z * (r j k z - R j z)
    calc
      _ = θlift z * (u j k z + χ j z * r j k z) -
          (θlift z * I j z + θlift z * χ j z * R j z) := by
        rw [hbaseValue j z hzU]
      _ = _ := by ring
  have hstageValue (j : ℕ) :
      Tendsto (fun k => eLpNorm (fun z => vStage j k z - f z) p.q μ) atTop (𝓝 0) := by
    have hs := PParabolic.FunctionSpaces.tendsto_eLpNorm_add (show 1 ≤ p.q from Fact.out)
      (hvVal1Meas j) (hvVal2Meas j) (hvVal1 j) (hvVal2 j)
    apply hs.congr
    intro k
    exact eLpNorm_congr_ae (hstageValueEq j k).symm
  have huDerivMeas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable
      (fun z => fderiv ℝ (u j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) μ := by
    have hc : Continuous (fun z =>
        fderiv ℝ (u j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) :=
      ((hu j k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.aestronglyMeasurable.restrict
  have hrDerivMeas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable
      (fun z => fderiv ℝ (r j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) μ := by
    have hc : Continuous (fun z =>
        fderiv ℝ (r j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) :=
      ((hr j k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.aestronglyMeasurable.restrict
  have huGradErrMeas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable (eUgrad j k i) μ := by
    exact (huDerivMeas j k i).sub (hGImeas j i)
  have hrGradErrMeas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable (eRgrad j k i) μ := by
    exact (hrDerivMeas j k i).sub (hGRmeas j i)
  have hvGrad1Meas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable (vGrad1 j k i) μ := by
    exact hθlift.continuous.aestronglyMeasurable.restrict |>.mul (huGradErrMeas j k i)
  have hvGrad2Meas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable (vGrad2 j k i) μ := by
    have hcont : Continuous (mG2 j) := by
      dsimp [mG2, mθχ, χ]
      exact (hθ.continuous.comp continuous_snd).mul
        (continuous_const.sub ((hη' j).continuous.comp continuous_fst))
    exact hcont.aestronglyMeasurable.restrict |>.mul (hrGradErrMeas j k i)
  have hvGrad3Meas (j k : ℕ) (i : Fin n) : AEStronglyMeasurable (vGrad3 j k i) μ := by
    obtain ⟨C,hC,hbound⟩ := PParabolic.Analysis.exists_norm_fderiv_le_of_hasCompactSupport (η' j) (hη' j) (hη'c j)
      (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hcont : Continuous (mG3 j i) := by
      dsimp [mG3]
      exact (hθ.continuous.comp continuous_snd).mul (hη'dcont j i) |>.neg
    exact hcont.aestronglyMeasurable.restrict |>.mul (hRerrMeas j k)
  have hvGrad1 (j : ℕ) (i : Fin n) :
      Tendsto (fun k => eLpNorm (vGrad1 j k i) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mG1 j) 1 (by norm_num) (fun z => hmθbound z)
      (fun k => hvGrad1Meas j k i)
    simpa [vGrad1, mG1, eUgrad, GI, μ] using coordU j i
  have hvGrad2 (j : ℕ) (i : Fin n) :
      Tendsto (fun k => eLpNorm (vGrad2 j k i) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mG2 j) 1 (by norm_num) (fun z => hmθχbound j z)
      (fun k => hvGrad2Meas j k i)
    simpa [vGrad2, mG2, eRgrad, GR, μ] using coordR j i
  have hvGrad3 (j : ℕ) (i : Fin n) :
      Tendsto (fun k => eLpNorm (vGrad3 j k i) p.q μ) atTop (𝓝 0) := by
    obtain ⟨C,hC,hbound⟩ := PParabolic.Analysis.exists_norm_fderiv_le_of_hasCompactSupport (η' j) (hη' j) (hη'c j)
      (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hmG3bound (z : PParabolic.Space n × ℝ) : |mG3 j i z| ≤ C := by
      dsimp [mG3]
      rw [abs_neg, abs_mul, abs_of_nonneg (hθ01 z.2).1]
      calc
        θ z.2 * |fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤
            1 * C := mul_le_mul (hθ01 z.2).2 (hbound z.1)
              (abs_nonneg _) (by norm_num)
        _ = C := one_mul _
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mG3 j i) C hC hmG3bound
      (fun k => hvGrad3Meas j k i)
    simpa [vGrad3, eRval, R, μ] using hrval j
  have hvGrad12 (j : ℕ) (i : Fin n) : Tendsto
      (fun k => eLpNorm (fun z => vGrad1 j k i z + vGrad2 j k i z) p.q μ)
      atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.tendsto_eLpNorm_add (show 1 ≤ p.q from Fact.out)
      (hvGrad1Meas j · i) (hvGrad2Meas j · i) (hvGrad1 j i) (hvGrad2 j i)
  have hvGradParts (j : ℕ) (i : Fin n) : Tendsto
      (fun k => eLpNorm (fun z => vGrad1 j k i z + vGrad2 j k i z + vGrad3 j k i z) p.q μ)
      atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.tendsto_eLpNorm_add (show 1 ≤ p.q from Fact.out)
      (fun k => (hvGrad1Meas j k i).add (hvGrad2Meas j k i))
      (hvGrad3Meas j · i) (hvGrad12 j i) (hvGrad3 j i)
  have hbaseGrad (j : ℕ) (i : Fin n) :
      (fun z => θlift z * GI j i z + θlift z * GR j i z) =ᵐ[μ]
        (fun z => g z i) := by
    filter_upwards [hgzero, ae_restrict_mem hU.measurableSet] with z hgz hzU
    by_cases ht : z.2 ∈ Icc a₀ c₀
    · simp [GI, GR, θlift, hθval z.2 ht]
      ring
    · have hfz := hfzero z hzU ht
      have hgz' : g z i = 0 := by
        have hz0 := hgz ht
        exact congrArg (fun q : PParabolic.HilbertVec n => q i) hz0
      simp [GI, GR, hfz, hgz']
  have hcutGrad (j : ℕ) (i : Fin n) (z : PParabolic.Space n × ℝ) :
      χ j z * GR j i z - R j z *
          fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = GR j i z := by
    have h := PParabolic.Analysis.spatialDerivative_one_sub_mul_eq (η j) (η' j) (hη j) (hη' j)
        (hsupp j) f (fun y => g y i) z
        (PParabolic.FunctionSpaces.Internal.basisVec i)
    simpa [χ, GR, R, mul_comm, mul_left_comm, mul_assoc] using h
  have hrawSmooth (j k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (raw j k) :=
    (hu j k).1.add
      ((contDiff_const.sub ((hη' j).comp contDiff_fst)).mul (hr j k).1)
  have hrawGrad (j k : ℕ) (i : Fin n) (z : PParabolic.Space n × ℝ) :
      fderiv ℝ (raw j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
        fderiv ℝ (u j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) +
          χ j z * fderiv ℝ (r j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) -
          r j k z * fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hchiRCont : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ j y * r j k y) := by
      exact (contDiff_const.sub ((hη' j).comp contDiff_fst)).mul (hr j k).1
    have hsum := fderiv_add ((hu j k).1.differentiable (by simp) z)
      (hchiRCont.differentiable (by simp) z)
    have hsum' : fderiv ℝ (fun y => u j k y + χ j y * r j k y) z =
        fderiv ℝ (u j k) z + fderiv ℝ (fun y => χ j y * r j k y) z := by
      convert hsum using 1
    change fderiv ℝ (fun y => u j k y + χ j y * r j k y) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hsum']
    simp only [χ]
    simp only [add_apply]
    rw [PParabolic.Analysis.spaceCutoff_spatialDerivative_product (η' j) (hη' j) (r j k)
      (hr j k).1 z i]
    ring
  have hstageGradEq (j k : ℕ) (i : Fin n) :
      (fun z => fderiv ℝ (vStage j k) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) =ᵐ[μ]
        (fun z => vGrad1 j k i z + vGrad2 j k i z + vGrad3 j k i z) := by
    change (fun z => fderiv ℝ (fun y => θ y.2 * raw j k y) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) =ᵐ[μ]
      (fun z => vGrad1 j k i z + vGrad2 j k i z + vGrad3 j k i z)
    filter_upwards [hbaseGrad j i, ae_restrict_mem hU.measurableSet] with z hbase hzU
    have hcut := hcutGrad j i z
    have hcutθ : θ z.2 * χ j z * GR j i z -
        θ z.2 * R j z * fderiv ℝ (η' j) z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i) = θ z.2 * GR j i z := by
      calc
        _ = θ z.2 * (χ j z * GR j i z - R j z *
            fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) := by ring
        _ = _ := by rw [hcut]
    have hbaseCut : θ z.2 * GI j i z + θ z.2 * χ j z * GR j i z -
        θ z.2 * R j z * fderiv ℝ (η' j) z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i) = g z i := by
      calc
        _ = θ z.2 * GI j i z + (θ z.2 * χ j z * GR j i z -
            θ z.2 * R j z * fderiv ℝ (η' j) z.1
              (PParabolic.FunctionSpaces.Internal.basisVec i)) := by ring
        _ = θ z.2 * GI j i z + θ z.2 * GR j i z := by rw [hcutθ]
        _ = g z i := by simpa [θlift] using hbase
    rw [PParabolic.Analysis.timeCutoff_spatialDerivative_product θ hθ (raw j k) (hrawSmooth j k) z i,
      hrawGrad]
    change θlift z * (fderiv ℝ (u j k) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) +
        χ j z * fderiv ℝ (r j k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) -
        r j k z * fderiv ℝ (η' j) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) -
        g z i = _
    calc
      _ = θ z.2 * (fderiv ℝ (u j k) z
            (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - GI j i z) +
          θ z.2 * χ j z * (fderiv ℝ (r j k) z
            (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - GR j i z) +
          (-(θ z.2 * fderiv ℝ (η' j) z.1
            (PParabolic.FunctionSpaces.Internal.basisVec i))) * (r j k z - R j z) +
          (θ z.2 * GI j i z + θ z.2 * χ j z * GR j i z -
            θ z.2 * R j z * fderiv ℝ (η' j) z.1
              (PParabolic.FunctionSpaces.Internal.basisVec i) - g z i) := by
        ring
      _ = _ := by rw [hbaseCut]; ring
  have hstageCoord (j : ℕ) (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun z => fderiv ℝ (vStage j k) z
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i)
        p.q μ) atTop (𝓝 0) := by
    apply (hvGradParts j i).congr
    intro k
    exact eLpNorm_congr_ae (hstageGradEq j k i).symm
  let eUtime (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z =>
    fderiv ℝ (u j k) z (0, 1) - HI j z
  let eRtime (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z =>
    fderiv ℝ (r j k) z (0, 1) - HR j z
  let mT1 : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2
  let mT2 (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * χ j z
  let mT3 : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ θ z.2 1
  let mT4 (j : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z =>
    fderiv ℝ θ z.2 1 * χ j z
  let vTime1 (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => mT1 z * eUtime j k z
  let vTime2 (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => mT2 j z * eRtime j k z
  let vTime3 (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => mT3 z * eIval j k z
  let vTime4 (j k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun z => mT4 j z * eRval j k z
  have hbaseTime (j : ℕ) :
      (fun z => θ z.2 * HI j z + θ z.2 * χ j z * HR j z +
        fderiv ℝ θ z.2 1 * I j z + fderiv ℝ θ z.2 1 * χ j z * R j z) =ᵐ[μ]
        h := by
    filter_upwards [hhzero, ae_restrict_mem hU.measurableSet] with z hhz hzU
    by_cases ht : z.2 ∈ Icc a₀ c₀
    · have hchiR : χ j z * HR j z = HR j z := by
        simpa [χ, HR] using PParabolic.Analysis.one_sub_mul_eq_of_tsupport_subset (η j) (η' j)
          (hsupp j) (fun y => h (y, z.2)) z.1
      simp [HI, HR, I, R, hθval z.2 ht, hθder z.2 ht, hchiR]
      ring
    · have hfz := hfzero z hzU ht
      have hhz' : h z = 0 := hhz ht
      simp [I, R, HI, HR, hfz, hhz']
  have hthetaDerBound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : PParabolic.Space n × ℝ, |fderiv ℝ θ z.2 1| ≤ C := by
    let d : ℝ → ℝ := fun t => fderiv ℝ θ t 1
    have hdc : Continuous d := (hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hds : HasCompactSupport d := hθc.fderiv_apply ℝ (1 : ℝ)
    obtain ⟨B,hB⟩ := hdc.norm.bddAbove_range_of_hasCompactSupport hds.norm
    have hBnonneg : 0 ≤ B := by
      have hb := hB (Set.mem_range_self (0 : ℝ))
      have hn := norm_nonneg (d 0)
      change ‖d 0‖ ≤ B at hb
      exact le_trans hn hb
    refine ⟨B + 1, by linarith, ?_⟩
    intro z
    have hb := hB (Set.mem_range_self z.2)
    change ‖d z.2‖ ≤ B at hb
    have habs : |d z.2| ≤ B := by simpa only [Real.norm_eq_abs] using hb
    simpa [d] using le_trans habs (by linarith : B ≤ B + 1)
  obtain ⟨CT,hCTderNonneg,hθ'bound⟩ := hthetaDerBound
  have hmT1bound (z : PParabolic.Space n × ℝ) : |mT1 z| ≤ 1 := by
    simpa [mT1] using hmθbound z
  have hmT2bound (j : ℕ) (z : PParabolic.Space n × ℝ) : |mT2 j z| ≤ 1 := by
    simpa [mT2, mθχ, abs_mul] using hmθχbound j z
  have hmT3bound (z : PParabolic.Space n × ℝ) : |mT3 z| ≤ CT := hθ'bound z
  have hmT4bound (j : ℕ) (z : PParabolic.Space n × ℝ) : |mT4 j z| ≤ CT := by
    dsimp [mT4]
    rw [abs_mul]
    calc
      |fderiv ℝ θ z.2 1| * |χ j z| ≤ CT * 1 := by
        apply mul_le_mul (hθ'bound z) _ (abs_nonneg _) hCTderNonneg
        rw [abs_of_nonneg (hχrange j z).1]
        exact (hχrange j z).2
      _ = CT := by ring
  have heUtimeMeas (j k : ℕ) : AEStronglyMeasurable (eUtime j k) μ := by
    dsimp [eUtime]
    have hc : Continuous (fun z : PParabolic.Space n × ℝ =>
        fderiv ℝ (u j k) z (0,1)) :=
      ((hu j k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.aestronglyMeasurable.restrict.sub (hHImeas j)
  have heRtimeMeas (j k : ℕ) : AEStronglyMeasurable (eRtime j k) μ := by
    dsimp [eRtime]
    have hc : Continuous (fun z : PParabolic.Space n × ℝ =>
        fderiv ℝ (r j k) z (0,1)) :=
      ((hr j k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.aestronglyMeasurable.restrict.sub (hHRmeas j)
  have hvTime1Meas (j k : ℕ) : AEStronglyMeasurable (vTime1 j k) μ := by
    have hm : Continuous mT1 := by
      dsimp [mT1]
      exact hθ.continuous.comp continuous_snd
    exact hm.aestronglyMeasurable.restrict.mul (heUtimeMeas j k)
  have hvTime2Meas (j k : ℕ) : AEStronglyMeasurable (vTime2 j k) μ := by
    have hm : Continuous (mT2 j) := by
      dsimp [mT2, χ]
      exact hθ.continuous.comp continuous_snd |>.mul
        (continuous_const.sub ((hη' j).continuous.comp continuous_fst))
    exact hm.aestronglyMeasurable.restrict.mul (heRtimeMeas j k)
  have hvTime3Meas (j k : ℕ) : AEStronglyMeasurable (vTime3 j k) μ := by
    have hm : Continuous mT3 := by
      dsimp [mT3]
      exact (hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp continuous_snd
    exact hm.aestronglyMeasurable.restrict.mul (hIerrMeas j k)
  have hvTime4Meas (j k : ℕ) : AEStronglyMeasurable (vTime4 j k) μ := by
    have hm : Continuous (mT4 j) := by
      dsimp [mT4, χ]
      exact (((hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp continuous_snd)).mul
        (continuous_const.sub ((hη' j).continuous.comp continuous_fst))
    exact hm.aestronglyMeasurable.restrict.mul (hRerrMeas j k)
  let Cq : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.q.toReal)
  have hCq : Cq ≠ ∞ := by
    have hexp : 0 ≤ 1 - 1 / p.val := by
      have hinv : 1 / p.val ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) p.one_lt.le
      linarith
    have hfinite : μ Set.univ ^ (1 - 1 / p.val) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hexp (measure_ne_top μ Set.univ)
    simpa [Cq, ENNReal.toReal_one, p.q_toReal] using ne_of_lt hfinite
  have hIerrL1 (j : ℕ) : Tendsto (fun k => eLpNorm (eIval j k) 1 μ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k => Cq * eLpNorm (eIval j k) p.q μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (ENNReal.Tendsto.const_mul (a := Cq) (huval j) (Or.inr hCq))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => zero_le)
    intro k
    have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (show (1 : ℝ≥0∞) ≤ p.q from Fact.out) (hIerrMeas j k)
    simpa [Cq, ENNReal.toReal_one, p.q_toReal, mul_comm] using hbound
  have hRerrL1 (j : ℕ) : Tendsto (fun k => eLpNorm (eRval j k) 1 μ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k => Cq * eLpNorm (eRval j k) p.q μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (ENNReal.Tendsto.const_mul (a := Cq) (hrval j) (Or.inr hCq))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => zero_le)
    intro k
    have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (show (1 : ℝ≥0∞) ≤ p.q from Fact.out) (hRerrMeas j k)
    simpa [Cq, ENNReal.toReal_one, p.q_toReal, mul_comm] using hbound
  have hvTime1 (j : ℕ) : Tendsto (fun k => eLpNorm (vTime1 j k) 1 μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mT1) 1 (by norm_num) (hmT1bound)
      (hvTime1Meas j)
    simpa [vTime1, eUtime, mT1] using uhtime j
  have hvTime2 (j : ℕ) : Tendsto (fun k => eLpNorm (vTime2 j k) 1 μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mT2 j) 1 (by norm_num) (hmT2bound j)
      (hvTime2Meas j)
    simpa [vTime2, eRtime, mT2] using rtime j
  have hvTime3 (j : ℕ) : Tendsto (fun k => eLpNorm (vTime3 j k) 1 μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mT3) CT hCTderNonneg (hmT3bound)
      (hvTime3Meas j)
    simpa [vTime3, mT3] using hIerrL1 j
  have hvTime4 (j : ℕ) : Tendsto (fun k => eLpNorm (vTime4 j k) 1 μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.tendsto_eLpNorm_bounded_mul (mT4 j) CT hCTderNonneg (hmT4bound j)
      (hvTime4Meas j)
    simpa [vTime4, mT4] using hRerrL1 j
  have hvTime12 (j : ℕ) : Tendsto
      (fun k => eLpNorm (fun z => vTime1 j k z + vTime2 j k z) 1 μ) atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.tendsto_eLpNorm_add (by norm_num)
      (hvTime1Meas j ·) (hvTime2Meas j ·) (hvTime1 j) (hvTime2 j)
  have hvTime123 (j : ℕ) : Tendsto
      (fun k => eLpNorm (fun z => vTime1 j k z + vTime2 j k z + vTime3 j k z) 1 μ)
      atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.tendsto_eLpNorm_add (by norm_num)
      (fun k => (hvTime1Meas j k).add (hvTime2Meas j k)) (hvTime3Meas j ·)
      (hvTime12 j) (hvTime3 j)
  have hvTimeParts (j : ℕ) : Tendsto
      (fun k => eLpNorm (fun z => vTime1 j k z + vTime2 j k z +
        vTime3 j k z + vTime4 j k z) 1 μ) atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.tendsto_eLpNorm_add (by norm_num)
      (fun k => ((hvTime1Meas j k).add (hvTime2Meas j k)).add (hvTime3Meas j k))
      (hvTime4Meas j ·) (hvTime123 j) (hvTime4 j)
  have hrawTime (j k : ℕ) (z : PParabolic.Space n × ℝ) :
      fderiv ℝ (raw j k) z (0,1) =
        fderiv ℝ (u j k) z (0,1) + χ j z * fderiv ℝ (r j k) z (0,1) := by
    have hchiRCont : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ j y * r j k y) := by
      exact (contDiff_const.sub ((hη' j).comp contDiff_fst)).mul (hr j k).1
    have hsum := fderiv_add ((hu j k).1.differentiable (by simp) z)
      (hchiRCont.differentiable (by simp) z)
    have hsum' : fderiv ℝ (fun y => u j k y + χ j y * r j k y) z =
        fderiv ℝ (u j k) z + fderiv ℝ (fun y => χ j y * r j k y) z := by
      convert hsum using 1
    change fderiv ℝ (fun y => u j k y + χ j y * r j k y) z (0,1) = _
    rw [hsum']
    simp only [add_apply, χ]
    rw [PParabolic.Analysis.spaceCutoff_timeDerivative_product (η' j) (hη' j) (r j k)
      (hr j k).1 z]
  have hstageTimeEq (j k : ℕ) :
      (fun z => fderiv ℝ (vStage j k) z (0,1) - h z) =ᵐ[μ]
        (fun z => vTime1 j k z + vTime2 j k z + vTime3 j k z + vTime4 j k z) := by
    filter_upwards [hbaseTime j, ae_restrict_mem hU.measurableSet] with z hbase hzU
    rw [PParabolic.Analysis.timeCutoff_timeDerivative_product θ hθ (raw j k) (hrawSmooth j k) z]
    rw [hrawTime]
    change θ z.2 * (fderiv ℝ (u j k) z (0,1) +
        χ j z * fderiv ℝ (r j k) z (0,1)) + fderiv ℝ θ z.2 1 *
          (u j k z + χ j z * r j k z) - h z = _
    calc
      _ = vTime1 j k z + vTime2 j k z + vTime3 j k z + vTime4 j k z +
          (θ z.2 * HI j z + θ z.2 * χ j z * HR j z +
            fderiv ℝ θ z.2 1 * I j z + fderiv ℝ θ z.2 1 * χ j z * R j z - h z) := by
        dsimp [vTime1, vTime2, vTime3, vTime4, mT1, mT2, mT3, mT4,
          eUtime, eRtime, eIval, eRval, HI, HR, I, R]
        ring
      _ = _ := by rw [hbase]; ring
  have hstageTime (j : ℕ) : Tendsto
      (fun k => eLpNorm (fun z => fderiv ℝ (vStage j k) z (0,1) - h z) 1 μ)
      atTop (𝓝 0) := by
    have hs := hvTimeParts j
    apply hs.congr
    intro k
    exact eLpNorm_congr_ae (hstageTimeEq j k).symm
  have hgμ : MemLp g p.q μ := by simpa [μ, U] using hg
  have hstageGradMem (j k : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vStage j k)) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      (hstageSmooth j k) (hstageCompact j k) p.q μ
  have hstageVecMeas (j k : ℕ) : AEStronglyMeasurable
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vStage j k) z - g z) μ :=
    ((hstageGradMem j k).sub hgμ).aestronglyMeasurable
  have hstageVec (j : ℕ) : Tendsto
      (fun k => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vStage j k) z - g z)
        p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => hstageVecMeas j k)
    intro i
    simpa [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient] using hstageCoord j i
  let ε : ℕ → ℝ := fun j => (1 : ℝ) / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0))
  have hεENN : Tendsto (fun j => ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hεlim
  have hvalEvent (j : ℕ) : ∀ᶠ k in atTop,
      eLpNorm (fun z => vStage j k z - f z) p.q μ < ENNReal.ofReal (ε j) :=
    (hstageValue j).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos j)))
  have hvecEvent (j : ℕ) : ∀ᶠ k in atTop,
      eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vStage j k) z - g z)
        p.q μ < ENNReal.ofReal (ε j) :=
    (hstageVec j).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos j)))
  have htimeEvent (j : ℕ) : ∀ᶠ k in atTop,
      eLpNorm (fun z => fderiv ℝ (vStage j k) z (0,1) - h z) 1 μ <
        ENNReal.ofReal (ε j) :=
    (hstageTime j).eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr (hεpos j)))
  have hunifEvent (j : ℕ) : ∀ᶠ k in atTop,
      ∀ z ∈ W j, dist (f z) (vStage j k z) < ε j := by
    have hu := hstageUniform j
    rw [Metric.tendstoUniformlyOn_iff] at hu
    exact hu (ε j) (hεpos j)
  have hselect (j : ℕ) : ∀ᶠ k in atTop,
      eLpNorm (fun z => vStage j k z - f z) p.q μ < ENNReal.ofReal (ε j) ∧
      eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vStage j k) z - g z)
        p.q μ < ENNReal.ofReal (ε j) ∧
      eLpNorm (fun z => fderiv ℝ (vStage j k) z (0,1) - h z) 1 μ <
        ENNReal.ofReal (ε j) ∧
      ∀ z ∈ W j, dist (f z) (vStage j k z) < ε j := by
    filter_upwards [hvalEvent j, hvecEvent j, htimeEvent j, hunifEvent j]
      with k hv hG hh hu
    exact ⟨hv,hG,hh,hu⟩
  let m : ℕ → ℕ := fun j =>
    Classical.choose (Filter.eventually_atTop.1 (hselect j))
  have hm (j : ℕ) :
      eLpNorm (fun z => vStage j (m j) z - f z) p.q μ < ENNReal.ofReal (ε j) ∧
      eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (vStage j (m j)) z - g z) p.q μ < ENNReal.ofReal (ε j) ∧
      eLpNorm (fun z => fderiv ℝ (vStage j (m j)) z (0,1) - h z) 1 μ <
        ENNReal.ofReal (ε j) ∧
      ∀ z ∈ W j, dist (f z) (vStage j (m j) z) < ε j :=
    (Classical.choose_spec (Filter.eventually_atTop.1 (hselect j)))
      (m j) (Nat.le_refl _)
  have hmUniform (j : ℕ) : ∀ z ∈ W j, dist (f z) (vStage j (m j) z) < ε j :=
    (hm j).2.2.2
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => vStage j (m j)
  have hvalFinal : Tendsto
      (fun j => eLpNorm (fun z => v j z - f z) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro j
    exact le_of_lt (hm j).1
  have hvecFinal : Tendsto
      (fun j => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z - g z)
        p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro j
    exact le_of_lt (hm j).2.1
  have htimeFinal : Tendsto
      (fun j => eLpNorm (fun z => fderiv ℝ (v j) z (0,1) - h z) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεENN
      (fun _ => zero_le)
    intro j
    exact le_of_lt (hm j).2.2.1
  have hcoordFinal (i : Fin n) : Tendsto
      (fun j => eLpNorm
        (fun z => fderiv ℝ (v j) z
          (PParabolic.FunctionSpaces.Internal.basisVec i,0) - g z i) p.q μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvecFinal
      (fun _ => zero_le)
    intro j
    apply eLpNorm_mono ((((hstageGradMem j (m j)).sub hgμ).eval_piLp i).aestronglyMeasurable)
    intro z
    exact PiLp.norm_apply_le
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) z - g z) i
  have hvSmoothCompact (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v j) ∧
      HasCompactSupport (v j) ∧ tsupport (v j) ⊆ D ×ˢ Icc A C := by
    simpa [v] using ⟨hstageSmooth j (m j),hstageCompact j (m j),hstageSupport j (m j)⟩
  have hAC : A < C := by dsimp [A,C]; linarith
  have hUniform : ∀ K' : Set (PParabolic.Space n × ℝ), IsCompact K' →
      K' ⊆ U → TendstoUniformlyOn v f atTop K' := by
    intro K' hK' hK'U
    have hKsub : IsCompact
        ((fun z : K' => (⟨z.1, hK'U z.2⟩ : {z // z ∈ U})) '' Set.univ) := by
      set_option linter.style.haveILetI false in
      haveI : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
      exact isCompact_univ.image
        (Continuous.subtype_mk continuous_subtype_val (fun z : K' => hK'U z.property))
    obtain ⟨j₀,hj₀⟩ := K.exists_superset_of_isCompact hKsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hεsmall : ∀ᶠ j in atTop, ε j < δ :=
      hεlim.eventually (isOpen_Iio.mem_nhds hδ)
    filter_upwards [eventually_ge_atTop j₀, hεsmall] with j hj₀j hjε
    intro z hz
    have hzK : (⟨z, hK'U hz⟩ : {z // z ∈ U}) ∈ K j := by
      apply K.subset hj₀j
      apply hj₀
      exact ⟨⟨z,hz⟩,Set.mem_univ _,rfl⟩
    have hzImage : z ∈ W j := ⟨⟨z, hK'U hz⟩,hzK,rfl⟩
    have hdist := lt_trans (hmUniform j z hzImage) hjε
    exact hdist
  refine ⟨A,C,v,hbA,hAC,hCT,hvSmoothCompact,hvalFinal,hcoordFinal,hvecFinal,htimeFinal,?_⟩
  intro K' hK' hK'U
  exact hUniform K' hK' (by simpa [U] using hK'U)

end PParabolic.FunctionSpaces

end
