/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.CapTransport
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Supported smooth reflected positive differences, with a strict gap at the plane.
These are actual cap test functions, not assumed Sobolev traces. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.LocalEnergy.Singular
open SobolevTruncation

/-- The one-sided scalar approximant is identically zero below its positive gap. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.positiveApprox_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t = 0 := by
  change (∫ s in (0:ℝ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) = 0
  calc
    _ = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ
      rcases le_total 0 t with h | h
      · rw [Set.uIcc_of_le h] at hs
        linarith only [hs.2,ht]
      · rw [Set.uIcc_of_ge h] at hs
        linarith only [hs.2,hδ]
    _ = 0 := intervalIntegral.integral_zero

/-- Smoothness of the actual one-sided primitive. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_positiveApprox (c δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨(PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one c δ).differentiable (by norm_num), ?_⟩
  rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox]
  exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_contDiff c δ

private theorem planeReflection_fixed_of_inner_eq {n : ℕ} (e : PParabolic.HilbertVec n) (a : ℝ)
    {x : PParabolic.Space n} (hx : inner ℝ (PParabolic.HilbertVec.ofVec x) e = a) : PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x = x := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, hx, sub_self, mul_zero, zero_smul, sub_zero,
    PParabolic.HilbertVec.toVec_ofVec]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) := by
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a =
      (fun x : PParabolic.Space n => ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.HilbertVec.ofVec x)) + (2*a) • e).toVec) :=
    funext (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_eq_affine e he a)
  rw [heq]
  exact (PParabolic.HilbertVec.continuousLinearEquivVec n).contDiff.comp
    (((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).toContinuousLinearEquiv.contDiff.comp
      (PParabolic.HilbertVec.ofVecL n).contDiff).add contDiff_const)

/-- A literal cap test approximating the outer positive reflected difference.
The zero extension outside the outer halfspace is part of this test's formula. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox {n : ℕ} (e : PParabolic.HilbertVec n) (a δ : ℝ)
    (f : PParabolic.Space n → ℝ) (x : PParabolic.Space n) : ℝ :=
  if a < inner ℝ (PParabolic.HilbertVec.ofVec x) e then
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) else 0

/-- The positive gap makes the outer-halfspace extension smooth across the plane. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_capPositiveApprox {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) := by
  have hinner : Continuous (fun x : PParabolic.Space n => inner ℝ (PParabolic.HilbertVec.ofVec x) e) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.inner continuous_const
  have hg := hf.sub (hf.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a))
  have hq := (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_positiveApprox 0 δ).comp hg
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : a < inner ℝ (PParabolic.HilbertVec.ofVec x) e
  · apply hq.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hinner).mem_nhds hx] with y hy
    exact if_pos hy
  · by_cases hxl : inner ℝ (PParabolic.HilbertVec.ofVec x) e < a
    · apply (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n => (0:ℝ)) x).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt hinner continuous_const).mem_nhds hxl] with y hy
      exact if_neg (not_lt_of_ge hy.le)
    · have hxeq : inner ℝ (PParabolic.HilbertVec.ofVec x) e = a := le_antisymm (le_of_not_gt hx) (le_of_not_gt hxl)
      have hzero : f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) = 0 := by
        rw [Wiener.LocalEnergy.Singular.planeReflection_fixed_of_inner_eq e a hxeq,sub_self]
      have hgap : ∀ᶠ y in 𝓝 x, f y-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a y) < δ :=
        (isOpen_lt hg.continuous continuous_const).mem_nhds (by
          change f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) < δ
          rw [hzero]
          exact hδ)
      apply (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n => (0:ℝ)) x).congr_of_eventuallyEq
      filter_upwards [hgap] with y hy
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox]
      split_ifs
      · exact PParabolic.Regularity.Internal.LocalEnergy.Singular.positiveApprox_zero_of_le hδ hy.le
      · rfl


/-- Nonnegative smooth data keep every reflected positive test inside the
original compact support, including the spherical part of the cap boundary. -/
private theorem tsupport_capPositiveApprox_subset {n : ℕ} (e : PParabolic.HilbertVec n) (a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {f : PParabolic.Space n → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hfx
  have hfzero : f x = 0 := image_eq_zero_of_notMem_tsupport hfx
  apply hx
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox]
  split_ifs
  · rw [hfzero,zero_sub]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.positiveApprox_zero_of_le hδ ((neg_nonpos.mpr (hf0 _)).trans hδ.le)
  · rfl

/-- The strict scalar gap prevents the support from touching the planar face. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.tsupport_capPositiveApprox_subset_cap {n : ℕ} (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (R a : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : ∀ x, 0 ≤ f x)
    (hfs : tsupport f ⊆ PParabolic.euclideanBall (6*R)) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) ⊆ PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a := by
  have hinner : Continuous (fun x : PParabolic.Space n => inner ℝ (PParabolic.HilbertVec.ofVec x) e) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.inner continuous_const
  have hg := hf.sub (hf.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a))
  have houter : tsupport (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) ⊆
      {x | a ≤ inner ℝ (PParabolic.HilbertVec.ofVec x) e} := by
    apply closure_minimal _ (isClosed_le continuous_const hinner)
    intro x hx
    have hout : a < inner ℝ (PParabolic.HilbertVec.ofVec x) e := by
      by_contra hn
      exact hx (if_neg hn)
    exact hout.le
  have hgap : tsupport (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) ⊆
      {x | δ ≤ f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)} := by
    apply closure_minimal _ (isClosed_le continuous_const hg.continuous)
    intro x hx
    by_contra hn
    have hlt : f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) < δ := lt_of_not_ge hn
    apply hx
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox]
    split_ifs
    · exact PParabolic.Regularity.Internal.LocalEnergy.Singular.positiveApprox_zero_of_le hδ hlt.le
    · rfl
  intro x hx
  refine ⟨hfs (Wiener.LocalEnergy.Singular.tsupport_capPositiveApprox_subset e a hδ hf0 hx), ?_⟩
  have hle := houter hx
  by_contra hn
  have hxeq : inner ℝ (PParabolic.HilbertVec.ofVec x) e = a := le_antisymm (le_of_not_gt hn) hle
  have hδ0 := hgap hx
  change δ ≤ f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) at hδ0
  rw [Wiener.LocalEnergy.Singular.planeReflection_fixed_of_inner_eq e a hxeq,sub_self] at hδ0
  exact (not_le_of_gt hδ) hδ0

/-- The smooth reflected cap approximants have actual compact support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.hasCompactSupport_capPositiveApprox {n : ℕ} (e : PParabolic.HilbertVec n) (a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {f : PParabolic.Space n → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfc : HasCompactSupport f) : HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f) :=
  hfc.mono' (fun _ hx => Wiener.LocalEnergy.Singular.tsupport_capPositiveApprox_subset e a hδ hf0 (subset_tsupport _ hx))


/-- Each smooth nonnegative ball datum produces a genuine supported-smooth
zero-trace cap pair, including its actual classical gradient. -/
private theorem capPositiveApprox_mem_zeroTraceGraph {n : ℕ} (p : PParabolic.Exponent)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (R a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : ∀ x, 0 ≤ f x)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ PParabolic.euclideanBall (6*R)) :
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair p (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_capPositiveApprox e he a hδ hf)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.hasCompactSupport_capPositiveApprox e a hδ hf0 hfc) ∈
      PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) :=
  PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) _ _ _
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.tsupport_capPositiveApprox_subset_cap e he R a hδ hf hf0 hfs)

end Wiener.LocalEnergy.Singular
