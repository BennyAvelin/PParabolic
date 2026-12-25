/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.CompactSupport
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Order
end Wiener.Replacement.Order


/-! Local full Sobolev functions can be cut off and zero extended with their
actual product gradient. This supplies the local truncation foundation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order

/-- Multiplication by a supported smooth function and zero extension gives a
global distributional gradient, with no trace assumption on the original u. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.weakGradient_cutoff_zeroExtension {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    {χ : PParabolic.Space n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    PParabolic.FunctionSpaces.HasWeakGradientOn univ
      (fun x => χ x * D.indicator u.toFun x)
      (fun x i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
        χ x * D.indicator (fun y => u.grad y i) x) := by
  intro i φ hφ hcφ _
  let dχ : PParabolic.Space n → ℝ := fun x => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let dφ : PParabolic.Space n → ℝ := fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hdχ : Continuous dχ := (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφ : Continuous dφ := (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdcχ : HasCompactSupport dχ := hcχ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hdχs : tsupport dχ ⊆ D := (tsupport_fderiv_apply_subset ℝ _).trans hsχ
  have h₁ : Integrable (fun x => u.toFun x * (dχ x * φ x)) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp ho p u.memLp (hdχ.mul hφ.continuous)
      (hdcχ.mul_right) (tsupport_mul_subset_left.trans hdχs)
  have h₂ : Integrable (fun x => u.toFun x * (χ x * dφ x)) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp ho p u.memLp (hχ.continuous.mul hdφ)
      (hcχ.mul_right) (tsupport_mul_subset_left.trans hsχ)
  have h₃ : Integrable (fun x => u.grad x i * (χ x * φ x)) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp ho p (u.gradMemLp i) (hχ.continuous.mul hφ.continuous)
      (hcχ.mul_right) (tsupport_mul_subset_left.trans hsχ)
  have htest := u.hasWeakGradient i (χ * φ) (hχ.mul hφ) hcχ.mul_right
    (tsupport_mul_subset_left.trans hsχ)
  have hd (x : PParabolic.Space n) : fderiv ℝ (χ * φ) x (PParabolic.FunctionSpaces.Internal.basisVec i) = dχ x * φ x + χ x * dφ x := by
    rw [fderiv_mul ((hχ.differentiable (by norm_num)).differentiableAt)
      ((hφ.differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul, dχ, dφ]
    ring
  simp_rw [hd, mul_add] at htest
  rw [integral_add h₁ h₂] at htest
  have hleft : (∫ x, (χ x * D.indicator u.toFun x) * dφ x ∂volume) =
      ∫ x, u.toFun x * (χ x * dφ x) ∂volume.restrict D := by
    rw [← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx, mul_zero, zero_mul]
  have hright : (∫ x, (dχ x * D.indicator u.toFun x +
      χ x * D.indicator (fun y => u.grad y i) x) * φ x ∂volume) =
      (∫ x, u.toFun x * (dχ x * φ x) ∂volume.restrict D) +
      ∫ x, u.grad x i * (χ x * φ x) ∂volume.restrict D := by
    rw [← integral_add h₁ h₃, ← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx, mul_zero, zero_mul, zero_add]
  simp only [Measure.restrict_univ]
  change (∫ x, (χ x * D.indicator u.toFun x) * dφ x ∂volume) =
    -(∫ x, (dχ x * D.indicator u.toFun x +
      χ x * D.indicator (fun y => u.grad y i) x) * φ x ∂volume)
  rw [hleft, hright]
  change (∫ x, u.toFun x * (dχ x * φ x) ∂volume.restrict D) +
    (∫ x, u.toFun x * (χ x * dφ x) ∂volume.restrict D) =
    -(∫ x, u.grad x i * (χ x * φ x) ∂volume.restrict D) at htest
  linarith only [htest]

/-- The literal cutoff and zero extension as a global full Sobolev witness. -/
def _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.cutoffW1p {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) {χ : PParabolic.Space n → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    PParabolic.FunctionSpaces.W1pFunction (univ : Set (PParabolic.Space n)) p.q := by
  have hv : MemLp (D.indicator u.toFun) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 u.memLp
  have hg (i : Fin n) : MemLp (D.indicator (fun x => u.grad x i)) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (u.gradMemLp i)
  have hmul {f a : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume)
      (ha : Continuous a) (hac : HasCompactSupport a) :
      MemLp (fun x => a x * f x) p.q volume := by
    simpa only [Measure.restrict_univ] using
      PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p (hf.restrict univ) ha hac
  exact
    { toFun := fun x => χ x * D.indicator u.toFun x
      grad := fun x i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
        χ x * D.indicator (fun y => u.grad y i) x
      memLp := (hmul hv hχ.continuous hcχ).restrict univ
      gradMemLp := fun i => ((hmul hv
        ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        (hcχ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).add (hmul (hg i) hχ.continuous hcχ)).restrict univ
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.Replacement.Order.weakGradient_cutoff_zeroExtension p ho u hχ hcχ hsχ }

/-- The strict physical positive-part gradient is valid for the full local
Sobolev carrier. No zero trace or global extension of u is assumed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_weakGradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (u.toFun x) 0)
      (fun x i => if 0 < u.toFun x then u.grad x i else 0) := by
  intro i φ hφ hcφ hsφ
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcφ.isCompact ho hsφ
  let v := PParabolic.FunctionSpaces.Internal.Replacement.Order.cutoffW1p p ho u hχ hcχ hsχ
  have hv : MemLp v.toFun p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.memLp
  have hg : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) p.q volume := by
    apply MemLp.of_eval_piLp
    intro j
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.gradMemLp j
  have hgweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ v.toFun
      (fun x => (PParabolic.HilbertVec.ofVec (v.grad x)).toVec) := v.hasWeakGradient
  have hglob := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_positivePart p hv hg hgweak
    (le_refl (0 : ℝ))).2.2 i φ hφ hcφ (subset_univ _)
  have hvK (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : v.toFun x = u.toFun x := by
    change χ x * D.indicator u.toFun x = _
    rw [indicator_of_mem (hsφ hx), subset_of_mem_nhdsSet hχ1 hx, one_mul]
  have hgK (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : v.grad x i = u.grad x i := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχ1 x hx
    have hdχ : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
      χ x * D.indicator (fun y => u.grad y i) x = _
    rw [hdχ, zero_apply, zero_mul, zero_add, subset_of_mem_nhdsSet hχ1 hx,
      one_mul, indicator_of_mem (hsφ hx)]
  have hdφs := tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) (f := φ)
  have hleft : (∫ x in D, max (u.toFun x) 0 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ x, max (v.toFun x - 0) 0 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsφ (hdφs hy))), mul_zero])]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [hvK x hx, sub_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hdφs hy)), mul_zero, mul_zero]
  have hright : (∫ x in D, (if 0 < u.toFun x then u.grad x i else 0) * φ x) =
      ∫ x, (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 v.toFun
        (fun y => PParabolic.HilbertVec.ofVec (v.grad y)) x).toVec i * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsφ hy)), mul_zero])]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hvK x hx]
      by_cases hpos : 0 < u.toFun x
      · simp only [hpos, ite_true]
        rw [show (PParabolic.HilbertVec.ofVec (v.grad x)).toVec i = v.grad x i from rfl, hgK x hx]
      · simp only [hpos, ite_false, PParabolic.HilbertVec.toVec, PiLp.zero_apply]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [hleft, hright]
  simpa only [Measure.restrict_univ] using hglob

end Wiener.Replacement.Order
