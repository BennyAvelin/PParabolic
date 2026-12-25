/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

/-! Explicit Euclidean torsion profile and its weak constant p-Laplacian.  -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_two (p : PParabolic.Exponent) (hp : p.val < 2) : 2 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower, lt_div_iff₀ (sub_pos.mpr p.one_lt)]
  linarith

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_scaling (p : PParabolic.Exponent) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p * (2 - p.val) = p.val := by
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower
  field_simp [sub_ne_zero.mpr p.one_lt.ne']
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds {n : ℕ} (p : PParabolic.Exponent) {R R₁ : ℝ}
    (_hR : 0 < R) (_hR₁ : R < R₁) {x : PParabolic.Space n} (hx : x ∈ PParabolic.euclideanBall R) :
    R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ≤ R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := by
  have hn : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have hr : PParabolic.spatialLength x < R := hx
  constructor
  · unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile
    exact sub_le_sub_left (Real.rpow_le_rpow hn hr.le
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)).le) _
  · exact sub_le_self _ (Real.rpow_nonneg hn _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one {n : ℕ} (p : PParabolic.Exponent) (R₁ : ℝ) :
    ContDiff ℝ 1 (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile (n := n) p R₁) := by
  change ContDiff ℝ 1 (fun x : PParabolic.Space n => R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - PParabolic.spatialLength x ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)
  have h := (contDiff_norm_rpow (E := PParabolic.HilbertVec n) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)).comp
    (PParabolic.HilbertVec.ofVecL n).contDiff
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
    (contDiff_const (c := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)).sub h

private theorem torsionProfile_fderiv {n : ℕ} (p : PParabolic.Exponent) (R₁ : ℝ)
    (x : PParabolic.Space n) :
    fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁) x =
      (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) * PParabolic.spatialLength x ^ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 2)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp (PParabolic.HilbertVec.ofVecL n) := by
  have hd := (hasFDerivAt_norm_rpow (PParabolic.HilbertVec.ofVec x) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)).comp x
    (PParabolic.HilbertVec.ofVecL n).hasFDerivAt
  have hsub := (hasFDerivAt_const (R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) x).sub hd
  have he : PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ =
      ((fun _ : PParabolic.Space n => R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) -
        (fun y : PParabolic.HilbertVec n => ‖y‖ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) ∘ PParabolic.HilbertVec.ofVec) := by
    funext y
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile, PParabolic.Analysis.spatialLength_eq_norm, Pi.sub_apply, Function.comp_apply]
  rw [he, hsub.fderiv]
  ext y
  simp only [zero_sub, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
    smul_eq_mul, PParabolic.Analysis.spatialLength_eq_norm]
  ring

private theorem hasWeakGradientOn_of_contDiff_one {n : ℕ} {D : Set (PParabolic.Space n)}
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ 1 f) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i ψ hψ hψc hψs
  have hdψ := hψ.differentiable (by simp)
  have hdf : Continuous (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψc : Continuous (fun x => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := (hdf.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
    (μ := volume)
  have h2 := (hf.continuous.mul hdψc).integrable_of_hasCompactSupport
    (hψc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left (μ := volume)
  have h3 := (hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport
    hψc.mul_left (μ := volume)
  have hg := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hdψ x)
  have hz1 : ∀ x, x ∉ D → f x * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hψs h)), zero_apply, mul_zero]
  have hz2 : ∀ x, x ∉ D → fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact hg

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis {n : ℕ} (p : PParabolic.Exponent) (R₁ : ℝ)
    (x : PParabolic.Space n) (i : Fin n) :
    fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁) x (PParabolic.FunctionSpaces.Internal.basisVec i) = PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x i := by
  have hb : inner ℝ (PParabolic.HilbertVec.ofVec x) (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)) = x i := by
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing, PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Wiener.LocalEnergy.Singular.torsionProfile_fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    PParabolic.HilbertVec.ofVecL_apply, hb, smul_eq_mul]
  rfl

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_gradient {n : ℕ} (p : PParabolic.Exponent) (_hp : p.val < 2)
    (R R₁ : ℝ) (_hR : 0 < R) (_hR₁ : R < R₁) :
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁)
      (fun x => PParabolic.HilbertVec.toVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) := by
  have h := Wiener.LocalEnergy.Singular.hasWeakGradientOn_of_contDiff_one
    (D := PParabolic.euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R₁)
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis] using h

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.Space n) :
    PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x) = -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1)) • PParabolic.HilbertVec.ofVec x := by
  have hd : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)
  by_cases hx : PParabolic.HilbertVec.ofVec x = 0
  · simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient, hx, smul_zero, PParabolic.Equation.Internal.pFlux_zero]
  have hr : 0 < PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_pos_iff.mpr hx
  have he : PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 2 + 1 = PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 1 := by ring
  have hn : ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x‖ = PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p * PParabolic.spatialLength x ^ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 1) := by
    unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hd,
      abs_of_nonneg (Real.rpow_nonneg hr.le _), ← PParabolic.Analysis.spatialLength_eq_norm]
    rw [mul_assoc, ← Real.rpow_add_one hr.ne', he]
  unfold PParabolic.Equation.pFlux
  rw [hn, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient, smul_smul]
  congr 1
  rw [Real.mul_rpow hd.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  have hexp : (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 1) * (p.val - 2) + (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 2) = 0 := by
    unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower
    field_simp [sub_ne_zero.mpr p.one_lt.ne']
    ring
  calc
    _ = -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 2) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) *
        (PParabolic.spatialLength x ^ ((PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 1) * (p.val - 2)) *
          PParabolic.spatialLength x ^ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 2)) := by ring
    _ = -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 2) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) := by
      rw [← Real.rpow_add hr, hexp, Real.rpow_zero, mul_one]
    _ = -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1)) := by
      rw [← Real.rpow_add_one hd.ne']
      congr 2
      ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_pLaplacian {n : ℕ} (p : PParabolic.Exponent) (_hp : p.val < 2)
    (R R₁ : ℝ) (_hR : 0 < R) (_hR₁ : R < R₁) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ PParabolic.euclideanBall R) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * ∫ x, φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
  have hcoord (i : Fin n) :
      (∫ x, x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
        -(∫ x, φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    have hc : ContDiff ℝ 1 (fun x : PParabolic.Space n => x i) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff
    have h := Wiener.LocalEnergy.Singular.hasWeakGradientOn_of_contDiff_one (D := PParabolic.euclideanBall R) hc i φ hφ hφc hφs
    have hd (x : PParabolic.Space n) : fderiv ℝ (fun x : PParabolic.Space n => x i) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
      rw [ContinuousLinearMap.fderiv]
      simp [PParabolic.FunctionSpaces.Internal.basisVec]
    simpa only [hd, one_mul] using h
  have hi (i : Fin n) : Integrable (fun x : PParabolic.Space n => x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    have hc : Continuous (fun x : PParabolic.Space n => x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (continuous_apply i).mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (hc.integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left).restrict
  have he (x : PParabolic.Space n) :
      inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) =
        -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1)) *
          ∑ i, x i * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux, inner_smul_left]
    simp only [conj_trivial, PParabolic.FunctionSpaces.smoothSpatialGradient, ← PParabolic.Analysis.Internal.spatialPairing_eq_inner,
      PParabolic.Analysis.Internal.spatialPairing]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hcoord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad
  ring

end Wiener.LocalEnergy.Singular
