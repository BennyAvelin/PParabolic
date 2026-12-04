/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Supported smooth functions as actual Sobolev AE-class pairs. -/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses


/-! The source C_c^∞ class pairs, with genuine classical weak gradients. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- The Euclidean realization of the coordinate classical gradient. -/
def _root_.PParabolic.FunctionSpaces.smoothSpatialGradient {n : ℕ} (φ : PParabolic.Space n → ℝ) (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i))

theorem _root_.PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q (volume.restrict D) := by
  apply MemLp.of_eval_piLp
  intro i
  have hcont : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hcont.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D

/-- The actual AE value/classical-gradient pair of a compactly supported smooth function. -/
def _root_.PParabolic.FunctionSpaces.Internal.supportedSmoothPair {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    PParabolic.FunctionSpaces.SobolevLpPair p D :=
  WithLp.toLp p.q
    (((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).toLp φ,
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ))

/-- The literal source set of C_c^∞ value/gradient AE-class pairs. -/
def _root_.PParabolic.FunctionSpaces.Internal.supportedSmoothPairs {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) : Set (PParabolic.FunctionSpaces.SobolevLpPair p D) :=
  {z | ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
    tsupport φ ⊆ D ∧ z = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc}

/-- Integration by parts identifies the genuine weak gradient of each supported smooth function. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth {n : ℕ} {D : Set (PParabolic.Space n)}
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D φ (fun x i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i ψ hψ hψc hψs
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφ' : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ' : Continuous (fun x => (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := (hφ'.mul hψ.continuous).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_right (μ := volume)
  have h2 := (hφ.continuous.mul hψ').integrable_of_hasCompactSupport hc.mul_right (μ := volume)
  have h3 := (hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_right (μ := volume)
  have hglobal := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hdφ x) (fun x _ => hdψ x)
  have hz1 : ∀ x, x ∉ D → φ x * (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  have hz2 : ∀ x, x ∉ D → (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact hglobal

/-- Every actual supported smooth pair is represented by a genuine constant-approximation W10 witness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD := by
  have hm : MemLp φ p.q (volume.restrict D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
  have hgm := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hc
  let w : PParabolic.FunctionSpaces.W10pFunction D p.q :=
    { toW1pFunction :=
        { toFun := φ
          grad := fun x i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
          memLp := hm
          gradMemLp := fun i => hgm.eval_piLp i
          hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth hφ hc hs }
      approx := fun _ => φ
      approx_smooth := fun _ => hφ
      approx_hasCompactSupport := fun _ => hc
      approx_support_subset := fun _ => hs
      tendsto_approx := by
        simpa only [sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      tendsto_approx_grad := fun _ => by
        simpa only [sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) }
  exact ⟨w, hm.coeFn_toLp, hgm.coeFn_toLp⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.supportedSmoothPairs_subset_zeroTraceGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D ⊆ (PParabolic.FunctionSpaces.zeroTraceGraph p hD : Set (PParabolic.FunctionSpaces.SobolevLpPair p D)) := by
  rintro z ⟨φ, hφ, hc, hs, rfl⟩
  exact PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD φ hφ hc hs

end Wiener
end

noncomputable section
section
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal
private theorem gradient_op_norm_clm_norm_le_sum_basis_vec {n : ℕ}
    (T : PParabolic.Space n →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun z => ?_
  have hz : z = ∑ i, z i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply,
      PParabolic.FunctionSpaces.Internal.basisVec_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => z i)]
    simp
  calc
    ‖T z‖ = ‖T (∑ i, z i • PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
      rw [← hz]
    _ = ‖∑ i, z i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖z i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖z i‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ i, ‖z‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _)
    _ = (∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖) * ‖z‖ := by
      rw [← Finset.mul_sum]
      ring

end PParabolic.FunctionSpaces.Internal
end

section
open scoped BigOperators
namespace PParabolic.FunctionSpaces.Internal
/-- The derivative operator norm is
bounded by the dimension times the physical norm of the smooth gradient. -/
theorem norm_fderiv_le_dim_mul_norm_smooth_spatial_gradient {n : ℕ} (w : PParabolic.Space n → ℝ)
    (x : PParabolic.Space n) :
    ‖fderiv ℝ w x‖ ≤ (n : ℝ) * ‖PParabolic.FunctionSpaces.smoothSpatialGradient w x‖ := by
  calc
    ‖fderiv ℝ w x‖ ≤
        ∑ i, ‖(fderiv ℝ w x) (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
      PParabolic.FunctionSpaces.Internal.gradient_op_norm_clm_norm_le_sum_basis_vec (fderiv ℝ w x)
    _ ≤ ∑ i : Fin n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient w x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [PParabolic.FunctionSpaces.smoothSpatialGradient] using
        (PiLp.norm_apply_le (PParabolic.FunctionSpaces.smoothSpatialGradient w x) i)
    _ = (n : ℝ) * ‖PParabolic.FunctionSpaces.smoothSpatialGradient w x‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

end PParabolic.FunctionSpaces.Internal
end
end
