/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.SpatialLpMollification
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Differentiability of spatial convolution pairings on L1. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis.Internal.SpatialLpMollification
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology
open MeasureTheory ContinuousLinearMap
private abbrev c10gFderivLOne (n : ℕ) :=
  Lp ℝ 1 (volume : Measure (PParabolic.Space n))

private theorem fderiv_integrable_pairing {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gFderivLOne n) :
    Integrable (fun y => u y • κ (x - y)) volume := by
  have hu : Integrable (u : PParabolic.Space n → ℝ) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp u)
  obtain ⟨C, hC⟩ := hκ.norm.bounded_above_of_compact_support hcκ.norm
  have hC1 : ∀ z, ‖κ z‖ ≤ C := fun z => by simpa only [norm_norm] using hC z
  have hf : AEStronglyMeasurable (fun y => u y • κ (x - y)) volume := by
    apply hu.aestronglyMeasurable.smul
    exact (hκ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hu.norm.const_mul C).mono' hf
  filter_upwards with y
  calc
    ‖u y • κ (x - y)‖ = ‖u y‖ * ‖κ (x - y)‖ := norm_smul _ _
    _ ≤ ‖u y‖ * C := mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
    _ = C * ‖u y‖ := mul_comm _ _

private def fderivPairingLinearMap {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) : c10gFderivLOne n →ₗ[ℝ] F where
  toFun u := ∫ y, u y • κ (x - y)
  map_add' u v := by
    have hu := fderiv_integrable_pairing κ hκ hcκ x u
    have hv := fderiv_integrable_pairing κ hκ hcκ x v
    calc
      (∫ y, (u + v) y • κ (x - y)) =
          ∫ y, (u y • κ (x - y)) + (v y • κ (x - y)) := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add u v] with y hy
            simp only [hy, Pi.add_apply, add_smul]
      _ = (∫ y, u y • κ (x - y)) + (∫ y, v y • κ (x - y)) := integral_add hu hv
  map_smul' a u := by
    have hu := fderiv_integrable_pairing κ hκ hcκ x u
    calc
      (∫ y, (a • u) y • κ (x - y)) = ∫ y, a • (u y • κ (x - y)) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a u] with y hy
        simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      _ = a • (∫ y, u y • κ (x - y)) := integral_smul _ _

private theorem fderiv_pairingLinearMap_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : c10gFderivLOne n,
      ‖fderivPairingLinearMap κ hκ hcκ x u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := hκ.norm.bounded_above_of_compact_support hcκ.norm
  have hC1 : ∀ z, ‖κ z‖ ≤ C := fun z => by simpa only [norm_norm] using hC z
  have hC0 : 0 ≤ C := (norm_nonneg (κ 0)).trans (hC1 0)
  refine ⟨C, hC0, fun u => ?_⟩
  have hu := fderiv_integrable_pairing κ hκ hcκ x u
  have hu' : Integrable (fun y => C * ‖u y‖) volume :=
    ((memLp_one_iff_integrable.mp (Lp.memLp u)).norm.const_mul C)
  calc
    ‖fderivPairingLinearMap κ hκ hcκ x u‖ ≤
        ∫ y, ‖u y • κ (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖u y‖ := integral_mono hu.norm hu' (fun y => by
      calc
        ‖u y • κ (x - y)‖ = ‖u y‖ * ‖κ (x - y)‖ := norm_smul _ _
        _ ≤ ‖u y‖ * C := mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
        _ = C * ‖u y‖ := mul_comm _ _)
    _ = C * ‖u‖ := by rw [integral_const_mul, ← L1.norm_eq_integral_norm]

private noncomputable def fderivPairingCLM {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) : c10gFderivLOne n →L[ℝ] F := by
  let h := fderiv_pairingLinearMap_bound κ hκ hcκ x
  exact (fderivPairingLinearMap κ hκ hcκ x).mkContinuous
    (Classical.choose h) (Classical.choose_spec h).2

private theorem fderiv_pairingCLM_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gFderivLOne n) :
    fderivPairingCLM κ hκ hcκ x u = ∫ y, u y • κ (x - y) := by
  simp [fderivPairingCLM, fderivPairingLinearMap]

private theorem kernel_taylor_uniform {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x h, ‖h‖ < δ →
      ‖κ (x + h) - κ x - fderiv ℝ κ x h‖ ≤ ε * ‖h‖ := by
  intro ε hε
  have huc : UniformContinuous (fderiv ℝ κ) :=
    (HasCompactSupport.fderiv (𝕜 := ℝ) hcκ).uniformContinuous_of_continuous
      (hκ.continuous_fderiv (by simp))
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro x h hh
  let s : Set (PParabolic.Space n) := Metric.closedBall x ‖h‖
  have hx : x ∈ s := by simp [s]
  have hy : x + h ∈ s := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp
  have hbound : ∀ z ∈ s, ‖fderiv ℝ κ z - fderiv ℝ κ x‖ ≤ ε := by
    intro z hz
    have hzdist : dist z x ≤ ‖h‖ := by
      simpa [s, Metric.mem_closedBall] using hz
    have hzd : dist z x < δ := hzdist.trans_lt hh
    have hsmall : dist (fderiv ℝ κ z) (fderiv ℝ κ x) < ε / 2 := hδuc hzd
    have hsmall' : ‖fderiv ℝ κ z - fderiv ℝ κ x‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hsmall
    linarith
  have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (f := κ) (C := ε) (s := s) (x := x) (y := x + h)
    (fun z _ => (hκ.differentiable (by norm_num) z)) hbound hx hy
  simpa using hmv

private def fderivKernelMap {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) :
    PParabolic.Space n → PParabolic.Space n →L[ℝ] F :=
  fun z => fderiv ℝ κ z

private theorem fderiv_kernelMap_cont {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) :
    Continuous (fderivKernelMap κ) := by
  change Continuous (fderiv ℝ κ)
  exact hκ.continuous_fderiv (by simp)

private theorem fderiv_kernelMap_support {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hcκ : HasCompactSupport κ) :
    HasCompactSupport (fderivKernelMap κ) := by
  change HasCompactSupport (fderiv ℝ κ)
  exact HasCompactSupport.fderiv (𝕜 := ℝ) hcκ

private noncomputable def fderivKernelDerivative {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (x : PParabolic.Space n) :
    PParabolic.Space n →L[ℝ] (c10gFderivLOne n →L[ℝ] F) :=
  ContinuousLinearMap.flipₗᵢ ℝ (c10gFderivLOne n) (PParabolic.Space n) F
    (fderivPairingCLM (fderivKernelMap κ)
      (fderiv_kernelMap_cont κ hκ)
      (fderiv_kernelMap_support κ hcκ) x)

private theorem fderiv_kernelDerivative_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (x h : PParabolic.Space n)
    (u : c10gFderivLOne n) :
    fderivKernelDerivative κ hκ hcκ x h u =
      ∫ y, u y • (fderiv ℝ κ (x - y) h) := by
  let κ' := fderivKernelMap κ
  let hκ' := fderiv_kernelMap_cont κ hκ
  let hcκ' := fderiv_kernelMap_support κ hcκ
  have hi : Integrable (fun y => u y • κ' (x - y)) volume :=
    fderiv_integrable_pairing κ' hκ' hcκ' x u
  change (fderivPairingCLM κ' hκ' hcκ' x u) h = _
  rw [fderiv_pairingCLM_apply]
  rw [ContinuousLinearMap.integral_apply hi h]
  apply integral_congr_ae
  filter_upwards with y
  simp [κ', fderivKernelMap]

private theorem fderiv_pairing_remainder_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ)
    (htaylor : ∀ x h, ‖h‖ < δ →
      ‖κ (x + h) - κ x - fderiv ℝ κ x h‖ ≤ ε * ‖h‖)
    (x h : PParabolic.Space n) (hh : ‖h‖ < δ) :
    ‖fderivPairingCLM κ hκ.continuous hcκ (x + h) -
        fderivPairingCLM κ hκ.continuous hcκ x -
        fderivKernelDerivative κ hκ hcκ x h‖ ≤ ε * ‖h‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _))
  intro u
  have hu : Integrable (u : PParabolic.Space n → ℝ) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp u)
  have hi₁ := fderiv_integrable_pairing κ hκ.continuous hcκ (x + h) u
  have hi₀ := fderiv_integrable_pairing κ hκ.continuous hcκ x u
  have hDcont : Continuous (fun z => fderiv ℝ κ z h) :=
    (hκ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDsupp : HasCompactSupport (fun z => fderiv ℝ κ z h) :=
    HasCompactSupport.fderiv_apply (𝕜 := ℝ) hcκ h
  have hiD := fderiv_integrable_pairing
    (fun z => fderiv ℝ κ z h) hDcont hDsupp x u
  have hiR : Integrable
      (fun y => u y • κ ((x + h) - y) - u y • κ (x - y) -
        u y • (fderiv ℝ κ (x - y) h)) volume :=
    (hi₁.sub hi₀).sub hiD
  have hu' : Integrable (fun y => (ε * ‖h‖) * ‖u y‖) volume :=
    hu.norm.const_mul (ε * ‖h‖)
  change ‖fderivPairingCLM κ hκ.continuous hcκ (x + h) u -
    fderivPairingCLM κ hκ.continuous hcκ x u -
    fderivKernelDerivative κ hκ hcκ x h u‖ ≤ (ε * ‖h‖) * ‖u‖
  rw [fderiv_pairingCLM_apply κ hκ.continuous hcκ (x + h) u,
    fderiv_pairingCLM_apply κ hκ.continuous hcκ x u,
    fderiv_kernelDerivative_apply κ hκ hcκ x h u]
  have hsub₁ :
      (∫ y, u y • κ ((x + h) - y)) - (∫ y, u y • κ (x - y)) =
        ∫ y, (u y • κ ((x + h) - y) - u y • κ (x - y)) :=
    (integral_sub hi₁ hi₀).symm
  have hsub₂ :
      (∫ y, (u y • κ ((x + h) - y) - u y • κ (x - y))) -
          (∫ y, u y • (fderiv ℝ κ (x - y) h)) =
        ∫ y, (u y • κ ((x + h) - y) - u y • κ (x - y)) -
          u y • (fderiv ℝ κ (x - y) h) :=
    (integral_sub (hi₁.sub hi₀) hiD).symm
  rw [hsub₁, hsub₂]
  calc
    ‖∫ y, u y • κ ((x + h) - y) - u y • κ (x - y) -
        u y • (fderiv ℝ κ (x - y) h)‖ ≤
        ∫ y, ‖u y • κ ((x + h) - y) - u y • κ (x - y) -
          u y • (fderiv ℝ κ (x - y) h)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (ε * ‖h‖) * ‖u y‖ := integral_mono hiR.norm hu' (fun y => by
      have hkernel : (x + h) - y = (x - y) + h := by abel
      have hrewrite :
          u y • κ ((x + h) - y) - u y • κ (x - y) -
            u y • (fderiv ℝ κ (x - y) h) =
          u y • (κ ((x - y) + h) - κ (x - y) - fderiv ℝ κ (x - y) h) := by
        rw [hkernel]
        simp only [smul_sub]
      rw [hrewrite, norm_smul]
      calc
        ‖u y‖ * ‖κ ((x - y) + h) - κ (x - y) - fderiv ℝ κ (x - y) h‖ ≤
            ‖u y‖ * (ε * ‖h‖) :=
          mul_le_mul_of_nonneg_left (htaylor (x - y) h hh) (norm_nonneg _)
        _ = (ε * ‖h‖) * ‖u y‖ := by ring)
    _ = (ε * ‖h‖) * ‖u‖ := by
      rw [integral_const_mul, ← L1.norm_eq_integral_norm]

private noncomputable def fderivPairingFamily {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) :
    PParabolic.Space n → c10gFderivLOne n →L[ℝ] F :=
  fun x => fderivPairingCLM κ hκ.continuous hcκ x

/-- For every smooth compactly supported Banach-valued kernel, the formula-defined
L1 pairing has the displayed Fréchet derivative in the operator norm.
-/
theorem hasFDerivAt_l1_kernel_eval {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F)
    (B : PParabolic.Space n →
      Lp ℝ 1 (volume : Measure (PParabolic.Space n)) →L[ℝ] F)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hB : ∀ x u, B x u = ∫ y, u y • κ (x - y)) :
    ∃ DB : PParabolic.Space n →
        PParabolic.Space n →L[ℝ]
          (Lp ℝ 1 (volume : Measure (PParabolic.Space n)) →L[ℝ] F),
      (∀ x h u, DB x h u = ∫ y, u y • (fderiv ℝ κ (x - y) h)) ∧
      ∀ x, HasFDerivAt B (DB x) x := by
  let DB : PParabolic.Space n →
      PParabolic.Space n →L[ℝ] (c10gFderivLOne n →L[ℝ] F) :=
    fun x => fderivKernelDerivative κ hκ hcκ x
  have hDB (x : PParabolic.Space n) :
      ∀ h u, DB x h u = ∫ y, u y • (fderiv ℝ κ (x - y) h) := by
    intro h u
    exact fderiv_kernelDerivative_apply κ hκ hcκ x h u
  have hpair (x : PParabolic.Space n) :
      B x = fderivPairingFamily κ hκ hcκ x := by
    ext u
    calc
      B x u = ∫ y, u y • κ (x - y) := hB x u
      _ = fderivPairingCLM κ hκ.continuous hcκ x u :=
        (fderiv_pairingCLM_apply κ hκ.continuous hcκ x u).symm
      _ = fderivPairingFamily κ hκ hcκ x u := rfl
  have hB_eq : B = fderivPairingFamily κ hκ hcκ := funext hpair
  have hpairing_derivative (x : PParabolic.Space n) :
      HasFDerivAt (fderivPairingFamily κ hκ hcκ)
        (fderivKernelDerivative κ hκ hcκ x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, htaylor⟩ := kernel_taylor_uniform κ hκ hcκ ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : PParabolic.Space n) hδ] with h hh
    have hh' : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    exact fderiv_pairing_remainder_bound κ hκ hcκ ε hε δ
      htaylor x h hh'
  refine ⟨DB, ?_, ?_⟩
  · exact hDB
  · intro x
    rw [hB_eq]
    simpa [DB] using hpairing_derivative x

private abbrev c10gContDiffLOne (n : ℕ) :=
  Lp ℝ 1 (volume : Measure (PParabolic.Space n))

private theorem contDiff_integrable_pairing {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gContDiffLOne n) :
    Integrable (fun y => u y • κ (x - y)) volume := by
  have hu : Integrable (u : PParabolic.Space n → ℝ) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp u)
  obtain ⟨C, hC⟩ := hκ.norm.bounded_above_of_compact_support hcκ.norm
  have hC1 : ∀ z, ‖κ z‖ ≤ C := fun z => by simpa only [norm_norm] using hC z
  have hf : AEStronglyMeasurable (fun y => u y • κ (x - y)) volume := by
    apply hu.aestronglyMeasurable.smul
    exact (hκ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hu.norm.const_mul C).mono' hf
  filter_upwards with y
  calc
    ‖u y • κ (x - y)‖ = ‖u y‖ * ‖κ (x - y)‖ := norm_smul _ _
    _ ≤ ‖u y‖ * C := mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
    _ = C * ‖u y‖ := mul_comm _ _

private def contDiffPairingLinearMap {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) : c10gContDiffLOne n →ₗ[ℝ] F where
  toFun u := ∫ y, u y • κ (x - y)
  map_add' u v := by
    have hu := contDiff_integrable_pairing κ hκ hcκ x u
    have hv := contDiff_integrable_pairing κ hκ hcκ x v
    calc
      (∫ y, (u + v) y • κ (x - y)) =
          ∫ y, (u y • κ (x - y)) + (v y • κ (x - y)) := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add u v] with y hy
            simp only [hy, Pi.add_apply, add_smul]
      _ = (∫ y, u y • κ (x - y)) + (∫ y, v y • κ (x - y)) := integral_add hu hv
  map_smul' a u := by
    have hu := contDiff_integrable_pairing κ hκ hcκ x u
    calc
      (∫ y, (a • u) y • κ (x - y)) = ∫ y, a • (u y • κ (x - y)) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a u] with y hy
        simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      _ = a • (∫ y, u y • κ (x - y)) := integral_smul _ _

private theorem contDiff_pairingLinearMap_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : c10gContDiffLOne n,
      ‖contDiffPairingLinearMap κ hκ hcκ x u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := hκ.norm.bounded_above_of_compact_support hcκ.norm
  have hC1 : ∀ z, ‖κ z‖ ≤ C := fun z => by simpa only [norm_norm] using hC z
  have hC0 : 0 ≤ C := (norm_nonneg (κ 0)).trans (hC1 0)
  refine ⟨C, hC0, fun u => ?_⟩
  have hu := contDiff_integrable_pairing κ hκ hcκ x u
  have hu' : Integrable (fun y => C * ‖u y‖) volume :=
    ((memLp_one_iff_integrable.mp (Lp.memLp u)).norm.const_mul C)
  calc
    ‖contDiffPairingLinearMap κ hκ hcκ x u‖ ≤
        ∫ y, ‖u y • κ (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖u y‖ := integral_mono hu.norm hu' (fun y => by
      calc
        ‖u y • κ (x - y)‖ = ‖u y‖ * ‖κ (x - y)‖ := norm_smul _ _
        _ ≤ ‖u y‖ * C := mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
        _ = C * ‖u y‖ := mul_comm _ _)
    _ = C * ‖u‖ := by rw [integral_const_mul, ← L1.norm_eq_integral_norm]

private noncomputable def contDiffPairingCLM {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) : c10gContDiffLOne n →L[ℝ] F := by
  let h := contDiff_pairingLinearMap_bound κ hκ hcκ x
  exact (contDiffPairingLinearMap κ hκ hcκ x).mkContinuous
    (Classical.choose h) (Classical.choose_spec h).2

private theorem contDiff_pairingCLM_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gContDiffLOne n) :
    contDiffPairingCLM κ hκ hcκ x u = ∫ y, u y • κ (x - y) := by
  simp [contDiffPairingCLM, contDiffPairingLinearMap]

private noncomputable def contDiffPairing {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ) :
    PParabolic.Space n → c10gContDiffLOne n →L[ℝ] F :=
  fun x => contDiffPairingCLM κ hκ hcκ x

private theorem contDiff_pairing_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (x : PParabolic.Space n) (u : c10gContDiffLOne n) :
    contDiffPairing κ hκ hcκ x u = ∫ y, u y • κ (x - y) :=
  contDiff_pairingCLM_apply κ hκ hcκ x u

private noncomputable def contDiffPairingDerivative {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (x : PParabolic.Space n) :
    PParabolic.Space n →L[ℝ] (c10gContDiffLOne n →L[ℝ] F) := by
  let κ' := fun z => fderiv ℝ κ z
  let hκ' : ContDiff ℝ (⊤ : ℕ∞) κ' := (contDiff_infty_iff_fderiv.mp hκ).2
  let hcκ' : HasCompactSupport κ' := HasCompactSupport.fderiv (𝕜 := ℝ) hcκ
  exact ContinuousLinearMap.flipₗᵢ ℝ (c10gContDiffLOne n) (PParabolic.Space n) F
    (contDiffPairingCLM κ' hκ'.continuous hcκ' x)

private theorem contDiff_pairingDerivative_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (x h : PParabolic.Space n)
    (u : c10gContDiffLOne n) :
    contDiffPairingDerivative κ hκ hcκ x h u =
      ∫ y, u y • (fderiv ℝ κ (x - y) h) := by
  let κ' := fun z => fderiv ℝ κ z
  have hκ' : ContDiff ℝ (⊤ : ℕ∞) κ' := (contDiff_infty_iff_fderiv.mp hκ).2
  have hcκ' : HasCompactSupport κ' := HasCompactSupport.fderiv (𝕜 := ℝ) hcκ
  have hi : Integrable (fun y => u y • κ' (x - y)) volume :=
    contDiff_integrable_pairing κ' hκ'.continuous hcκ' x u
  change (contDiffPairingCLM κ' hκ'.continuous hcκ' x u) h = _
  rw [contDiff_pairingCLM_apply]
  rw [ContinuousLinearMap.integral_apply hi h]
  apply integral_congr_ae
  filter_upwards with y
  rfl

private theorem contDiff_pairing_contDiff_finite (m : ℕ) :
    ∀ {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (κ : PParabolic.Space n → F)
      (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ),
      ContDiff ℝ (m : ℕ∞) (contDiffPairing κ hκ.continuous hcκ) := by
  induction m with
  | zero =>
      intro n F _ _ _ κ hκ hcκ
      let P := contDiffPairing κ hκ.continuous hcκ
      have hP (x : PParabolic.Space n) (u : c10gContDiffLOne n) :
          P x u = ∫ y, u y • κ (x - y) := contDiff_pairing_apply κ hκ.continuous hcκ x u
      obtain ⟨DB, _hDB, hAt⟩ :=
        PParabolic.Analysis.Internal.SpatialLpMollification.hasFDerivAt_l1_kernel_eval κ P hκ hcκ hP
      have hdiff : Differentiable ℝ P := fun x => (hAt x).differentiableAt
      exact contDiff_zero.mpr hdiff.continuous
  | succ m ih =>
      intro n F _ _ _ κ hκ hcκ
      let P := contDiffPairing κ hκ.continuous hcκ
      have hP (x : PParabolic.Space n) (u : c10gContDiffLOne n) :
          P x u = ∫ y, u y • κ (x - y) := contDiff_pairing_apply κ hκ.continuous hcκ x u
      obtain ⟨DB, hDB, hAt⟩ :=
        PParabolic.Analysis.Internal.SpatialLpMollification.hasFDerivAt_l1_kernel_eval κ P hκ hcκ hP
      have hκ' : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ κ z) :=
        (contDiff_infty_iff_fderiv.mp hκ).2
      have hcκ' : HasCompactSupport (fun z => fderiv ℝ κ z) :=
        HasCompactSupport.fderiv (𝕜 := ℝ) hcκ
      let P' := contDiffPairing (fun z => fderiv ℝ κ z) hκ'.continuous hcκ'
      have hP'smooth : ContDiff ℝ (m : ℕ∞) P' := ih _ hκ' hcκ'
      have hDBeq (x : PParabolic.Space n) :
          DB x = contDiffPairingDerivative κ hκ hcκ x := by
        ext h u
        rw [hDB x h u, contDiff_pairingDerivative_apply]
      have hAt' (x : PParabolic.Space n) :
          HasFDerivAt P (contDiffPairingDerivative κ hκ hcκ x) x := by
        simpa only [hDBeq x] using hAt x
      have hdiff : Differentiable ℝ P := fun x => (hAt' x).differentiableAt
      have hderivEq : fderiv ℝ P = fun x => contDiffPairingDerivative κ hκ hcκ x := by
        funext x
        exact (hAt' x).fderiv
      have hderivSmooth :
          ContDiff ℝ (m : ℕ∞) (fun x => contDiffPairingDerivative κ hκ hcκ x) := by
        rw [contDiff_clm_apply_iff]
        intro h
        let evalh : (PParabolic.Space n →L[ℝ] F) →L[ℝ] F :=
          ContinuousLinearMap.apply ℝ F h
        have heq (x : PParabolic.Space n) :
            contDiffPairingDerivative κ hκ hcκ x h =
              (evalh.comp (P' x)) := by
          ext u
          have hi : Integrable
              (fun y => u y • (fderiv ℝ κ (x - y))) volume :=
            contDiff_integrable_pairing (fun z => fderiv ℝ κ z)
              hκ'.continuous hcκ' x u
          rw [contDiff_pairingDerivative_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            contDiff_pairing_apply, ContinuousLinearMap.integral_apply hi h]
          apply integral_congr_ae
          filter_upwards with y
          rfl
        have hcomp : ContDiff ℝ (m : ℕ∞)
            (fun x => evalh.comp (P' x)) := by
          exact (contDiff_const : ContDiff ℝ (m : ℕ∞) fun _ : PParabolic.Space n => evalh)
            |>.clm_comp hP'smooth
        convert hcomp using 1
        funext x
        exact heq x
      change ContDiff ℝ ((m : ℕ∞) + 1) P
      rw [contDiff_succ_iff_fderiv]
      refine ⟨hdiff, ?_, ?_⟩
      · intro hω
        norm_num at hω
      · rw [hderivEq]
        exact hderivSmooth

private theorem contDiff_pairing_contDiff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) :
    ContDiff ℝ (⊤ : ℕ∞) (contDiffPairing κ hκ.continuous hcκ) := by
  apply contDiff_infty.mpr
  intro m
  exact contDiff_pairing_contDiff_finite m κ hκ hcκ

/-- For every smooth compactly supported Banach-valued kernel, the formula-defined
L1 pairing is smooth to all orders in the operator norm.
-/
theorem contDiff_l1_kernel_eval {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (κ : PParabolic.Space n → F)
    (B : PParabolic.Space n →
      Lp ℝ 1 (volume : Measure (PParabolic.Space n)) →L[ℝ] F)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hB : ∀ x u, B x u = ∫ y, u y • κ (x - y)) :
    ContDiff ℝ (⊤ : ℕ∞) B := by
  have hBpair : B = contDiffPairing κ hκ.continuous hcκ := by
    funext x
    ext u
    rw [hB, contDiff_pairing_apply]
  rw [hBpair]
  exact contDiff_pairing_contDiff κ hκ hcκ
end PParabolic.Analysis.Internal.SpatialLpMollification

end
