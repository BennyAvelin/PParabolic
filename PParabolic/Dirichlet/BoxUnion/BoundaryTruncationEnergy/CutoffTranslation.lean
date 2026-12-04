/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal
namespace Wiener.Resolutivity.Dirichlet

/-- A fixed smooth compact cutoff and each of its spatial coordinate
 derivatives have uniform Lipschitz bounds under time translation. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_time_translation_bounds {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ≥0, (∀ x t h, ‖φ (x,t+h) - φ (x,t)‖ ≤ C * |h|) ∧
      ∀ i : Fin n, ∃ Ci : ℝ≥0, ∀ x t h,
        ‖fderiv ℝ φ (x,t+h) (PParabolic.FunctionSpaces.Internal.basisVec i,0) -
          fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)‖ ≤ Ci * |h| := by
  obtain ⟨C,hC⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz
    (hφ.of_le (by simp)) hcφ
  refine ⟨C, ?_, ?_⟩
  · intro x t h
    have ht := hC.norm_sub_le (x,t+h) (x,t)
    have he : ‖((x,t+h) : PParabolic.Space n × ℝ) - (x,t)‖ = |h| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    simpa only [he] using ht
  · intro i
    let g : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    have hg : ContDiff ℝ 1 g := (hφ.fderiv_right (m := 1) (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
    obtain ⟨Ci,hCi⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz hg
      (hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0))
    refine ⟨Ci, ?_⟩
    intro x t h
    have ht := hCi.norm_sub_le (x,t+h) (x,t)
    have he : ‖((x,t+h) : PParabolic.Space n × ℝ) - (x,t)‖ = |h| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    simpa only [he, g] using ht

/-- The spatial derivative vector of the fixed cutoff also varies at most
linearly with the time step, uniformly over space and time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_spatial_gradient_time_translation_bound {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t h,
      ‖(PParabolic.HilbertVec.ofVecL n) (fun i => fderiv ℝ φ (x,t+h) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) -
        (PParabolic.HilbertVec.ofVecL n) (fun i => fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0))‖ ≤ C * |h| := by
  classical
  obtain ⟨_C,_hC,hi⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_time_translation_bounds φ hφ hcφ
  choose Ci hCi using hi
  let K : ℝ := ∑ i : Fin n, (Ci i : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => (Ci i).coe_nonneg
  refine ⟨‖PParabolic.HilbertVec.ofVecL n‖ * K, mul_nonneg (norm_nonneg _) hK, ?_⟩
  intro x t h
  let v : PParabolic.Space n := fun i =>
    fderiv ℝ φ (x,t+h) (PParabolic.FunctionSpaces.Internal.basisVec i,0) - fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hv : ‖v‖ ≤ K * |h| := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (abs_nonneg h))).2
    intro i
    have hle : (Ci i : ℝ) ≤ K := Finset.single_le_sum
      (fun j _ => (Ci j).coe_nonneg) (Finset.mem_univ i)
    exact (hCi i x t h).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg h))
  have he : (PParabolic.HilbertVec.ofVecL n) v =
      (PParabolic.HilbertVec.ofVecL n) (fun i => fderiv ℝ φ (x,t+h) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) -
      (PParabolic.HilbertVec.ofVecL n) (fun i => fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) := by
    rw [← map_sub]
    rfl
  rw [← he]
  exact ((PParabolic.HilbertVec.ofVecL n).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (by ring))

end Wiener.Resolutivity.Dirichlet
end
