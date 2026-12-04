/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.AbsoluteTruncation
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.FDeriv.Pow
namespace Wiener
end Wiener

/-! The two-dimensional p=2 endpoint, from W1,1 GNS applied to the square. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Wiener

private theorem clm_norm_le_sum_basis {n : ℕ} (T : PParabolic.Space n →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ i, x i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => x i)]
    simp only [Finset.mem_univ, ite_true]
  calc
    ‖T x‖ = ‖T (∑ i, x i • PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [← hx]
    _ = ‖∑ i, x i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i, ‖x i • T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i, ‖x‖ * ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (norm_le_pi_norm x i) (norm_nonneg _)
    _ = (∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖) * ‖x‖ := by rw [← Finset.mul_sum]; ring

private theorem clm_norm_le_two_gradient (T : PParabolic.Space 2 →L[ℝ] ℝ) :
    ‖T‖ ≤ 2 * ‖PParabolic.HilbertVec.ofVec (fun i => T (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := by
  calc
    ‖T‖ ≤ ∑ i, ‖T (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := clm_norm_le_sum_basis T
    _ ≤ ∑ _i : Fin 2, ‖PParabolic.HilbertVec.ofVec (fun i => T (PParabolic.FunctionSpaces.Internal.basisVec i))‖ :=
      Finset.sum_le_sum fun i _ => PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (fun i => T (PParabolic.FunctionSpaces.Internal.basisVec i))) i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]

/-- The endpoint on compact smooth functions, with an explicit universal
coefficient. The only Sobolev input is Mathlib's W1,1 GNS inequality. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.spatial_ladyzhenskaya_smooth (φ : PParabolic.Space 2 → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    let G := fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (∫⁻ x, ‖φ x‖ₑ ^ (4:ℝ)) ≤
      16 * (∫⁻ x, ‖G x‖ₑ ^ (2:ℝ)) * (∫⁻ x, ‖φ x‖ₑ ^ (2:ℝ)) := by
  dsimp only
  let G := fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hG : Continuous G := (PParabolic.HilbertVec.ofVecL 2).continuous.comp
    (continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsq := lintegral_pow_le_pow_lintegral_fderiv_aux (ι := Fin 2) (p := 2)
    (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using Real.HolderConjugate.two_two)
    ((hφ.of_le (by simp)).pow 2) (hc.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hderiv (x : PParabolic.Space 2) :
      ‖fderiv ℝ (fun x => φ x ^ 2) x‖ₑ ≤ 4 * ‖φ x‖ₑ * ‖G x‖ₑ := by
    have heq : fderiv ℝ (fun x => φ x ^ 2) x = (2*φ x) • fderiv ℝ φ x := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
        fderiv_fun_pow 2 (hφ.differentiable (by simp) x)
    have hb := Wiener.clm_norm_le_two_gradient (fderiv ℝ φ x)
    have hb' : ‖fderiv ℝ (fun x => φ x ^ 2) x‖ ≤ 4 * |φ x| *‖G x‖ := by
      simp only [heq,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        2 * |φ x| *‖fderiv ℝ φ x‖ ≤ 2 * |φ x| *(2*‖G x‖) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    simp only [← ofReal_norm, Real.norm_eq_abs]
    have he : (4:ℝ≥0∞)*ENNReal.ofReal |φ x| *ENNReal.ofReal ‖G x‖ =
        ENNReal.ofReal (4 * |φ x| *‖G x‖) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * |φ x|)]
    rw [he]
    exact ENNReal.ofReal_le_ofReal hb'
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hφ.continuous.aestronglyMeasurable.enorm hG.aestronglyMeasurable.enorm
  have hD : (∫⁻ x, ‖fderiv ℝ (fun x => φ x ^ 2) x‖ₑ) ≤
      4 * ((∫⁻ x, ‖φ x‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ)) *
        (∫⁻ x, ‖G x‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ))) := by
    calc
      _ ≤ ∫⁻ x, 4*‖φ x‖ₑ*‖G x‖ₑ := lintegral_mono hderiv
      _ = 4 * ∫⁻ x, ‖φ x‖ₑ*‖G x‖ₑ := by
        simp_rw [mul_assoc]
        exact lintegral_const_mul' _ _ (by norm_num)
      _ ≤ _ := mul_le_mul' le_rfl hH
  have hL : (∫⁻ x, ‖φ x‖ₑ ^ (4:ℝ)) ≤
      (∫⁻ x, ‖fderiv ℝ (fun x => φ x ^ 2) x‖ₑ) ^ (2:ℝ) := by
    convert hsq using 1
    apply lintegral_congr
    intro x
    rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  exact hL.trans ((ENNReal.rpow_le_rpow hD (by norm_num)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
    ac_rfl))

end Wiener
