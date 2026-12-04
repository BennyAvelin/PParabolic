/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Variational.EulerGapConvergence
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace Wiener.Evolution

lemma _root_.PParabolic.Existence.Internal.Evolution.integral_remaining_cell_sq (a h : ℝ) (hh : 0 < h) :
    (∫ t in a..a+h, (1-(t-a)/h)^2) = h/3 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (-h/3)*(1-(t-a)/h)^3)
      ((1-(t-a)/h)^2) t := by
    convert (((hasDerivAt_const t 1).sub
      (((hasDerivAt_id t).sub_const a).div_const h)).pow 3).const_mul (-h/3) using 1
    all_goals first | rfl | (dsimp; field_simp [hh.ne']; ring)
  have hi : IntervalIntegrable (fun t : ℝ => (1-(t-a)/h)^2) volume a (a+h) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  field_simp
  ring

theorem _root_.PParabolic.Existence.Internal.Evolution.affine_step_squared_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b T : ℝ) (hbt : b < T) (K : ℕ) (hK : 0 < K)
    (u : Fin (K+1) → E) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 3 * ∑ k : Fin K, ‖u k.succ - u k.castSucc‖^2 := by
  have hi := (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt hK u 2).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hcell : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t‖^2
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (1-(t.val-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)^2 *
        ‖u k.succ-u k.castSucc‖^2
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)] with t ht
    rw [PParabolic.Existence.Internal.Evolution.affineProfile_sub_step_eq, (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt hK t k).mpr ht,
      norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hcell, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k).le
      (fun t : ℝ => (1-(t-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)^2 *
        ‖u k.succ-u k.castSucc‖^2), intervalIntegral.integral_mul_const]
  have hend : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val + PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
    linarith only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k]
  rw [hend, PParabolic.Existence.Internal.Evolution.integral_remaining_cell_sq _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)]
lemma _root_.PParabolic.Existence.Internal.Evolution.eLpNorm_one_le_arbitrary {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (f : α → E) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f 1 μ ≤ eLpNorm f q μ * μ univ ^ (1-1/q.toReal) := by
  obtain ⟨g, hg, hle, heq⟩ := exists_measurable_le_lintegral_eq μ (fun x => ‖f x‖ₑ)
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hq hg.aestronglyMeasurable
  have hmono : eLpNorm g q μ ≤ eLpNorm f q μ :=
    eLpNorm_mono_enorm (fun x => by simpa only [enorm_eq_self] using hle x)
  calc
    _ = eLpNorm g 1 μ := by simp only [eLpNorm_one_eq_lintegral_enorm, enorm_eq_self]; exact heq
    _ ≤ _ := by simpa only [ENNReal.toReal_one, div_one] using hb
    _ ≤ _ := mul_le_mul hmono le_rfl (by positivity) (by positivity)

theorem _root_.PParabolic.Existence.Internal.Evolution.affine_step_L2_norm_squared {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b T : ℝ) (hbt : b < T) (K : ℕ) (hK : 0 < K)
    (u : Fin (K+1) → E) :
    (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal^2 =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 3 * ∑ k : Fin K, ‖u k.succ-u k.castSucc‖^2 := by
  have hm := PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt hK u 2
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg (fun _ => sq_nonneg _))]
  norm_num
  exact PParabolic.Existence.Internal.Evolution.affine_step_squared_integral b T hbt K hK u

theorem _root_.PParabolic.Existence.Internal.Evolution.affine_step_squared_integral_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b T : ℝ) (hbt : b < T)
    (u : (j : ℕ) → Fin ((j+1)+1) → E) (J : ℝ)
    (hjumps : ∀ j, ∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2 ≤ J) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t‖^2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
  have hupper : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1) / 3 * J) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using ((PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).div_const 3).mul_const J
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hupper
  rw [PParabolic.Existence.Internal.Evolution.affine_step_squared_integral b T hbt (j+1) (Nat.succ_pos j) (u j)]
  exact mul_le_mul_of_nonneg_left (hjumps j) (div_nonneg (PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos hbt j).le (by norm_num))

private theorem affine_common_L1_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b T : ℝ) (hbt : b < T) (p : ℝ) (hp : 1 < p)
    (u : (j : ℕ) → Fin ((j+1)+1) → E) (A J : ℝ)
    (hknots : ∀ j k, ‖u j k‖^2 ≤ A)
    (hjumps : ∀ j, ∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2 ≤ J)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hstrong : Tendsto (fun j => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t-z t)
      (ENNReal.ofReal p) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)-z t)
      1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let f (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t-z t
  let gap (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)-
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t
  let C := (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) univ ^ (1-1/(ENNReal.ofReal p).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]; exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < p)).mpr hp.le)) (measure_ne_top _ _)
  have hlow : Tendsto (fun j => eLpNorm (f j) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (a := (0 : ℝ≥0∞)) tendsto_const_nhds (h := fun j => eLpNorm (f j) (ENNReal.ofReal p) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)*C) ?_ (fun _ => bot_le) (fun j => PParabolic.Existence.Internal.Evolution.eLpNorm_one_le_arbitrary (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (f j) (q := ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr hp.le))
    simpa only [zero_mul, f] using ENNReal.Tendsto.mul_const hstrong (Or.inr hC)
  have hgap : Tendsto (fun j => eLpNorm (gap j) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_one] using PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero hbt u A J hknots hjumps 1 le_rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (a := (0 : ℝ≥0∞)) tendsto_const_nhds (by simpa only [add_zero] using hgap.add hlow) (fun _ => bot_le) (fun j => ?_)
  simp only [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ t, ‖gap j t‖ₑ + ‖f j t‖ₑ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply lintegral_mono
      intro t
      simpa only [gap, f, sub_add_sub_cancel] using enorm_add_le (gap j t) (f j t)
    _ = _ := lintegral_add_left' (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt (Nat.succ_pos j) (u j) 1).aestronglyMeasurable.enorm _
end Wiener.Evolution


