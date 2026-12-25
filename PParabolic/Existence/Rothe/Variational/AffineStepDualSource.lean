/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Variational.AffineStepIdentity
public import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal BigOperators
namespace Wiener.Evolution

theorem _root_.PParabolic.Existence.Internal.Evolution.source_affine_step_exact_and_dual {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 < p.val) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (b T : ℝ) (hbt : b < T) (K : ℕ) (hK : 0 < K)
    (z : Fin (K+1) → PParabolic.FunctionSpaces.ValueLp D) :
    let A := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) he
    let gap := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => z k.succ) t
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, gap t =
      (1-(t.val-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        (z (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc-z (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ)) ∧
    (∀ a h : ℝ, 0 < h → (∫ t in a..a+h, (1-(t-a)/h)^2) = h/3) ∧
    (∫ t, ‖gap t‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 3 * ∑ k : Fin K, ‖z k.succ-z k.castSucc‖^2 ∧
    (eLpNorm gap 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal^2 =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 3 * ∑ k : Fin K, ‖z k.succ-z k.castSucc‖^2 ∧
    (∀ w : PParabolic.FunctionSpaces.ValueLp D, ‖A w‖ ≤ ‖A‖*‖w‖) ∧
    (∀ a : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ, MemLp a 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
      (eLpNorm a p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        (T-b)^(1/p.conjugate-1/2)*(eLpNorm a 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal) ∧
    (eLpNorm (fun t => A (gap t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
      ‖A‖*(T-b)^(1/p.conjugate-1/2)*
        Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 3 * ∑ k : Fin K, ‖z k.succ-z k.castSucc‖^2) := by
  let A := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := ho) (hb := hb) he
  let gap := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => z k.succ) t
  have hq : p.dual.q ≤ 2 := by
    rw [PParabolic.Exponent.dual_q, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    change p.val / (p.val-1) ≤ 2
    apply (div_le_iff₀ (by linarith only [hp])).mpr
    linarith only [hp]
  have hholder {E : Type} [NormedAddCommGroup E]
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (hf : MemLp f 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      (eLpNorm f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        (T-b)^(1/p.conjugate-1/2)*(eLpNorm f 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable
    have hfin : eLpNorm f 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) univ ^ (1/p.dual.q.toReal-1/(2 : ℝ≥0∞).toReal) ≠ ∞ :=
      ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (by rw [PParabolic.Exponent.dual_q, ENNReal.toReal_ofReal (zero_lt_one.trans p.one_lt_conjugate).le];
            have hh : p.conjugate ≤ 2 := by simpa only [PParabolic.Exponent.dual_q, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)] using hq
            norm_num
            simpa only [one_div] using (one_div_le_one_div_of_le (zero_lt_one.trans p.one_lt_conjugate) hh))
        (measure_ne_top _ _))
    have hr := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hbt).le,
      PParabolic.Exponent.dual_q, ENNReal.toReal_ofReal (zero_lt_one.trans p.one_lt_conjugate).le] at hr
    norm_num at hr
    simpa only [mul_comm, PParabolic.Exponent.dual_q, one_div] using hr
  have hg : MemLp gap 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt hK z 2
  have hAg := A.comp_memLp' hg
  have hbound := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hAg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => A.le_opNorm (gap t))) (2 : ℝ≥0∞)
  have hreal : (eLpNorm (fun t => A (gap t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
      ‖A‖*(eLpNorm gap 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hbound
    simpa only [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg A)] using h
  have hsquare := PParabolic.Existence.Internal.Evolution.affine_step_L2_norm_squared b T hbt K hK z
  have hsqrt : (eLpNorm gap 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal =
      Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 3 * ∑ k : Fin K, ‖z k.succ-z k.castSucc‖^2) := by
    rw [← hsquare, Real.sqrt_sq ENNReal.toReal_nonneg]
  refine ⟨?_, PParabolic.Existence.Internal.Evolution.integral_remaining_cell_sq, PParabolic.Existence.Internal.Evolution.affine_step_squared_integral b T hbt K hK z,
    hsquare, fun w => A.le_opNorm w, fun a ha => hholder a ha, ?_⟩
  · intro t
    change PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - _ = _
    rw [PParabolic.Existence.Internal.Evolution.affineProfile_sub_step_eq, neg_smul, ← smul_neg, neg_sub]
  · change (eLpNorm (fun t => A (gap t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤ _
    calc
      _ ≤ (T-b)^(1/p.conjugate-1/2) *
          (eLpNorm (fun t => A (gap t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := hholder _ hAg
      _ ≤ (T-b)^(1/p.conjugate-1/2) *
          (‖A‖*(eLpNorm gap 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal) :=
        mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg (sub_pos.mpr hbt).le _)
      _ = _ := by rw [hsqrt]; ring

end Wiener.Evolution
