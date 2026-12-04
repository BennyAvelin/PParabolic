/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Actual affine/step mismatch on source cells. The reaction and gradient use
Hbar and Vbar; J(Vhat) = Uhat, whereas J(Vbar) = Hbar. No finite interpolant is
asserted to be an evolution witness. All estimates allow arbitrary positive h. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Evolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)

/-- On the actual source cell, the mismatch has the negative remaining-cell factor. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.affineProfile_sub_step_eq (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t =
      - (1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
      (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ - u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc) := by
  have ht := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u _ _ ht.1.le ht.2, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  change (1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) • u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc +
    ((t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) • u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ -
    u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ = _
  rw [neg_smul, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
  abel

/-- The remaining-cell factor belongs to [0,1], with no upper restriction on h. -/
private theorem remaining_cell_factor_mem (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    0 ≤ 1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K ∧
    1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K ≤ 1 := by
  have ht := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
  have hθ0 := div_nonneg (sub_nonneg.mpr ht.1.le) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hθ1 : (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K ≤ 1 := by
    apply (div_le_one (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)).mpr
    linarith only [ht.2, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)]
  exact ⟨sub_nonneg.mpr hθ1, sub_le_self 1 hθ0⟩

/-- Pointwise H mismatch is controlled by the jump of the very same chain. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.norm_affineProfile_sub_step_le (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t‖ ≤
      ‖u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ - u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc‖ := by
  rw [PParabolic.Existence.Internal.Evolution.affineProfile_sub_step_eq, norm_smul, norm_neg,
    Real.norm_of_nonneg (Wiener.Evolution.remaining_cell_factor_mem hbt hK t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (Wiener.Evolution.remaining_cell_factor_mem hbt hK t).2

/-- Both interpolations are strongly Bochner measurable, and so is their gap. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step (u : Fin (K + 1) → E) (r : ℝ≥0∞) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt hK u r).sub
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (fun k => u k.succ) r)

/-- The exact mesh factor multiplying the sum of squared jumps. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_sq_affineProfile_sub_step_le (u : Fin (K + 1) → E) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2 := by
  have h := integral_mono_of_nonneg
    (Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time b T => sq_nonneg
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t‖)
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK (fun k => ‖u k.succ - u k.castSucc‖ ^ 2))
    (Eventually.of_forall fun t =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (PParabolic.Existence.Internal.Evolution.norm_affineProfile_sub_step_le hbt hK u t))
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile] at h
  exact h

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- The canonical dual gap belongs to every Bochner Lr, without an integrability premise. -/
private theorem memLp_hToDual_affinePath_sub_step (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (r : ℝ≥0∞) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t)) r
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp).comp_memLp'
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt hK u r)

/-- All profiles of specified arrays have strong Bochner membership, including both gaps. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_euler_profiles (v₀ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) (r : ℝ≥0∞) :
    MemLp (PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (Fin.cases v₀ w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (fun k => u k.succ) r
  · exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w r
  · exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK d r
  · apply PParabolic.Existence.Internal.Evolution.memLp_affineProfile
  · exact PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt hK u r
  · exact PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt hK u r
  · exact Wiener.Evolution.memLp_hToDual_affinePath_sub_step hbt hK hn p ho hb hp u r

/-- Exact canonical V* mismatch: the inverse h in d cancels the displayed h.
The negative sign is forced by using the right endpoint as Hbar. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.hToDual_affinePath_sub_step_eq (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t) =
      (-(1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc).val) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) •
        PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u t := by
  change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
    (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => u k.succ) t) = _
  rw [PParabolic.Existence.Internal.Evolution.affineProfile_sub_step_eq, map_smul]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes, map_smul,
    smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne', mul_one]

/-- The V* mismatch is at most h times the actual slope norm. -/
private theorem norm_hToDual_affinePath_sub_step_le (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t)‖ ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u t‖ := by
  rw [PParabolic.Existence.Internal.Evolution.hToDual_affinePath_sub_step_eq, norm_smul, norm_mul, norm_neg,
    Real.norm_of_nonneg (remaining_cell_factor_mem hbt hK t).1,
    Real.norm_of_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le]
  calc
    _ ≤ (1 * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) * ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u t‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (remaining_cell_factor_mem hbt hK t).2 (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le) (norm_nonneg _)
    _ = _ := by rw [one_mul]

/-- Full conjugate-power estimate; valid for p' below or above two and h greater than one. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_rpow_hToDual_affinePath_sub_step_le (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t)‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ^ p.conjugate *
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u t‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hc : 0 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile hbt hK
    (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T u) p.conjugate).const_mul
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ^ p.conjugate)
  have h := integral_mono_of_nonneg
    (Eventually.of_forall fun t => Real.rpow_nonneg (norm_nonneg _) p.conjugate) hi
    (Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time b T => by
      have hr := Real.rpow_le_rpow (norm_nonneg _)
        (Wiener.Evolution.norm_hToDual_affinePath_sub_step_le hbt hK hn p ho hb hp u t) hc.le
      rw [Real.mul_rpow (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le (norm_nonneg _)] at hr
      exact hr)
  rw [integral_const_mul] at h
  exact h

/-- The dual estimate for an actual produced family, identified by every V test. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_rpow_hToDual_gap_le_of_action (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (d : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : ∀ k v, d k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
      inner ℝ (u k.succ - u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK u t)‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ^ p.conjugate *
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have h := PParabolic.Existence.Internal.Evolution.integral_rpow_hToDual_affinePath_sub_step_le hbt hK hn p ho hb hp u
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.Existence.Internal.Evolution.affineDualSlopes_eq_of_action hn p ho hb hp u d hd] at h
  exact h

end Wiener.Evolution
end
