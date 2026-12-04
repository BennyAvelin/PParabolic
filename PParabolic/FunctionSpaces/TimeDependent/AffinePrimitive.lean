/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Exact original-time primitives of finite affine interpolants.
Partial source cells integrate to the literal clipped ramp lengths. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Wiener.Evolution

variable {b T : ℝ} {K : ℕ}

private theorem partial_cell_mass (hbt : b < T) (hK : 0 < K)
    (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t).real
      {τ : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK τ = k} =
        min (max (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) 0)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) := by
  let a := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
  let c := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
  let z : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨min t.val c.val,
    le_min t.property.1 c.property.1, (min_le_left _ _).trans t.property.2⟩
  have hi : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a c ∩ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t = PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a z := by
    ext τ
    change ((a.val < τ.val ∧ τ.val ≤ c.val) ∧ (b < τ.val ∧ τ.val ≤ t.val)) ↔
      (a.val < τ.val ∧ τ.val ≤ min t.val c.val)
    constructor
    · rintro ⟨⟨ha, hc⟩, hb, ht⟩
      exact ⟨ha, le_min ht hc⟩
    · rintro ⟨ha, hz⟩
      exact ⟨⟨ha, hz.trans (min_le_right _ _)⟩,
        a.property.1.trans_lt ha, hz.trans (min_le_left _ _)⟩
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, measureReal_restrict_apply
    (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k), PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_fiber, hi,
    Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice, ENNReal.toReal_ofReal']
  change max (min t.val c.val - a.val) 0 = _
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hac : c.val - a.val = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k
  change max (min t.val c.val - a.val) 0 =
    min (max (t.val - a.val) 0) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
  by_cases hta : t.val ≤ a.val
  · rw [max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hta)),
      max_eq_right (sub_nonpos.mpr hta), min_eq_left hh.le]
  · have hat := (lt_of_not_ge hta).le
    by_cases htc : t.val ≤ c.val
    · rw [min_eq_left htc, max_eq_left (sub_nonneg.mpr hat),
        min_eq_left (by linarith only [htc, hac])]
    · have hct := (lt_of_not_ge htc).le
      rw [min_eq_right hct, hac, max_eq_left hh.le,
        max_eq_left (sub_nonneg.mpr hat),
        min_eq_right (by linarith only [hct, hac])]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The primitive of a finite step profile is the sum of its partial-cell integrals. -/
private theorem bochnerPrimitive_uniformStepProfile (hbt : b < T) (hK : 0 < K)
    (d : Fin K → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d) t =
      ∑ k : Fin K, (min (max (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) 0)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)) • d k := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_sum_indicator, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_indicator_const _ (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k),
      partial_cell_mass]
  · intro k _
    exact ((integrable_const (d k)).indicator
      (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k)).integrableOn

/-- The literal finite affine interpolant is the primitive of its inverse-step jumps. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_sub_initial_eq_bochnerPrimitive (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t - u 0 =
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ • (u k.succ - u k.castSucc))) t := by
  rw [Wiener.Evolution.bochnerPrimitive_uniformStepProfile]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, PParabolic.FunctionSpaces.Internal.Evolution.uniformRamp, div_eq_mul_inv]

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- Finite canonical dual slopes are integrable, with no regularity premise on H knots. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_affineDualDerivative (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T u)

/-- Exact identification with the literal original-time Banach primitive at all closed times. -/
private theorem hToDual_affinePath_sub_initial_eq_bochnerPrimitive
    (hbt : b < T) (hK : 0 < K) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t) -
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (u 0) =
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u) t := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes
  have h := PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_sub_initial_eq_bochnerPrimitive hbt hK
    (fun j => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (u j)) t
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, map_add, map_sum, map_smul, map_sub,
    PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes] using h

/-- Actual vector increments over every ordered closed source slice, including endpoints. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hToDual_affinePath_sub_eq_integral (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t - PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u s) =
      ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_affineDualDerivative hn p ho hb hp hbt hK u) s t hst,
    ← Wiener.Evolution.hToDual_affinePath_sub_initial_eq_bochnerPrimitive hn p ho hb hp hbt hK u t,
    ← Wiener.Evolution.hToDual_affinePath_sub_initial_eq_bochnerPrimitive hn p ho hb hp hbt hK u s,
    sub_sub_sub_cancel_right, map_sub]

/-- The exact coefficient-one Hölder bound, valid for every source exponent greater than one. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_hToDual_affinePath_sub_le (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t - PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u s)‖ ≤
      (t.val - s.val) ^ (1 / p.val) *
        (∫ τ, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u τ‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ^ (1 / p.conjugate) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    infer_instance
  have hd := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative_conjugate hn p ho hb hp hbt hK u).norm.restrict
    (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (Real.HolderConjugate.conjExponent p.one_lt)
    (f := fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => (1 : ℝ))
    (g := fun τ => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u τ‖)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun τ => norm_nonneg _)
    (memLp_const 1) hd
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
    PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s t hst] at hh
  rw [PParabolic.FunctionSpaces.Internal.Evolution.hToDual_affinePath_sub_eq_integral hn p ho hb hp hbt hK u s t hst]
  exact (norm_integral_le_integral_norm _).trans hh

end Wiener.Evolution
end
