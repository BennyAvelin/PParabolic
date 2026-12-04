/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.VariableWeight
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! Remove the cutoff amplitude normalization internally. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
  [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] {J G : ℝ → ℝ} {A : ℝ≥0}

omit [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] in
private theorem primitiveEnergy_const_smul (c : ℝ) (q : PParabolic.Space n →ᵇ ℝ) (v : PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (c • q) J v = c * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J v := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, ← integral_const_mul]
  congr 1
  funext x
  change (c * q x) * J (v x) = c * (q x * J (v x))
  exact mul_assoc _ _ _

private theorem primitiveCorrectionPath_const_smul
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q) (c : ℝ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm (fun s => c • q s) (hq.const_smul c) t =
      c * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq t := by
  change PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (deriv (fun s => c • q s) t.val) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG (U t)) = _
  have hder : deriv (fun s => c • q s) t.val = c • deriv q t.val :=
    ((hq.differentiable (by norm_num) t.val).hasDerivAt.const_smul c).deriv
  rw [hder, map_smul,
    smul_apply, smul_eq_mul]
  rfl

/-- Arbitrary nonnegative regular cutoffs satisfy the chain. Their compact
closed-time range supplies the amplitude bound internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.variablePrimitiveEnergy_time_identity_of_nonneg
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)) :
    Integrable (fun t => d t (w t) +
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U t) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q s.val) J (U s) =
          ∫ τ, d τ (w τ) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨C, hC⟩ := (isCompact_range
    (hq.continuous.comp (continuous_subtype_val : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => t.val)))).isBounded.exists_norm_le
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let c : ℝ := M⁻¹
  have hc : 0 < c := inv_pos.mpr hM
  have hqbound (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) : q t.val x ≤ M :=
    (le_abs_self _).trans (((q t.val).norm_coe_le_norm x).trans
      ((hC _ (mem_range_self t)).trans (le_max_left C 1)))
  have hn0 (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) : 0 ≤ (c • q t.val) x :=
    mul_nonneg hc.le (hq0 t x)
  have hn1 (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) : (c • q t.val) x ≤ 1 := by
    change c * q t.val x ≤ 1
    calc
      _ ≤ c * M := mul_le_mul_of_nonneg_left (hqbound t x) hc.le
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hscaled : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (c • w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (c • q t.val) x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
    filter_upwards [hshared] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_smul]
    filter_upwards [Lp.coeFn_smul c (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t)), ht] with x hx ht'
    rw [hx, Pi.smul_apply, smul_eq_mul, ht']
    change c * (q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)) = (c * q t.val x) * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
    exact (mul_assoc _ _ _).symm
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.variablePrimitiveEnergy_time_identity hp hbt U hJ hG hm
    (fun t => c • q t) (hq.const_smul c) hn0 hn1 hd (hw.const_smul c) hweak hscaled
  refine ⟨(PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hw).add
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq)), fun s t hst => ?_⟩
  have he := hchain.2 s t hst
  have heInt : (∫ τ, d τ ((c • w) τ) +
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm (fun r => c • q r) (hq.const_smul c) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      c * ∫ τ, d τ (w τ) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with τ
    rw [Pi.smul_apply, map_smul, smul_eq_mul,
      Wiener.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath_const_smul U hJ hG hm q hq c (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ), mul_add]
  rw [Wiener.LocalEnergy.Nonlinear.Time.primitiveEnergy_const_smul, Wiener.LocalEnergy.Nonlinear.Time.primitiveEnergy_const_smul, heInt, ← mul_sub] at he
  exact mul_left_cancel₀ hc.ne' he

end Wiener.LocalEnergy.Nonlinear.Time
end
