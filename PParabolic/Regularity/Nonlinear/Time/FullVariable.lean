/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.NonnegativeWeight
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Family
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! The actual original-data chain for a joint regular cutoff. Time and spatial
derivatives are actual classical derivatives of the supplied cutoff. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution

variable {α : Type*} [TopologicalSpace α]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.deriv_cutoff_apply (q : ℝ → α →ᵇ ℝ) (hq : ContDiff ℝ 1 q) (t : ℝ) (x : α) :
    deriv (fun s => q s x) t = (deriv q t) x := by
  let L : (α →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have hL : HasFDerivAt (fun f : α →ᵇ ℝ => f x) L (q t) := L.hasFDerivAt
  exact (hL.comp_hasDerivAt t ((hq.differentiable (by norm_num) t).hasDerivAt)).deriv


variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
  {J G : ℝ → ℝ} {A : ℝ≥0}

private theorem primitiveCorrectionPath_eq_integral [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq t =
      ∫ x, deriv (fun s => q s x) t.val * J (U t x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (deriv q t.val) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG (U t)) = _
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing_primitiveL1 hJ hG, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy]
  simp_rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.deriv_cutoff_apply q hq]

/-- Original full-energy data internally produce the actual nonlinear tests
and the variable-cutoff primitive identity. The two spatial-gradient inputs
characterize the cutoff only; the nonlinear test gradient is proved internally.
There is no common compact-support or top-time vanishing premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_variable_primitive_time_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (J G : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : ContDiff ℝ 1 G) (hm : Monotone G)
    {B : ℝ} (hB : ∀ s, |deriv G s| ≤ B)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hqt : ContDiff ℝ 1 q)
    (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hqc : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContDiff ℝ 1 (q t.val : PParabolic.Space n → ℝ))
    (hcq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, HasCompactSupport (q t.val : PParabolic.Space n → ℝ))
    (hsq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, tsupport (q t.val : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ t x, dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t.val) x)
    (hdqc : Continuous dq)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x) :
    let w := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)
      (hqc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hcq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hsq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) G hG hB (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q t.val x * deriv G ((z t).val.fst x)) • (z t).val.snd x +
          G ((z t).val.fst x) • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        ∫ x, deriv (fun s => q s x) t.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U t) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q s.val) J (U s) =
          (∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
            ∫ τ, (∫ x, deriv (fun r => q r x) τ.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.fullEnergy_test_family hb hp he (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => q t.val)
    dq hqc hcq hsq hdq (hqt.continuous.comp continuous_subtype_val) hdqc G hG hB
  have hL := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hB
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.variablePrimitiveEnergy_time_identity_of_nonneg hp hbt U hJ hL hm q hqt hq0
    he.2.1 hw.1 he.2.2.2 hw.2.1
  have hd := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing he.2.1 hw.1
  have hc := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hL hm q hqt)
  have heq (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hL hm q hqt (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) =
      ∫ x, deriv (fun r => q r x) τ.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    Wiener.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath_eq_integral U hJ hL hm q hqt (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
  refine ⟨hw.1, hw.2.2, hd, hc.congr (Eventually.of_forall heq), fun s t hst => ?_⟩
  have hds : Integrable (fun τ => d τ
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ).val) (hqc _) (hcq _) (hsq _) G hG hB (z τ)))
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hd.integrableOn
  have hcs : Integrable (fun τ => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hL hm q hqt (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hc.integrableOn
  rw [hchain.2 s t hst, integral_add hds hcs]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall heq

/-- The original-data joint-cutoff chain for every C2 convex J with globally
bounded actual J'', retaining arbitrary J(0), J'(0) and both endpoints. -/
private theorem fullEnergy_variable_convex_C2_time_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (J : ℝ → ℝ) (hJ : ContDiff ℝ 2 J) (hc : ConvexOn ℝ univ J)
    {B : ℝ} (hB : ∀ s, |deriv (deriv J) s| ≤ B)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hqt : ContDiff ℝ 1 q)
    (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hqc : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContDiff ℝ 1 (q t.val : PParabolic.Space n → ℝ))
    (hcq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, HasCompactSupport (q t.val : PParabolic.Space n → ℝ))
    (hsq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, tsupport (q t.val : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ t x, dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t.val) x)
    (hdqc : Continuous dq)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x) :
    let w := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)
      (hqc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hcq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hsq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (deriv J) hJ.deriv' hB (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q t.val x * deriv (deriv J) ((z t).val.fst x)) • (z t).val.snd x +
          deriv J ((z t).val.fst x) • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        ∫ x, deriv (fun s => q s x) t.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U t) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q s.val) J (U s) =
          (∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
            ∫ τ, (∫ x, deriv (fun r => q r x) τ.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hdJ : Differentiable ℝ J := hJ.differentiable (by norm_num)
  exact PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_variable_primitive_time_identity hp hbt he J (deriv J)
    (fun s => (hdJ s).hasDerivAt) hJ.deriv'
    (fun x y hxy => hc.monotoneOn_deriv (fun s _ => hdJ s)
      (mem_univ x) (mem_univ y) hxy) hB q hqt dq hqc hcq hsq hdq hdqc hq0

/-- Bottom-only vanishing removes the initial energy. No upper-time support
condition is imposed, and the actual upper-time primitive is retained. -/
private theorem fullEnergy_variable_primitive_time_upper
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (J G : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : ContDiff ℝ 1 G) (hm : Monotone G)
    {B : ℝ} (hB : ∀ s, |deriv G s| ≤ B)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hqt : ContDiff ℝ 1 q)
    (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hqc : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContDiff ℝ 1 (q t.val : PParabolic.Space n → ℝ))
    (hcq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, HasCompactSupport (q t.val : PParabolic.Space n → ℝ))
    (hsq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, tsupport (q t.val : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ t x, dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t.val) x)
    (hdqc : Continuous dq)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    (hqb : ∀ x, q b x = 0) :
    let w := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)
      (hqc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hcq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hsq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) G hG hB (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q t.val x * deriv G ((z t).val.fst x)) • (z t).val.snd x +
          G ((z t).val.fst x) • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        ∫ x, deriv (fun s => q s x) t.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U t) =
          (∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) +
            ∫ τ, (∫ x, deriv (fun r => q r x) τ.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t := by
  have hmain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_variable_primitive_time_identity hp hbt he J G hJ hG hm hB
    q hqt dq hqc hcq hsq hdq hdqc hq0
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, fun t => ?_⟩
  have hzero : PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val) J (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0 := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change q b x * J (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) = 0
    rw [hqb x, zero_mul]
  simpa only [hzero, sub_zero] using
    hmain.2.2.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1

end Wiener.LocalEnergy.Nonlinear.Time
end
