/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
public import PParabolic.FunctionSpaces.TimeDependent.AffineBoundaryIdentity
public import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Bounded time observations used to pass an actual affine approximation to its initial trace.
The finite affine boundary formula is the canonical arbitrary-H-knot identity.
This file concerns time observations and does not construct an Euler subsequence
or convergence data. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.Evolution
variable {b T : ℝ}

/-- A scalar time observation, built from the actual Mathlib Hölder pairing. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ := by
  letI : Fact (1 ≤ r.q) := ⟨r.q_one_lt.le⟩
  letI : Fact (1 ≤ r.dual.q) := ⟨r.dual.q_one_lt.le⟩
  letI : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) r.q r.dual.q).flip
    ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ r.dual.q).toLp (fun t => φ t.val))).comp
    (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))

/-- The observation acts by its literal integral on every Lp representative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (f : Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) r L φ hφ f =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (f t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : Fact (1 ≤ r.q) := ⟨r.q_one_lt.le⟩
  let : Fact (1 ≤ r.dual.q) := ⟨r.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL f,
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ r.dual.q).coeFn_toLp] with t hL hφt
  change (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) f) t *
    ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ r.dual.q).toLp (fun t => φ t.val)) t = _
  rw [hL, hφt]

/-- Passing to the Lp class does not change the literal scalar test integral. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) r L φ hφ (hf.toLp f) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (f t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- The actual Lp class of a continuous closed path, using compactness only. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp {X : Type*} [NormedAddCommGroup X] (r : PParabolic.Exponent)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) : Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (MemLp.of_bound (u.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    ‖u‖ (Eventually.of_forall fun t => u.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).toLp
      (fun t => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

/-- The closed path class retains its actual interior values almost everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn {X : Type*} [NormedAddCommGroup X] (r : PParabolic.Exponent)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) :
    PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp r u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
  MemLp.coeFn_toLp _

/-- The endpoint test is literally the affine real function with values one and zero. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest (b T x : ℝ) : ℝ := (T - x) / (T - b)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest (b T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest b T) :=
  (contDiff_const.sub contDiff_id).div_const _

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial (hbt : b < T) : PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest b T b = 1 :=
  div_self (sub_pos.mpr hbt).ne'

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal (b T : ℝ) : PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest b T T = 0 := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest, sub_self, zero_div]

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The actual Lp class of the canonical affine H difference derivative. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb hp hbt hK u p.dual.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u)

/-- The canonical derivative class agrees with its literal finite affine derivative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt hK u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u := MemLp.coeFn_toLp _

/-- Actual arbitrary H knots and actual strong/weak limits determine the original initial H
trace. This is a background criterion; it does not construct Euler convergence data. -/
private theorem initial_eq_of_affine_strong_weak_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (u : (j : ℕ) → Fin (j + 2) → PParabolic.FunctionSpaces.ValueLp D) (q₀ : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hinitial : Tendsto (fun j => u j 0) atTop (𝓝 q₀))
    (hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (by omega : 0 < j + 1) (u j))) atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)))
    (hdual : ∀ L : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt
        (by omega : 0 < j + 1) (u j))) atTop (𝓝 (L (hd.toLp d)))) :
    U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ := by
  apply PParabolic.FunctionSpaces.DirichletSpace.hToDual_injective (hn := hn) (ho := ho) (hb := hb) hp
  apply ContinuousLinearMap.ext
  intro v
  let φ := PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest b T
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest b T
  let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)
  let A : PParabolic.FunctionSpaces.Evolution.HPath D b T → ℝ := fun W =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior W t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let B : (PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) → ℝ := fun e =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hA (W : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional p L (deriv φ) (hφ.continuous_deriv (by simp))
        (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W) = A W := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W] with t ht
    rw [ht]
    rfl
  have hB (j : ℕ) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional p.dual (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (by omega : 0 < j + 1) (u j)) =
      B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (by omega : 0 < j + 1) (u j)) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn hp hbt (by omega : 0 < j + 1) (u j)]
      with t ht
    rw [ht]
    rfl
  have hAU : Tendsto (fun j => A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (by omega : 0 < j + 1) (u j)))
      atTop (𝓝 (A U)) := by
    rw [← hA U]
    exact (((PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p L (deriv φ)
      (hφ.continuous_deriv (by simp))).continuous.tendsto (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)).comp
        hstrong).congr (fun j => hA _)
  have hBU := hdual (PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p.dual
    (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp] at hBU
  simp only [hB] at hBU
  have hq := (L.continuous.tendsto q₀).comp hinitial
  have hfinite (j : ℕ) :
      A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (by omega : 0 < j + 1) (u j)) +
        B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (by omega : 0 < j + 1) (u j)) =
      -L (u j 0) := by
    have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_affinePath_mul_deriv_boundary hn p ho hb hp hbt
      (by omega : 0 < j + 1) (u j) v φ hφ
    simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hbt, mul_zero,
      mul_one, zero_sub] at he
    change A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (by omega : 0 < j + 1) (u j)) =
      -L (u j 0) - B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt
        (by omega : 0 < j + 1) (u j)) at he
    linarith only [he]
  have hsum : A U + B d = -L q₀ := tendsto_nhds_unique (hAU.add hBU)
    (hq.neg.congr (fun j => (hfinite j).symm))
  have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_HPath_mul_deriv_boundary hp hbt U
    (hd.integrable p.dual.q_one_lt.le) hweak v hφ
  simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hbt, mul_zero,
    mul_one, zero_sub] at he
  change A U = -L (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) - B d at he
  change L (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = L q₀
  linarith only [hsum, he]

end Wiener.Evolution
end
