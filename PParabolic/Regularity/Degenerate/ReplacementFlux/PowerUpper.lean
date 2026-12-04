/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.PowerBalance
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction
namespace Wiener.Necessity
open Evolution
/-- The actual positive regularized source primitive permits dropping only
the nonnegative terminal energy; the initial endpoint term is retained. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_shifted_power_upper {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hEq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M)
    (beta eps : ℝ) (hbeta : 0 < beta) (heps : 0 < eps)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hqt : ContDiff ℝ 1 q)
    (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hqc : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContDiff ℝ 1 (q t.val : PParabolic.Space n → ℝ))
    (hcq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, HasCompactSupport (q t.val : PParabolic.Space n → ℝ))
    (hsq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, tsupport (q t.val : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ t x, dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t.val) x)
    (hdqc : Continuous dq) (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((q t.val x*beta*((z t).val.fst x+eps)^(beta-1)) • (z t).val.snd x +
          ((z t).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, deriv (fun r => q r x) t.val *
      ((PParabolic.FunctionSpaces.Evolution.HPath.interior P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).val.snd x))
        ((q τ.val x*beta*((z τ).val.fst x+eps)^(beta-1)) • (z τ).val.snd x +
          ((z τ).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ x, q s.val x*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, deriv (fun r => q r x) τ.val *
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨w,hwm,hws,hfi,hci,hbal⟩ := PParabolic.Regularity.Internal.Necessity.homogeneous_shifted_power_balance hn p ho hb hp hbt P z d
    hE hEq M hM hr beta eps hbeta heps q hqt dq hqc hcq hsq hdq hdqc hq0
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hHr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ≤ M := by
    filter_upwards [hr,hE.2.2.1] with t ht he
    filter_upwards [ht,he] with x hx hex
    rwa [← hex]
  have hclosed := PParabolic.Regularity.Internal.hPath_closed_range hbt P hHr
  refine ⟨hfi,hci,?_⟩
  intro s t hst
  have hn0 : 0 ≤ ∫ x, q t.val x*((P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_nonneg_of_ae
    filter_upwards [hclosed t] with x hx
    exact mul_nonneg (hq0 t x) (div_nonneg
      (Real.rpow_nonneg (add_nonneg hx.1 heps.le) _) (by linarith))
  have hh := hbal s t hst
  linarith only [hh,hn0]
end Wiener.Necessity
