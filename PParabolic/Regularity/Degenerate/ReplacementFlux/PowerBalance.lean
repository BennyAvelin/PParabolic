/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ShiftedPower
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ClosedRange
public import PParabolic.Regularity.Nonlinear.Time.FullVariable
public import PParabolic.Equation.Weak.ForcedEnergyEquation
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

/-- Actual original full energy and homogeneous equation produce the shifted
power test and its exact variable-cutoff balance, with both endpoint powers.
No nonlinear test, time derivative identity or endpoint bound is a premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_shifted_power_balance {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => q t.val x*((z t).val.fst x+eps)^beta) ∧
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (q t.val x*beta*((z t).val.fst x+eps)^(beta-1)) • (z t).val.snd x +
            ((z t).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x)) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
          ((q t.val x*beta*((z t).val.fst x+eps)^(beta-1)) • (z t).val.snd x +
            ((z t).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x,
        deriv (fun s => q s x) t.val *
          ((PParabolic.FunctionSpaces.Evolution.HPath.interior P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (∫ x, q t.val x*((P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
          (∫ x, q s.val x*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).val.snd x))
            ((q τ.val x*beta*((z τ).val.fst x+eps)^(beta-1)) • (z τ).val.snd x +
              ((z τ).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
          (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, deriv (fun r => q r x) τ.val *
            ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨J,G,A,hJ,hG,hm,hA0,hA,hagree⟩ := PParabolic.Regularity.Internal.Necessity.exists_shifted_power_extension beta eps M hbeta heps hM
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_variable_primitive_time_identity hp hbt hE
    J G hJ hG hm hA q hqt dq hqc hcq hsq hdq hdqc hq0
  let w := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val)
    (hqc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hcq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hsq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) G hG hA (z t)
  have hHr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ≤ M := by
    filter_upwards [hr,hE.2.2.1] with t ht he
    filter_upwards [ht,he] with x hx hex
    rwa [← hex]
  have hclosed := PParabolic.Regularity.Internal.hPath_closed_range hbt P hHr
  have hsecs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => q t.val x*((z t).val.fst x+eps)^beta) ∧
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (q t.val x*beta*((z t).val.fst x+eps)^(beta-1)) • (z t).val.snd x +
          ((z t).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
    filter_upwards [hr] with t ht
    constructor
    · filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb _ (hqc _) (hcq _) (hsq _) G hG hA (z t),ht] with x hx hrx
      rw [hx,(hagree _ hrx).2.1]
      rfl
    · filter_upwards [hchain.2.1 t,ht] with x hx hrx
      rw [hx,(hagree _ hrx).2.1,(hagree _ hrx).2.2]
      rw [mul_assoc]
  let F := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
    ((q t.val x*beta*((z t).val.fst x+eps)^(beta-1)) • (z t).val.snd x +
      ((z t).val.fst x+eps)^beta • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have heqF : (fun t => d t (w t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => -F t := by
    filter_upwards [hEq,hsecs] with t ht hs0
    have he := ht (w t)
    have heqI : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = F t := by
      apply integral_congr_ae
      filter_upwards [hs0.2] with x hx
      rw [hx]
    rw [heqI] at he
    simp only [zero_mul,integral_zero] at he
    linarith only [he]
  have hiF : Integrable F (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hi := hchain.2.2.1.congr heqF
    exact hi.neg.congr (Eventually.of_forall fun t => neg_neg (F t))
  have hJend (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (P t) =
        ∫ x, q t.val x*((P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hclosed t] with x hx
    rw [(hagree _ hx).1]
  let C := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, deriv (fun r => q r x) t.val *
    ((PParabolic.FunctionSpaces.Evolution.HPath.interior P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have heqC (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∫ x, deriv (fun r => q r x) t.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior P t x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = C t := by
    apply integral_congr_ae
    filter_upwards [hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    have hx' : 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior P t x ≤ M := hx
    rw [(hagree _ hx').1]
  refine ⟨w,hchain.1,hsecs,hiF,hchain.2.2.2.1.congr (Eventually.of_forall heqC),?_⟩
  intro s t hst
  have he := hchain.2.2.2.2 s t hst
  rw [hJend,hJend] at he
  have hds : (∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = -(∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    calc
      _ = ∫ τ, -F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := integral_congr_ae (ae_restrict_of_ae heqF)
      _ = _ := integral_neg _
  have hcs : (∫ τ, (∫ x, deriv (fun r => q r x) τ.val * J (PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ τ, C τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
    integral_congr_ae (Eventually.of_forall heqC)
  rw [hds,hcs] at he
  exact he
end Wiener.Necessity
