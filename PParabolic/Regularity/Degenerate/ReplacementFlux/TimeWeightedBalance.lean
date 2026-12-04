/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ProductCutoff
public import PParabolic.Regularity.Degenerate.ReplacementFlux.PowerUpper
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

/-- The actual energy/equation data yield the literal separated-cutoff
regularized power balance; all cutoff carriers are constructed internally. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_time_weighted_shifted_power_upper {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcchi : HasCompactSupport chi) (hschi : tsupport chi ⊆ D)
    (hchi0 : ∀ x, 0 ≤ chi x) (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a)
    (ha0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, 0 ≤ a t.val) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((a t.val*(chi x)^p.val*beta*((z t).val.fst x+eps)^(beta-1)) • (z t).val.snd x +
          ((z t).val.fst x+eps)^beta • ((a t.val*p.val*(chi x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (deriv a t.val*(chi x)^p.val) *
      ((PParabolic.FunctionSpaces.Evolution.HPath.interior P t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).val.snd x))
        ((a τ.val*(chi x)^p.val*beta*((z τ).val.fst x+eps)^(beta-1)) • (z τ).val.snd x +
          ((z τ).val.fst x+eps)^beta • ((a τ.val*p.val*(chi x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ x, a s.val*(chi x)^p.val*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (deriv a τ.val*(chi x)^p.val) *
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨q,dq,hqt,hdqc,hqv,hdqv,hqc,hcq,hsq,hdq,hq0⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_time_power_spatial_cutoff p chi hchi hcchi hschi hchi0 a ha
  have htderiv (r x) : deriv (fun t => q t x) r = deriv a r*(chi x)^p.val := by
    have he : (fun t => q t x) = fun t => a t*(chi x)^p.val := funext (fun t => hqv t x)
    rw [he]
    exact (ha.differentiable (by norm_num) r).hasDerivAt.mul_const _ |>.deriv
  have H := PParabolic.Regularity.Internal.Necessity.homogeneous_shifted_power_upper hn p ho hb hp hbt P z d hE hEq M hM hr
    beta eps hbeta heps q hqt (fun t => dq t.val)
    (fun t => hqc t.val) (fun t => hcq t.val) (fun t => hsq t.val)
    (fun t x => hdq t.val x) (hdqc.comp continuous_subtype_val)
    (fun t x => hq0 t.val (ha0 t) x)
  simp_rw [htderiv] at H
  have hcoe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val = t.val := rfl
  simpa only [hqv,hdqv,hcoe] using H
end Wiener.Necessity
