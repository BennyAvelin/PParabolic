/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.WeightedEnergy
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeDerivative
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution

/-- The actual constructed smooth time collar yields the literal source time
power weighted estimate after its collar, with the original lower primitive. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_homogeneous_time_power_energy_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (_hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (_hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (_hEq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d)
    (M : ℝ) (_hM : 0 ≤ M)
    (_hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M)
    (beta eps : ℝ) (_hbeta : 0 < beta) (_hbeta1 : beta ≤ 1) (_heps : 0 < eps)
    (chi : PParabolic.Space n → ℝ) (_hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (_hcchi : HasCompactSupport chi) (_hschi : tsupport chi ⊆ D)
    (_hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1) (gamma delta : ℝ)
    (_hgamma : 0 < gamma) (_hdelta : 0 < delta),
    ∃ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, b+2*delta ≤ s.val → s.val ≤ t.val →
      (beta/2)*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*
        ((V (x,τ.val)+eps)^(beta-1)*‖G (x,τ.val)‖^p.val*(chi x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ x, (s.val-b)^gamma*(chi x)^p.val*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
      C*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*beta^(1-p.val)*
        (V (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_homogeneous_shifted_weighted_energy_constant p
  refine ⟨C,hC,?_⟩
  intro n hn D ho hb hp b T hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps chi hchi hcchi hschi hchi01 gamma delta hgamma hdelta
  obtain ⟨a,ha,hzero,ha01,haeq,haderiv⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_collared_time_power_with_derivative b T gamma delta hgamma hdelta
  obtain ⟨V,G,hraw,hs,hineq⟩ := H hn ho hb hp hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps
    chi hchi hcchi hschi hchi01 a ha (fun t => (ha01 t.val t.property).1)
  refine ⟨V,G,hraw,hs,?_⟩
  intro s t hstart hst
  have htime : ∀ᵐ τ : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t,
      a τ.val = (τ.val-b)^gamma ∧ deriv a τ.val = gamma*(τ.val-b)^(gamma-1) := by
    filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)] with τ hτ
    have hh : τ.val ∈ Ioo (b+2*delta) T := ⟨hstart.trans_lt hτ.1,τ.property.2⟩
    exact ⟨haeq τ.val ⟨hh.1.le,hh.2.le⟩,haderiv τ.val hh⟩
  have he1 : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, a τ.val*((V (x,τ.val)+eps)^(beta-1)*‖G (x,τ.val)‖^p.val*(chi x)^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t] (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (τ.val-b)^gamma*((V (x,τ.val)+eps)^(beta-1)*‖G (x,τ.val)‖^p.val*(chi x)^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [htime] with τ hτ
    simp only [hτ.1]
  have he2 : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, a τ.val*beta^(1-p.val)*(V (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t] (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (τ.val-b)^gamma*beta^(1-p.val)*(V (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [htime] with τ hτ
    simp only [hτ.1]
  have he3 : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (deriv a τ.val*(chi x)^p.val)*((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t] (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [htime] with τ hτ
    simp only [hτ.2]
  have Hst := hineq s t hst
  rw [integral_congr_ae he1,integral_congr_ae he2,integral_congr_ae he3,
    haeq s.val ⟨hstart,s.property.2⟩] at Hst
  exact Hst
end Wiener.Necessity
