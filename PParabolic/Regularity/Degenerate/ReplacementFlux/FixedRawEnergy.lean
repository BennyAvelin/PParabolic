/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimePowerEnergy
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

/-- Every positive lower cutoff is tested on one fixed actual raw source
representative, via the exact original value/gradient section identities. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_fixed_raw_time_power_energy_constant (p : PParabolic.Exponent) :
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
    (_hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (V0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V0 G0)
    (_hs0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => G0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (gamma : ℝ) (_hgamma : 0 < gamma),
    ∀ delta : ℝ, 0 < delta →
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, b+2*delta ≤ s.val → s.val ≤ t.val →
      (beta/2)*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*
        ((V0 (x,τ.val)+eps)^(beta-1)*‖G0 (x,τ.val)‖^p.val*(chi x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ x, (s.val-b)^gamma*(chi x)^p.val*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
      C*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*beta^(1-p.val)*
        (V0 (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_homogeneous_time_power_energy_constant p
  refine ⟨C,hC,?_⟩
  intro n hn D ho hb hp b T hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps chi hchi hcchi hschi hchi01 V0 G0 hraw0 hs0 gamma hgamma delta hdelta
  obtain ⟨V,G,hraw,hs,hineq⟩ := H hn ho hb hp hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps
    chi hchi hcchi hschi hchi01 gamma delta hgamma hdelta
  have heq : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      V (x,τ.val) = V0 (x,τ.val) ∧ G (x,τ.val) = G0 (x,τ.val) := by
    filter_upwards [hs,hs0] with τ hτ hτ0
    filter_upwards [hτ.1,hτ.2,hτ0.1,hτ0.2] with x hx hg hx0 hg0
    exact ⟨hx.trans hx0.symm,hg.trans hg0.symm⟩
  intro s t hstart hst
  have heqs := ae_mono (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T from Measure.restrict_le_self) heq
  have he1 : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (τ.val-b)^gamma*((V (x,τ.val)+eps)^(beta-1)*‖G (x,τ.val)‖^p.val*(chi x)^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t] (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (τ.val-b)^gamma*((V0 (x,τ.val)+eps)^(beta-1)*‖G0 (x,τ.val)‖^p.val*(chi x)^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [heqs] with τ hτ
    apply integral_congr_ae
    filter_upwards [hτ] with x hx
    rw [hx.1,hx.2]
  have he2 : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (τ.val-b)^gamma*beta^(1-p.val)*(V (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t] (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (τ.val-b)^gamma*beta^(1-p.val)*(V0 (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [heqs] with τ hτ
    apply integral_congr_ae
    filter_upwards [hτ] with x hx
    rw [hx.1]
  have Hst := hineq s t hstart hst
  rwa [integral_congr_ae he1,integral_congr_ae he2] at Hst
end Wiener.Necessity
