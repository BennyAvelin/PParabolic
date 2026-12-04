/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeWeightedBalance
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawPowerDensities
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

/-- Actual homogeneous full-energy data yield the absorbed weighted power
estimate on every closed slice. The Young constant precedes all physical and
source data; actual joint representatives and absolute integrability are output. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_homogeneous_shifted_weighted_energy_constant (p : PParabolic.Exponent) :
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
    (_hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1) (a : ℝ → ℝ) (_ha : ContDiff ℝ 1 a)
    (_ha0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, 0 ≤ a t.val) ,
    ∃ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (beta/2)*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, a τ.val*
        ((V (x,τ.val)+eps)^(beta-1)*‖G (x,τ.val)‖^p.val*(chi x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ x, a s.val*(chi x)^p.val*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (deriv a τ.val*(chi x)^p.val)*
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
      C*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, a τ.val*beta^(1-p.val)*
        (V (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_shifted_power_absorption_constant p
  refine ⟨C,hC,?_⟩
  intro n hn D ho hb hp b T hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps chi hchi hcchi hschi hchi01 a ha ha0
  obtain ⟨V,G,hraw,hs,hvr,hi,he,hf⟩ := PParabolic.Regularity.Internal.Necessity.exists_raw_integrable_shifted_power_densities
    p ho hb z hE.1 M hM hr chi hchi hcchi hchi01 a ha beta eps hbeta hbeta1 heps
  have hbal := (PParabolic.Regularity.Internal.Necessity.homogeneous_time_weighted_shifted_power_upper hn p ho hb hp hbt P z d hE hEq
    M hM hr beta eps hbeta heps chi hchi hcchi hschi (fun x => (hchi01 x).1) a ha ha0).2.2
  refine ⟨V,G,hraw,hs,?_⟩
  intro s t hst
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    infer_instance
  have hle : (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have his := hi.mono_measure hle
  have hes := he.mono_measure hle
  have hfs := hf.mono_measure hle
  have hpw : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t),
      (beta/2)*(a y.2.val*((V (y.1,y.2.val)+eps)^(beta-1)*‖G (y.1,y.2.val)‖^p.val*(chi y.1)^p.val)) ≤
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val)))
        ((a y.2.val*(chi y.1)^p.val*beta*(V (y.1,y.2.val)+eps)^(beta-1)) • G (y.1,y.2.val) +
          (V (y.1,y.2.val)+eps)^beta •
            ((a y.2.val*p.val*(chi y.1)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) +
      C*(a y.2.val*beta^(1-p.val)*(V (y.1,y.2.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val) := by
    filter_upwards [ae_mono hle hvr] with y hy
    convert H n (G (y.1,y.2.val)) (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)
      (a y.2.val) (chi y.1) (V (y.1,y.2.val)) beta eps
      (ha0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) (hchi01 y.1).1 hy.1 hbeta heps using 1 <;> ring
  have hineq := integral_mono_ae (his.const_mul (beta/2)) (hfs.add (hes.const_mul C)) hpw
  simp only [Pi.add_apply] at hineq
  rw [integral_const_mul,integral_add hfs (hes.const_mul C),integral_const_mul,
    integral_prod_symm _ his,integral_prod_symm _ hfs,integral_prod_symm _ hes] at hineq
  have hfluxeq :
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val)))
        ((a τ.val*(chi x)^p.val*beta*(V (x,τ.val)+eps)^(beta-1)) • G (x,τ.val) +
          (V (x,τ.val)+eps)^beta • ((a τ.val*p.val*(chi x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).val.snd x))
        ((a τ.val*(chi x)^p.val*beta*((z τ).val.fst x+eps)^(beta-1)) • (z τ).val.snd x +
          ((z τ).val.fst x+eps)^beta • ((a τ.val*p.val*(chi x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    apply integral_congr_ae
    filter_upwards [ae_mono (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T from Measure.restrict_le_self) hs] with τ hτ
    apply integral_congr_ae
    filter_upwards [hτ.1,hτ.2] with x hx hgx
    rw [hx,hgx]
  rw [hfluxeq] at hineq
  exact hineq.trans (add_le_add (hbal s t hst) le_rfl)
end Wiener.Necessity
