/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.FixedRawEnergy
public import PParabolic.Regularity.Degenerate.ReplacementFlux.LowerTime
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawTimeIntegrability
public import PParabolic.Regularity.Degenerate.ReplacementFlux.InitialPrimitive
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

/-- The genuine lower-time limit removes the retained primitive and yields
the full-interval weighted estimate on one actual raw source representative. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_full_time_power_energy_constant (p : PParabolic.Exponent) :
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
      (beta/2)*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*
        ((V0 (x,τ.val)+eps)^(beta-1)*‖G0 (x,τ.val)‖^p.val*(chi x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
        ((PParabolic.FunctionSpaces.Evolution.HPath.interior P τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      C*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, (τ.val-b)^gamma*beta^(1-p.val)*
        (V0 (x,τ.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖^p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_fixed_raw_time_power_energy_constant p
  refine ⟨C,hC,?_⟩
  intro n hn D ho hb hp b T hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps chi hchi hcchi hschi hchi01 V0 G0 hraw0 hs0 gamma hgamma
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw0.value_memLp
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V0 (x,t.val) ∧ V0 (x,t.val) ≤ M := by
    filter_upwards [hs0,hr] with t ht htr
    filter_upwards [ht.1,htr] with x hx hxr
    rwa [hx]
  have hlow := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun _ => 0) (fun y => V0 (y.1,y.2.val)) aestronglyMeasurable_const hv.aestronglyMeasurable
    (hsections.mono fun _ h => h.mono fun _ k => k.1)
  have hhigh := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V0 (y.1,y.2.val)) (fun _ => M) hv.aestronglyMeasurable aestronglyMeasurable_const
    (hsections.mono fun _ h => h.mono fun _ k => k.2)
  have hvr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V0 (y.1,y.2.val) ∧ V0 (y.1,y.2.val) ≤ M := hlow.and hhigh
  obtain ⟨hi,he,hc⟩ := PParabolic.Regularity.Internal.Necessity.integrable_raw_time_power_densities p hb hbt V0 G0 hraw0 M hM hvr
    chi hchi hcchi hchi01 beta eps gamma hbeta hbeta1 heps hgamma
  have hiT := hi.integral_prod_right
  have heT := he.integral_prod_right
  have hcT := hc.integral_prod_right
  have hP : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ P.interior τ x ∧ P.interior τ x ≤ M := by
    filter_upwards [hr,hE.2.2.1] with τ hτ hshare
    filter_upwards [hτ,hshare] with x hx hxs
    rwa [← hxs]
  have hclosed := PParabolic.Regularity.Internal.hPath_closed_range hbt P hP
  have hcP : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x,
      (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
      ((P.interior τ x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x,
      (gamma*(τ.val-b)^(gamma-1)*(chi x)^p.val)*
      ((V0 (x,τ.val)+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hs0,hE.2.2.1] with τ hτ hshare
    apply integral_congr_ae
    filter_upwards [hτ.1,hshare] with x hx hxs
    rw [hx,hxs]
  have hcPT := hcT.congr hcP.symm
  let B := (PParabolic.FunctionSpaces.spatialMeasure D).real univ*((M+eps)^(1+beta)/(1+beta))
  have hend (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      (∫ x, (s.val-b)^gamma*(chi x)^p.val*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ (s.val-b)^gamma*B := by
    have hcm : AEStronglyMeasurable (fun x => (chi x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      ((Real.continuous_rpow_const p.pos.le).comp hchi.continuous).aestronglyMeasurable
    have hcr : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (chi x)^p.val ∧ (chi x)^p.val ≤ 1 :=
      ae_of_all _ (fun x => ⟨Real.rpow_nonneg (hchi01 x).1 _,Real.rpow_le_one (hchi01 x).1 (hchi01 x).2 p.pos.le⟩)
    have hbnd := (PParabolic.Regularity.Internal.Necessity.bounded_shifted_initial_primitive (PParabolic.FunctionSpaces.spatialMeasure D) (Lp.memLp (P s)).aestronglyMeasurable hcm hM hbeta heps (hclosed s) hcr).2.2
    calc
      _ = (s.val-b)^gamma*(∫ x, (chi x)^p.val*((P s x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
        rw [← integral_const_mul]
        congr 1
        funext x
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg (sub_nonneg.mpr s.property.1) _)
  have hineq (j : ℕ) := H hn ho hb hp hbt P z d hE hEq M hM hr beta eps hbeta hbeta1 heps
    chi hchi hcchi hschi hchi01 V0 G0 hraw0 hs0 gamma hgamma
    (((PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val-b)/2) (by have hh := PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_pos hbt j; linarith)
    (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) (by linarith) (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).property.2
  have hbnd (j : ℕ) := (hineq j).trans
    (add_le_add (add_le_add (hend (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j)) le_rfl) le_rfl)
  have hzero : Tendsto (fun j => ((PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val-b)^gamma*B) atTop (𝓝 0) := by
    have htime : Tendsto (fun j => (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val-b) atTop (𝓝 0) := by
      simpa only [sub_self] using (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_tendsto hbt).sub_const b
    have hpw := ((Real.continuous_rpow_const hgamma.le).continuousAt (x := (0:ℝ))).tendsto.comp htime
    simpa only [Function.comp_def,Real.zero_rpow hgamma.ne',zero_mul] using hpw.mul_const B
  have hleft := (PParabolic.Regularity.Internal.Necessity.tendsto_integral_lower_timeSlice hbt hiT).const_mul (beta/2)
  have hright := (hzero.add (PParabolic.Regularity.Internal.Necessity.tendsto_integral_lower_timeSlice hbt hcPT)).add
    ((PParabolic.Regularity.Internal.Necessity.tendsto_integral_lower_timeSlice hbt heT).const_mul C)
  have Hlim := le_of_tendsto_of_tendsto hleft hright (Filter.Eventually.of_forall hbnd)
  simpa only [zero_add] using Hlim
end Wiener.Necessity
