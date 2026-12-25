/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.CutoffMoments
public import PParabolic.Regularity.Degenerate.ReplacementFlux.FullTimeEnergy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- Consume the actual full-energy equation and actual regional moments.
The time primitive is identified using the original sections, and all
product/time iterated integrals are identified by proved integrability. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_regional_power_energy_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 2 ≤ n)
    {D B : Set (PParabolic.Space n)} (ho : IsOpen D) (hD : Bornology.IsBounded D)
    (_hB : MeasurableSet B) (_hBD : B ⊆ D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (_hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hD)
    (_hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hD hp P z d)
    (_heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hD hp (fun _ => 0) z d)
    (M : ℝ) (_hM : 0 ≤ M)
    (_hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M)
    (beta eps gamma : ℝ) (_hb : 0 < beta) (_hb1 : beta ≤ 1) (_heps : 0 < eps) (_hg : 0 < gamma)
    (chi : PParabolic.Space n → ℝ) (_hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (_hc : HasCompactSupport chi) (_hs : tsupport chi ⊆ B)
    (_h01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (_hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (K A1 A2 : ℝ) (_hK : 0 ≤ K) (_hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ K)
    (_hi1 : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(gamma-1)*(V (y.1,y.2.val)+eps)^(1+beta)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (_hi2 : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma*(V (y.1,y.2.val)+eps)^(p.val-1+beta)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (_ha1 : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^(gamma-1)*(V (y.1,y.2.val)+eps)^(1+beta) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ≤ A1)
    (_ha2 : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^gamma*(V (y.1,y.2.val)+eps)^(p.val-1+beta) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ≤ A2),
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma*
      ((V (y.1,y.2.val)+eps)^(beta-1)*‖G (y.1,y.2.val)‖^p.val*(chi y.1)^p.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (beta/2)*(∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^gamma*
      ((V (y.1,y.2.val)+eps)^(beta-1)*‖G (y.1,y.2.val)‖^p.val*(chi y.1)^p.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (gamma/(1+beta))*A1+C*((beta^(1-p.val)*K^p.val)*A2) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_full_time_power_energy_constant p
  refine ⟨C,hC,?_⟩
  intro n hn D B ho hD hB hBD hp b T hbt P z d hE heq M hM hr beta eps gamma hb hb1 heps hg chi hchi hc hs h01 V G hraw hsections K A1 A2 hK hgrad hi1 hi2 ha1 ha2
  have hv := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp).aestronglyMeasurable
  have hvr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ M := by
    have hsr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t.val) ∧ V (x,t.val) ≤ M := by
      filter_upwards [hsections,hr] with t ht hrt
      filter_upwards [ht.1,hrt] with x hx hxr
      rwa [hx]
    exact (PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (fun _ => 0) (fun y => V (y.1,y.2.val)) aestronglyMeasurable_const hv
      (hsr.mono fun _ h => h.mono fun _ k => k.1)).and
      (PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (fun y => V (y.1,y.2.val)) (fun _ => M) hv aestronglyMeasurable_const
      (hsr.mono fun _ h => h.mono fun _ k => k.2))
  have hnve : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val)+eps :=
    hvr.mono fun _ h => by linarith [h.1]
  obtain ⟨hcorr,herr⟩ := PParabolic.Regularity.Internal.Necessity.homogeneous_cutoff_moment_integrals p hB hBD b T
    (fun y => V (y.1,y.2.val)+eps) (hv.add_const eps) hnve beta gamma hb hg
    chi hchi hs h01 K hK hgrad hi1 hi2
  obtain ⟨hip,_,_⟩ := PParabolic.Regularity.Internal.Necessity.integrable_raw_time_power_densities p hD hbt V G hraw M hM hvr
    chi hchi hc h01 beta eps gamma hb hb1 heps hg
  have hprim : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, (gamma*(t.val-b)^(gamma-1)*(chi x)^p.val)*
      ((P.interior t x+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, (gamma*(t.val-b)^(gamma-1)*(chi x)^p.val)*
      ((V (x,t.val)+eps)^(1+beta)/(1+beta)) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsections,hE.2.2.1] with t ht hshare
    apply integral_congr_ae
    filter_upwards [ht.1,hshare] with x hx hxs
    rw [hx,hxs]
  have he := H hn ho hD hp hbt P z d hE heq M hM hr beta eps hb hb1 heps
    chi hchi hc (hs.trans hBD) h01 V G hraw hsections gamma hg
  rw [integral_congr_ae hprim,← integral_prod_symm _ hip,
    ← integral_prod_symm _ hcorr.1,← integral_prod_symm _ herr.1] at he
  refine ⟨hip,he.trans ?_⟩
  apply add_le_add
  · exact hcorr.2.trans (mul_le_mul_of_nonneg_left ha1 (by positivity))
  · exact mul_le_mul_of_nonneg_left (herr.2.trans (mul_le_mul_of_nonneg_left ha2
      (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hK _)))) hC
end Wiener.Necessity
