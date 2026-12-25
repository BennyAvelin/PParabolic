/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.FluxIntegrability
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Regularity.Upper.Energy.RawProfiles
public import PParabolic.Equation.Weak.Trace.LocalPath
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

/-- One actual raw representative of the original Sobolev profile carries
all three absolutely integrable nonlinear power densities. No pairing
integrability or jointly measurable arbitrary class sections are assumed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_raw_integrable_shifted_power_densities {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcchi : HasCompactSupport chi) (hchi01 : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a)
    (beta eps : ℝ) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) (heps : 0 < eps) :
    ∃ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ M) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => a y.2.val*
        ((V (y.1,y.2.val)+eps)^(beta-1)*‖G (y.1,y.2.val)‖^p.val*(chi y.1)^p.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => a y.2.val*beta^(1-p.val)*
        (V (y.1,y.2.val)+eps)^(p.val-1+beta)*‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖^p.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val)))
        ((a y.2.val*(chi y.1)^p.val*beta*(V (y.1,y.2.val)+eps)^(beta-1)) • G (y.1,y.2.val) +
          (V (y.1,y.2.val)+eps)^beta •
            ((a y.2.val*p.val*(chi y.1)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  obtain ⟨V,G,hE,hs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile ho hb z hz
  have hV := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.value_memLp
  have hG := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V (x,t.val) ∧ V (x,t.val) ≤ M := by
    filter_upwards [hs,hr] with t ht htr
    filter_upwards [ht.1,htr] with x hx hxr
    rwa [hx]
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun _ => 0) (fun y => V (y.1,y.2.val)) aestronglyMeasurable_const hV.aestronglyMeasurable
    (hsections.mono fun _ h => h.mono fun _ k => k.1)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V (y.1,y.2.val)) (fun _ => M) hV.aestronglyMeasurable aestronglyMeasurable_const
    (hsections.mono fun _ h => h.mono fun _ k => k.2)
  have hvr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ M :=
    hlo.and hhi
  let ac : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T,ℝ) := ⟨fun t => a t.val,ha.continuous.comp continuous_subtype_val⟩
  have hact : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => a y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (ha.continuous.comp (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have haK : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖a y.2.val‖ ≤ ‖ac‖ :=
    ae_of_all _ (fun y => ac.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
  have hchit : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => chi y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := (hchi.continuous.comp continuous_fst).aestronglyMeasurable
  have hchi01t : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ chi y.1 ∧ chi y.1 ≤ 1 := ae_of_all _ (fun y => hchi01 y.1)
  have hd : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hchi hcchi).comp_fst _
  exact ⟨V,G,hE,hs,hvr,
    PParabolic.Regularity.Internal.Necessity.integrable_shifted_weighted_gradient _ p hV.aestronglyMeasurable hG (hvr.mono fun _ h => h.1)
      hchit hchi01t hact haK hbeta1 heps,
    PParabolic.Regularity.Internal.Necessity.integrable_shifted_power_cutoff_error _ p hV.aestronglyMeasurable hd hM hvr hact haK hbeta heps,
    PParabolic.Regularity.Internal.Necessity.integrable_shifted_power_flux_pairing _ p hV.aestronglyMeasurable hG hd hvr hchit hchi01t hact haK hbeta hbeta1 heps⟩
end Wiener.Necessity
