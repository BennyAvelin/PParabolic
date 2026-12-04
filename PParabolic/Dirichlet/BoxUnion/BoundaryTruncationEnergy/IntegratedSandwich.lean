/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EndpointSandwich
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EndpointPairings
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.MiddleQuotientMeasurable
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.IntegrableSqueeze
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The time-integrated convexity sandwich, for the source's fixed lower
and upper endpoint tests and the same continuous L² path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integrated_sandwich {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a T : ℝ} (p : PParabolic.Exponent)
    (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφpos : ∀ z, 0 ≤ φ z)
    {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hspan : ρ ≤ T-ρ)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x))
    (R : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD)
    (hR : ∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
    (hRv : ∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
      ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
          (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x)) :
    ∀ h : {h : ℝ // 0 < h ∧ h < ρ},
      let Q := fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
        Z hρ h.property.1 h.property.2 t
      let B := fun (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
        φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
          (((∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
            (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)
      Integrable (fun t => Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      Integrable B (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      Integrable (fun t => Q t (R h t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∫ t, Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
        (∫ t, B t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∫ t, B t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
        (∫ t, Q t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
 := by
  have _hspan := hspan
  intro h
  let Q := fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    Z hρ h.property.1 h.property.2 t
  let H : ℝ → ℝ := fun z => ∫ r in (0 : ℝ)..z, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r
  let B := fun (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
    φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
      ((H (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x) -
        H (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x)) / h.val)
  have hc : Continuous (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
  have hB : AEStronglyMeasurable B (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_middle_quotient_measurable hDb Z φ hφ.continuous H hH hρ h.property.1 h.property.2
  have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_endpoint_pairings_integrable hD p Z hρ h.property.1 h.property.2 w hw (R h) (hR h)
  have hbounds := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_ae_endpoint_sandwich hD hDb p Z φ hφ hcφ hφpos hε hδ hρ
    h.property.1 h.property.2 w hwv (R h) (hRv h)
  have hresult := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integrable_squeeze (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
    (fun t => Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)) B (fun t => Q t (R h t))
    hp.1 hp.2 hB hbounds
  exact ⟨hp.1,hresult.1,hp.2,hresult.2⟩

end Wiener.Resolutivity.Dirichlet
end
