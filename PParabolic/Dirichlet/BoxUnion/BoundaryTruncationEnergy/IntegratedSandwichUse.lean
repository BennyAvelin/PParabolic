/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothEntropyIdentifiedLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Apply the integrated sandwich to the same positive graph identified by the source data. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integrated_sandwich_of_positive_graph
    (integrated_sandwich : ∀ {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (_hDb : Bornology.IsBounded D) {a T : ℝ} (p : PParabolic.Exponent)
    (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (_hcφ : HasCompactSupport φ) (_hφpos : ∀ z, 0 ≤ φ z)
    {ε δ ρ : ℝ} (_hε : 0 < ε) (_hδ : 0 < δ) (hρ : 0 < ρ)
    (_hspan : ρ ≤ T-ρ)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (_hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (_hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x))
    (R : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD)
    (_hR : ∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
    (_hRv : ∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
      ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
          (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x)),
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
        (∫ t, Q t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
 {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a T : ℝ} (p : PParabolic.Exponent)
    (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφpos : ∀ z, 0 ≤ φ z)
    {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hspan : ρ ≤ T-ρ)
    (q : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, (q t).val.snd = Lp.posPart (Z.interior t))
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x))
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
        (∫ t, Q t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
  have hs (r : ℝ) : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (max r 0) = PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r := by
    by_cases hr : 0 ≤ r
    · rw [max_eq_left hr]
    · have hz := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.1
      rw [max_eq_right (le_of_not_ge hr),hz 0 le_rfl,hz r (le_of_not_ge hr)]
  have hwZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
    filter_upwards [hwv,hshared] with t ht hq
    have hp := Lp.coeFn_posPart (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    filter_upwards [ht,hp] with x hx hxpos
    rw [hx,hq]
    change φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (Lp.posPart (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x) = _
    rw [hxpos,hs]
  exact integrated_sandwich hD hDb p Z φ hφ hcφ hφpos hε hδ hρ hspan w hw hwZ R hR hRv

end Wiener.Resolutivity.Dirichlet
end
