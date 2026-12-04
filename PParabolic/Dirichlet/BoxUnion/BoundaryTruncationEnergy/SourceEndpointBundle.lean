/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex

import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.NormalizedTestIdentity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EndpointBundleTransfer
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceEndpointNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceEndpointNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceEndpointCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_endpoint_bundle_of_value {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a T ρ : ℝ} (hρ : 0 < ρ) (p : PParabolic.Exponent)
    (q0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (g0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T)) (k : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (ε δ : ℝ)
    (w : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k))
    (h : (    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q0 t).val.snd x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,a+t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q0 t).val.snd x) • (q0 t).val.fst.val.snd x) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q0 t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,a+t.val)) x) ∧
      ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
        (∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        (∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
          ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
              (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x)) ∧
        Tendsto (fun h : Hρ => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (fun h : Hρ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z0 hρ h.property.1 h.property.2 t (R h t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        (    ∀ h : {h : ℝ // 0 < h ∧ h < ρ},
      let Q := fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
        Z0 hρ h.property.1 h.property.2 t
      let B := fun (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
        φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
          (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
            (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)
      Integrable (fun t => Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      Integrable B (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      Integrable (fun t => Q t (R h t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∫ t, Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
        (∫ t, B t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∫ t, B t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
        (∫ t, Q t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        Tendsto (fun h : Hρ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), (∫ x in D,
          φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
            (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
              (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
                PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val))
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) => ∫ x in D,
          (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
            fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), (∫ x in D,
            (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
              fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
        Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) =>
          g0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
            (w (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
          (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
            fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), g0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
            (w (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
          (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
            fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
          (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
            fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        Tendsto (fun d : ℝ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
          (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε d r) *
            fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))
          (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
          (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
            fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))))) :
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    let w0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => w (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
      ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
        (∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        (∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
          ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
              (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x)) ∧
        Tendsto (fun h : Hρ => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (fun h : Hρ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z0 hρ h.property.1 h.property.2 t (R h t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        (    ∀ h : {h : ℝ // 0 < h ∧ h < ρ},
      let Q := fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
        Z0 hρ h.property.1 h.property.2 t
      let B := fun (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
        φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
          (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
            (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)
      Integrable (fun t => Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      Integrable B (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      Integrable (fun t => Q t (R h t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∫ t, Q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
        (∫ t, B t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∫ t, B t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
        (∫ t, Q t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
        Tendsto (fun h : Hρ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), (∫ x in D,
          φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
            (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
              (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
                PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val))
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))  := by
  rcases h with ⟨v,H⟩
  rcases H with ⟨_,H⟩
  rcases H with ⟨_,H⟩
  rcases H with ⟨hvv,H⟩
  rcases H with ⟨_,H⟩
  rcases H with ⟨R,H⟩
  rcases H with ⟨hRm,H⟩
  rcases H with ⟨hRv,H⟩
  rcases H with ⟨hRlim,H⟩
  rcases H with ⟨hupper,H⟩
  rcases H with ⟨hsand,H⟩
  rcases H with ⟨hmid,_⟩
  let w0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => w (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  have heq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_normalized_test_eq_physical p hD v w
    (fun t x => (u t).val.snd x + F.toFun (x,t.val)-k) φ (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) hvv hw
  let Q := fun (h : {h : ℝ // 0 < h ∧ h < ρ}) t x =>
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z0 hρ h.property.1 h.property.2 t x
  let B := fun (h : {h : ℝ // 0 < h ∧ h < ρ}) (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
    φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
      (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
        (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)
  have hb := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_endpoint_bundle_of_ae_eq hρ p.q v w0 heq (fun t x => g0 t x) Q R B hsand hRlim hupper hmid
  exact ⟨R,hRm,hRv,hb.2.1,hb.2.2.1,hb.1,hb.2.2.2⟩
end Wiener.Resolutivity.Dirichlet
end
