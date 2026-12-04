/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourcePhysicalApproximation
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.TimeFactsProjection
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothPrimitiveProjection
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceEndpointBundle
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceFamilyBasic
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.IdentifiedFamilyGradients
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PointwiseTimeFamily
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ScalarPairing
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
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.finalS2NAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.finalS2NS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.finalS2CS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_weighted_entropy_time_chain_of_sandwich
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
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    (htφ : tsupport φ ⊆ univ ×ˢ Ioo a (a+T)) (hφpos : ∀ z, 0 ≤ φ z) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T),
      (∀ t ∈ Icc a (a+T), ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T),
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
          (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T),
          (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => (fderiv ℝ F₀.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) ∧
        let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t =>
          f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
        let shiftC : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T) :=
          PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
        let shiftT : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.FunctionSpaces.Evolution.Time a (a+T) :=
          PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
        let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
          ⟨fun t => (U+L) (shiftC t),
            (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
        MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), s.val ≤ t.val →
          ∀ v : PParabolic.MixedGraph p hD,
            (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD ((U+L) s)) v =
              ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        ∀ ε : ℝ, 0 < ε → ∃ w : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD,
          MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
            ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
          (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
              (if k < (u t).val.snd x + F.toFun (x,t.val) then
                (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) *
              fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
          ∃ wδ : ℝ → PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD,
            (∀ δ : ℝ, 0 < δ → MemLp (wδ δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
              ((wδ δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
                φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
            (fun x => (wδ δ t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((u t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (u t).val.snd x + F.toFun (x,t.val) then
                  (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
            (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
              ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
                (v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (wδ δ t).val.snd) ∧
                (∀ i : Fin n, (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                  fun x => (wδ δ t).val.fst.val.snd x i) ∧
                (∀ m, tsupport (v.approx m) ⊆ D) ∧
                Tendsto (fun m => eLpNorm (fun x => v.approx m x - v.toFun x)
                  p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
                ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
                  fderiv ℝ (v.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - v.grad x i)
                    p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)) ∧
            (∀ δ : ℝ, 0 < δ →
              Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f t (wδ δ t))
                (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
              Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
                (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ)))
                (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (wδ δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                  (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
                    fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ∃ hρ : 0 < ρ,
              ρ ≤ T-ρ ∧ tsupport φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ) ∧
              let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
              let w0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => wδ δ (shiftT t)
              let g0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t => f (shiftT t)
              let Q := fun (h : Hρ) t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
                Z0 hρ h.property.1 h.property.2 t
              let B := fun (h : Hρ) (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
                φ (x,(shiftT (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)).val) *
                  (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
                    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
                    (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
                      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)
              ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
                (∀ h : Hρ, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
                (∀ h : Hρ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
                  ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
                    φ (x,(shiftT (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)).val) *
                      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
                        (Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x)) ∧
                (∀ h : Hρ,
                  Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t))
                    (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
                  Integrable (B h) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
                  Integrable (fun t => Q h t (R h t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
                  (∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
                    (∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
                  (∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ≤
                    (∫ t, Q h t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
                Tendsto (fun h : Hρ => ∫ t, Q h t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
                  (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
                  (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
                    PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
                      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
                Tendsto (fun h : Hρ => ∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
                  (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
                  (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
                    PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
                      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))) ∧
            (∀ δ : ℝ, 0 < δ → ∀ ρ : ℝ, (hρ : 0 < ρ) → ρ ≤ T-ρ →
              ∀ {ι : Type} {l : Filter ι} {steps : ι → ℝ}
                (hh : ∀ i, 0 < steps i) (hsmall : ∀ i, steps i < ρ)
                (_hsteps : Tendsto steps l (𝓝 0)),
                let w0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => wδ δ (shiftT t)
                let g0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t => f (shiftT t)
                let Q := fun i t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) Z0
                  hρ (hh i) (hsmall i) t
                Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
                  Q i t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) l
                  (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
                    PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
                      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
                Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
                  Q i t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hsmall i) w0 t)
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) l
                  (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
                    PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
                      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))) ∧
            Tendsto (fun δ : ℝ => eLpNorm (fun t => wδ δ t - w t) p.q
              (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
            Tendsto (fun δ : ℝ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (wδ δ t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) (nhdsWithin 0 (Ioi 0))
              (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            Tendsto (fun δ : ℝ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))
              (nhdsWithin 0 (Ioi 0))
              (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
            Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
              (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
                fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
              -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) := by
  have H := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_physical_time_approximation_of_sandwich integrated_sandwich hn hD hDb hT p F u hu U hUrep f0 hf0 hweak N hN k horder φ hφ hcφ hsφ hφpos htφ
  rcases H with ⟨ρ,H⟩
  rcases H with ⟨hρ,H⟩
  rcases H with ⟨hρb,H⟩
  rcases H with ⟨hφρ,H⟩
  rcases H with ⟨F₀,H⟩
  rcases H with ⟨hbd,H⟩
  rcases H with ⟨hnear,H⟩
  rcases H with ⟨L,H⟩
  rcases H with ⟨Ld,H⟩
  rcases H with ⟨hL,H⟩
  rcases H with ⟨hLd,H⟩
  rcases H with ⟨q,H⟩
  rcases H with ⟨_hqmem,H⟩
  rcases H with ⟨_hq,H⟩
  rcases H with ⟨hf,H⟩
  rcases H with ⟨_hg,H⟩
  rcases H with ⟨hinc,H⟩
  rcases H with ⟨_hinc0,htime⟩
  refine ⟨F₀,hbd,hnear,L,Ld,hL,hLd,hf,hinc,?_⟩
  intro ε hε
  have hfam := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_entropy_basic_projection hn hD hDb (lt_add_of_pos_right a hT) p F u hu N hN k horder φ hφ hcφ hsφ ε hε
  rcases hfam with ⟨z,H⟩
  rcases H with ⟨hz,H⟩
  rcases H with ⟨hzv,H⟩
  rcases H with ⟨w,H⟩
  rcases H with ⟨hw,H⟩
  rcases H with ⟨hwv,hgraph⟩
  have hgrad := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_identified_family_gradients hn hD hDb (lt_add_of_pos_right a hT) p F u hu N hN k horder φ hφ hcφ hsφ hε z w hzv hwv
  rcases hgrad with ⟨hzg,H⟩
  rcases H with ⟨hwg,hwd⟩
  refine ⟨z,hz,hzv,hzg,w,hw,hwv,hwg,hwd,?_⟩
  let f := fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
  let g0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  let q0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => q (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T := ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
    (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let J := fun δ : ℝ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
    (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
      fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)
  let J0 := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
    (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
      fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)
  have hproj : ∀ δ : ℝ, 0 < δ → ∃ v : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, ((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
          ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k)) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))
        (v (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = -J δ := by
    intro δ hδ
    have P := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_extract_smooth_time_facts hD hρ p q0 Z0 g0 u F k φ ε δ (htime ε δ hε hδ)
    rcases P with ⟨v,P⟩
    rcases P with ⟨hv,P⟩
    rcases P with ⟨hi,_⟩
    exact ⟨v,hv,hi⟩
  have P1 := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_extract_smooth_time_facts hD hρ p q0 Z0 g0 u F k φ ε 1 (htime ε 1 hε zero_lt_one)
  rcases P1 with ⟨_v,P1⟩
  rcases P1 with ⟨_,P1⟩
  rcases P1 with ⟨_,P1⟩
  rcases P1 with ⟨hJ0int,hJlim⟩
  have hlim := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_time_identity_of_pointwise_source_tests p hD
    (fun t x => (u t).val.snd x + F.toFun (x,t.val)-k) φ (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε)
    w z f hf hz hw hgraph hwv J J0 hJlim hproj
  refine ⟨?_,?_,?_,hgraph,hlim.2.2.2.1,hJlim,hlim.2.1,hJ0int,hlim.2.2.2.2⟩
  · intro δ hδ
    refine ⟨hlim.2.2.1 δ hδ,?_,hlim.1 δ hδ⟩
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_extract_smooth_primitive_integrability hD hρ p q0 Z0 g0 u F k φ ε δ (htime ε δ hε hδ)
  · intro δ hδ
    have E := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_endpoint_bundle_of_value hD hρ p q0 Z0 g0 u F k φ ε δ (w δ) (hwv δ hδ) (htime ε δ hε hδ)
    rcases E with ⟨R,E⟩
    rcases E with ⟨hRm,E⟩
    rcases E with ⟨hRv,E⟩
    rcases E with ⟨_hRlim,E⟩
    rcases E with ⟨hupper,E⟩
    rcases E with ⟨hsand,hmid⟩
    exact ⟨ρ,hρ,hρb,hφρ,R,hRm,hRv,hsand,hupper,hmid⟩
  · intro δ hδ ρ' hρ' _hspan ι l steps hh hsmall hsteps
    have hall := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_scalar_increment_pairing_limits hT (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (U+L) p f hf hinc (w δ) (hw δ hδ)
    exact hall.2.2.2 hρ' hh hsmall hsteps
end Wiener.Resolutivity.Dirichlet
end
