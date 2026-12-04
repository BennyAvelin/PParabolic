/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyIdentityCore
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyRawGraph
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LocalFluxDual
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceGradientLp
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.RawFluxDual
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_identity_of_S2 {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (p : PParabolic.Exponent)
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
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (N Q : Set (PParabolic.Space n × ℝ))
    (hQsub : closure Q ⊆ N ∩ (univ ×ˢ Ioo a (a+T))) (k : ℝ)

    (hS2 : ∀ (φ : PParabolic.Space n × ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (_hcφ : HasCompactSupport φ) (_hsφ : tsupport φ ⊆ N)
    (_htφ : tsupport φ ⊆ univ ×ˢ Ioo a (a+T)) (_hφpos : ∀ z, 0 ≤ φ z),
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
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ z, 0 ≤ φ.val z) → ∀ ε : ℝ, 0 < ε →
    (∫ y in PParabolic.spaceTimeCylinder D a (a+T), -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) +
    (∫ y in PParabolic.spaceTimeCylinder D a (a+T), φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) = 0 := by
  intro φ hφpos ε hε
  have hφN : tsupport φ.val ⊆ N := fun z hz => (hQsub (subset_closure (φ.property.2.2 hz))).1
  have hφtime : tsupport φ.val ⊆ univ ×ˢ Ioo a (a+T) := fun z hz => (hQsub (subset_closure (φ.property.2.2 hz))).2
  let hS := hS2 φ.val φ.property.1 φ.property.2.1 hφN hφtime hφpos
  let F0 := hS.choose
  let hFs := hS.choose_spec
  let L0 := hFs.2.2.choose
  let hLs := hFs.2.2.choose_spec
  let Ld0 := hLs.choose
  let hLds := hLs.choose_spec
  let he := hLds.2.2.2.2 ε hε
  let w := he.choose
  let hw := he.choose_spec
  let hdelta := hw.2.2.2.choose_spec
  let hd1 := hdelta.2.2.2.2.2.2.2.2.2.2.2.2
  let hchain := hd1
  let hGp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_gradient_memLp_of_graph p hD hDb F u hu uraw G hG hGident
  let hlift := PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative hD hDb F
  let L := hlift.choose
  let hL := hlift.choose_spec
  let Ld := hL.choose
  let hLd := hL.choose_spec
  let hrepr := hLd.choose_spec
  let hdual := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exists_raw_source_flux_dual p hD hDb G hGp
  let d := hdual.choose
  let hds := hdual.choose_spec
  let hr := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_graph_original_value_gradient p hD F u w uraw G k ε φ.val φ.property.1 huident hGident hw.2.1 hw.2.2.1
  have hl := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_lift_weighted_flux_dual_ae hn p hD hDb F u U hUrep f0 hf0 hweak L Ld hrepr.1 hrepr.2.1 uraw G hsolution hG hGp M hM huident d hds.1 hds.2 F0 k φ.val hFs.2.1 (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw z-k)) w hr.1 Ld0 hLds.2.1
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_identity_of_graph_time_chain p hD hDb F u w uraw G hsolution hGp M hM k ε hε Q φ huident hGident hw.2.1 hw.2.2.1 _ d hds.2 hl hchain
end Wiener.Resolutivity.Dirichlet
