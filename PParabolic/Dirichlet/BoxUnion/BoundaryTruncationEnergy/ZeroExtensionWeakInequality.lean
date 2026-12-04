/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts

import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyIdentityFromTruncation
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyIntegrable
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SiteLimits
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceAction
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LocalEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeakTransfer
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceProfile
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.Complement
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

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_weak_inequality_of_zeroExtension_of_S2 {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (Nbox : ℕ) (lo hi : Fin Nbox → PParabolic.Space n)
    (hboxes : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin Nbox × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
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
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (N Q : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (hQ : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQsub : closure Q ⊆ N ∩ (univ ×ˢ Ioo a (a+T))) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k)
    (hS3 : ∀(_χ : PParabolic.Space n × ℝ → ℝ) (_hχ : ContDiff ℝ (⊤ : ℕ∞) _χ)
    (_hcχ : HasCompactSupport _χ) (_hsχ : tsupport _χ ⊆ N)
    (_φ : PParabolic.Space n × ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) _φ)
    (_hcφ : HasCompactSupport _φ) (_hsφ : tsupport _φ ⊆ N)
    (_htφ : tsupport _φ ⊆ univ ×ˢ Ioo a (a+T)) (_hφpos : ∀ z, 0 ≤ _φ z) ,
  PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G ∧
  (    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          _χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          _χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
            fderiv ℝ (fun y => _χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
        MemLp (D.indicator (fun x => _χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume ∧
        (eLpNorm (D.indicator (fun x => _χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume).toReal ≤ C ∧
        MemLp ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume ∧
        (eLpNorm ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume).toReal ≤ C) ∧
  (    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => _χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => _χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
          (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
            max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
              fderiv ℝ (fun y => _χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => _χ (y,t.val) * max ((u t).val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => _χ (y,t.val) * (if k < (u t).val.snd y + F.toFun (y,t.val) then
            (u t).val.fst.val.snd y i + fderiv ℝ (fun z => F.toFun (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
              max ((u t).val.snd y + F.toFun (y,t.val) - k) 0 *
                fderiv ℝ (fun z => _χ (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
                  p.q volume) atTop (𝓝 0))) ∧
  (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ z ∈ tsupport _χ ∩ (closure D ×ˢ Icc a (a+T)),
      ∀ y ∈ tsupport _χ ∩ (closure D ×ˢ Icc a (a+T)),
        y.1 ∈ frontier D → dist z y < ρ → F.toFun z < k + δ) ∧
  (∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ∧
      Monotone (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ∧
      (∀ s ≤ 0, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s = 0) ∧
      (∀ s, |deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s| ≤ 1 / ε) ∧
      (∀ r s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r * (s-r) ≤
        (∫ x in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) -
          (∫ x in (0 : ℝ)..r, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) ∧
        (∫ x in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) -
          (∫ x in (0 : ℝ)..r, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) ≤
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s * (s-r))) ∧
  (    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T),
      (∀ t ∈ Icc a (a+T), ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport _φ, z ∈ closure D ×ˢ Icc a (a+T) →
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
              _φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
          (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            _φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
              (if k < (u t).val.snd x + F.toFun (x,t.val) then
                (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) *
              fderiv ℝ (fun y => _φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
          ∃ wδ : ℝ → PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD,
            (∀ δ : ℝ, 0 < δ → MemLp (wδ δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
              ((wδ δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
                _φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
            (fun x => (wδ δ t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              _φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((u t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (u t).val.snd x + F.toFun (x,t.val) then
                  (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => _φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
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
                  fderiv ℝ _φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ)))
                (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (wδ δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                  (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
                    fderiv ℝ _φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ∃ hρ : 0 < ρ,
              ρ ≤ T-ρ ∧ tsupport _φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ) ∧
              let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
              let w0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => wδ δ (shiftT t)
              let g0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t => f (shiftT t)
              let Q := fun (h : Hρ) t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
                Z0 hρ h.property.1 h.property.2 t
              let B := fun (h : Hρ) (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) => ∫ x in D,
                _φ (x,(shiftT (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)).val) *
                  (((∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
                    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
                    (∫ r in (0 : ℝ)..(Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
                      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)
              ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
                (∀ h : Hρ, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
                (∀ h : Hρ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
                  ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
                    _φ (x,(shiftT (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)).val) *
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
                  fderiv ℝ _φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))
              (nhdsWithin 0 (Ioi 0))
              (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
                  fderiv ℝ _φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
            Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
            Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
              (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
                fderiv ℝ _φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
              -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), (∫ x in D,
                (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
                  fderiv ℝ _φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))))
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
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) :
    let E : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a (a+T)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p E uraw G ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ φ.val y) → ∀ ε : ℝ, 0 < ε →
      Integrable (fun y => -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) (volume.restrict E) ∧
      Integrable (fun y => φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) (volume.restrict E) ∧
      0 ≤ (∫ y in E, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) ∧
      (∫ y in E, -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) +
        (∫ y in E, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) = 0) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ φ.val y) →
      Tendsto (fun ε : ℝ => eLpNorm (fun y =>
        (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) - max (uraw y-k) 0)
          1 (volume.restrict (tsupport φ.val ∩ E))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ y, |(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ |uraw y-k|) ∧
      Tendsto (fun ε : ℝ => eLpNorm (fun y =>
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) -
          (if k < uraw y then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) else 0))
          1 (volume.restrict (tsupport φ.val ∩ E))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v Gv ∧ PParabolic.IsWeakSubsolution p Q v ∧
    (∀ K : Set (PParabolic.Space n), IsCompact K → ∀ c d : ℝ, c < d → K ×ˢ Icc c d ⊆ Q →
      Integrable (fun z : PParabolic.Space n × ℝ => v z) (volume.restrict (K ×ˢ Ioo c d)) ∧
      ∃ V : ℝ → Lp ℝ 1 (volume.restrict K),
        MemLp V 1 (volume.restrict (Ioo c d)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo c d), (V t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K]
          fun x => v (x,t)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo c d), Tendsto (fun r : ℝ => (2*r)⁻¹ *
          ∫ s in Ioo (t-r) (t+r), ‖V s - V t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ∀ H : ℝ, PParabolic.IsWeakSupersolutionWith p Q (fun y => H - v y) (fun y => -Gv y) := by
  have _ := hS3
  have _ := hboxes
  have _ := hfaces
  have _ := hDbox
  have hQtime : Q ⊆ univ ×ˢ Ioo a (a+T) := fun z hz => (hQsub (subset_closure hz)).2
  have hab : a < a+T := by linarith
  let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
  let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
  have henergy := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_zeroExtension_local_energy hn hD hDb hab p F u hu U hUrep uraw G huident hGident N hN k horder hsolution hG Q hQ hQcompact hQsub
  have heq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_identity_of_S2 hn hD hDb p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident M hM N Q hQsub k hS2
  have hsub : PParabolic.IsWeakSubsolution p Q v := by
    refine ⟨henergy.2.2, Gv, henergy.2.1, ?_⟩
    intro φ hφ
    have hlim := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_action_tendsto p hD hDb F u hu uraw G hsolution hG hGident M hM k Q φ
    have hevent : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in PParabolic.spaceTimeCylinder D a (a+T), -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hi := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_integrable_and_nonnegative p hD hDb F u hu uraw G hsolution hG hGident M hM k Q φ hφ ε hε
      have he := heq φ hφ ε hε
      linarith only [hi.2.2, he]
    have hle := le_of_tendsto hlim hevent
    rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.zeroExtension_weak_integral p hD uraw G k Q hQ hQtime φ]
    exact hle
  refine ⟨hG, ?_, ?_, henergy.2.1, hsub, ?_, ?_⟩
  · intro φ hφ ε hε
    have hi := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_integrable_and_nonnegative p hD hDb F u hu uraw G hsolution hG hGident M hM k Q φ hφ ε hε
    exact ⟨hi.1, hi.2.1, hi.2.2, heq φ hφ ε hε⟩
  · intro φ _hφ
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_L1_limits p hD hDb F u hu uraw G hsolution hG hGident M hM k Q φ
  · intro K hK c d hcd hKQ
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_L1_time_profile p hD uraw hsolution M hM k Q hQtime K hK c d hcd hKQ
  · intro H
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.subsolution_constant_complement_raw p hQ v Gv hsub henergy.2.1 H
end Wiener.Resolutivity.Dirichlet
