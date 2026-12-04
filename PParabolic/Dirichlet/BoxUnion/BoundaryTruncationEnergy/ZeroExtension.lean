/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedEntropyTimeChainUnconditional
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LocalL2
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

/-- Assuming `hu`, `hUrep`, `hweak`, and `hG` give the source evolution
formulation and coherent gradient, and `horder` bounds the boundary lift, the
zero extension satisfies the weighted source entropy time-chain identity for
the given lift and tests, with endpoint quotient limits for every admissible
positive step. -/
private theorem source_zeroExtension_core {n : ℕ} (hn : 1 ≤ n)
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
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (_huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (_hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    (htφ : tsupport φ ⊆ univ ×ˢ Ioo a (a+T)) (hφpos : ∀ z, 0 ≤ φ z) :
  PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G ∧
  (    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
            fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
        MemLp (D.indicator (fun x => χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume ∧
        (eLpNorm (D.indicator (fun x => χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume).toReal ≤ C ∧
        MemLp ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume ∧
        (eLpNorm ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume).toReal ≤ C) ∧
  (    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
          (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
            max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
              fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => χ (y,t.val) * max ((u t).val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ (y,t.val) * (if k < (u t).val.snd y + F.toFun (y,t.val) then
            (u t).val.fst.val.snd y i + fderiv ℝ (fun z => F.toFun (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
              max ((u t).val.snd y + F.toFun (y,t.val) - k) 0 *
                fderiv ℝ (fun z => χ (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
                  p.q volume) atTop (𝓝 0))) ∧
  (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ z ∈ tsupport χ ∩ (closure D ×ˢ Icc a (a+T)),
      ∀ y ∈ tsupport χ ∩ (closure D ×ˢ Icc a (a+T)),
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
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) := by
  have hab : a < a + T := by linarith
  refine ⟨hG, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_and_bound hn hD hDb hab p F u hu U hUrep N hN k horder χ hχ hcχ hsχ,
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_boundary_zeroExtension_slices hn hD hDb hab p F u hu N hN k horder χ hχ hcχ hsχ, ?_, ?_, ?_⟩
  · intro δ hδ
    have hK : IsCompact (tsupport χ ∩ (closure D ×ˢ Icc a (a+T))) :=
      hcχ.inter_right (isClosed_closure.prod isClosed_Icc)
    have hKN : tsupport χ ∩ (closure D ×ˢ Icc a (a+T)) ⊆ F.neighborhood :=
      fun z hz => F.contains hz.2
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smoothLift_uniform_lateral_collar F _ hK hKN k
      (fun z hz hfront => horder z (hsχ hz.1) hfront hz.2.2) hδ
  · intro ε δ hε hδ
    refine ⟨(PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1,
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.1,
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.1,
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.2.1, ?_⟩
    intro r s
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_primitive_sandwich hε hδ r s
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_weighted_entropy_time_chain hn hD hDb hT p F u hu U hUrep f0 hf0 hweak N hN k horder φ hφ hcφ hsφ htφ hφpos


theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_zeroExtension_node {n : ℕ} (hn : 1 ≤ n)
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
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    (htφ : tsupport φ ⊆ univ ×ˢ Ioo a (a+T)) (hφpos : ∀ z, 0 ≤ φ z) :
  (  PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G ∧
  (    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
            fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
        MemLp (D.indicator (fun x => χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume ∧
        (eLpNorm (D.indicator (fun x => χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume).toReal ≤ C ∧
        MemLp ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume ∧
        (eLpNorm ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume).toReal ≤ C) ∧
  (    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
          (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
            max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
              fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => χ (y,t.val) * max ((u t).val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ (y,t.val) * (if k < (u t).val.snd y + F.toFun (y,t.val) then
            (u t).val.fst.val.snd y i + fderiv ℝ (fun z => F.toFun (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
              max ((u t).val.snd y + F.toFun (y,t.val) - k) 0 *
                fderiv ℝ (fun z => χ (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
                  p.q volume) atTop (𝓝 0))) ∧
  (∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ z ∈ tsupport χ ∩ (closure D ×ˢ Icc a (a+T)),
      ∀ y ∈ tsupport χ ∩ (closure D ×ˢ Icc a (a+T)),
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
                  fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))) ∧
  (∀ K : Set (PParabolic.Space n), IsCompact K → ∀ c d : ℝ, K ×ˢ Icc c d ⊆ N →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), t.val ∈ Icc c d →
      MemLp ((K ∩ D).indicator (fun x => max (uraw (x,t.val)-k) 0)) 2 volume ∧
      (eLpNorm ((K ∩ D).indicator (fun x => max (uraw (x,t.val)-k) 0)) 2 volume).toReal ≤ C) ∧
  (∃ Z : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
    MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
        χ (x,t.val) * max (uraw (x,t.val) - k) 0)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ i : Fin n,
      (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
        χ (x,t.val) * (if k < uraw (x,t.val) then G (x,t.val) i else 0) +
        max (uraw (x,t.val) - k) 0 * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
  refine ⟨Wiener.Resolutivity.Dirichlet.source_zeroExtension_core hn hD hDb hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident N hN k horder χ hχ hcχ hsχ φ hφ hcφ hsφ htφ hφpos, ?_, ?_⟩
  · intro K hK c d hKN
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_truncation_local_L2_bound_original hn hD hDb (by linarith) p F u hu U hUrep uraw huident N hN k horder K hK c d hKN
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_original hn hD hDb (by linarith) p F u hu U hUrep uraw G huident hGident N hN k horder χ hχ hcχ hsχ

end Wiener.Resolutivity.Dirichlet
end
