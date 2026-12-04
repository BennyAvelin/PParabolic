/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.OriginalFluxDual
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LiftCancellation
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_lift_weighted_flux_dual_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a T : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F.toFun (x,t.val))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (hGp : MemLp G p.q (volume.restrict (PParabolic.spaceTimeCylinder D a (a+T))))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (d : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hdMem : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (hd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ w : PParabolic.MixedGraph p hD,
      d t w = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (w.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D))

    (F0 : PParabolic.Existence.Replacement.SmoothLifting D a (a+T)) (k : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
      F0.toFun =ᶠ[𝓝 z] (fun y => F.toFun y-k))
    (q : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (w t).val.snd x = φ (x,t.val) * q (x,t.val))
    (Ld0 : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hLd0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (Ld0 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F0.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
      (f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld0.interior t)) (w t) = d t (w t) := by
  have heq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_original_flux_dual_ae hn p hD hDb F u U hUrep f0 hf0 hweak L Ld hL hLd
    uraw G hu hG hGp M hM huident d hdMem hd
  have hLdi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), (Ld.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) :=
    Eventually.of_forall fun t => hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hLd0i : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), (Ld0.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F0.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) :=
    Eventually.of_forall fun t => hLd0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hcancel := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.lift_adjoint_time_pairing_cancellation p hD F F0 k φ hnear q w hw
    Ld.interior Ld0.interior hLdi hLd0i
  filter_upwards [heq,hcancel] with t ht hc
  have hsource := congrArg (fun A : StrongDual ℝ (PParabolic.MixedGraph p hD) => A (w t)) ht
  change f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) (w t) +
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) (w t) = d t (w t) at hsource
  have hdiff : PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld0.interior t) (w t) -
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) (w t) = 0 := by
    simpa only [map_sub, sub_apply] using hc
  change f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) (w t) +
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld0.interior t) (w t) = d t (w t)
  linarith only [hsource,hdiff]
end Wiener.Resolutivity.Dirichlet
