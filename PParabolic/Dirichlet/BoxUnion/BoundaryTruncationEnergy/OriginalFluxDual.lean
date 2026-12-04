/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GeneratorIdentity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphDualDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DualTestIntegrability
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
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
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_original_flux_dual_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
 :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) +
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] d := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t =>
    f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)
  have hf0' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) p.dual.q μ :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hf0
  have hLd' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q μ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_profile_of_clm μ p.dual.q (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) Ld.interior (Ld.memLp_interior p.dual.q)
  let hfBoth := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_add_integrable μ p.dual.q p.dual.q_one_lt.le
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) hf0' hLd'
  have hfInt : Integrable f μ := hfBoth.2
  have htests : ∀ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D), (∀ x, 0 ≤ ψ x) →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a (a+T) →
      let v : PParabolic.MixedGraph p hD := ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
        (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), θ t.val * f t v ∂μ) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), θ t.val * d t v ∂μ := by
    intro ψ hψ hcψ hsψ _hpos θ hθ hcθ hsθ
    have hh := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_flux_dual_smooth_generator_identity p hD hDb F u U hUrep f0 hf0 hweak L Ld hL hLd
      uraw G hu hG hGp M hM huident d hd ψ hψ hcψ hsψ θ hθ hcθ hsθ
    simpa only [f, add_apply, mul_comm] using hh
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_dual_ae_of_generator_tests hn p hD f d
    hfInt (hdMem.integrable p.dual.q_one_lt.le) htests
end Wiener.Resolutivity.Dirichlet
