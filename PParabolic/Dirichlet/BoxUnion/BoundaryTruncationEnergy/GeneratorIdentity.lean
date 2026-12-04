/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphValue
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.TensorFubini
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.OriginalLiftWeak
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DualTestIntegrability
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ScalarAction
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

/-- The original weak equation identifies the original-lift graph derivative
with the physical flux on each supported smooth spatial generator. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_flux_dual_smooth_generator_identity {n : ℕ} (p : PParabolic.Exponent)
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
    (hd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ w : PParabolic.MixedGraph p hD,
      d t w = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (w.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a (a+T)) :
    let v : PParabolic.MixedGraph p hD := ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
      (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
      (f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) v) * θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), d t v * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T) := by
  let z := PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ
  let v : PParabolic.MixedGraph p hD := ⟨WithLp.toLp 1 z.val,z.property⟩
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)
  have hθtop : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => θ t.val) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 ((hθ.continuous.memLp_of_hasCompactSupport hcθ).restrict _)
  have hdθtop : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => deriv θ t.val) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2 (((hθ.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hcθ.deriv).restrict _)
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
  have hf : MemLp f p.dual.q μ := PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a hf0
  have hfi : Integrable (fun t => f t v * θ t.val) μ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integrable_dual_profile_test μ p.dual.q p.dual.q_one_lt.le f hf v _ hθtop
  have hldi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) v * θ t.val) μ := by
    have hLdm : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q μ :=
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_profile_of_clm μ p.dual.q (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) Ld.interior (Ld.memLp_interior p.dual.q)
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integrable_dual_profile_test μ p.dual.q p.dual.q_one_lt.le _ hLdm v _ hθtop
  let evalH : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  have hUi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val) μ := by
    have hU : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) 1 μ :=
      (U.memLp_interior 1).ae_eq hUrep.symm
    have hi := (evalH.comp_memLp' hU).integrable le_rfl
    apply (hi.mul_of_top_right hdθtop).congr
    filter_upwards with t
    change deriv θ t.val * inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) = _
    rw [real_inner_comm]
    ring
  have hLi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => inner ℝ (L.interior t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val) μ := by
    have hi := (evalH.comp_memLp' (L.memLp_interior 1)).integrable le_rfl
    apply (hi.mul_of_top_right hdθtop).congr
    filter_upwards with t
    change deriv θ t.val * inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) (L.interior t) = _
    rw [real_inner_comm]
    ring
  have hval := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_value_pairing_on_smooth_test p hD F u L hL uraw huident ψ hψ hcψ hsψ
  have hgrad : (v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient ψ :=
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
  have hflux : ∀ᵐ t ∂μ, d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hd] with t ht
    rw [ht v]
    congr 1
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx]
  have htime := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.original_lift_graph_weak_time_derivative p hD hDb F L Ld hL hLd v θ hθ hcθ hsθ
  have htensor := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_original_tensor_equation_iterated p hD hDb uraw G hu hG hGp M hM ψ hψ hcψ hsψ θ hθ hcθ hsθ
  have hvint : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val +
      inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val ∂μ) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), deriv θ t.val * (∫ x, uraw (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hval] with t ht
    calc
      _ = deriv θ t.val * (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
          inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) := by ring
      _ = _ := congrArg (fun r : ℝ => deriv θ t.val * r) ht
  have hfluxint : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), d t v * θ t.val ∂μ) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), θ t.val * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂μ) := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), -(θ t.val * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hflux] with t ht
        exact (congrArg (fun r : ℝ => r * θ t.val) ht).trans (by ring)
      _ = _ := integral_neg _
  have hcombine := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.scalar_integral_action_identity μ
    (fun t => f t v * θ t.val)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) v * θ t.val)
    (fun t => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val)
    (fun t => inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val)
    (fun t => deriv θ t.val * (∫ x, uraw (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D))
    (fun t => θ t.val * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D))
    (fun t => d t v * θ t.val) hfi hldi hUi hLi (hweak v θ hθ hcθ hsθ) htime hvint htensor hfluxint
  apply (integral_congr_ae ?_).trans hcombine
  filter_upwards with t
  change (f t v + PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) v) * θ t.val = _
  ring
end Wiener.Resolutivity.Dirichlet
