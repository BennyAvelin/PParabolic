/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.DualAdapt
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SliceAdapt
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.GradientSource
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.StageFields
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
open Classical

/-- Cylinder estimates follow from the given data almost everywhere in time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_cylinder_stage_from_source_ae {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (Nbox : ℕ) (lo hi : Fin Nbox → PParabolic.Space n)
    (hboxes : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin Nbox × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a T : ℝ) (hT : 0 < T) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (w : ℝ → PParabolic.MixedGraph p hD) (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hw : MemLp w p.q (volume.restrict (Ioo a (a+T))))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (hd : MemLp d p.dual.q (volume.restrict (Ioo a (a+T))))
    (hderiv : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+T) →
      (∫ t in Ioo a (a+T), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) = -(∫ t in Ioo a (a+T), d t v * φ t))
    (uraw rep : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hboch : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (a+T)),
      (∫ z in PParabolic.spaceTimeCylinder D a (a+T), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G φ z) = 0)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a (a+T)), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a (a+T)),
      uraw z = F.toFun z + rep z)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hQcompact : IsCompact (closure Q))
    (hQtime : closure Q ⊆ univ ×ˢ Ioo a (a+T)) (k : ℝ)
    (horder : ∀ z ∈ Q, z.1 ∈ frontier D → F.toFun z ≤ k) :
    PParabolic.IsWeakSubsolution p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k)
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G z =
        if z.1 ∈ D ∧ k < uraw z then G z else 0) ∧
    (∀ (x' : PParabolic.Space n) (r' c d : ℝ), 0 < r' → c < d →
      Metric.closedBall x' r' ×ˢ Icc c d ⊆ Q →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo c d),
        Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ s in Ioo (t-h) (t+h),
          ∫ x in Metric.closedBall x' r',
            |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k (x,s)-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k (x,t)|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k z)) := by
  let W : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD := fun t => w t.val
  have hW : MemLp W p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hw
  obtain ⟨f0,hf0,hfpoint⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_dual_time_restrict p hD a T d hd
  have hfweak := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_dual_time_identity p hD a T w d f0 hfpoint hderiv
  have hv := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_value_slices p hD a (a+T) uraw F.toFun rep w hrep hdecomp
  have hg := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_graph_lift_gradient p hD hDb a (a+T) F w hw uraw rep G
    hboch hG hrep hdecomp
  have hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw :=
    ⟨hboch,G,hG,hweak⟩
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_parent_to_dd34_cylinder hn hD hDb Nbox lo hi hboxes hfaces hDbox
    hT p F W hW U hUrep f0 hf0 hfweak uraw G hsolution hG hv hg M hM Q hQ hQcompact
    hQtime k horder

/-- The continuous-source version of the cylinder estimate follows from the
almost-everywhere version. -/
private theorem dd34_cylinder_stage_from_source_continuous_compat {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (Nbox : ℕ) (lo hi : Fin Nbox → PParabolic.Space n)
    (hboxes : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin Nbox × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (a T : ℝ) (hT : 0 < T) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (w : ℝ → PParabolic.MixedGraph p hD) (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hw : MemLp w p.q (volume.restrict (Ioo a (a+T))))
    (hcont : ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) (Icc a (a+T)))
    (hd : MemLp d p.dual.q (volume.restrict (Ioo a (a+T))))
    (hderiv : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+T) →
      (∫ t in Ioo a (a+T), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) = -(∫ t in Ioo a (a+T), d t v * φ t))
    (uraw rep : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hboch : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (a+T)),
      (∫ z in PParabolic.spaceTimeCylinder D a (a+T), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G φ z) = 0)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a (a+T)), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a (a+T)),
      uraw z = F.toFun z + rep z)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hQcompact : IsCompact (closure Q))
    (hQtime : closure Q ⊆ univ ×ˢ Ioo a (a+T)) (k : ℝ)
    (horder : ∀ z ∈ Q, z.1 ∈ frontier D → F.toFun z ≤ k) :
    PParabolic.IsWeakSubsolution p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k)
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D uraw k G z =
        if z.1 ∈ D ∧ k < uraw z then G z else 0) ∧
    (∀ (x' : PParabolic.Space n) (r' c d : ℝ), 0 < r' → c < d →
      Metric.closedBall x' r' ×ˢ Icc c d ⊆ Q →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo c d),
        Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ s in Ioo (t-h) (t+h),
          ∫ x in Metric.closedBall x' r',
            |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k (x,s)-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k (x,t)|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D uraw k z)) := by
  let U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T) :=
    ⟨fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val),hcont.domRestrict⟩
  have hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior :=
    Filter.Eventually.of_forall (fun _ => rfl)
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_cylinder_stage_from_source_ae hn p hD hDb Nbox lo hi hboxes hfaces hDbox
    a T hT F w d hw U hUrep hd hderiv uraw rep G hboch hG hweak hrep hdecomp M hM
    Q hQ hQcompact hQtime k horder
end Wiener.Resolutivity.Dirichlet
