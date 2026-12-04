/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.StageBuilder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SignProduct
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

/-- Cylinder estimates for a single solution. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_single_stage_from_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (N : ℕ) (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDopen : IsOpen D) (a b : ℝ) (hab : a < b) (k M : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (w : ℝ → PParabolic.MixedGraph p hDopen)
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen)) :

      (_hsrc : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D a b) u ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
          (∫ z in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0) →
      (_hbnd : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M) →
      (_hfs : (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
        closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)) →
      (_hwLp' : MemLp w p.q (volume.restrict (Set.Ioo a b))) →
      (_hwContinuous' : ContinuousOn
        (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t)) (Set.Icc a b)) →
      (_hdLp' : MemLp d p.dual.q (volume.restrict (Set.Ioo a b))) →
      (_hwDerivative' : ∀ (v : PParabolic.MixedGraph p hDopen)
          (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
          -(∫ t in Set.Ioo a b, d t v * φ t)) →
      (_hdecomp' : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b),
        u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w z.2) z.1) →
      (∀ z ∈
        ((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd,
        F z ≤ k) →
      ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
        (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
          Q = PParabolic.spaceTimeCylinder X l r) →
        IsCompact (closure Q) →
        closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
        (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), F z ≤ k) →
        PParabolic.IsWeakSubsolution p Q
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G z =
            if z.1 ∈ D ∧ k < u z then G z else 0) ∧
        (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
          (fun z => H - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z)) := by
  intro hsrc hbnd hfs hw hwcont hd hderiv hdecomp hboundary Q hQ hQcyl hQcompact hQinside hlocal
  have hmeas := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_joint_measurable_of_source p hDopen a b u F w
    hsrc.1 hfs hdecomp
  have hstage := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source hn p N lo hi hnondeg hfaces D hD hDopen
    a b hab k M Nbd (fun _ : Unit => u) (fun _ => F) (fun _ => G) (fun _ => w) (fun _ => d)
    (fun _ z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w z.2) z.1)
  exact hstage () hsrc hbnd hfs hw hwcont hd hderiv hmeas
    (Filter.Eventually.of_forall (fun _ => Filter.Eventually.of_forall (fun _ => rfl)))
    hdecomp hboundary Q hQ hQcyl hQcompact hQinside hlocal
end Wiener.Resolutivity.Dirichlet
