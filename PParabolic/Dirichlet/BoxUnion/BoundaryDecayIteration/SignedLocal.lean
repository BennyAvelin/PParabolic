/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FixedJoint
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SignedData
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.DualNeg
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegData
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegativeRepresentative
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

/-- The two signs use the same source cylinder and original graph path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_signed_local_source_on_fixed_cylinder {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hDopen : IsOpen D) (a b k M : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ))
    (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ι → ℝ → PParabolic.MixedGraph p hDopen)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) (u i))
    (hcoherent : ∀ i, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a b) (u i) (G i))
    (hweak : ∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D a b),
      (∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u i) (G i) φ z) = 0)
    (hbound : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), |u i z| ≤ M)
    (hFsm : ∀ i, ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Set.Ioo a b)))
    (hwcont : ∀ i, ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t)) (Set.Icc a b))
    (hdlp : ∀ i, MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)))
    (hderiv : ∀ i, ∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      (∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d i t v * φ t))
    (hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u i z = F i z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
    (hStageUp : ∀ i : ι,
        (PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a b) (u i) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder D a b) (u i) (G i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D a b),
            (∫ z in PParabolic.spaceTimeCylinder D a b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u i) (G i) φ z) = 0)) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |u i z| ≤ M) →
        (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
          closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) →
        MemLp (w i) p.q (volume.restrict (Set.Ioo a b)) →
        ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
          (Set.Icc a b) →
        MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, d i t v * φ t)) →
        AEStronglyMeasurable ((fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          u i z = F i z + (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i z) →
        (∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
          (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) →
        ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
          (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
            Q = PParabolic.spaceTimeCylinder X l r) →
          IsCompact (closure Q) →
          closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
          (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), F i z ≤ k) →
          PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i) z =
              if z.1 ∈ D ∧ k < u i z then G i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)))
    (hStageDown : ∀ i : ι,
        (PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ((fun i z => -G i z) i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D a b),
            (∫ z in PParabolic.spaceTimeCylinder D a b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p ((fun i z => -u i z) i) ((fun i z => -G i z) i) φ z) = 0)) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |(fun i z => -u i z) i z| ≤ M) →
        (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
          closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) ((fun i z => -F i z) i) U) →
        MemLp ((fun i t => -w i t) i) p.q (volume.restrict (Set.Ioo a b)) →
        ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t))
          (Set.Icc a b) →
        MemLp ((fun i t => -d i t) i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, (fun i t => -d i t) i t v * φ t)) →
        AEStronglyMeasurable ((fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          (fun i z => -u i z) i z = (fun i z => -F i z) i z + (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i z) →
        (∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
          (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), (fun i z => -F i z) i z ≤ (-k)) →
        ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
          (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
            Q = PParabolic.spaceTimeCylinder X l r) →
          IsCompact (closure Q) →
          closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
          (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), (fun i z => -F i z) i z ≤ (-k)) →
          PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k))
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i) z =
              if z.1 ∈ D ∧ (-k) < (fun i z => -u i z) i z then (fun i z => -G i z) i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k) z)))
    (hM : 0 ≤ M) (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQcyl : ∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
      Q = PParabolic.spaceTimeCylinder X l r)
    (hQcompact : IsCompact (closure Q))
    (hQinside : closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Ioo a b))
 :
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) →
        (∀ i : ι, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a b) (u i) (G i)) ∧
    (∀ i : ι,           PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i) z =
              if z.1 ∈ D ∧ k < u i z then G i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))) ∧
    (∀ i : ι, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ M+|k|)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) →
        (∀ i : ι, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ((fun i z => -G i z) i)) ∧
    (∀ i : ι,           PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k))
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i) z =
              if z.1 ∈ D ∧ (-k) < (fun i z => -u i z) i z then (fun i z => -G i z) i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k) z))) ∧
    (∀ i : ι, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k) z ≤ M+|(-k)|)) := by
  constructor
  · intro hFupper
    have hp (i : ι) : AEStronglyMeasurable
        (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) := by
      have hr := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_joint_representative p hDopen a b
        (u i) (F i) (w i) (hboch i) (hFsm i) (hdecomp i)).1.neg
      change AEStronglyMeasurable
        (fun z : PParabolic.Space n × ℝ => - -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) at hr
      simpa only [neg_neg] using hr
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_local_facts_fixed_joint p D hDopen a b k M Nbd u F G w d
      (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
      hp (fun _ => Filter.Eventually.of_forall (fun _ => Filter.Eventually.of_forall (fun _ => rfl)))
      hboch hcoherent hweak hbound hFsm hwlp hwcont hdlp hderiv hdecomp hStageUp
      hM Q hQopen hQcyl hQcompact hQinside hFupper
  · intro hFlower
    have hs (i : ι) := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_solution_data p (PParabolic.spaceTimeCylinder D a b)
      (u i) (G i) M (hboch i) (hcoherent i) (hweak i) (hbound i)
    have hd (i : ι) := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negative_family_data p D hDopen a b k Nbd u F w d
      hboch hFsm hwlp hwcont hderiv hdecomp hFlower i
    have hdual (i : ι) := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_dual_path_neg_memLp p hDopen a b (d i) (hdlp i)
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_local_facts_fixed_joint p D hDopen a b (-k) M Nbd
      (fun i z => -u i z) (fun i z => -F i z) (fun i z => -G i z)
      (fun i t => -w i t) (fun i t => -d i t)
      (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
      (fun i => (hd i).2.2.2.2.2.1)
      (fun i => (hd i).2.2.2.2.2.2.1)
      (fun i => (hs i).2.1) (fun i => (hs i).2.2.1)
      (fun i => (hs i).2.2.2.1) (fun i => (hs i).2.2.2.2)
      (fun i => (hd i).1) (fun i => (hd i).2.2.1) (fun i => (hd i).2.2.2.1)
      hdual (fun i => (hd i).2.2.2.2.1) (fun i => (hd i).2.2.2.2.2.2.2)
      hStageDown hM Q hQopen hQcyl hQcompact hQinside (fun i => (hd i).2.1)
end Wiener.Resolutivity.Dirichlet
