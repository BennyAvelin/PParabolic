/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.IntervalStageAE
import PParabolic.Supersolutions.Majorants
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

/-- For source objects satisfying the displayed weak-solution, boundedness, smooth-lift,
mixed-graph, derivative, representative, decomposition, and boundary-order hypotheses, the
boundary truncation is a weak subsolution on each compactly contained cylinder, with local
Sobolev regularity, its coherent truncated gradient, and almost-everywhere Lebesgue-time points;
every constant minus the truncation is a weak supersolution. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {ι : Type*} (N : ℕ) (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDopen : IsOpen D) (a b : ℝ) (hab : a < b) (k M : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (w : ι → ℝ → PParabolic.MixedGraph p hDopen)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (rep : ι → PParabolic.Space n × ℝ → ℝ) :
∀ i : ι,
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
        (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) →
        (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior) →
        MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, d i t v * φ t)) →
        AEStronglyMeasurable (rep i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          u i z = F i z + rep i z) →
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
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)) := by
  have hDb : Bornology.IsBounded D := by
    rw [hD]
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  intro i hsource hbound hF hw U hUrep hd hderiv _hrepmeas hrep hdecomp _hboundary
    Q hQ _hQcyl hQcompact hQinside hlocal
  obtain ⟨O,hO,hOcontains,hOsmooth⟩ := hF
  let L : PParabolic.Existence.Replacement.SmoothLifting D a b := ⟨F i,O,hO,hOcontains,hOsmooth⟩
  have htime : closure Q ⊆ univ ×ˢ Ioo a b := fun z hz => (hQinside hz).2
  have horder : ∀ z ∈ Q, z.1 ∈ frontier D → L.toFun z ≤ k := by
    intro z hz hfront
    apply hlocal z
    exact ⟨⟨hfront,(htime (subset_closure hz)).2⟩,hz⟩
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_cylinder_stage_from_source_interval_ae hn p hDopen hDb N lo hi hnondeg hfaces hD
    a b hab L (w i) (d i) hw U hUrep hd hderiv (u i) (rep i) (G i)
    hsource.1 hsource.2.1 hsource.2.2 hrep hdecomp M hbound Q hQ hQcompact htime k horder
private theorem dd34_stage_family_from_source_continuous_compat {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {ι : Type*} (N : ℕ) (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n)) (hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDopen : IsOpen D) (a b : ℝ) (hab : a < b) (k M : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (w : ι → ℝ → PParabolic.MixedGraph p hDopen)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (rep : ι → PParabolic.Space n × ℝ → ℝ) :
∀ i : ι,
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
        AEStronglyMeasurable (rep i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          u i z = F i z + rep i z) →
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
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)) := by
  intro i hsource hbound hFsmooth hw hwcont hd hderiv hrepmeas hrep hdecomp hboundary
    Q hQ hQcyl hQcompact hQinside hlocal
  let U : PParabolic.FunctionSpaces.Evolution.HPath D a b :=
    ⟨fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val),hwcont.domRestrict⟩
  have hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior :=
    Filter.Eventually.of_forall (fun _ => rfl)
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source_ae hn p N lo hi hnondeg hfaces D hD hDopen
    a b hab k M Nbd u F G w d rep i hsource hbound hFsmooth hw U hUrep hd hderiv
    hrepmeas hrep hdecomp hboundary Q hQ hQcyl hQcompact hQinside hlocal
end Wiener.Resolutivity.Dirichlet
