/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.CylinderGeometry
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Classical

/-- The source boundary truncation, extended by zero. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation {n : ℕ} (D : Set (PParabolic.Space n))
    (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun z => if z.1 ∈ D then max (u z-k) 0 else 0

/-- The source zero-extended truncation gradient. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient {n : ℕ} (D : Set (PParabolic.Space n))
    (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun z => if z.1 ∈ D ∧ k < u z then G z else 0

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_cylinder_repaired {n N : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (_hp : 1 < p.val)
    (lo hi : Fin N → PParabolic.Space n)
    (_hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDopen : IsOpen D)
    (a b : ℝ) (_hab : a < b)
    (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ frontier D)
    (t₀ : ℝ) (ha₀ : a < t₀) (ht₀b : t₀ < b)
    (k M : ℝ) (hM : 0 ≤ M)
    (Nbd : Set (PParabolic.Space n × ℝ)) (hNopen : IsOpen Nbd)
    (hcenter : (x₀,t₀) ∈ Nbd)
    (u F : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ℝ → PParabolic.MixedGraph p hDopen)
    (hwLp : MemLp w p.q (volume.restrict (Set.Ioo a b)))
    (hwContinuous : ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t)) (Set.Icc a b))
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (hdLp : MemLp d p.dual.q (volume.restrict (Set.Ioo a b)))
    (hwDerivative : ∀ (v : PParabolic.MixedGraph p hDopen)
        (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        (∫ t in Set.Ioo a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d t v * φ t))
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w z.2) z.1)
    (hFsm : (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
        closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U))
    (hsource :
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D a b) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        (∫ z in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M)
    (hForder : ∀ z ∈
      ((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd,
      F z ≤ k)
    (hDD36 :
      (hsrc : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D a b) u ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
          (∫ z in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0) →
      (hbnd : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M) →
      (hfs : (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
        closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)) →
      (hwLp' : MemLp w p.q (volume.restrict (Set.Ioo a b))) →
      (hwContinuous' : ContinuousOn
        (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t)) (Set.Icc a b)) →
      (hdLp' : MemLp d p.dual.q (volume.restrict (Set.Ioo a b))) →
      (hwDerivative' : ∀ (v : PParabolic.MixedGraph p hDopen)
          (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
          -(∫ t in Set.Ioo a b, d t v * φ t)) →
      (hdecomp' : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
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
          (fun z => H - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z))) :
    ∃ r : ℝ, 0 < r ∧
      ∃ s : Fin n → ℝ, ∃ rstar : ℝ, 0 < rstar ∧
        (∀ i, s i = -1 ∨ s i = 1) ∧
        (∀ y : PParabolic.Space n,
          (∀ i, 0 < s i * (y i - x₀ i) ∧ s i * (y i - x₀ i) < rstar) → y ∉ D) ∧
        (x₀,t₀) ∈ PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r) ∧
        IsOpen (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)) ∧
        IsCompact (closure (PParabolic.spaceTimeCylinder
          (Metric.ball x₀ r) (t₀-r) (t₀+r))) ∧
        closure (PParabolic.spaceTimeCylinder
          (Metric.ball x₀ r) (t₀-r) (t₀+r)) ⊆
          Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ M + |k|) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
        PParabolic.IsWeakSubsolution p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G z =
            if z.1 ∈ D ∧ k < u z then G z else 0) ∧
        (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0))
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        (∀ H : ℝ, PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (fun z => H - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z)) := by
  have hfront : x₀ ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    rw [← hD]
    exact hx₀
  obtain ⟨sign,rstar,hrstar,hsign,horth⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_exterior_orthant lo hi hfaces x₀ hfront
  have horthD : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x₀ i) ∧ sign i*(y i-x₀ i) < rstar) → y ∉ D := by
    intro y hy hyD
    exact horth y hy (by simpa [hD] using hyD)
  obtain ⟨r,hr,hpoint,hopen,hcompact,hinside⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_compact_centered_cylinder x₀ t₀ a b Nbd hNopen hcenter ha₀ ht₀b
  let Q := PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)
  have hboundary : ∀ z ∈ ((frontier D ×ˢ Ioo a b) ∩ Q), F z ≤ k := by
    intro z hz
    apply hForder z
    refine ⟨Or.inl ⟨hz.1.1, ?_⟩, (hinside (subset_closure hz.2)).1⟩
    exact ⟨hz.1.2.1.le, hz.1.2.2.le⟩
  have hcyl : ∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
      Q = PParabolic.spaceTimeCylinder X l r :=
    ⟨Metric.ball x₀ r,t₀-r,t₀+r,Metric.isOpen_ball,by linarith,rfl⟩
  have hstage := hDD36 hsource hbound hFsm hwLp hwContinuous hdLp hwDerivative hdecomp
    hForder Q hopen hcyl hcompact hinside hboundary
  have hboundAll : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      z ∈ PParabolic.spaceTimeCylinder D a b → |u z| ≤ M := by
    exact (ae_restrict_iff' (hDopen.measurableSet.prod measurableSet_Ioo)).mp hbound
  have hboundQ : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ M+|k| := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards [hboundAll] with z hz hzQ
    by_cases hzd : z.1 ∈ D
    · have htime : z.2 ∈ Ioo a b := (hinside (subset_closure hzQ)).2.2
      have hu := (abs_le.mp (hz ⟨hzd,htime⟩)).2
      simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, hzd, if_true]
      apply max_le
      · linarith [neg_le_abs k]
      · exact add_nonneg hM (abs_nonneg k)
    · simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, hzd, if_false]
      exact add_nonneg hM (abs_nonneg k)
  exact ⟨r,hr,sign,rstar,hrstar,hsign,horthD,hpoint,hopen,hcompact,hinside,hboundQ,hsource.2.1,
    hstage.1,hstage.2.1,hstage.2.2.1,hstage.2.2.2.1,hstage.2.2.2.2.1,hstage.2.2.2.2.2⟩
end Wiener.Resolutivity.Dirichlet
