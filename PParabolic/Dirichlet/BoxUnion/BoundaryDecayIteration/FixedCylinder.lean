/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import Mathlib.Tactic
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

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_bound_nonneg {n : ℕ} (D : Set (PParabolic.Space n))
    (hDopen : IsOpen D) (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ frontier D)
    (a b M : ℝ) (hab : a < b) (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M) :
    0 ≤ M := by
  have hxcl : x₀ ∈ closure D := frontier_subset_closure hx₀
  have hDne : D.Nonempty := by
    by_contra h
    have h0 : D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [h0] at hx₀
    simp at hx₀
  obtain ⟨y,hy⟩ := hDne
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hDopen y hy
  have hr2 : 0 < r/2 := by linarith
  have hcube : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube y (r/2) ⊆ D := by
    intro z hz
    apply hball
    apply Metric.mem_ball.mpr
    apply (dist_pi_lt_iff hr).2
    intro i
    have hcoord := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff y z (r/2)).1 hz i
    rw [Real.dist_eq] at ⊢
    linarith
  let t₁ := (2*a+b)/3
  let t₂ := (a+2*b)/3
  have ht₁ : a < t₁ := by dsimp [t₁]; linarith
  have ht₂ : t₁ < t₂ := by dsimp [t₁,t₂]; linarith
  have ht₃ : t₂ < b := by dsimp [t₂]; linarith
  let P := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube y (r/2) ×ˢ Ioo t₁ t₂
  have hPsub : P ⊆ PParabolic.spaceTimeCylinder D a b := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hcube hz, ⟨lt_trans ht₁ ht.1, lt_trans ht.2 ht₃⟩⟩
  have hPpos : 0 < volume P := by
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ]
    rw [Measure.prod_prod]
    rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.volume_cube y hr2]
    have hI : 0 < volume (Ioo t₁ t₂) :=
      (Measure.measure_Ioo_pos volume).2 ht₂
    exact ENNReal.mul_pos (by positivity) (ne_of_gt hI)
  have hboundP : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict P, |u z| ≤ M :=
    ae_mono (Measure.restrict_mono hPsub le_rfl) hbound
  obtain ⟨z,hz,huz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure (PParabolic.Space n × ℝ))) (s := P) (ne_of_gt hPpos) hboundP
  exact le_trans (abs_nonneg (u z)) huz

/-- Given the boundary-truncation cylinder estimate `hDD36` for every member
of the family, apply it on a cylinder fixed before the boundary-order case is selected. -/
private theorem dd34_source_local_facts_on_fixed_cylinder {n : ℕ} {ι : Type*}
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
    (hDD36 : ∀ i : ι,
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
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          u i z = F i z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) →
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
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)))    (hM : 0 ≤ M) (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQcyl : ∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
      Q = PParabolic.spaceTimeCylinder X l r)
    (hQcompact : IsCompact (closure Q))
    (hQinside : closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Ioo a b))
    (hFupper : ∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) :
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
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ M+|k|) := by
  have hForderLocal (i : ι) : ∀ z ∈ ((frontier D ×ˢ Ioo a b) ∩ Q), F i z ≤ k := by
    intro z hz
    apply hFupper i z
    refine ⟨Or.inl ⟨hz.1.1, ⟨hz.1.2.1.le,hz.1.2.2.le⟩⟩,
      (hQinside (subset_closure hz.2)).1⟩
  have hstage (i : ι) := hDD36 i
    ⟨hboch i, hcoherent i, hweak i⟩ (hbound i) (hFsm i) (hwlp i)
    (hwcont i) (hdlp i) (hderiv i) (hdecomp i) (hFupper i)
    Q hQopen hQcyl hQcompact hQinside (hForderLocal i)
  have hboundQ : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ M+|k| := by
    intro i
    have hboundAll : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        z ∈ PParabolic.spaceTimeCylinder D a b → |u i z| ≤ M :=
      (ae_restrict_iff' (hDopen.measurableSet.prod measurableSet_Ioo)).mp (hbound i)
    apply (ae_restrict_iff' hQopen.measurableSet).2
    filter_upwards [hboundAll] with z hz hzQ
    by_cases hzD : z.1 ∈ D
    · have ht : z.2 ∈ Ioo a b := (hQinside (subset_closure hzQ)).2.2
      have hu := (abs_le.mp (hz ⟨hzD,ht⟩)).2
      simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation,hzD,if_true]
      apply max_le
      · linarith [neg_le_abs k]
      · exact add_nonneg hM (abs_nonneg k)
    · simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation,hzD,if_false]
      exact add_nonneg hM (abs_nonneg k)
  exact ⟨hcoherent,fun i => hstage i,hboundQ⟩
end Wiener.Resolutivity.Dirichlet
