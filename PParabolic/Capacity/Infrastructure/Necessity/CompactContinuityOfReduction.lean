/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Wiener
open scoped Topology ENNReal

namespace Wiener.Necessity

private theorem compact_reduction_balayage_ae_of_compactData {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
          (PParabolic.Capacity.obstacle d) z =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let ψ : PParabolic.Space n × ℝ → ℝ := PParabolic.Capacity.obstacle d
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hψbounds : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ d.height := by
    intro z hz
    by_cases hzK : z ∈ d.compactSet <;>
      simp [ψ, PParabolic.Capacity.obstacle, hzK, d.height_pos.le]
  have hBoundedReduction := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source
    p U hU d.height d.height_pos.le ψ hψbounds
  have hredEq : ∀ z ∈ U,
      PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ d.height z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z := hBoundedReduction.2.2.1
  have hregEq : ∀ g z, z ∈ U →
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z =
        PParabolic.Analysis.Comparison.lowerRegularization U g z := hBoundedReduction.2.2.2.1
  have hbalEq (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.boundedBalayage p U ψ d.height z =
        PParabolic.balayage p d.radius d.bottom ψ z := by
    calc
      PParabolic.boundedBalayage p U ψ d.height z =
          PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ d.height) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization U
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ d.height) z :=
        hregEq _ z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization U
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := by
        unfold PParabolic.Analysis.Comparison.lowerRegularization PParabolic.Analysis.Internal.Comparison.ballInfimum
        apply iSup_congr
        intro r
        apply iInf_congr
        intro y
        exact hredEq y.val (r.property.2 y.property)
      _ = PParabolic.balayage p d.radius d.bottom ψ z := rfl
  have hEnvelope := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
    hn p hp U hU d.height d.height_pos.le ψ hψbounds
  filter_upwards [hEnvelope.2.1, ae_restrict_mem hU.measurableSet] with z henv hz
  calc
    PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z =
        PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ d.height z :=
      (hredEq z hz).symm
    _ = PParabolic.boundedBalayage p U ψ d.height z := henv.symm
    _ = PParabolic.balayage p d.radius d.bottom ψ z := hbalEq z hz

private theorem compact_time_le_sSup_CPC2 {n : ℕ}
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S) :
    ∀ z ∈ S, z.2 ≤ sSup (Prod.snd '' S) := by
  have htime : IsCompact (Prod.snd '' S) := hS.image continuous_snd
  have hupper := htime.bddAbove
  intro z hz
  exact le_csSup hupper ⟨z, hz, rfl⟩

private theorem compactContinuity_reduction_balayage_ae
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S) :
    ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b)
          ((⋂ j, Kj j).indicator (fun _ => a)) z =
        PParabolic.balayage p R b
          ((⋂ j, Kj j).indicator (fun _ => a)) z := by
  let K : Set (PParabolic.Space n × ℝ) := ⋂ j, Kj j
  have hKclosed : IsClosed K := by
    exact isClosed_iInter fun j => (hKj j).isClosed
  have hKS : K ⊆ S := by
    intro z hz
    exact hKjS 0 (Set.mem_iInter.mp hz 0)
  have hKcompact : IsCompact K := hS.of_isClosed_subset hKclosed hKS
  let top : ℝ := max (b + 1) (sSup (Prod.snd '' S) + 1)
  have hbtop : b < top := by
    dsimp [top]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hStime (z : PParabolic.Space n × ℝ) (hz : z ∈ S) : z.2 < top := by
    apply lt_of_le_of_lt (compact_time_le_sSup_CPC2 S hS z hz)
    dsimp [top]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let d : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := top
      height := a
      compactSet := K
      radius_pos := hR
      bottom_lt_top := hbtop
      height_pos := ha
      isCompact := hKcompact
      subset := by
        intro z hz
        have hzS := hKS hz
        have hzΩ := hSΩ hzS
        change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b top
        exact ⟨hzΩ.1, hzΩ.2, hStime z hzS⟩ }
  simpa [d, K, PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle] using
    compact_reduction_balayage_ae_of_compactData hn p hp d

/-- Compact continuity identifies the reduction and balayage of the intersection
obstacle almost everywhere on the continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactContinuity_suffCompactApproximation_use {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S) :
    ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b)
          ((⋂ j, Kj j).indicator (fun _ => a)) z =
        PParabolic.balayage p R b
          ((⋂ j, Kj j).indicator (fun _ => a)) z := by
  exact Wiener.Necessity.compactContinuity_reduction_balayage_ae hn p hp R b a hR ha
    Kj hKj S hS hSΩ hKjS

/-- The reduction and balayage of the intersection obstacle agree almost
everywhere on the continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactContinuity_necCanonical_use {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S) :
    ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b),
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b)
          ((⋂ j, Kj j).indicator (fun _ => a)) z =
        PParabolic.balayage p R b
          ((⋂ j, Kj j).indicator (fun _ => a)) z := by
  exact Wiener.Necessity.compactContinuity_reduction_balayage_ae hn p hp R b a hR ha
    Kj hKj S hS hSΩ hKjS

/-- Assuming `hNecPotentialSupportInput`, the support and representation
properties hold for the Riesz measure of the compact-data balayage of the
intersection obstacle. -/
private theorem compactContinuity_necPotentials_use {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S)
    (hNecPotentialSupportInput :
      ∀ (d : PParabolic.CapacityDatum n)
        (μ : Measure (PParabolic.Capacity.continuation d)),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) z).toReal) G ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable
                (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                  (fun z =>
                    (PParabolic.balayage p d.radius d.bottom
                      (PParabolic.Capacity.obstacle d) z).toReal) G φ.val)
                (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              (∫ z in PParabolic.Capacity.continuation d,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                  (fun z =>
                    (PParabolic.balayage p d.radius d.bottom
                      (PParabolic.Capacity.obstacle d) z).toReal) G φ.val z) =
                ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) →
          μ.support ⊆
            {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet}) :
    ∀ j, ∃! μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Analysis.Comparison.continuationCylinder R b)
            (fun z =>
              (PParabolic.balayage p R b
                ((Kj j).indicator (fun _ => a)) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z =>
                  (PParabolic.balayage p R b
                    ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z =>
                  (PParabolic.balayage p R b
                    ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ) ∧
        μ.support ⊆
          {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ Kj j} := by
  have htime : IsCompact (Prod.snd '' S) := hS.image continuous_snd
  have hupper := htime.bddAbove
  let top : ℝ := max (b + 1) (sSup (Prod.snd '' S) + 1)
  have hbtop : b < top := by
    dsimp [top]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hStime (z : PParabolic.Space n × ℝ) (hz : z ∈ S) : z.2 < top := by
    have hle : z.2 ≤ sSup (Prod.snd '' S) := le_csSup hupper ⟨z, hz, rfl⟩
    apply lt_of_le_of_lt hle
    dsimp [top]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  intro j
  let d : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := top
      height := a
      compactSet := Kj j
      radius_pos := hR
      bottom_lt_top := hbtop
      height_pos := ha
      isCompact := hKj j
      subset := by
        intro z hz
        have hzS := hKjS j hz
        have hzΩ := hSΩ hzS
        change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b top
        exact ⟨hzΩ.1, hzΩ.2, hStime z hzS⟩ }
  obtain ⟨μ, hμ, hμunique⟩ :=
    (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d).2.2.2.2
  have hμSourceSupport := hNecPotentialSupportInput d μ hμ
  have hμActual :
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Analysis.Comparison.continuationCylinder R b)
            (fun z =>
              (PParabolic.balayage p R b
                ((Kj j).indicator (fun _ => a)) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z =>
                  (PParabolic.balayage p R b
                    ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z =>
                  (PParabolic.balayage p R b
                    ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ) := by
    simpa [d, PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle] using hμ
  have hμSupportActual :
      μ.support ⊆
        {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ Kj j} := by
    simpa [d, PParabolic.Capacity.continuation] using hμSourceSupport
  refine ⟨μ, ?_, ?_⟩
  · exact ⟨hμActual.1, hμActual.2.1, hμActual.2.2, hμSupportActual⟩
  · intro ν hν
    apply hμunique ν
    have hνActual :
        IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
              (PParabolic.Analysis.Comparison.continuationCylinder R b)
              (fun z =>
                (PParabolic.balayage p R b
                  ((Kj j).indicator (fun _ => a)) z).toReal) G ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.Analysis.Comparison.continuationCylinder R b),
              Integrable
                (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                  (fun z =>
                    (PParabolic.balayage p R b
                      ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val)
                (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
              (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                  (fun z =>
                    (PParabolic.balayage p R b
                      ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val z) =
                ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂ν) :=
      ⟨hν.1, hν.2.1, hν.2.2.1⟩
    exact hνActual

end Wiener.Necessity
