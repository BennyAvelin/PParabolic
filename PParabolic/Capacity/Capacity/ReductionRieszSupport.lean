/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity


public section
noncomputable section

open Set MeasureTheory Wiener

namespace Wiener.Capacity

theorem _root_.PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
      ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y := by
  obtain ⟨_, _, _, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu
  have hGpair := (huniq G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have hHpair := (huniq H hH.1 hH.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  exact hGpair.2.2.symm.trans hHpair.2.2

theorem _root_.PParabolic.Capacity.Internal.Capacity.tsupport_obstacle_eq_compactSet {n : ℕ} (d : PParabolic.CapacityDatum n) :
    tsupport (PParabolic.Capacity.obstacle d) = d.compactSet := by
  have hsupp : Function.support (PParabolic.Capacity.obstacle d) ⊆ d.compactSet := by
    intro z hz
    by_contra hzK
    apply hz
    simp [PParabolic.Capacity.obstacle, hzK]
  apply Subset.antisymm
  · change closure (Function.support (PParabolic.Capacity.obstacle d)) ⊆ d.compactSet
    exact closure_minimal hsupp d.isCompact.isClosed
  · intro z hz
    apply subset_tsupport
    change PParabolic.Capacity.obstacle d z ≠ 0
    simp [PParabolic.Capacity.obstacle, hz, d.height_pos.ne']

theorem _root_.PParabolic.Capacity.Internal.Capacity.existsUnique_reduction_rieszMeasure_supported {n : ℕ} (p : PParabolic.Exponent)
    (hn : 2 ≤ n) (R b : ℝ) (ψ u : PParabolic.Space n × ℝ → ℝ)
    (_hredpot : ∀ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.balayage p R b ψ z.val = (u z.val : EReal))
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) u)
    (hoff : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
        tsupport φ.val ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b \ tsupport ψ →
          (∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0) :
    ∃! μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ)
            (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
              ∫ y : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val y.val ∂μ) ∧
      μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ tsupport ψ} := by
  let U := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨Goff, hGoff, hoff⟩ := hoff
  obtain ⟨μ, hμ, hμunique⟩ := PParabolic.existsUnique_rieszMeasure p U hU u hu
  obtain ⟨G, hG, hrepresentationData⟩ := hμ.2.2
  have hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂μ := fun φ => (hrepresentationData φ).2
  have hoffG : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      tsupport φ.val ⊆ U \ tsupport ψ →
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
    intro φ hφ
    calc
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
          ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Goff φ y :=
        PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p U hU u hu.1 G Goff hG hGoff φ
      _ = 0 := hoff φ hφ
  have hsupport := @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation n p hn U hU u G μ
    hμ.1 hμ.2.1 hrepresentation (tsupport ψ) (isClosed_tsupport ψ) hoffG
  refine ⟨μ, ⟨hμ.1, hμ.2.1, ⟨G, hG, hrepresentationData⟩, hsupport⟩, ?_⟩
  intro ν hν
  apply hμunique ν
  exact ⟨hν.1, hν.2.1, hν.2.2.1⟩

end Wiener.Capacity
