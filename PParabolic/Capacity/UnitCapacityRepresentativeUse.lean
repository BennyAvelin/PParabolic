/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Capacity.BoundedCanonicalBridge
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Wiener

namespace Wiener.Necessity

/-- Assuming local Sobolev data `hlocal`, gradient `hG`, measure equation
`hsource`, and bounds `hbound`, the solution is a weak supersolution bounded by
one, its regular measure source is unique, and its canonical lower
regularization is superparabolic. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.bounded_measure_source_canonical_representative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b : ℝ) (_hR : 0 < R) (u : PParabolic.Space n × ℝ → ℝ)
    (ν : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b))
    (hνloc : IsLocallyFiniteMeasure ν) (hνreg : Measure.Regular ν)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u G)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      (∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
          ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, φ.val z.val ∂ν)
    (hbound : ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      0 ≤ u z ∧ u z ≤ 1) :
    PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      |u z| ≤ 1) ∧
    (∀ ρ : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
      IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
            (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b)) ∧
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b, φ.val z.val ∂ρ) →
      ρ = ν) ∧
    ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b,
        v z.val = PParabolic.essLiminf
          (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) u z) ∧
      PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) v := by
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hweak : PParabolic.IsWeakSupersolution p Ω u := by
    refine ⟨hlocal, G, hG, ?_⟩
    intro φ hφ
    rw [hsource φ]
    exact integral_nonneg (fun z => hφ z.val)
  have hbounded : ∀ᵐ z ∂volume.restrict Ω, |u z| ≤ 1 := by
    filter_upwards [hbound] with z hz
    exact abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
  obtain ⟨_H, _hHm, _hHE, _hHi, hgrad⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ u hlocal
  have hsource' (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z : Ω, φ.val z.val ∂ν := by
    refine ⟨?_, hsource φ⟩
    exact ((hgrad G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2).1
  obtain ⟨μ, _hμ, huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ u hweak
  have hνeq : ν = μ := huniq ν ⟨hνloc, hνreg, G, hG, hsource'⟩
  have huniqueness : ∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) =
            ∫ z : Ω, φ.val z.val ∂ρ) → ρ = ν := by
    intro ρ hρloc hρreg hρ
    exact (huniq ρ ⟨hρloc, hρreg, hρ⟩).trans hνeq.symm
  obtain ⟨v, hrep, hsuper⟩ :=
    (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).2.1 u hweak ⟨1, hbounded⟩
  exact ⟨hweak, hbounded, huniqueness, v, hrep, hsuper⟩

end Wiener.Necessity
