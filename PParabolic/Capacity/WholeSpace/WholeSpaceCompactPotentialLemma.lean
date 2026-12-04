/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceCompactStabilization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- The source compact-potential stabilization lemma, with the original
obstacles and compact-set potential identified on each horizon. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ τ₁ τ₂ T : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbτ₁ : b < τ₁) (hτ₁t₁ : τ₁ < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ht₂τ₂ : t₂ < τ₂) (hτ₂T : τ₂ < T)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSbox : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψc : ∀ j, Continuous (ψ j))
    (hψs : ∀ j, tsupport (ψ j) ⊆ S)
    (hψb : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψ j z = a)
    (hψdec : ∀ j z, ψ (j+1) z ≤ ψ j z)
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) :
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 3
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
    let P := fun j z => PParabolic.balayage p.val L b (ψ j) z
    let ψK := K.indicator (fun _ => a)
    (∀ j L', L ≤ L' →
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b T,
        P j z = PParabolic.balayage p.val L' b (ψ j) z) ∧
      (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b T,
        PParabolic.balayage p.val L' b (ψ j) z = 0)) ∧
    (∀ L', L ≤ L' →
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ψK z =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψK z) ∧
      (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψK z = 0) ∧
      (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b T,
        Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
          (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψK z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b T),
        Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p.val L' b ψK z)))) ∧
    (∀ z ∈ Ω, Antitone (fun j => P j z)) ∧
    (∀ z ∈ Ω, Tendsto (fun j => P j z) atTop
      (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ψK z))) ∧
    (∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => P j z) atTop
      (𝓝 (PParabolic.balayage p.val L b ψK z))) ∧
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
      (∀ j z, z ∈ Ω → P j z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
      PParabolic.IsWeakSupersolutionWith p.val Ω
        (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
          (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
          (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ K} ∧
      ∀ L', L ≤ L' →
        let Ω' := PParabolic.Analysis.Comparison.continuationCylinder L' b
        ∃ (H' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ' : Measure Ω'),
          PParabolic.IsWeakSupersolutionWith p.val Ω'
            (fun z => (PParabolic.balayage p.val L' b ψK z).toReal) H' ∧
          IsLocallyFiniteMeasure μ' ∧ Measure.Regular μ' ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω',
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
              (fun z => (PParabolic.balayage p.val L' b ψK z).toReal) H' φ.val)
              (volume.restrict Ω') ∧
            Integrable (fun z : Ω' => φ.val z.val) μ' ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
              (fun z => (PParabolic.balayage p.val L' b ψK z).toReal) H' φ.val z
              ∂volume.restrict Ω') = ∫ z : Ω', φ.val z.val ∂μ') ∧
          μ'.support ⊆ {z : Ω' | z.val ∈ K} ∧
          ∀ F : Set (PParabolic.Space n × ℝ), F ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
            μ (Subtype.val ⁻¹' F) = μ' (Subtype.val ⁻¹' F) := by
  exact PParabolic.Capacity.Internal.Necessity.whole_space_compact_stabilization_source hn p R a b t₁ t₂ τ₁ τ₂ T hR ha
    hbτ₁ hτ₁t₁ ht₁t₂ ht₂τ₂ hτ₂T K hK hKbox S hS hSbox ψ hψc hψs hψb hψK hψdec hnear
end Wiener.Necessity
