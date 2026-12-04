/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonGeneralCapacityUse
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity LocalEnergy.Weak
open scoped ENNReal

theorem _root_.PParabolic.Capacity.Internal.Necessity.height_general_eleven_application {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (ell : ℝ) (hl : 0 < ell) (_hlone : ell ≤ 1) :
    let hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
    let dl : PParabolic.CapacityDatum n := { d with height := ell, height_pos := hl }
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω := PParabolic.Capacity.continuation d
    let Pl : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dl) z).toReal
    let P₁ : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
    ∃ μl μ₁ : Measure Ω,
      μl = Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp' dl) ∧
      μ₁ = Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp' d₁) ∧
      IsLocallyFiniteMeasure μl ∧ Measure.Regular μl ∧
      IsLocallyFiniteMeasure μ₁ ∧ Measure.Regular μ₁ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω Pl G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Pl G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Pl G φ.val z) = ∫ z : Ω, φ.val z.val ∂μl) ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P₁ G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₁ G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₁ G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ₁) ∧
      μl.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      μ₁.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' dl = μl Set.univ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp' d₁ = μ₁ Set.univ := by
  exact PParabolic.Capacity.Internal.Necessity.height_comparison_general_compact_capacity_use hn p hp d ell hl _hlone

end Wiener.Necessity
