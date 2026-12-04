/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactCapacityHeightConsistency
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity LocalEnergy.Weak
open scoped ENNReal

/-- The compact-capacity height comparison for the two balayage potentials of
heights `ell` and `1`. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.height_comparison_general_compact_capacity_use {n : ℕ} (hn : 2 ≤ n)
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
  classical
  dsimp only
  let hp' : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
  let dl : PParabolic.CapacityDatum n := { d with height := ell, height_pos := hl }
  let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
  have hlsource := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp' dl
  have h₁source := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp' d₁
  dsimp only at hlsource h₁source
  rcases hlsource with ⟨μl, hlloc, hlreg, hlrep, hlsupp, _, _, _, hlid, _, _, hlcap, _⟩
  rcases h₁source with ⟨μ₁, h₁loc, h₁reg, h₁rep, h₁supp, _, _, _, h₁id, _, _, h₁cap, _⟩
  let : Measure.Regular μl := hlreg
  let : Measure.Regular μ₁ := h₁reg
  have hml : μl (Subtype.val ⁻¹' d.compactSet) = μl Set.univ := by
    apply measure_congr
    filter_upwards [μl.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true (hlsupp hz) (Set.mem_univ z))
  have hm₁ : μ₁ (Subtype.val ⁻¹' d.compactSet) = μ₁ Set.univ := by
    apply measure_congr
    filter_upwards [μ₁.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true (h₁supp hz) (Set.mem_univ z))
  exact ⟨μl, μ₁, hlid, h₁id, hlloc, hlreg, h₁loc, h₁reg,
    hlrep, h₁rep, hlsupp, h₁supp, hlcap.trans hml, h₁cap.trans hm₁⟩

end Wiener.Necessity
