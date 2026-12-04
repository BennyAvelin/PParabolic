/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener
open scoped ENNReal

/-- Actual compact potentials at heights one and lambda on the same compact
source set have their continuation Riesz measures and coherent gradients.
The energy and mass names are the extended integrals of those source objects;
no finiteness is asserted at this setup step. -/
private theorem finite_box_compact_potential_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → EReal :=
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne)
    let PLambda : PParabolic.Space n × ℝ → EReal :=
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda)
    ∃ muOne : Measure (PParabolic.Capacity.continuation dOne),
      ∃ GOne : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      let EOne : ℝ≥0∞ := ∫⁻ z in PParabolic.Capacity.continuation dOne,
        ENNReal.ofReal (‖GOne z‖ ^ p.val)
      let MOne : ℝ≥0∞ := muOne Set.univ
      ∃ muLambda : Measure (PParabolic.Capacity.continuation dLambda),
        ∃ GLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        let ELambda : ℝ≥0∞ := ∫⁻ z in PParabolic.Capacity.continuation dLambda,
          ENNReal.ofReal (‖GLambda z‖ ^ p.val)
        let MLambda : ℝ≥0∞ := muLambda Set.univ
        EOne = (∫⁻ z in PParabolic.Capacity.continuation dOne,
          ENNReal.ofReal (‖GOne z‖ ^ p.val)) ∧
        MOne = muOne Set.univ ∧
        ELambda = (∫⁻ z in PParabolic.Capacity.continuation dLambda,
          ENNReal.ofReal (‖GLambda z‖ ^ p.val)) ∧
        MLambda = muLambda Set.univ ∧
        IsLocallyFiniteMeasure muOne ∧ Measure.Regular muOne ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Capacity.continuation dOne) (fun z => (POne z).toReal) GOne ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation dOne),
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (POne z).toReal) GOne φ)
            (volume.restrict (PParabolic.Capacity.continuation dOne)) ∧
          (∫ z in PParabolic.Capacity.continuation dOne,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (POne z).toReal) GOne φ z) =
          ∫ z : PParabolic.Capacity.continuation dOne, φ.val z.val ∂muOne) ∧
        muOne (Subtype.val ⁻¹' dOne.compactSet) < ⊤ ∧
        IsLocallyFiniteMeasure muLambda ∧ Measure.Regular muLambda ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.Capacity.continuation dLambda) (fun z => (PLambda z).toReal) GLambda ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation dLambda),
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (PLambda z).toReal) GLambda φ)
            (volume.restrict (PParabolic.Capacity.continuation dLambda)) ∧
          (∫ z in PParabolic.Capacity.continuation dLambda,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (PLambda z).toReal) GLambda φ z) =
          ∫ z : PParabolic.Capacity.continuation dLambda, φ.val z.val ∂muLambda) ∧
        muLambda (Subtype.val ⁻¹' dLambda.compactSet) < ⊤ := by
  classical
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne)
  let PLambda : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda)
  have hp' :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inr hp
  obtain ⟨muOne, hmuOne, _hmuOneuniq⟩ :=
    PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p hp' dOne
  obtain ⟨GOne, hGOne, hrepOne⟩ := hmuOne.2.2.1
  obtain ⟨muLambda, hmuLambda, _hmuLambdauniq⟩ :=
    PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p hp' dLambda
  obtain ⟨GLambda, hGLambda, hrepLambda⟩ := hmuLambda.2.2.1
  refine ⟨muOne, GOne, muLambda, GLambda, ?_⟩
  dsimp only [dOne, POne, dLambda, PLambda]
  exact ⟨rfl, rfl, rfl, rfl,
    hmuOne.1, hmuOne.2.1, hGOne, hrepOne, hmuOne.2.2.2,
    hmuLambda.1, hmuLambda.2.1, hGLambda, hrepLambda,
    hmuLambda.2.2.2⟩

end Wiener.Necessity
