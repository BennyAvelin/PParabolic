/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

/-- Every spatial section of the actual canonical compact potential is
measurable in future time, including spatial points in a null exceptional set. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) :
    AEStronglyMeasurable (fun t =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)
      (volume.restrict (Ioi d.bottom)) := by
  let E : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  have hE : LowerSemicontinuousOn E (PParabolic.Capacity.continuation d) := by
    exact PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc p d.radius d.bottom d.radius_pos
      (PParabolic.Capacity.obstacle d) (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).1
  let T := Ioi d.bottom
  let φ : T → PParabolic.Space n × ℝ := fun t => (x,t.val)
  have hφ : Continuous φ := continuous_const.prodMk continuous_subtype_val
  have hφmap : MapsTo φ univ (PParabolic.Capacity.continuation d) := by
    intro t _
    exact ⟨hx,t.property⟩
  have hls : LowerSemicontinuous (fun t : T => E (φ t)) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hE.comp hφ.continuousOn hφmap
  let f : T → ℝ := fun t => (E (φ t)).toReal
  have hf : Measurable f := hls.measurable.ereal_toReal
  let ext : ℝ → ℝ := Function.extend (Subtype.val : T → ℝ) f (fun _ => 0)
  have hext : Measurable ext :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend hf measurable_const
  apply hext.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Subtype.coe_injective.extend_apply f (fun _ => 0) ⟨t,ht⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

/-- Every time section of the literal height difference is measurable and
bounded by the smaller obstacle height. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_time_sections
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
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
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    ∀ x ∈ PParabolic.euclideanBall d.radius,
      AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) ∧
      ∀ t ∈ Ioi d.bottom, |q (x,t)| ≤ lambda := by
  dsimp only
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
  intro x hx
  have h1 := PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p dOne x hx
  have hL := PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p dLambda x hx
  refine ⟨h1.const_mul lambda |>.sub hL, ?_⟩
  intro t ht
  have hb1 := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dOne).2.1 (x,t) ⟨hx,ht⟩
  have hbL := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dLambda).2.1 (x,t) ⟨hx,ht⟩
  change 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) (x,t)).toReal ∧
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) (x,t)).toReal ≤ 1 at hb1
  change 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) (x,t)).toReal ∧
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) (x,t)).toReal ≤ lambda at hbL
  apply abs_le.mpr
  have hnonneg := mul_nonneg hlambda.1.le hb1.1
  have hupper := mul_le_mul_of_nonneg_left hb1.2 hlambda.1.le
  constructor <;> nlinarith
end Wiener.Necessity
end

public section
open MeasureTheory Set Filter
namespace Wiener

/-- A finite set of exceptional times remains null on any restricted time interval. -/
private theorem ae_avoid_finite_time_exceptions (b : ℝ) {N : ℕ} (s : Fin N → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi b), ∀ j, t ≠ s j := by
  apply ae_all_iff.mpr
  intro j
  rw [ae_iff]
  simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
    (measure_singleton (s j) : (volume.restrict (Ioi b)) {s j} = 0)
end Wiener
end
