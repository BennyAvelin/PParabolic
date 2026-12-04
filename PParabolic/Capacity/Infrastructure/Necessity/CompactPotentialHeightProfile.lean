/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialGlobalZeroTrace
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual height difference and its actual coherent-gradient difference
share one globally Lp zero-trace profile. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_global_zeroTrace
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
    ∃ HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne HOne ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda HLambda ∧
      Integrable (fun z => ‖HOne z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      Integrable (fun z => ‖HLambda z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)] fun x => q (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
            fun x => lambda • HOne (x,t) - HLambda (x,t)) := by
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
  obtain ⟨H1,hR1,hE1,w1,hw1,hv1,hg1⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_zeroTrace_profile hn p hp dOne
  obtain ⟨H2,hR2,hE2,w2,hw2,hv2,hg2⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_global_zeroTrace_profile hn p hp dLambda
  let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius) :=
    fun t => lambda • w1 t - w2 t
  have hw : MemLp w p.q (volume.restrict (Ioi d.bottom)) := (hw1.const_smul lambda).sub hw2
  refine ⟨H1,H2,hR1,hR2,hE1,hE2,w,hw,?_,?_⟩
  · filter_upwards [hv1,hv2] with t hv1t hv2t
    filter_upwards [Lp.coeFn_smul lambda (w1 t).val.fst,
      Lp.coeFn_sub (lambda • (w1 t).val.fst) (w2 t).val.fst,hv1t,hv2t] with x hsm hsub h1 h2
    change ((lambda • (w1 t).val.fst - (w2 t).val.fst) : Lp ℝ p.q
      (volume.restrict (PParabolic.euclideanBall d.radius))) x = _
    rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,h1,h2,smul_eq_mul]
  · filter_upwards [hg1,hg2] with t hg1t hg2t
    filter_upwards [Lp.coeFn_smul lambda (w1 t).val.snd,
      Lp.coeFn_sub (lambda • (w1 t).val.snd) (w2 t).val.snd,hg1t,hg2t] with x hsm hsub h1 h2
    change ((lambda • (w1 t).val.snd - (w2 t).val.snd) : Lp (PParabolic.HilbertVec n) p.q
      (volume.restrict (PParabolic.euclideanBall d.radius))) x = _
    rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,h1,h2]
end Wiener.Necessity
end
