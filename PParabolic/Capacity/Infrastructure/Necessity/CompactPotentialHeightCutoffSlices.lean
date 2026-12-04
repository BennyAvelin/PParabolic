/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialHeightForwardZeroTrace
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Actual time-truncated height-difference forward averages possess the
literal zero-boundary value and gradient on every future slice. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_cutoff_zeroTrace_slices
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
      ∀ τ t : ℝ, 0 < τ → d.bottom < t → ∀ θ : ℝ,
        ∃ u : PParabolic.FunctionSpaces.W10pFunction (PParabolic.euclideanBall d.radius) p.q,
          (fun x => θ * (τ⁻¹ * ∫ s in Ioi t, q (x,s) * Real.exp ((t-s)/τ))) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)] u.toFun ∧
          (fun x => θ • (lambda • (∫ s in Ioi t,
            (τ⁻¹ * Real.exp ((t-s)/τ)) • HOne (x,s)) -
            ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HLambda (x,s))) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
  dsimp only
  obtain ⟨H1,H2,h1,h2,hE1,hE2,w,hw,hW⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_zeroTrace hn p hp d lambda hlambda
  refine ⟨H1,H2,h1,h2,hE1,hE2,?_⟩
  intro τ t hτ ht θ
  obtain ⟨W,_heq,hv,hg⟩ := hW τ t hτ ht
  obtain ⟨u,hu,hdu⟩ := (θ • W).property
  refine ⟨u, ?_, ?_⟩
  · have hs := Lp.coeFn_smul θ W.val.fst
    filter_upwards [hs,hv,hu] with x hsx hvx hux
    change (θ • W.val.fst : Lp ℝ p.q (volume.restrict (PParabolic.euclideanBall d.radius))) x = _ at hux
    rw [hsx,Pi.smul_apply,hvx,smul_eq_mul] at hux
    exact hux
  · have hs := Lp.coeFn_smul θ W.val.snd
    filter_upwards [hs,hg,hdu] with x hsx hgx hux
    change (θ • W.val.snd : Lp (PParabolic.HilbertVec n) p.q (volume.restrict (PParabolic.euclideanBall d.radius))) x = _ at hux
    rw [hsx,Pi.smul_apply,hgx] at hux
    exact hux
end Wiener.Necessity
end
