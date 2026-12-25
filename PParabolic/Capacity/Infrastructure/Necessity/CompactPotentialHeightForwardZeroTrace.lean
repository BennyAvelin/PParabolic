/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialHeightProfile
public import PParabolic.Capacity.Infrastructure.Necessity.ZeroTraceForwardAverage
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The literal forward average of the actual height difference has a
zero-trace class with the exact difference of averaged source gradients. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_zeroTrace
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
        ∀ τ t : ℝ, 0 < τ → d.bottom < t →
          ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
            W = ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s ∧
            (((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => τ⁻¹ * ∫ s in Ioi t, q (x,s) * Real.exp ((t-s)/τ))) ∧
            (((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => lambda • (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HOne (x,s)) -
                ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HLambda (x,s))) := by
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
  let B := PParabolic.euclideanBall (n := n) d.radius
  let Ω := PParabolic.Capacity.continuation d
  let P1 : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let P2 : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * P1 z - P2 z
  obtain ⟨H1,H2,hR1,hR2,hE1,hE2,w,hw,hval,hgrad⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_global_zeroTrace hn p hp d lambda hlambda
  refine ⟨H1,H2,hR1,hR2,hE1,hE2,w,hw,?_⟩
  intro τ t hτ ht
  let ν := volume.restrict (Ioi t)
  let μ := volume.restrict B
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => lambda • H1 z - H2 z
  have hsub : Ioi t ⊆ Ioi d.bottom := fun _ hs => ht.trans hs
  have hw' := hw.mono_measure (Measure.restrict_mono_set volume hsub)
  have hs : ∀ᵐ s ∂ν,
      (((w s).val.fst : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => q (x,s)) ∧
      (((w s).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => G (x,s)) := by
    filter_upwards [hval.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)),
      hgrad.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with s hv hg
    exact ⟨hv,hg⟩
  have hb1 : ∀ z ∈ Ω, |P1 z| ≤ 1 := by
    intro z hz
    have h := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dOne).2.1 z hz
    rw [abs_of_nonneg h.1]
    exact h.2
  have hb2 : ∀ z ∈ Ω, |P2 z| ≤ lambda := by
    intro z hz
    have h := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dLambda).2.1 z hz
    rw [abs_of_nonneg h.1]
    exact h.2
  have hu1 := PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable B (PParabolic.Analysis.isOpen_euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom 1 P1 hR1.1.1 hb1 hτ ht.le
  have hu2 := PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable B (PParabolic.Analysis.isOpen_euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom lambda P2 hR2.1.1 hb2 hτ ht.le
  have hg1 := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p B (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom H1 hR1.1.2.1 hE1 hτ ht.le
  have hg2 := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p B (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom H2 hR2.1.2.1 hE2 hτ ht.le
  have hu : Integrable (fun z => k z.2 * q z) (μ.prod ν) := by
    apply ((hu1.const_mul lambda).sub hu2).congr
    filter_upwards with z
    dsimp only [q,k,Pi.sub_apply]
    ring
  have hg : Integrable (fun z => k z.2 • G z) (μ.prod ν) := by
    apply ((hg1.smul lambda).sub hg2).congr
    filter_upwards with z
    dsimp only [G,k,Pi.sub_apply,Pi.smul_apply]
    rw [smul_sub, smul_comm]
  obtain ⟨W,hW,hv,hgW,_⟩ := PParabolic.Capacity.Internal.Necessity.zeroTrace_forward_exponential_of_global_profile p
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    τ t hτ w hw' q G hu hg hs
  have hlin := PParabolic.Capacity.Internal.Necessity.integral_weighted_gradient_difference_ae μ ν
    (fun z => k z.2 • H1 z) (fun z => k z.2 • H2 z) lambda hg1 hg2
  refine ⟨W,hW,hv,?_⟩
  filter_upwards [hgW,hlin] with x hx hlinx
  have heq : (∫ s, k s • G (x,s) ∂ν) =
      ∫ s, lambda • (k s • H1 (x,s)) - k s • H2 (x,s) ∂ν := by
    apply integral_congr_ae
    filter_upwards with s
    dsimp only [G]
    rw [smul_sub, smul_comm]
  exact hx.trans (heq.trans hlinx)
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- An Lp field on a future cylinder has an Lp forward exponential average
on every later finite slab. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab
    {n : ℕ} (p : PParabolic.Exponent) (B : Set (PParabolic.Space n)) (hB : MeasurableSet B)
    (b a c τ : ℝ) (hba : b < a) (hτ : 0 < τ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : MemLp H p.q (volume.restrict (B ×ˢ Ioi b))) :
    MemLp (fun z => ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H (z.1,s))
      p.q (volume.restrict (B ×ˢ Ioo a c)) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict B
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi b
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := S.indicator H
  have hmeasure : (μ.prod volume).restrict S = volume.restrict (B ×ˢ Ioi b) := by
    dsimp only [μ,S]
    rw [← Measure.prod_restrict (μ := volume.restrict B) (ν := volume)
      (s := univ) (t := Ioi b)]
    simp only [Measure.restrict_univ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hF : MemLp F p.q (μ.prod volume) := by
    change MemLp (S.indicator H) p.q (μ.prod volume)
    have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, hmeasure]
    exact hH
  have havg := PParabolic.Capacity.Internal.memLp_forward_exponential_future μ p hF hτ
  have hν : volume.restrict (B ×ˢ Ioo a c) ≤ μ.prod volume := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  apply (memLp_congr_ae ?_).mp (havg.mono_measure hν)
  filter_upwards [ae_restrict_mem (hB.prod measurableSet_Ioo)] with z hz
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hsS : (z.1,s) ∈ S := ⟨mem_univ _,hba.trans (hz.2.1.trans hs)⟩
  simp only [F,indicator_of_mem hsS]
end Wiener.Necessity
end
