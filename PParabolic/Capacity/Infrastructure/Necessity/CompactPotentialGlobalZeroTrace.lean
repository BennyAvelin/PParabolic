/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Capacity.Sufficiency.Penalization.EnergyBoundZeroTrace
import PParabolic.Regularity.Analysis.SmoothApproximation.FiniteSelectionProducer
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual compact potential and one of its coherent source gradients
admit one zero-trace profile on the entire future continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_global_zeroTrace_profile
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
            fun x => P (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
            fun x => H (x,t)) := by
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let Ω := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,hCbound⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius) (PParabolic.Analysis.isBounded_euclideanBall (n := n) d.radius)
  obtain ⟨H,hRaw,hEnergy,hprofiles⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p (Or.inr hp) d
  have hHm : AEStronglyMeasurable H (volume.restrict Ω) := hRaw.1.2.1
  have hH : MemLp H p.q (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff hHm p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  let K : ℝ≥0∞ := ENNReal.ofReal C * eLpNorm H p.q (volume.restrict Ω)
  have hK : K < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.eLpNorm_lt_top
  have huniform : ∀ T : ℝ, d.bottom < T →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
        eLpNorm w p.q (volume.restrict (Ioo d.bottom T)) ≤ K ∧
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] fun x => P (x,t) := by
    intro T hT
    obtain ⟨w,hw,hval,hgrad,_henergy⟩ := hprofiles T hT
    let ν := volume.restrict (Ioo d.bottom T)
    let Gclass : ℝ → Lp (PParabolic.HilbertVec n) p.q (volume.restrict B) := fun t => (w t).val.snd
    have hsub : B ×ˢ Ioo d.bottom T ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
    have hμ : (volume.restrict B).prod ν = volume.restrict (B ×ˢ Ioo d.bottom T) := by
      dsimp only [ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hmeas : AEStronglyMeasurable H ((volume.restrict B).prod ν) := by
      rw [hμ]
      exact hHm.mono_measure (Measure.restrict_mono_set volume hsub)
    have heq : eLpNorm H p.q ((volume.restrict B).prod ν) = eLpNorm Gclass p.q ν :=
      PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne hmeas Gclass hgrad
    have hbound : eLpNorm w p.q ν ≤ ENNReal.ofReal C * eLpNorm Gclass p.q ν := by
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw.aestronglyMeasurable
        (Eventually.of_forall fun t => hCbound (w t)) p.q
    refine ⟨w,hw, ?_,hval⟩
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm Gclass p.q ν := hbound
      _ = ENNReal.ofReal C * eLpNorm H p.q ((volume.restrict B).prod ν) := by rw [heq]
      _ ≤ K := by
        have hm := eLpNorm_mono_measure (p := p.q) H (Measure.restrict_mono_set volume hsub)
        rw [hμ]
        exact mul_le_mul_right hm (ENNReal.ofReal C)
  obtain ⟨w,hw,hval⟩ := PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
    p B (PParabolic.Analysis.isOpen_euclideanBall d.radius) d.bottom P K hK huniform
  refine ⟨H,hRaw,hEnergy,w,hw,hval,?_⟩
  let I : ℕ → Set ℝ := fun j => Ioo d.bottom (d.bottom + (j : ℝ) + 1)
  have hcover : (⋃ j, I j) = Ioi d.bottom := by
    ext t
    constructor
    · intro ht
      obtain ⟨j,hj⟩ := mem_iUnion.mp ht
      exact hj.1
    · intro ht
      obtain ⟨j,hj⟩ := exists_nat_gt (t-d.bottom)
      apply mem_iUnion.mpr
      refine ⟨j,ht,?_⟩
      linarith
  rw [← hcover,ae_restrict_iUnion_iff]
  intro j
  have hj : d.bottom < d.bottom + (j : ℝ) + 1 := by
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hsub : B ×ˢ I j ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (B ×ˢ I j) P H := by
    refine ⟨hRaw.1.1.mono_measure (Measure.restrict_mono_set volume hsub),
      hRaw.1.2.1.mono_measure (Measure.restrict_mono_set volume hsub), ?_⟩
    intro D hD hDc a c hac hsubset
    exact hRaw.1.2.2 D hD hDc a c hac (hsubset.trans hsub)
  have hIsub : I j ⊆ Ioi d.bottom := fun _ ht => ht.1
  have hwj := hw.mono_measure (Measure.restrict_mono_set volume hIsub)
  have hvalj := hval.filter_mono (ae_mono (Measure.restrict_mono_set volume hIsub))
  exact (PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) P H hrawQ w hwj hvalj).2
end Wiener.Necessity
end
