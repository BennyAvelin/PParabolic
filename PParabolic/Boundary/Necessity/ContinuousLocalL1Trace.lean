/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.LocalForcedWindowTrace
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
namespace Wiener.Evolution
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology

/-- A continuous source has its own L² and L¹ time trace on a bounded window. -/
theorem _root_.PParabolic.Boundary.Internal.Evolution.continuous_source_local_l1_trace
    {n : ℕ} {D : Set (PParabolic.Space n)} {a c : ℝ}
    (hD : MeasurableSet D) (hcD : IsCompact (closure D)) (_hac : a < c)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : ContinuousOn U (closure D ×ˢ Icc a c)) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath D a c,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) ∧
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, Tendsto (fun v : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
        eLpNorm (fun x => P v x-P s x) 1 (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝 s) (𝓝 0)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  obtain ⟨M,hM,hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hcD hU
  have hslice (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : ContinuousOn (fun x => U (x,t.val)) D := by
    exact hU.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨subset_closure hx,t.property⟩)
  have hm (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : MemLp (fun x => U (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply MemLp.of_bound ((hslice t).aestronglyMeasurable hD) M
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hbound (x,t.val) ⟨subset_closure hx,t.property⟩
  let Pfun : PParabolic.FunctionSpaces.Evolution.ClosedTime a c → PParabolic.FunctionSpaces.ValueLp D := fun t => (hm t).toLp (fun x => U (x,t.val))
  have hPc : Continuous Pfun := by
    apply continuous_iff_seqContinuous.mpr
    intro s t hs
    have hlim : Tendsto (fun k => eLpNorm
        (fun x => U (x,(s k).val) - U (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (by norm_num) (by simp) (fun k => (hm (s k)).aestronglyMeasurable) (hm t)
        (memLp_const M)
      · intro k
        filter_upwards [ae_restrict_mem hD] with x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using
          hbound (x,(s k).val) ⟨subset_closure hx,(s k).property⟩
      · filter_upwards [ae_restrict_mem hD] with x hx
        have hc : Continuous (fun v : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => U (x,v.val)) :=
          hU.comp_continuous (continuous_const.prodMk continuous_subtype_val)
            (fun v => ⟨subset_closure hx,v.property⟩)
        exact (hc.tendsto t).comp hs
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k x => U (x,(s k).val)) (fun k => hm (s k))
      (fun x => U (x,t.val)) (hm t)).2 hlim
  let P : PParabolic.FunctionSpaces.Evolution.HPath D a c := ⟨Pfun,hPc⟩
  refine ⟨P,?_,?_⟩
  · intro t
    exact (hm t).coeFn_toLp
  · intro s
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.tendsto_L1_of_L2 (P.continuous.tendsto s)
end Wiener.Evolution
