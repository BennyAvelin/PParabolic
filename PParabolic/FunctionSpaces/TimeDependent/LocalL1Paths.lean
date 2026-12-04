/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Order.Filter.Defs
import PParabolic.Boundary.Necessity.ContinuousLocalL1Trace

/-! Continuity in time of local L¹ representatives on bounded spatial cylinders. -/

public section
noncomputable section
section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem exists_continuous_l1Path_of_lt {n : ℕ} {b T a c r : ℝ}
    (hba : b < a) (hac : a < c) (hcT : c < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (Set.univ ×ˢ Ioo b T)) :
    ∃ Qr : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (n := n) r))),
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (Qr t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) r)]
          fun x => V (x,t.val) := by
  let D := PParabolic.euclideanBall (n := n) r
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  have hD : MeasurableSet D := (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet
  have hcD : IsCompact (closure D) :=
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  have hcont : ContinuousOn V (closure D ×ˢ Icc a c) := by
    apply hV.mono
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨mem_univ _, ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩⟩
  obtain ⟨P,hP,hPcont⟩ :=
    PParabolic.Boundary.Internal.Evolution.continuous_source_local_l1_trace
      hD hcD hac V hcont
  have hmem1 (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      MemLp (P t : PParabolic.Space n → ℝ) 1 μ := by
    exact (Lp.memLp (P t)).mono_exponent (by norm_num)
  let q : PParabolic.FunctionSpaces.Evolution.ClosedTime a c → Lp ℝ 1 μ :=
    fun t => (hmem1 t).toLp (P t)
  have hq : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto q (𝓝 t) (𝓝 (q t))
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact hPcont t
  refine ⟨⟨q,hq⟩, ?_⟩
  intro t
  change (MemLp.toLp (P t) (hmem1 t) : PParabolic.Space n → ℝ) =ᵐ[μ]
    fun x => V (x,t.val)
  exact (hmem1 t).coeFn_toLp |>.trans (hP t)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- (manuscript, `lem:growth`):
On each compact interior time window and bounded ball, one continuous L¹ path
has the prescribed value at every time. -/
theorem exists_continuous_l1Path_of_continuousOn_ball_time {n : ℕ} {b T a c r : ℝ}
    (hba : b < a) (hac : a ≤ c) (hcT : c < T) (_hr : 0 < r)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (Set.univ ×ˢ Ioo b T)) :
    ∃ Qr : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure
          (PParabolic.euclideanBall (n := n) r))),
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (Qr t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) r)]
          fun x => V (x,t.val) := by
  rcases lt_or_eq_of_le hac with hac' | hac'
  · exact exists_continuous_l1Path_of_lt hba hac' hcT V hV
  · subst c
    let D := PParabolic.euclideanBall (n := n) r
    let μ := PParabolic.FunctionSpaces.spatialMeasure D
    have hD : MeasurableSet D := (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet
    have hcD : IsCompact (closure D) :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure
    let : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
    let hcont : ContinuousOn V (closure D ×ˢ Icc a a) := by
      apply hV.mono
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨mem_univ _, ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩⟩
    obtain ⟨M,hM,hbound⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hcD hcont
    have hslice : ContinuousOn (fun x => V (x,a)) D := by
      exact hcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨subset_closure hx, ⟨le_rfl,le_rfl⟩⟩)
    have hmem : MemLp (fun x => V (x,a)) 1 μ := by
      apply MemLp.of_bound (hslice.aestronglyMeasurable hD) M
      filter_upwards [ae_restrict_mem hD] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using
        hbound (x,a) ⟨subset_closure hx, ⟨le_rfl,le_rfl⟩⟩
    let q : Lp ℝ 1 μ := hmem.toLp (fun x => V (x,a))
    refine ⟨⟨fun _ => q, continuous_const⟩, ?_⟩
    intro t
    have ht : t.val = a := le_antisymm t.property.2 t.property.1
    change (q : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => V (x,t.val)
    rw [ht]
    exact hmem.coeFn_toLp

end PParabolic.FunctionSpaces.Internal.Evolution
end
end
