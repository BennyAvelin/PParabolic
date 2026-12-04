/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.LpSections
public import PParabolic.Comparison.DifferenceEnergy.VectorAverage
public import PParabolic.Comparison.DifferenceEnergy.MovingGraph
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener
/-- Original product Lp yields an actual whole-line spatial Lp profile, with
literal zero-extended sections and no spatial measure assumption. -/
theorem _root_.PParabolic.Comparison.Internal.exists_source_global_Lp_profile {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → E) (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∃ F : ℝ → Lp E p.q (volume.restrict D), MemLp F p.q volume ∧
      ∀ᵐ t ∂volume, (F t : PParabolic.Space n → E) =ᵐ[volume.restrict D]
        fun x => (univ ×ˢ Ioo b T).indicator w (x,t) := by
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := E) p.q p.q_lt_top.ne
  have hwt := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hw
  let W := hwt.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E p.q (volume.restrict D) := e W
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Lp.memLp (e W)
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → E) =ᵐ[volume.restrict D] fun x => w (x,t.val) := by
    have hsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hwt.coeFn_toLp
    filter_upwards [he W,hsec] with t ht hst
    exact ht.trans hst
  obtain ⟨F,hF,hFt,hFo⟩ := PParabolic.Existence.Internal.exists_zero_extended_time_profile b T p.q z hz
  refine ⟨F,hF,?_⟩
  have hsr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (F t : PParabolic.Space n → E) =ᵐ[volume.restrict D] fun x => w (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hs] with t ht
    rw [hFt]
    exact ht
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsr] with t ht
  by_cases htime : t ∈ Ioo b T
  · filter_upwards [ht htime] with x hx
    rw [indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo b T from ⟨mem_univ _,htime⟩)]
    exact hx
  · rw [hFo t htime]
    filter_upwards [Lp.coeFn_zero E p.q (volume.restrict D)] with x hx
    change (0 : Lp E p.q (volume.restrict D)) x = (univ ×ˢ Ioo b T).indicator w (x,t)
    rw [hx,Pi.zero_apply,indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hm => htime hm.2)]

/-- Literal scalar source averages converge strongly from original product membership. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_source_scalar_average {n : ℕ} {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {s : ι → ℝ} (hpos : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    let f := (univ ×ˢ Ioo b T).indicator w
    Tendsto (fun i => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)
      p.q ((volume.restrict D).prod volume)) l (𝓝 0) := by
  obtain ⟨F,hF,hs⟩ := PParabolic.Comparison.Internal.exists_source_global_Lp_profile p D b T w hw
  have hf := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q w hw
  exact PParabolic.Comparison.Internal.tendsto_raw_average_of_sections (volume.restrict D) p hf hF hs hpos hst
    (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p hf (hpos i))

/-- Literal physical-gradient averages converge strongly from original product membership. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_source_vector_average {n : ℕ} {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {s : ι → ℝ} (hpos : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    let f := (univ ×ˢ Ioo b T).indicator g
    Tendsto (fun i => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)
      p.q ((volume.restrict D).prod volume)) l (𝓝 0) := by
  obtain ⟨F,hF,hs⟩ := PParabolic.Comparison.Internal.exists_source_global_Lp_profile p D b T g hg
  have hf := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q g hg
  exact PParabolic.Comparison.Internal.tendsto_raw_average_of_sections (volume.restrict D) p hf hF hs hpos hst
    (fun i => PParabolic.Comparison.Internal.memLp_vector_average _ p hf (hpos i))
end Wiener
