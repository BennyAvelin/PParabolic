/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.L2Sections
public import PParabolic.Comparison.DifferenceEnergy.SourcePrimitive
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Original product L2 yields an actual whole-line spatial L2 profile, with
literal zero-extended sections and no spatial measure assumption. -/
private theorem exists_source_global_L2_profile {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : MemLp w 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∃ F : ℝ → Lp ℝ 2 (volume.restrict D), MemLp F 2 volume ∧
      ∀ᵐ t ∂volume, (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w (x,t) := by
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := ℝ) (2 : ℝ≥0∞) (by norm_num)
  have hwt := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hw
  let W := hwt.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ 2 (volume.restrict D) := e W
  have hz : MemLp z 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Lp.memLp (e W)
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => w (x,t.val) := by
    have hsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hwt.coeFn_toLp
    filter_upwards [he W,hsec] with t ht hst
    exact ht.trans hst
  obtain ⟨F,hF,hFt,hFo⟩ := PParabolic.Existence.Internal.exists_zero_extended_time_profile b T 2 z hz
  refine ⟨F,hF,?_⟩
  have hsr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => w (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hs] with t ht
    rw [hFt]
    exact ht
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsr] with t ht
  by_cases htime : t ∈ Ioo b T
  · filter_upwards [ht htime] with x hx
    change F t x = (univ ×ˢ Ioo b T).indicator w (x,t)
    rw [indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo b T from ⟨mem_univ _,htime⟩)]
    exact hx
  · rw [hFo t htime]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx
    change (0 : Lp ℝ 2 (volume.restrict D)) x = (univ ×ˢ Ioo b T).indicator w (x,t)
    rw [hx,Pi.zero_apply,indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hm => htime hm.2)]

/-- Actual raw source averages converge strongly in the full product L2 space;
the convergence is derived from source membership, not supplied. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_source_raw_average_L2 {n : ℕ} {ι : Type*} {l : Filter ι}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (hw : MemLp w 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    {s : ι → ℝ} (hpos : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    let f := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
    Tendsto (fun i => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s i) (fun r => f (y.1,r)) y.2-f y)
      2 ((volume.restrict D).prod volume)) l (𝓝 0) := by
  obtain ⟨F,hF,hs⟩ := Wiener.exists_source_global_L2_profile D b T w hw
  exact PParabolic.Comparison.Internal.tendsto_raw_average_L2_of_sections (volume.restrict D)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw) hF hs hpos hst
end Wiener
