/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
private theorem cutoffC1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f χ : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hχ : ContDiff ℝ 1 χ) (hs : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hnx : x ∉ tsupport χ := fun h => hx (hs h)
    have heq : (fun y => χ y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq heq
/-- A C¹ function near a compact set has a global C¹ extension agreeing there locally. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_extend_C1_near_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hχ,_hc,hs,_h01,hnear⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  refine ⟨fun x => χ x * f x, Wiener.Resolutivity.Obstacle.cutoffC1 hU hf hχ1 hs, ?_⟩
  intro x hx
  filter_upwards [hnear.filter_mono (nhds_le_nhdsSet hx)] with y hy
  rw [hy,one_mul]
end Wiener.Resolutivity.Obstacle
end
