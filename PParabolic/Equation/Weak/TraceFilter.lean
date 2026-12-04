/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


/-! Right initial-time limits ignoring a fixed null set of raw time slices.
The filter is nontrivial because every small positive time interval has
positive Lebesgue measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Wiener.LocalEnergy.Weak

def _root_.PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter (a b : ℝ) : Filter ℝ :=
  𝓝[Ioo a b] a ⊓ ae volume

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot {a b : ℝ} (hab : a < b) :
    NeBot (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter, Filter.inf_neBot_iff]
  intro s hs t ht
  obtain ⟨u, hu, hus⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.mp hu
  let δ := min ε (b - a)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hab)
  have hIs : Ioo a (a + δ) ⊆ s := by
    intro x hx
    apply hus
    refine ⟨hεu ?_, hx.1, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have hxd : x - a < δ := by linarith only [hx.2]
      exact hxd.trans_le (min_le_left ε (b - a))
    · exact hx.2.trans_le (by dsimp [δ]; linarith [min_le_right ε (b - a)])
  have hpos : 0 < volume (Ioo a (a + δ)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  by_contra hn
  have hsub : Ioo a (a + δ) ⊆ tᶜ := by
    intro x hx hxt
    exact hn ⟨x, hIs hx, hxt⟩
  have hz : volume (Ioo a (a + δ)) = 0 :=
    measure_mono_null hsub (mem_ae_iff.mp ht)
  exact hpos.ne' hz

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b ≤ 𝓝[Ioo a b] a := inf_le_left

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b ≤ ae volume := inf_le_right

end Wiener.LocalEnergy.Weak
