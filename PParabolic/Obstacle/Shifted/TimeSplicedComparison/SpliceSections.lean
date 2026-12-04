/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c21_paste_pointwise {V : Type*} [AddCommGroup V]
    (r t T : ℝ) (a b z : V) (hd : r ∈ Set.Ioo (0 : ℝ) T)
    (he : r ∈ Set.Ioo (0 : ℝ) t ↔ r ∈ Set.Ioc (0 : ℝ) t)
    (hz : z = if r ∈ Set.Ioc (0 : ℝ) t then b-a else 0) :
    a+z = (if r ∈ Set.Ioo (0 : ℝ) t then b else 0) +
      (if r ∈ Set.Ioo t T then a else 0) := by
  by_cases hb : r < t
  · have hc : r ∈ Set.Ioc (0 : ℝ) t := ⟨hd.1,hb.le⟩
    have hleft : r ∈ Set.Ioo (0 : ℝ) t := ⟨hd.1,hb⟩
    have hright : r ∉ Set.Ioo t T := fun h => (not_lt_of_ge hb.le) h.1
    rw [hz, if_pos hc, if_pos hleft, if_neg hright, add_zero, add_comm a, sub_add_cancel]
  · have hne : r ≠ t := by
      intro h
      have hc : r ∈ Set.Ioc (0 : ℝ) t := ⟨hd.1,h.le⟩
      exact (not_lt_of_ge h.ge) (he.mpr hc).2
    have ha : t < r := lt_of_le_of_ne (le_of_not_gt hb) hne.symm
    have hc : r ∉ Set.Ioc (0 : ℝ) t := fun h => (not_le_of_gt ha) h.2
    have hleft : r ∉ Set.Ioo (0 : ℝ) t := fun h => hb h.2
    have hright : r ∈ Set.Ioo t T := ⟨ha,hd.2⟩
    rw [hz, if_neg hc, if_neg hleft, if_pos hright, add_zero, zero_add]

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SectionsGraphGroup {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SectionsGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

/-- The cut competitor has the exact source open-interval splice representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_cut_competitor_source_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u₀ u₁ : d.X) (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (u₀+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).1 r =
        (Set.Ioo (0 : ℝ) s.val).indicator (fun r => u₁.1 r) r +
        (Set.Ioo s.val d.T).indicator (fun r => u₀.1 r) r := by
  let z := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  have hadd := Lp.coeFn_add u₀ z
  have hsub := Lp.coeFn_sub u₁ u₀
  have hcut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  have hdom : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, r ∈ Set.Ioo (0 : ℝ) d.T :=
    ae_restrict_mem measurableSet_Ioo
  let _ : NullSingletonClass (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change NullSingletonClass ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) d.T))
    infer_instance
  have hsets := Ioo_ae_eq_Ioc (μ := PParabolic.FunctionSpaces.timeMeasure d.T) (a := (0 : ℝ)) (b := s.val)
  filter_upwards [hadd,hsub,hcut,hdom,hsets] with r ha hs hc hd he
  have hcz : z.1 r = if r ∈ Set.Ioc (0 : ℝ) s.val then u₁.1 r-u₀.1 r else 0 := by
    by_cases hm : r ∈ Set.Ioc (0 : ℝ) s.val
    · have hm' : r ∈ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val := hm
      have hz : z.1 r = (u₁-u₀).1 r := by simpa only [Set.indicator_of_mem hm'] using hc
      exact hz.trans (hs.trans (if_pos hm).symm)
    · have hm' : r ∉ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val := hm
      have hz : z.1 r = 0 := by simpa only [Set.indicator_of_notMem hm'] using hc
      exact hz.trans (if_neg hm).symm
  have hp := Wiener.Resolutivity.Obstacle.c21_paste_pointwise r s.val d.T (u₀.1 r) (u₁.1 r) (z.1 r) hd (Iff.of_eq he) hcz
  have hright : ((if r ∈ Set.Ioo (0 : ℝ) s.val then u₁.1 r else 0) +
      (if r ∈ Set.Ioo s.val d.T then u₀.1 r else 0)) =
      (Set.Ioo (0 : ℝ) s.val).indicator (fun r => u₁.1 r) r +
      (Set.Ioo s.val d.T).indicator (fun r => u₀.1 r) r := by
    simp [Set.indicator]
  exact ha.trans (hp.trans hright)

end Wiener.Resolutivity.Obstacle
end
