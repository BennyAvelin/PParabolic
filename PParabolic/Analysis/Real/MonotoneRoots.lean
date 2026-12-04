/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Existence and uniqueness of positive roots for decreasing profiles. -/

public section

open Set Filter
open scoped Topology

namespace PParabolic.Analysis

/-- A profile continuous and nonincreasing on `(0, ∞)` with a positive right limit at zero and limit zero
at infinity equals the square function at exactly one positive point. -/
theorem existsUnique_pos_sq_eq_of_antitone_of_tendsto
    (R : ℝ → ℝ) (cInf : ℝ) (hcInf : 0 < cInf)
    (hRcont : ContinuousOn R (Ioi 0))
    (hRmono : ∀ x y, 0 < x → 0 < y → x < y → R y ≤ R x)
    (hRzero : Tendsto R (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 cInf))
    (hRinf : Tendsto R atTop (𝓝 0)) :
    ∃! x : ℝ, 0 < x ∧ x ^ 2 = R x := by
  have hsmallR : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), cInf / 2 < R x := by
    exact hRzero.eventually (Ioi_mem_nhds (by linarith [hcInf]))
  have hsmallX : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), x < 1 := by
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hsmallSq : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), x ^ 2 < cInf / 2 := by
    have hhalf : 0 < cInf / 2 := by positivity
    have hcont : ContinuousAt (fun x : ℝ => x ^ 2) (0 : ℝ) := continuousAt_id.pow 2
    have hmem : (0 : ℝ) ^ 2 < cInf / 2 := by simpa using hhalf
    exact (hcont.eventually (Iio_mem_nhds hmem)).filter_mono nhdsWithin_le_nhds
  have hsmallPos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), 0 < x := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))] with x hx
    exact hx
  obtain ⟨a, ⟨⟨haR, haX⟩, haSq⟩, ha0⟩ := (((hsmallR.and hsmallX).and hsmallSq).and hsmallPos).exists
  have hlargeR : ∀ᶠ x in atTop, R x < 1 := by
    exact hRinf.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlargeX : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  obtain ⟨b, hbR, hbX⟩ := (hlargeR.and hlargeX).exists
  have hab : a ≤ b := le_trans (le_of_lt haX) (le_of_lt hbX)
  let F : ℝ → ℝ := fun x => x ^ 2 - R x
  have hFcont : ContinuousOn F (Icc a b) := by
    have hpow : ContinuousOn (fun x : ℝ => x ^ 2) (Icc a b) :=
      continuousOn_id.pow 2
    have hR' : ContinuousOn R (Icc a b) := hRcont.mono (by
      intro x hx
      exact lt_of_lt_of_le ha0 hx.1)
    exact hpow.sub hR'
  have hFa : F a < 0 := by
    simp only [F]
    nlinarith
  have hFb : 0 < F b := by
    simp only [F]
    nlinarith
  have h0mem : 0 ∈ Icc (F a) (F b) := by
    constructor <;> linarith
  have h0 : 0 ∈ F '' Icc a b := intermediate_value_Icc hab hFcont h0mem
  obtain ⟨x, hxI, hxF⟩ := h0
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hxI.1
  have hxroot : x ^ 2 = R x := by
    dsimp [F] at hxF
    linarith
  refine ⟨x, ⟨hx0, hxroot⟩, ?_⟩
  intro y hy
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hRy := hRmono y x hy.1 hx0 hlt
    have hsq : 0 < (x - y) * (x + y) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith
  · have hRy := hRmono x y hx0 hy.1 hgt
    have hsq : 0 < (y - x) * (x + y) :=
      mul_pos (sub_pos.mpr hgt) (by linarith)
    nlinarith

end PParabolic.Analysis
