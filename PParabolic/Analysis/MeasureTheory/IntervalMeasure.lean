/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict

/-! Measure facts for real intervals. -/

public section

open MeasureTheory Set

namespace PParabolic.Analysis

/-- If `S` contains almost every point of `(b, T)`, then for every `x < T` some
`t ∈ S` lies above `x`. -/
theorem exists_mem_Ioo_above_of_ae_mem {b T : ℝ} (hbt : b < T)
    (S : Set ℝ) (hS : ∀ᵐ t ∂volume.restrict (Ioo b T), t ∈ S)
    (x : ℝ) (hxT : x < T) : ∃ t ∈ S, x < t := by
  let a := max b x
  have haT : a < T := max_lt hbt hxT
  have hsub : Ioo a T ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_of_le_of_lt (le_max_left b x) ht.1, ht.2⟩
  have hmeasure : (volume.restrict (Ioo b T)) (Ioo a T) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr haT)).ne'
  have hS' : ∀ᵐ t ∂(volume.restrict (Ioo b T)).restrict (Ioo a T), t ∈ S :=
    hS.filter_mono (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self)
  obtain ⟨t, ht, htS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure hS'
  exact ⟨t, htS, (le_max_right b x).trans_lt ht.1⟩

end PParabolic.Analysis
