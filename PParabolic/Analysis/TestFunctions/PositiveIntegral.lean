/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic.Linarith

/-! Positive smooth tests on nonempty open space-time cylinders. -/

public section

open Set MeasureTheory
open scoped Topology

namespace PParabolic.Analysis

/-- Every nonempty open spacetime cylinder admits a nonnegative smooth test
with compact support and strictly positive ambient integral. -/
theorem exists_nonneg_smoothTest_integral_pos {n : ℕ} (D : Set (PParabolic.Space n))
    (a b : ℝ) (hD : IsOpen D) (hDne : D.Nonempty) (hab : a < b) :
    ∃ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D a b),
      (∀ z, 0 ≤ φ.val z) ∧ 0 < ∫ z, φ.val z := by
  classical
  obtain ⟨x, hx⟩ := hDne
  let z : PParabolic.Space n × ℝ := (x, (a + b) / 2)
  have hz : z ∈ PParabolic.spaceTimeCylinder D a b := by
    refine ⟨hx, ?_, ?_⟩ <;> dsimp [z] <;> linarith
  have hsubset : ({z} : Set (PParabolic.Space n × ℝ)) ⊆
      PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hz
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      (isCompact_singleton : IsCompact ({z} : Set (PParabolic.Space n × ℝ)))
      (hD.prod isOpen_Ioo) hsubset
  have hχz : χ z = 1 := hχone.self_of_nhdsSet z (Set.mem_singleton z)
  have hχintegrable : Integrable χ (volume : Measure (PParabolic.Space n × ℝ)) :=
    hχ.continuous.integrable_of_hasCompactSupport hcχ
  have hχsupport : 0 < volume (Function.support χ) :=
    hχ.continuous.isOpen_support.measure_pos volume ⟨z, by simp [hχz]⟩
  have hχintpos : 0 < ∫ z, χ z :=
    (integral_pos_iff_support_of_nonneg (fun y => (hχ01 y).1) hχintegrable).2 hχsupport
  let φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D a b) := ⟨χ, hχ, hcχ, hsχ⟩
  exact ⟨φ, fun y => hχ01 y |>.1, by simpa [φ] using hχintpos⟩

end PParabolic.Analysis
