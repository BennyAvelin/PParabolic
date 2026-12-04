/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Geometry
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.EssSup
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Interior terminal windows exhaust top time one without a terminal cutoff. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 3)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_lt_one (j : ℕ) : PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j < 1 := by
  have hj : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  exact sub_lt_self 1 (one_div_pos.mpr hj)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.half_lt_terminalTime (j : ℕ) : (1 : ℝ) / 2 < PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j := by
  have hj : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hh : 1 / ((j : ℝ) + 3) < (1 : ℝ) / 2 :=
    (div_lt_div_iff₀ hj (by norm_num)).mpr (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime]
  linarith only [hh]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_mono : Monotone PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime := by
  intro i j hij
  have hd : 1 / ((j : ℝ) + 3) ≤ 1 / ((i : ℝ) + 3) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 3)
  exact sub_le_sub_left hd 1

private theorem iUnion_terminalTime (b : ℝ) :
    (⋃ j, Ioo b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j)) = Ioo b 1 := by
  ext t
  simp only [mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨j, hbt, ht⟩
    exact ⟨hbt, ht.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_lt_one j)⟩
  · rintro ⟨hbt, ht⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
    have hd : 1 / ((j : ℝ) + 3) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨j, hbt, ?_⟩
    dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime]
    linarith only [hd, hj]

private theorem iUnion_cylinder_terminalTime {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ) :
    (⋃ j, PParabolic.spaceTimeCylinder D b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j)) = PParabolic.spaceTimeCylinder D b 1 := by
  change (⋃ j, D ×ˢ Ioo b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j)) = D ×ˢ Ioo b 1
  rw [← prod_iUnion, iUnion_terminalTime]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.lintegral_cylinder_top {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b 1) =
      ⨆ j, ∫⁻ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j) := by
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  change (∫⁻ y in PParabolic.spaceTimeCylinder D b 1, f y ∂(volume.prod volume)) =
    ⨆ j, ∫⁻ y in PParabolic.spaceTimeCylinder D b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j), f y ∂(volume.prod volume)
  rw [← Wiener.LocalEnergy.Moser.iUnion_cylinder_terminalTime D b]
  apply setLIntegral_iUnion_of_directed
  intro i j
  refine ⟨max i j, ?_, ?_⟩
  · rintro y ⟨hx, ht, hc⟩
    exact ⟨hx, ht, hc.trans_le (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_mono (le_max_left i j))⟩
  · rintro y ⟨hx, ht, hc⟩
    exact ⟨hx, ht, hc.trans_le (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_mono (le_max_right i j))⟩

private theorem ae_cylinder_top_iff {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ)
    (P : PParabolic.Space n × ℝ → Prop) :
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b 1, P y) ↔
      ∀ j, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j), P y := by
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  change (∀ᵐ y ∂(volume.prod volume).restrict (PParabolic.spaceTimeCylinder D b 1), P y) ↔
    ∀ j, ∀ᵐ y ∂(volume.prod volume).restrict (PParabolic.spaceTimeCylinder D b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j)), P y
  rw [← iUnion_cylinder_terminalTime D b]
  exact ae_restrict_iUnion_iff _ _

private theorem ae_time_top_iff (b : ℝ) (P : ℝ → Prop) :
    (∀ᵐ t ∂volume.restrict (Ioo b 1), P t) ↔
      ∀ j, ∀ᵐ t ∂volume.restrict (Ioo b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j)), P t := by
  rw [← iUnion_terminalTime b]
  exact ae_restrict_iUnion_iff _ _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.essSup_time_top_le (b : ℝ) (f : ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ j, essSup f (volume.restrict (Ioo b (PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j))) ≤ C) :
    essSup f (volume.restrict (Ioo b 1)) ≤ C := by
  refine essSup_le_of_ae_le C ?_
  apply (Wiener.LocalEnergy.Moser.ae_time_top_iff b (fun t => f t ≤ C)).mpr
  intro j
  exact (ENNReal.ae_le_essSup f).mono (fun _ hx => hx.trans (h j))

end Wiener.LocalEnergy.Moser
