/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.SourceMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity
open Evolution

/-- The literal original forcing integral is nonnegative and at most the
literal original source budget; finiteness is genuine L1 membership. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.original_forcing_mass_le_budget {n : ℕ} {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hbound : ∃ H : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ H)
    (hU0 : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) :
    Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ 0 ≤ (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+
          (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := ⟨by
    intro hz
    have hh : PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt)).ne' hh⟩
  obtain ⟨H,hH⟩ := hbound
  have hup : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real univ*H := by
    intro t
    have hh : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖U (x,t)‖ ≤ H :=
      (ae_restrict_mem ho.measurableSet).mono fun x hx => hH (x,t) hx
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,mul_comm] using norm_integral_le_of_norm_le_const hh)
  have hlo : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, 0 ≤ (∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) := fun t =>
    integral_nonneg_of_ae ((ae_restrict_mem ho.measurableSet).mono fun x hx => hU0 (x,t) hx)
  have hle : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ae_le_essSup ⟨_,ae_of_all _ hup⟩
  obtain ⟨t,ht⟩ := hle.exists
  have hs : 0 ≤ essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hlo t).trans ht
  exact ⟨hf.integrable le_top,integral_nonneg_of_ae hf0,le_add_of_nonneg_left hs⟩
end Wiener.Necessity
