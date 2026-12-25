/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.Height
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Scaling

/-- A positive finite multiplier and a measurable homeomorphism act invertibly on measures. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.scaled_homeomorph_measure_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y) (a : ℝ) (ha : 0 < a) :
    Function.Bijective (fun μ : Measure X => ENNReal.ofReal a • Measure.map e μ) ∧
    (∀ μ : Measure X,
      (ENNReal.ofReal a)⁻¹ • Measure.map e.symm
        (ENNReal.ofReal a • Measure.map e μ) = μ) ∧
    (∀ ν : Measure Y,
      ENNReal.ofReal a • Measure.map e
        ((ENNReal.ofReal a)⁻¹ • Measure.map e.symm ν) = ν) := by
  classical
  have hc : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have ht : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  let f : Measure X → Measure Y := fun μ => ENNReal.ofReal a • Measure.map e μ
  let g : Measure Y → Measure X := fun ν => (ENNReal.ofReal a)⁻¹ • Measure.map e.symm ν
  have hgf (μ : Measure X) : g (f μ) = μ := by
    dsimp [g, f]
    rw [Measure.map_smul _ e.symm.measurable.aemeasurable, smul_smul, ENNReal.inv_mul_cancel hc ht, one_smul]
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp only [Function.comp_def, e.symm_apply_apply]
    exact Measure.map_id
  have hfg (ν : Measure Y) : f (g ν) = ν := by
    dsimp [g, f]
    rw [Measure.map_smul _ e.measurable.aemeasurable, smul_smul, ENNReal.mul_inv_cancel hc ht, one_smul]
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp only [Function.comp_def, e.apply_symm_apply]
    exact Measure.map_id
  change Function.Bijective f ∧ (∀ μ, g (f μ) = μ) ∧ (∀ ν, f (g ν) = ν)
  exact ⟨⟨fun x y h => by simpa only [hgf] using congrArg g h, fun ν => ⟨g ν,hfg ν⟩⟩,
    hgf, hfg⟩
end Wiener.LocalEnergy.Scaling
