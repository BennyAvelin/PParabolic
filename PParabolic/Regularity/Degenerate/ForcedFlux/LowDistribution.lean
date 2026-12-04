/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Profiles
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- Genuine slice mass bounds give the low-level space-time distribution
estimate on the original product measure, with actual Fubini and Markov. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.low_level_distribution_of_slice_mass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {b T : ℝ} (hbt : b < T)
    (w : α × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hi : Integrable w (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hn : ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), 0 ≤ w y)
    (M : ℝ) (hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (∫ x, w (x,t) ∂μ) ≤ M) :
    (∫ y, w y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤ (T-b)*M ∧
    ∀ k : ℝ, 0 < k → (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).real {y | k < w y} ≤ (T-b)*M/k := by
  have hbound : (∫ y, w y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤ (T-b)*M := by
    rw [integral_prod_symm _ hi]
    calc
      _ ≤ ∫ _ : PParabolic.FunctionSpaces.Evolution.Time b T, M ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := integral_mono_ae hi.integral_prod_right (integrable_const _) hm
      _ = _ := by
        rw [integral_const,smul_eq_mul]
        have he : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real univ = T-b := by
          rw [measureReal_def,PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hbt.le)]
        rw [he]
  refine ⟨hbound,?_⟩
  intro k hk
  have hMarkov := mul_meas_ge_le_integral_of_nonneg hn hi k
  have hsubset : {y | k < w y} ⊆ {y | k ≤ w y} := by
    intro y hy
    change k < w y at hy
    change k ≤ w y
    exact hy.le
  apply (le_div_iff₀ hk).mpr
  calc
    _ = k*(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).real {y | k < w y} := mul_comm _ _
    _ ≤ k*(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).real {y | k ≤ w y} := mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hk.le
    _ ≤ _ := hMarkov.trans hbound
end Wiener.Necessity
