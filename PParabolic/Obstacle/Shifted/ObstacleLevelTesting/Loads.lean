/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The three source loads are integrable against a product-space test on every initial cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_loads_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (t : ℝ) (ht : t ≤ d.T) :
    Integrable (fun y => d.q y * z y) (volume.restrict (d.D ×ˢ Ioo 0 t)) ∧
    Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y * z y)
      (volume.restrict (d.D ×ˢ Ioo 0 t)) ∧
    Integrable (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 * z y)
      (volume.restrict (d.D ×ˢ Ioo 0 t)) := by
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (fun y : PParabolic.Space n × ℝ => d.q y) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hR : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp d).1
  have hh : MemLp (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∞
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hqint := (hq.mono_exponent (p := p.dual.q) le_top).integrable_mul (Lp.memLp z)
  have hRint := (hR.mono_exponent (p := p.dual.q) le_top).integrable_mul (Lp.memLp z)
  have hhint := (hh.mono_exponent (p := p.dual.q) le_top).integrable_mul (Lp.memLp z)
  have hsub : d.D ×ˢ Ioo 0 t ⊆ d.Q := by
    intro y hy
    exact ⟨hy.1, ⟨hy.2.1, lt_of_lt_of_le hy.2.2 ht⟩⟩
  have hmeasure : volume.restrict (d.D ×ˢ Ioo 0 t) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict (d.D ×ˢ Ioo 0 t) ≤
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Measure.restrict_mono_set volume hsub
  exact ⟨hqint.mono_measure hmeasure, hRint.mono_measure hmeasure, hhint.mono_measure hmeasure⟩

/-- Positivity of the actual source truncation saturates the capped penalty. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_nonneg_and_saturated {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hvalue : ∀ᵐ y ∂volume.restrict d.Q,
      v y = max (d.psiExtension y - u y - epsilon) 0)
    (t : ℝ) (ht : t ≤ d.T) :
    (∀ᵐ y ∂volume.restrict (d.D ×ˢ Ioo 0 t), 0 ≤ v y) ∧
    (∀ᵐ y ∂volume.restrict (d.D ×ˢ Ioo 0 t), 0 < v y →
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) := by
  have hsub : d.D ×ˢ Ioo 0 t ⊆ d.Q := by
    intro y hy
    exact ⟨hy.1, ⟨hy.2.1, lt_of_lt_of_le hy.2.2 ht⟩⟩
  have hv := hvalue.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
  constructor
  · filter_upwards [hv] with y hy
    rw [hy]
    exact le_max_right _ _
  · filter_upwards [hv] with y hy hpos
    have hgap : epsilon < d.psiExtension y - u y := by
      rw [hy] at hpos
      rcases (lt_max_iff).1 hpos with hpos | hzero
      · linarith
      · exact (lt_irrefl _ hzero).elim
    have hcap : 1 ≤ max (-(u y - d.psiExtension y)) 0 / epsilon := by
      apply (le_div_iff₀ he).2
      have hbound := le_max_left (-(u y - d.psiExtension y)) 0
      linarith
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
    simp only [min_eq_right hcap, mul_one, neg_neg]


end Wiener.Resolutivity.Obstacle
end
