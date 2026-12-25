/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothEveryTime
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A bounded scalar composition has one finite L2 bound uniformly at every
time, on the original spatial domain. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_bounded_value_uniform_L2 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → ℝ) (h : ℝ → ℝ) (M : ℝ)
    (hM : ∀ r, |h r| ≤ M)
    (hval : ∀ t, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h (v t x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)‖ ≤ B := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let K : ℝ≥0∞ := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ univ))
    ENNReal.ofReal_ne_top
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t
  change ‖(P t).val.snd‖ ≤ K.toReal
  rw [Lp.norm_def]
  apply ENNReal.toReal_mono hK
  apply eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable (P t).val.snd)
  filter_upwards [hval t] with x hx
  rw [hx, Real.norm_eq_abs]
  exact hM (v t x)

end Wiener.Resolutivity.Dirichlet
end
