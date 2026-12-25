/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Uniform time bound for the actual source lift gradient. -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_uniform_Lp_bound_of_pointwise
    {T X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : T → X → E) (G : T → Lp E q μ) (M : ℝ) (_hM : 0 ≤ M)
    (hrep : ∀ t, (G t : X → E) =ᵐ[μ] g t)
    (hbound : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖G t‖ ≤ K := by
  let N : ℝ≥0∞ := (μ Set.univ) ^ (q.toReal)⁻¹ * ENNReal.ofReal M
  have hN : N ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg
        (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ Set.univ)
    · exact ENNReal.ofReal_ne_top
  refine ⟨N.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t
  rw [Lp.norm_def, eLpNorm_congr_ae (hrep t)]
  apply ENNReal.toReal_mono hN
  change eLpNorm (g t) q μ ≤ μ Set.univ ^ (q.toReal)⁻¹ * ENNReal.ofReal M
  exact eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable (G t)).congr (hrep t)) (hbound t)

/-- The source lift has a uniform spatial Lp gradient bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_gradientLp_uniform {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ≤ G := by
  obtain ⟨M, hM, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDerivatives_bounded hD hDb F
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t := fun t => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hbound t x hx).1
  exact Wiener.Resolutivity.Dirichlet.dd12_uniform_Lp_bound_of_pointwise (PParabolic.FunctionSpaces.spatialMeasure D) p.q
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F) M hM hrep hpoint

end Wiener.Resolutivity.Dirichlet
end
