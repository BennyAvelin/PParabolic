/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Equation.Evolution.CellReaction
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
/-- The source real-time Lp class restricts to the literal open-time carrier. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} {T : ℝ} (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f.val t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Ioo (0 : ℝ) T → ℝ)) = volume.restrict (Ioo (0 : ℝ) T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hf : MemLp f.val q (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    rw [hmap]
    exact Lp.memLp f
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp hf
private theorem innerMulIntegral {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure α)
    (a b : α → H) (v : H) (c : α → ℝ) (h : a =ᵐ[μ] b) :
    (∫ x, inner ℝ (a x) v * c x ∂μ) = ∫ x, inner ℝ (b x) v * c x ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
/-- A fixed source weak derivative identity transfers to the open-time carrier and H path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_weak_time_adapter {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (G : d.XStar) (H : ℝ → d.H)
    (hrep : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t))
      =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] H)
    (hweak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u G) :
    ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, G.val t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (H t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro v φ hφ hc hs
  have h1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := 0) (T := d.T) (fun t => G.val t v * φ t)
  have h2 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := 0) (T := d.T) (fun t =>
    inner ℝ (H t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t)
  have h3 := @Wiener.Resolutivity.Obstacle.innerMulIntegral ℝ d.H _ _ _ (PParabolic.FunctionSpaces.timeMeasure d.T)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t)) H
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) (fun t => deriv φ t) hrep
  exact h1.trans ((hweak v φ hφ hc hs).trans (congrArg Neg.neg (h3.trans h2.symm)))
end Wiener.Resolutivity.Obstacle
end
