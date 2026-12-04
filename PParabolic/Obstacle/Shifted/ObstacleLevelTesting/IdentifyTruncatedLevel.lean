/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.MixedGraphTruncation
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SelectTruncatedLevel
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
/-- Any continuous path with the same graph trace represents the same solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_c8_level_identified {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] {T : ℝ} (hT : 0 < T)
    {u : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (Z : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hZ : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ (k : ℝ) (hk : 0 ≤ k) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), s.val ≤ t.val →
        (∫ τ, f τ (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD ⟨k, hk⟩ (-u τ))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
          (∫ x, (1 / 2 : ℝ) * (max (Z t x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          (∫ x, (1 / 2 : ℝ) * (max (Z s x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨W, hW, hlevel⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_c8_level_select hn p hD hDb hT hu hf hweak
  have heq : W = Z := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT W Z (hW.symm.trans hZ)
  exact heq ▸ hlevel
end Wiener.Resolutivity.Obstacle
end
