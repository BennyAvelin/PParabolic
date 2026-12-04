/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.JointObstacleLevelTest
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

/-- The barrier construction for any solution satisfying the source
characterization.
The value and gradient maps are fixed independently of epsilon. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C9_step1_of_c7
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d P G epsilon u du U) :
    ∃ v : d.X, ∃ V : ℝ → d.H,
        ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
        (∀ t, 0 ≤ t → t ≤ d.T →
          ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
            w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
        (∀ᵐ y ∂volume.restrict d.Q,
          P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
        (∀ᵐ y ∂volume.restrict d.Q,
          P v y > 0 →
            -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P u y - d.psiExtension y) =
                max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
        (∀ᵐ y ∂volume.restrict d.Q,
          G v y =
            if P v y > 0 then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y
            else 0) ∧
        (∀ t, 0 ≤ t → t ≤ d.T →
          (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
              ∫ y in (d.D ×ˢ Set.Ioo 0 t),
                if P v y > 0 then
                  inner ℝ
                    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
                    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y)
                else 0 ∂volume =
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
                max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
                max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData at hC7
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C9_step1_joint d P G hP hG
    (fun _ => epsilon) (fun _ => hepsilon) (fun _ => u) (fun _ => du) (fun _ => U) 0 hC7

end Wiener.Resolutivity.Obstacle
end
