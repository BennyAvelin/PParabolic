/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.PathEqualityFromFeasibleSplices
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueSplice
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTail
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_regularized_solution_unique
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : Fin 2 → ℝ → d.H)
    (hC14 : ∀ i : Fin 2,
      ContinuousOn (U i) (Set.Icc 0 d.T) ∧ U i 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du i t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u i) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu i y ∧ mu i y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
        (∫ t, du i t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y)) (G w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + mu i y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu i y * (P (u i) y - d.psiExtension y) = 0)) :
    u 0 = u 1 ∧ du 0 = du 1 ∧ mu 0 = mu 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t := by
  have hFeas := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splices_feasible d P G hP hG u du mu U hC14
  have hPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_path_equal_of_feasible_splices
    d P G hP hG u du mu U hC14 hFeas
  have hTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Icc (0 : ℝ) d.T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hInc : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 0) :
      ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u 1) :
        ℝ → d.H) := by
    filter_upwards [hTime, (hC14 0).2.2.1, (hC14 1).2.2.1] with t ht h0 h1
    exact h0.symm.trans ((hPath t ht).trans h1)
  have hu : u 0 = u 1 := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (Lp.ext hInc)
  exact ⟨hu,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu2_du_equal d P G hP hG u du mu U hC14 hPath,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu2_mu_equal d P G hP hG u du mu U hC14 hPath,
    hPath⟩
end Wiener.Resolutivity.Obstacle
end
