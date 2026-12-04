/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LevelPath
import PParabolic.Analysis.PositivePartEnergy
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
/-- The endpoint energy integral equals the squared norm of the fixed test path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_endpoint_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z v : d.X) (k : ℝ) (Z V : ℝ → d.H)
    (hZ : ContinuousOn Z (Icc 0 d.T)) (hV : ContinuousOn V (Icc 0 d.T))
    (hZae : Z =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z : ℝ → d.H))
    (hVae : V =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v : ℝ → d.H))
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max ((z.val t).val.snd x - k) 0) :
    ∀ t, 0 ≤ t → t ≤ d.T →
      (∫ x, (1 / 2 : ℝ) * (max (Z t x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  have hpath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_path_identified d z v k Z V hZ hV hZae hVae hv
  intro t ht0 htT
  have hVt := hpath t ht0 htT
  calc
    _ = PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Z t)
        (PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) k) :=
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_constantThreshold_eq_integral (Z t) k).symm
    _ = (1 / 2 : ℝ) * ‖Lp.posPart (Z t -
        PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) k)‖ ^ 2 := rfl
    _ = _ := congrArg (fun a : d.H => (1 / 2 : ℝ) * ‖a‖ ^ 2) hVt.symm
end Wiener.Resolutivity.Obstacle
end
