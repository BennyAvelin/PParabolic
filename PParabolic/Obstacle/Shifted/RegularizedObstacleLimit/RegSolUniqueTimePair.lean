/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTimeSum
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniquePathEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1TimePairXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1TimePairXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- Opposite tests combine the two fixed time duals. -/
private theorem cData_rgu1_splice_time_sum_neg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ t, du 0 t ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ t, du 1 t ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, (du 1-du 0).val t ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0)
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _rgu1TimeSumGraphAdd : NormedAddCommGroup d.V :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _rgu1TimeSumGraphSpace : NormedSpace ℝ d.V :=
    PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let _rgu1TimeSumHolder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let z0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  let z1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  have hneg : (fun t : ℝ => z1.val t) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => -z0.val t := by
    have hsum : (fun t : ℝ => (u 0-u 1).val t) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun t => -(u 1-u 0).val t := by
      have hEq : u 0-u 1 = -(u 1-u 0) := by abel
      have hn := Lp.coeFn_neg (u 1-u 0)
      filter_upwards [hn] with t ht
      exact (congrArg (fun z : d.X => z.val t) hEq).trans ht
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d (u 1-u 0)
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest_coe d (u 0-u 1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s,
      hsum] with t h0 h1 hn
    change z0.val t = _ at h0
    change z1.val t = _ at h1
    by_cases ht : t ∈ Set.Ioc (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val s.val
    · have hc0 : z0.val t = (u 1-u 0).val t := by
        simpa only [Set.indicator_of_mem ht] using h0
      have hc1 : z1.val t = (u 0-u 1).val t := by
        simpa only [Set.indicator_of_mem ht] using h1
      exact hc1.trans (hn.trans (congrArg Neg.neg hc0.symm))
    · have hc0 : z0.val t = 0 := by
        simpa only [Set.indicator_of_notMem ht] using h0
      have hc1 : z1.val t = 0 := by
        simpa only [Set.indicator_of_notMem ht] using h1
      exact hc1.trans ((congrArg Neg.neg hc0).trans (neg_zero : -(0 : d.V) = 0)).symm
  have hi0 : Integrable (fun t : ℝ => du 0 t (z0.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (Lp.memLp (du 0)) (Lp.memLp z0))
  have hi1 : Integrable (fun t : ℝ => du 1 t (z1.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (Lp.memLp (du 1)) (Lp.memLp z1))
  have hsum := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_time_pair_sum (fun t : ℝ => du 0 t)
    (fun t : ℝ => du 1 t) (fun t => z1.val t) (fun t => z0.val t) hneg hi0 hi1
  have hdu : (fun t : ℝ => (du 1-du 0).val t) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => du 1 t-du 0 t := Lp.coeFn_sub (du 1) (du 0)
  have hpair : (∫ t, (du 1 t-du 0 t) (z0.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t, (du 1-du 0).val t (z0.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [hdu] with t ht
    exact congrArg (fun f : StrongDual ℝ d.V => f (z0.val t)) ht.symm
  exact hsum.trans (congrArg Neg.neg hpair)

/-- The two fixed splice time pairings are minus the difference-path energy. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splice_time_pair_sum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar) (U : Fin 2 → ℝ → d.H)
    (hcont : ∀ i, ContinuousOn (U i) (Set.Icc 0 d.T))
    (hzero : ∀ i, U i 0 = 0)
    (hrep : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
    (hweak : ∀ i, PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (u i) (du i))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ t, du 0 t ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ t, du 1 t ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -((1 / 2 : ℝ) * ‖U 1 s.val-U 0 s.val‖ ^ 2) := by
  exact (Wiener.Resolutivity.Obstacle.cData_rgu1_splice_time_sum_neg d u du s).trans
    (congrArg Neg.neg (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_difference_path_energy d u du U
      hcont hzero hrep hweak s))
end Wiener.Resolutivity.Obstacle
end
