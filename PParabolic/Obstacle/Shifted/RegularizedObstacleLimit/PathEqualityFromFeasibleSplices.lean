/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueVI
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueWeak
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTimePair
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueValueCuts
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueFluxCuts
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1Step1BXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1Step1BXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- Same-data regular-solution paths coincide, using the two fixed feasible source splices. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_path_equal_of_feasible_splices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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
        mu i y * (P (u i) y - d.psiExtension y) = 0))
    (hFeas : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ P (u 0 + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0)
          (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ P (u 1 + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1)
          (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s) y)) :
    ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t := by
  have hcont : ∀ i, ContinuousOn (U i) (Set.Icc 0 d.T) := fun i => (hC14 i).1
  have hzero : ∀ i, U i 0 = 0 := fun i => (hC14 i).2.1
  have hrep : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t :=
    fun i => (hC14 i).2.2.1
  have hweak : ∀ i, PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (u i) (du i) := by
    intro i
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_c14_weak_to_c3 d (u i) (du i) (hC14 i).2.2.2.1
  intro t ht
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := ⟨t, ht⟩
  let z0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  let z1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  let T0 : ℝ := ∫ r, du 0 r (z0.val r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let T1 : ℝ := ∫ r, du 1 r (z1.val r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let F0 : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y))
    (G z0 y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let F1 : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 1) y))
    (G z1 y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let Q0 : ℝ := ∫ y, d.q y * P z0 y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let Q1 : ℝ := ∫ y, d.q y * P z1 y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let E : ℝ := (1 / 2 : ℝ) * ‖U 1 t-U 0 t‖ ^ 2
  have hVI0 : 0 ≤ T0+F0-Q0 := by
    let R : d.X → ℝ := fun v =>
      (∫ r, du 0 r (v.val r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y))
        (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      ∫ y, d.q y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    have hn : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu 0 y :=
      ((hC14 0).2.2.2.2.2.1).mono fun _ hy => hy.1
    have hv : 0 ≤ R (u 0+z0-u 0) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_variational_inequality d P G u du mu 0
        (hC14 0).2.2.2.2.2.2.1 (hC14 0).2.2.2.2.2.2.2 hn
        (u 0+z0) (hFeas s).1
    have heq : u 0+z0-u 0 = z0 := by abel
    exact hv.trans (congrArg R heq).le
  have hVI1 : 0 ≤ T1+F1-Q1 := by
    let R : d.X → ℝ := fun v =>
      (∫ r, du 1 r (v.val r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 1) y))
        (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      ∫ y, d.q y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    have hn : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu 1 y :=
      ((hC14 1).2.2.2.2.2.1).mono fun _ hy => hy.1
    have hv : 0 ≤ R (u 1+z1-u 1) :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_variational_inequality d P G u du mu 1
        (hC14 1).2.2.2.2.2.2.1 (hC14 1).2.2.2.2.2.2.2 hn
        (u 1+z1) (hFeas s).2
    have heq : u 1+z1-u 1 = z1 := by abel
    exact hv.trans (congrArg R heq).le
  have htime : T0+T1 = -E :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splice_time_pair_sum d u du U hcont hzero hrep hweak s
  have hq : Q0+Q1 = 0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_q_sum_from_cuts d P hP (u 0) (u 1) s
  have hf : F0+F1 ≤ 0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_flux_sum_nonpos d G hG (u 0) (u 1) s
  have hE : E ≤ 0 := by linarith only [hVI0, hVI1, htime, hq, hf]
  have hnorm : ‖U 1 t-U 0 t‖ = 0 := by
    change (1 / 2 : ℝ) * ‖U 1 t-U 0 t‖ ^ 2 ≤ 0 at hE
    nlinarith only [hE, sq_nonneg ‖U 1 t-U 0 t‖, norm_nonneg (U 1 t-U 0 t)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
end Wiener.Resolutivity.Obstacle
end
