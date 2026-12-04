/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
public import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.PairPredicates
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.RegularizedSolutionPaths
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SecondSolutionPath
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SecondSolutionWeakEquation
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SecondSolutionObstacle
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.EnergyFromSplices
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.LocalizedVI
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18Step2XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18Step2GraphNormedAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18Step2GraphNormedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18Step2DualNormedAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18Step2DualNormedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance


private abbrev c18Step2Output {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (w1 w2 : d.X) (du1 du2 : d.XStar) : Prop :=
    ∃ U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w1.val t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w2.val t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      U2 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        (∃ dplus r v1 v2 : d.X,
    dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1-w2) ∧
    (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s) ∧
    v1 = w1-r ∧ v2 = w2+r ∧
    (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if P w1 y > P w2 y then G w1 y - G w2 y else 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v1 y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v2 y) ∧
    ((∫ s, du1 s ((v1-w1).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
        (G (v1-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v1-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ s, du2 s ((v2-w2).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
        (G (v2-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v2-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ τ, (du1-du2) τ.val
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).1 τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) +
    (∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P w1 y > P w2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G w1 y - G w2 y))) y ∂volume) ≤ 0) ∧
        (∫ τ, (du1-du2) τ.val
          (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).val τ.val))
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
          (1 / 2 : ℝ) * ‖Lp.posPart (U1 t-U2 t)‖ ^ 2 ∧
        (0 ≤ ∫ y in d.D ×ˢ Set.Ioo 0 t.val,
          (Set.indicator {y | P w1 y > P w2 y} (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y)) (G w1 y-G w2 y))) y ∂volume) ∧
        Lp.posPart (U1 t-U2 t) = 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w1 y ≤ P w2 y)
section

private theorem c18_step2_core {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (w1 w2 : d.X) (du1 du2 : d.XStar)
    (mu1 mu2 : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14one : (∃ U : ℝ → d.H, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d {P := P, G := G} w1 du1 mu1 U))
    (hC14two : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C14SecondObstaclePair d psi2 hpsi2_smooth hpsi2_compact
      hpsi2_support hpsi2_nonpos P G w2 du2 mu2)
    (hVI1 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ s, du1 s ((v-w1).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
          (G (v-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hVI2 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v y) →
      (∫ s, du2 s ((v-w2).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G (v-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y) :
    c18Step2Output d psi2 P G w1 w2 du1 du2 := by
  have hobs1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_c14_solution_obstacle d P G w1 du1 mu1 hC14one
  have hobs2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_second_c14_obstacle d psi2 hpsi2_smooth hpsi2_compact
    hpsi2_support hpsi2_nonpos P G w2 du2 mu2 hC14two
  obtain ⟨U1, hU1, h01⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_c14_solution_path d P G w1 du1 mu1 hC14one
  obtain ⟨U2, hU2, h02⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_second_c14_path d psi2 hpsi2_smooth hpsi2_compact
    hpsi2_support hpsi2_nonpos P G w2 du2 mu2 hC14two
  have hw1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_c14_solution_weak d P G w1 du1 mu1 hC14one
  have hw2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_second_c14_weak d psi2 hpsi2_smooth hpsi2_compact
    hpsi2_support hpsi2_nonpos P G w2 du2 mu2 hC14two
  have hcomp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_energy_comparison_from_splices d psi2 hpsi2_smooth hpsi2_compact
    hpsi2_support hpsi2_nonpos P G hP hG w1 w2 du1 du2
    U1 U2 hU1 hU2 h01 h02 hw1 hw2 hVI1 hVI2 hobs1 hobs2 horder
  unfold c18Step2Output
  exact ⟨U1, U2, hU1, hU2, h01, h02, hcomp.1, hcomp.2⟩

end

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_ordered_obstacles_step2 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (w1 w2 : d.X) (du1 du2 : d.XStar)
    (mu1 mu2 : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14one : (∃ U : ℝ → d.H, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d {P := P, G := G} w1 du1 mu1 U))
    (hC14two : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18C14SecondObstaclePair d psi2 hpsi2_smooth hpsi2_compact
      hpsi2_support hpsi2_nonpos P G w2 du2 mu2)
    (hVI1 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ s, du1 s ((v-w1).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
          (G (v-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hVI2 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v y) →
      (∫ s, du2 s ((v-w2).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G (v-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y) :
    ∃ U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w1.val t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w2.val t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      U2 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        (∃ dplus r v1 v2 : d.X,
    dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1-w2) ∧
    (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s) ∧
    v1 = w1-r ∧ v2 = w2+r ∧
    (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if P w1 y > P w2 y then G w1 y - G w2 y else 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v1 y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v2 y) ∧
    ((∫ s, du1 s ((v1-w1).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
        (G (v1-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v1-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ s, du2 s ((v2-w2).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
        (G (v2-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v2-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ τ, (du1-du2) τ.val
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).1 τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) +
    (∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P w1 y > P w2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G w1 y - G w2 y))) y ∂volume) ≤ 0) ∧
        (∫ τ, (du1-du2) τ.val
          (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).val τ.val))
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
          (1 / 2 : ℝ) * ‖Lp.posPart (U1 t-U2 t)‖ ^ 2 ∧
        (0 ≤ ∫ y in d.D ×ˢ Set.Ioo 0 t.val,
          (Set.indicator {y | P w1 y > P w2 y} (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y)) (G w1 y-G w2 y))) y ∂volume) ∧
        Lp.posPart (U1 t-U2 t) = 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w1 y ≤ P w2 y) :=
  Wiener.Resolutivity.Obstacle.c18_step2_core d psi2 hpsi2_smooth hpsi2_compact hpsi2_support hpsi2_nonpos
    P G hP hG w1 w2 du1 du2 mu1 mu2 hC14one hC14two hVI1 hVI2 horder
end Wiener.Resolutivity.Obstacle
end
