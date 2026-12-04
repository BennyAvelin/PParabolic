/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.AbstractEnergyPathConstruction
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TracePathFamily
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
open MeasureTheory Filter
open scoped ENNReal Topology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SPGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SPGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SPDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SPDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SPQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SPDualQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
private def c11SPRestrictV {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T u
private def c11SPRestrictDual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (du : d.XStar) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T du

private def c11SPData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H) : Prop :=
  (∀ j, ContinuousOn (U j) (Set.Icc 0 d.T)) ∧
  (∀ j, U j 0 = 0) ∧
  (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, U j t =
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t) ∧
  (∀ j (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, (du j).1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))

private def c11SPA3 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H) (j : ℕ) : Prop :=
  ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
  (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((u j).1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
    (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
  (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val → ∀ v : d.V,
    inner ℝ (A t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
    inner ℝ (A s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
      ∫ τ, (du j).1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
  (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, U j t.val = A t)

private def c11SPFamily {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H) (B : ℝ) : Prop :=
  ∃ A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
  (∀ j t, ‖A j t‖ ≤ B) ∧
  (∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (c11SPRestrictV d (u j) t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
  (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (v : d.V),
    inner ℝ (A j t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
      ∫ τ, c11SPRestrictDual d (du j) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
  (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), U j t.val = A j t)

private theorem c11SPIndividual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (h : c11SPData d u du U) : ∀ j, c11SPA3 d u du U j := by
  intro j
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_a3_path_bundle d (u j) (du j) (U j)
    (h.1 j) (h.2.2.1 j) (h.2.2.2 j)

private theorem c11SPAssemble {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H) (B : ℝ)
    (h : c11SPData d u du U)
    (hBound : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), ‖U j t.val‖ ≤ B) :
    c11SPFamily d u du U B := by
  have hPaths : ∀ j, c11SPA3 d u du U j := c11SPIndividual d u du U h
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_path_family d.V d.H
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
    inferInstance inferInstance d.T d.T_pos
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (fun j t => (u j).1 t.val) (fun j t => c11SPRestrictV d (u j) t)
    (fun j t => (du j).1 t.val) (fun j t => c11SPRestrictDual d (du j) t) U B
    h.2.1 hBound (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_v_restriction_rep d (u j))
    (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_dual_restriction_rep d (du j)) hPaths

/-- Assuming `hCont`, `hZero`, `hRep`, `hDerivative`, and `hBound`, there is a
uniformly bounded continuous representative family with the canonical source
derivative identities and initial integral formula. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_source_path_family {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H) (B : ℝ)
    (hCont : ∀ j, ContinuousOn (U j) (Set.Icc 0 d.T))
    (hZero : ∀ j, U j 0 = 0)
    (hRep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, U j t =
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
    (hDerivative : ∀ j (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, (du j).1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u j) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hBound : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), ‖U j t.val‖ ≤ B) :
    ∃ A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
  (∀ j t, ‖A j t‖ ≤ B) ∧
  (∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T (u j)) t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
  (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) (v : d.V),
    inner ℝ (A j t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
      ∫ τ, (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T (du j)) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
  (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), U j t.val = A j t) := by
  have hData : Wiener.Resolutivity.Obstacle.c11SPData d u du U := ⟨hCont, hZero, hRep, hDerivative⟩
  exact Wiener.Resolutivity.Obstacle.c11SPAssemble d u du U B hData hBound

end Wiener.Resolutivity.Obstacle
end
