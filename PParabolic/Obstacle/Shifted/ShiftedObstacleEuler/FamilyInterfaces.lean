/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The initial knot and all cell equations in one fixed Euler row. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointEulerFields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Prop :=
  u 0 = 0 ∧ ∀ k : Fin N,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k

/-- One fixed Euler family row, with its product flux expressed through the
joint gradient map at the same affine path. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ) (j : ℕ)
    (u : Fin ((j + 1) + 1) → d.V) (barX hatX : d.X)
    (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointEulerFields d epsilon he (j + 1) (Nat.le_add_left 1 j) u ∧
  ((barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) u) ∧
  ((fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((hatX : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) u) ∧
  ((bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d (j + 1) (Nat.le_add_left 1 j)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he (j + 1) (Nat.le_add_left 1 j) u)) ∧
  ((dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d (j + 1) (Nat.le_add_left 1 j) u) ∧
  ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap barX y))) ∧
  ((err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
    (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) u t -
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) u t))) ∧
  (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _⟩
      (fun k : Fin (j + 1) => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) +
    ∑ k : Fin (j + 1), ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2) +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
  ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
  ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
    ∑ k : Fin (j + 1), ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
    ∑ k : Fin (j + 1), ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
      C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j)

/-- Project the Euler equations from a complete fixed product-representation row. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow_eulerFields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ) (j : ℕ)
    (u : Fin ((j + 1) + 1) → d.V) (barX hatX : d.X)
    (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hrow : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j u barX hatX bN dN flux err Gmap) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointEulerFields d epsilon he (j + 1) (Nat.le_add_left 1 j) u := hrow.1


/-- Project the Euler equations from a whole fixed family. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRows_eulerFields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hfamily : ∀ j : ℕ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ∀ j : ℕ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointEulerFields d epsilon he (j + 1)
      (Nat.le_add_left 1 j) (u j) := by
  intro j
  exact (hfamily j).1

end Wiener.Resolutivity.Obstacle
end
