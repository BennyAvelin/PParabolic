/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyInterfaces
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Obstacle

private theorem rotheC6_canonical_of_euler {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hEuler : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointEulerFields d epsilon he N hN u) :
    u = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he N hN :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_eq hn d epsilon he N hN u ⟨hEuler.1, hEuler.2⟩

/-- Identify the knot sequence from the Euler field of a complete fixed row. -/
private theorem rotheC6_canonical_of_row {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (j : ℕ) (u : Fin ((j + 1) + 1) → d.V) (barX hatX : d.X)
    (bN dN : d.XStar)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hrow : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j u barX hatX bN dN flux err Gmap) :
    u = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (Nat.le_add_left 1 j) := by
  exact rotheC6_canonical_of_euler hn d epsilon he (j + 1)
    (Nat.le_add_left 1 j) u
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow_eulerFields d epsilon he C j u barX hatX bN dN flux err Gmap hrow)

/-- Apply the source Euler uniqueness result pointwise to a family of rows. -/
private theorem rotheC6_canonical_of_euler_family {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hEuler : ∀ j : ℕ,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointEulerFields d epsilon he (j + 1) (Nat.le_add_left 1 j) (u j)) :
    ∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j) := by
  intro j
  exact rotheC6_canonical_of_euler hn d epsilon he (j + 1)
    (Nat.le_add_left 1 j) (u j) (hEuler j)

/-- Identify every knot sequence from a complete fixed family of joint rows. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheC6_canonical_of_joint_rows {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hfamily : ∀ j : ℕ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    ∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j) := by
  exact Wiener.Resolutivity.Obstacle.rotheC6_canonical_of_euler_family hn d epsilon he u
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRows_eulerFields d epsilon he C u bar hat b der flux err Gmap hfamily)

end Wiener.Resolutivity.Obstacle
end
