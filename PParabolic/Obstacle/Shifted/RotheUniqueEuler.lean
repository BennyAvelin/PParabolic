/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Types
public import PParabolic.Existence.Rothe.RotheUniqueEuler
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.Obstacle.Shifted.EulerUniqueSteps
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

/-- The source Euler equations determine their knot sequence uniquely. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_euler_exists_unique {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) :
    ∃! u : Fin (N + 1) → d.V, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u := by
  obtain ⟨C, _hC, hC6⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EulerExistenceAndBounds p hn d.center d.radius d.T d.T_pos
    (fun y => d.aExtension y.1) d.delta ‖d.q‖
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖
  have hmatch : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch p d.center d.radius d.T
      (fun y => d.aExtension y.1) d.delta ‖d.q‖
        ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ d :=
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨u, _bar, _hat, _b, _du, _flux, _err, hu, _rest⟩ :=
    hC6 d hmatch epsilon he N hN
  refine ⟨u, ⟨hu.1, hu.2⟩, ?_⟩
  intro v hv
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_family_unique d epsilon he N hN v u
    (hv.initial_eq.trans hu.1.symm) hv.cell_eq hu.2

/-- The uniquely determined Euler knots for the fixed source data. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) :
    Fin (N + 1) → d.V := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_euler_exists_unique hn d epsilon he N hN)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_relation {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he N hN) :=
  (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_euler_exists_unique hn d epsilon he N hN)).1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_eq {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u) :
    u = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he N hN :=
  (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_euler_exists_unique hn d epsilon he N hN)).2 u hu

/-- The uniquely characterized CData knot family agrees with the family for
the adapted evolution data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he N hN =
      PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn
        (↑d : PParabolic.RotheData n p) epsilon he N hN := by
  exact PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_eq hn
    (↑d : PParabolic.RotheData n p) epsilon he N hN
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he N hN)
    ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerC6Relation_toEvolutionData d epsilon he N hN
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he N hN)).mp
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_relation hn d epsilon he N hN))
end Wiener.Resolutivity.Obstacle
end
