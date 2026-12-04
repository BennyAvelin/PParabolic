/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FixedData
import PParabolic.Existence.Rothe.EulerUniqueSteps
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The generic Euler equations determine one knot sequence. -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace Wiener.Existence.Rothe

/-- The Euler equations for the generic source data have a unique solution. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6_euler_exists_unique {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃! u : Fin (N + 1) → d.V,
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u := by
  obtain ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, hfamily⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.c6ExtractEuler d
  obtain ⟨u, hu, _⟩ := hfamily epsilon he N hN
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact (PParabolic.Existence.Internal.Existence.Rothe.euler_family_unique d epsilon he N hN u v
    (hu.initial_eq.trans hv.initial_eq.symm) hu.cell_eq hv.cell_eq).symm

/-- The uniquely determined Euler knots for the generic source data. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) : Fin (N + 1) → d.V :=
  Classical.choose (PParabolic.Existence.Internal.Existence.Rothe.c6_euler_exists_unique hn d epsilon he N hN)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_relation {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he N hN) :=
  (Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.c6_euler_exists_unique hn d epsilon he N hN)).1

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_eq {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hu : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u) :
    u = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he N hN :=
  (Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.c6_euler_exists_unique hn d epsilon he N hN)).2 u hu

end Wiener.Existence.Rothe
end
