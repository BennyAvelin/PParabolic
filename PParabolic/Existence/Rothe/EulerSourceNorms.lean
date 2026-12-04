/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerSourceNormIdentities
public import PParabolic.Existence.Rothe.EulerEnergyCoreInterpolation
public import PParabolic.Existence.Rothe.EulerScheme
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source-time energy identities for the abstract Euler bar path. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceNormsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceNormsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The source-time energy identity in the source-line integral convention. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarEnergyIdentity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (∫ t, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  change (∫ t in Set.Ioo (0 : ℝ) d.T,
    ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val) = _
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphIntegral d N hN u

/-- A finite-step energy budget controls the source-time `Lᵖ` norm of the
Euler bar path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarXNormFromBudget {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (B : ℝ)
    (hB : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)‖ ≤ B ^ (1 / p.val) := by
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarXNormBound d N hN u B
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarEnergyIdentity]
  exact hB

end Wiener.Existence.Rothe
end
