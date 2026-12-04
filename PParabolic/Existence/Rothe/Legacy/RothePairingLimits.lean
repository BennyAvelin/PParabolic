/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Wiener.Resolutivity.Obstacle

/-- Replace the value of a scalar limit by an equal scalar. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_scalar_limit_of_eq {a b : ℝ} (x : ℕ → ℝ)
    (h : a = b) (hx : Tendsto x atTop (𝓝 a)) : Tendsto x atTop (𝓝 b) := by
  subst b
  exact hx

/-- Identify a scalar pairing almost everywhere through a continuous representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_ae_pairing_of_rep {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure α) (x y : α → H) (v : H) (g : α → ℝ)
    (hxy : x =ᵐ[μ] y) (hyg : ∀ t, inner ℝ (y t) v = g t) :
    (fun t => inner ℝ (x t) v) =ᵐ[μ] g := by
  filter_upwards [hxy] with t ht
  exact (congrArg (fun z : H => inner ℝ z v) ht).trans (hyg t)
end Wiener.Resolutivity.Obstacle
end
