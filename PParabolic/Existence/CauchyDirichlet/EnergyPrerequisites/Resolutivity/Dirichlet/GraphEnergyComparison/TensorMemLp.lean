/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Existence.Reaction.SupplementTesting.Density
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- A smooth compact time factor times a fixed graph vector is an Lp path. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_tensor_memLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (a b : ℝ) (z : X) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => θ t.val • z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨C,hC⟩ := hθ.continuous.bounded_above_of_compact_support hcθ
  apply MemLp.of_bound (((hθ.continuous.comp continuous_subtype_val).aestronglyMeasurable).smul_const z) (C*‖z‖)
  filter_upwards with t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC t.val) (norm_nonneg z)
end Wiener.Resolutivity.Dirichlet
end
