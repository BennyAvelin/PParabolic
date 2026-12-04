/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import Mathlib.MeasureTheory.Function.L2Space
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

/-- The source L² path pairing is the integral of the same lift and test. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lift_graph_pairing {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (F : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F (x,t.val))
    (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
    (hz : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) =
      ∫ x, F (x,t.val) * φ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU t,hz] with x hu hz'
  simp only [RCLike.inner_apply,conj_trivial,hu,hz',mul_comm]
end Wiener.Resolutivity.Dirichlet
end
