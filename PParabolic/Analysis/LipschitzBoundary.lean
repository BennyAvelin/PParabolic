/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import Mathlib.Topology.MetricSpace.Lipschitz
namespace Wiener
end Wiener


/-!
# Local Lipschitz graphs

A boundary neighborhood is a strict epigraph over the plane orthogonal to a
unit vector. The radius, direction and Lipschitz constant may depend on the
boundary point. Openness and boundedness are separate geometric conditions.
-/

@[expose] public section

open scoped NNReal

namespace Wiener

/-- Projection to the hyperplane perpendicular to a unit direction.
The formula is defined for every direction; orthogonality uses the unit hypothesis. -/
noncomputable def _root_.PParabolic.Analysis.Internal.tangentialPart {n : ℕ} (e z : PParabolic.HilbertVec n) : PParabolic.HilbertVec n :=
  z - inner ℝ e z • e

/-- A domain has locally Lipschitz graph boundary, with the interior on one side.
Only the restriction of `g` to the plane perpendicular to `e` is evaluated.
No openness, connectedness, uniform chart data or analytic theorem is included. -/
def _root_.PParabolic.Analysis.HasLipschitzBoundary {n : ℕ} (D : Set (PParabolic.Space n)) : Prop :=
  ∀ x ∈ frontier D,
    ∃ r : ℝ, 0 < r ∧
      ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
        ∃ K : ℝ≥0, ∃ g : PParabolic.HilbertVec n → ℝ,
          LipschitzWith K g ∧ g 0 = 0 ∧
            ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
              (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
                inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)))

/-- The defining projection has no component in its unit normal direction. -/
theorem _root_.PParabolic.Analysis.Internal.inner_tangentialPart {n : ℕ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    (z : PParabolic.HilbertVec n) : inner ℝ e (PParabolic.Analysis.Internal.tangentialPart e z) = 0 := by
  rw [PParabolic.Analysis.Internal.tangentialPart, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

end Wiener
