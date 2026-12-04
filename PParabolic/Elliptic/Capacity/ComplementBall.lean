/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Analysis.Series.DyadicRadius
import Mathlib.Topology.MetricSpace.Bounded

/-! Geometry of intersections of set complements with closures of Euclidean balls centered at the origin. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic.Elliptic

/-- The closed-ball portion of the complement of `D` at the spatial origin. -/
def closedComplementBall {n : ℕ} (D : Set (PParabolic.Space n)) (r : ℝ) :
    Set (PParabolic.Space n) :=
  Dᶜ ∩ closure (PParabolic.euclideanBall r)

/-- For open `D`, the closed complement ball is compact, contained in
`{x | PParabolic.spatialLength x ≤ r}`, and nested as the radius grows. The
fixed dyadic radii are positive, and the closure of the origin-centered open
ball of radius `r` is contained in the origin-centered open ball of any radius
`R > r`. -/
theorem closed_complement_ball_properties {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (r : ℝ) (_hr : 0 < r) :
    IsCompact (closedComplementBall D r) ∧
      closedComplementBall D r ⊆ {x | PParabolic.spatialLength x ≤ r} ∧
      (∀ R : ℝ, r ≤ R → closedComplementBall D r ⊆ closedComplementBall D R) ∧
      (∀ k : ℕ, 0 < PParabolic.Analysis.dyadicRadius k) ∧
      (∀ R : ℝ, r < R →
        closure (PParabolic.euclideanBall (n := n) r) ⊆
          PParabolic.euclideanBall (n := n) R) := by
  have hlength : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosedBall :
      closure (PParabolic.euclideanBall (n := n) r) ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} := by
    apply closure_minimal
    · intro x hx
      change PParabolic.spatialLength x < r at hx
      exact hx.le
    · exact isClosed_le hlength continuous_const
  have hclosed : IsClosed (closedComplementBall D r) := by
    change IsClosed (Dᶜ ∩ closure (PParabolic.euclideanBall r))
    exact hD.isClosed_compl.inter isClosed_closure
  have hbounded : Bornology.IsBounded (closedComplementBall D r) := by
    apply (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).closure.subset
    intro x hx
    exact hx.2
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hclosedBall hx.2
  · intro R hR x hx
    change x ∈ Dᶜ ∩ closure (PParabolic.euclideanBall R)
    refine ⟨hx.1, closure_mono ?_ hx.2⟩
    intro y hy
    change PParabolic.spatialLength y < R
    exact lt_of_lt_of_le hy hR
  · intro k
    rw [PParabolic.Analysis.dyadicRadius]
    exact pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) k
  · intro R hR x hx
    change PParabolic.spatialLength x < R
    exact lt_of_le_of_lt (hclosedBall hx) hR

end PParabolic.Elliptic
