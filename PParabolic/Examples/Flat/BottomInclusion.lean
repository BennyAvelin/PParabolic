/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Tactic.Linarith
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples


public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Set
open scoped Topology

private theorem closure_euclideanBall_radius_bound {n : ℕ} (r : ℝ) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ {x | PParabolic.spatialLength x ≤ r} := by
  have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  apply closure_minimal
  · intro x hx
    change PParabolic.spatialLength x < r at hx
    exact hx.le
  · exact isClosed_le hcont continuous_const

/-- In the initial-bottom example, the entire past band belongs to the complement;
the half-radius centered ball also fits strictly inside the intrinsic ball.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.flat_bottom_inclusion {n : ℕ} (p : PParabolic.Exponent)
    (data : PParabolic.IntrinsicData n p)
    (hTheta : data.theta = PParabolic.euclideanBall (n := n) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∀ j : ℕ, 1 ≤ j → ∀ q : ℝ, ∀ hq : 0 < q,
      (closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆ data.thetaᶜ) ∧
      PParabolic.intrinsicTestSet data j q hq =
        closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ∧
      closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq / 2)) ⊆
        PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
      closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq / 2)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
          PParabolic.intrinsicTestSet data j q hq := by
  intro j hj q hq
  let r : ℝ := PParabolic.intrinsicRadius p j q hq
  let s : ℝ := PParabolic.intrinsicTime j
  let slab : Set (PParabolic.Space n × ℝ) :=
    closure (PParabolic.euclideanBall (n := n) r) ×ˢ Icc (-4 * s) (-2 * s)
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hslabComplement : slab ⊆ data.thetaᶜ := by
    intro z hz
    rcases hz with ⟨hx, ht⟩
    intro hzTheta
    have hzTheta' : z.1 ∈ PParabolic.euclideanBall (n := n) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 := by
      simpa only [hTheta, Set.mem_prod] using hzTheta
    have htneg : z.2 < 0 := by
      calc
        z.2 ≤ -2 * s := ht.2
        _ < 0 := by nlinarith [hs]
    exact (not_lt_of_ge (le_of_lt hzTheta'.2.1)) htneg
  have hK : PParabolic.intrinsicTestSet data j q hq = slab := by
    change data.thetaᶜ ∩ slab = slab
    ext z
    simp only [Set.mem_inter_iff]
    constructor
    · exact And.right
    · intro hz
      exact ⟨hslabComplement hz, hz⟩
  have hhalf : closure (PParabolic.euclideanBall (n := n) (r / 2)) ⊆
      PParabolic.euclideanBall (n := n) r := by
    intro x hx
    have hxlen := Wiener.Examples.closure_euclideanBall_radius_bound (n := n) (r / 2) hx
    change PParabolic.spatialLength x < r
    exact lt_of_le_of_lt hxlen (by linarith)
  refine ⟨hslabComplement, ?_, hhalf, ?_⟩
  · simpa [r, s, slab] using hK
  · intro z hz
    rcases hz with ⟨hx, ht⟩
    rw [hK]
    exact ⟨subset_closure (hhalf hx), ht⟩

end Wiener.Examples
end
