/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

namespace Internal

-- BEGIN SIGNED COMMAND
/-- The compact intrinsic trial and its reference cylinder at the positive paper index. -/
def intrinsicCapacityData (p : Exponent) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j})
    (q : ℝ) (hq : 0 < q) (_hqa : q ≤ a) : PParabolic.CapacityDatum n := by
  let s := intrinsicTime j.val
  let r := intrinsicRadius p j.val q hq
  have hgeometry := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq
  have hs : 0 < s := hgeometry.1
  have hr : 0 < r := hgeometry.2.1
  have hLpos : 0 < L := by linarith
  have hfactor : 1 < 8 * L := by linarith
  have hball : closure (euclideanBall (n := n) r) ⊆ euclideanBall (8 * L * r) := by
    have hclosure : closure (euclideanBall (n := n) r) ⊆ {x | spatialLength x ≤ r} :=
      closure_minimal (fun _ hx => (show spatialLength _ < r from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const)
    intro x hx
    change spatialLength x < 8 * L * r
    exact (show spatialLength x ≤ r from hclosure hx).trans_lt (lt_mul_of_one_lt_left hr hfactor)
  refine
    { radius := 8 * L * r
      bottom := -5 * s
      top := s
      height := a
      compactSet := Θᶜ ∩ (closure (euclideanBall r) ×ˢ Icc (-4 * s) (-2 * s))
      radius_pos := mul_pos (mul_pos (by norm_num) hLpos) hr
      bottom_lt_top := by linarith
      height_pos := ha
      isCompact := ?_
      subset := ?_ }
  · exact ((Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure.prod
        isCompact_Icc).of_isClosed_subset
      (hΘ.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)) inter_subset_right
  · intro z hz
    obtain ⟨_, hx, ht₁, ht₂⟩ := hz
    exact ⟨hball hx, by linarith, by linarith⟩
-- END SIGNED COMMAND

end Internal

end PParabolic.Coefficient
