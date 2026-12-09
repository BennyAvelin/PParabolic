/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Evolution.HomogeneousSemigroup

/-! Coherence properties of the selected homogeneous semigroup for the
capacity time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.Internal.TierC.CapacityTimeSlice

/-- Coefficient-one contraction, the strong initial trace, strong time
continuity, and the restart identity for the selected homogeneous evolution.
 (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
theorem contraction_coherence {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (T : ℝ) :
    (∀ g : PParabolic.FunctionSpaces.ValueLp D.carrier,
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T ⟨0, by norm_num⟩ g = g) ∧
    (∀ g : PParabolic.FunctionSpaces.ValueLp D.carrier,
      Continuous (fun τ => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g)) ∧
    (∀ (τ : Set.Ici (0 : ℝ))
      (f g : PParabolic.FunctionSpaces.ValueLp D.carrier),
      ‖PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f -
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g‖ ≤ ‖f - g‖) ∧
    (∀ (s t : Set.Ici (0 : ℝ)) (g : PParabolic.FunctionSpaces.ValueLp D.carrier),
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨s.val + t.val, by change 0 ≤ s.val + t.val; exact add_nonneg s.property t.property⟩ g =
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T + s.val) t
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact PParabolic.Equation.Evolution.homogeneousSemigroup_zero hn p hp D T g
  · intro g
    exact PParabolic.Equation.Evolution.continuous_homogeneousSemigroup hn p hp D T g
  · intro τ f g
    exact PParabolic.Equation.Evolution.norm_homogeneousSemigroup_sub_le hn p hp D T τ f g
  · intro s t g
    exact PParabolic.Equation.Evolution.homogeneousSemigroup_add hn p hp D T s t g

end PParabolic.Internal.TierC.CapacityTimeSlice
