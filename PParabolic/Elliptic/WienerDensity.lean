/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.EllipticCapacity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace PParabolic.Elliptic

/-- The homogeneous elliptic Wiener density at dyadic radius `2⁻ᵏ`.

Source (manuscript, `eq:g-rough-dyadic-density`), with the capacity
convention (manuscript, `def:elliptic-capacity`). -/
noncomputable def wienerDensity {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (k : ℕ) : ℝ :=
  let r : ℝ := (2 : ℝ)⁻¹ ^ k
  let H := Dᶜ ∩ closure (euclideanBall r)
  have hH : IsCompact H :=
    (Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure.of_isClosed_subset
      (hD.isClosed_compl.inter isClosed_closure) inter_subset_right
  ((GeneralReference.ellipticCapacity p hp univ isOpen_univ H hH (subset_univ H)).toReal /
    r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1))

end PParabolic.Elliptic
