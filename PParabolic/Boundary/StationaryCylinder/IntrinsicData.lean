/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Scaling.IntrinsicGeometry

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace PParabolic

/-- The intrinsic test data for the stationary cylinder `D ×ˢ Ioo (-1) 1`.

Source (manuscript, `sec:g-rough-sec`) and (manuscript, `def:wiener`),
with the degenerate parameter range specified in the geometric examples
(manuscript, `sec:g-examples`). -/
def stationaryCylinderIntrinsicData {n : ℕ} (p : Exponent) (hp : 2 < p.val)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D) :
    IntrinsicData n p where
  theta := D ×ˢ Ioo (-1 : ℝ) 1
  scale := L
  threshold := Cstar
  isOpen := hD.prod isOpen_Ioo
  isBounded := hDb.prod (Metric.isBounded_Ioo (-1 : ℝ) 1)
  zero_mem_frontier := by
    rw [frontier_prod_eq]
    exact Or.inr ⟨h0, subset_closure (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩
  four_lt_scale := hL
  threshold_pos := hC
  singular_scale := fun h => False.elim (lt_asymm hp h)

end PParabolic
