/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Retaining the actual upper-time supremum when combining localized energy bounds. -/

public section
namespace Wiener.LocalEnergy.Caccioppoli

/-- A uniform endpoint-plus-full-cylinder bound gives exactly the supremum
plus the same full-cylinder energy. No endpoint term is discarded. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.iSup_add_le_of_forall {ι : Sort*} [Nonempty ι]
    (E : ι → ℝ) (G B : ℝ) (h : ∀ t, E t + G ≤ B) :
    (⨆ t, E t) + G ≤ B := by
  apply (le_sub_iff_add_le).mp
  exact ciSup_le (fun t => (le_sub_iff_add_le).mpr (h t))

/-- The two applications of the localized identity use the same RHS. The
full-cylinder and every-time estimates can be combined by enlarging the
p-only constant, independently of the endpoint attaining the supremum. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpoint_and_full_energy_le
    {E G P Q C p : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hE : E ≤ 2 * C * P + p * Q)
    (hG : G ≤ 2 * C * P + p * Q) :
    E + G ≤ (4 * C + 2 * p) * (P + Q) := by
  have hCP : 0 ≤ 4 * C * Q := mul_nonneg (mul_nonneg (by norm_num) hC) hQ
  have hpP : 0 ≤ 2 * p * P := mul_nonneg (mul_nonneg (by norm_num) hp) hP
  linarith only [hE, hG, hCP, hpP]

end Wiener.LocalEnergy.Caccioppoli
