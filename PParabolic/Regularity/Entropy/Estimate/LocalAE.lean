/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Adapters
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The actual countable interior-window cover of the open unit time interval. -/

public section
noncomputable section
open Set MeasureTheory Filter

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- AE information proved on every genuine interior window holds on the whole
open unit interval. The proof supplies a concrete countable cover; no global
trace sharing or global energy membership is a hidden premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_on_windows {Q : ℝ → Prop}
    (hQ : ∀ a c : ℝ, 0 < a → a < c → c < 1 →
      ∀ᵐ t ∂volume.restrict (Ioo a c), Q t) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Q t := by
  let S : ℕ → Set ℝ := fun m => Ioo (1 / ((m : ℝ)+3)) (1-1/((m : ℝ)+3))
  have hsmall (m : ℕ) : 1 / ((m : ℝ)+3) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith only [hm])
  have hpos (m : ℕ) : 0 < 1 / ((m : ℝ)+3) := by positivity
  have hcover : Ioo (0 : ℝ) 1 = ⋃ m, S m := by
    ext t
    constructor
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.mpr ht.2))
      have hm' : 1 / ((m : ℝ)+3) < min t (1-t) := by
        apply lt_of_le_of_lt _ hm
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      refine mem_iUnion.mpr ⟨m, ?_⟩
      change 1 / ((m : ℝ)+3) < t ∧ t < 1-1/((m : ℝ)+3)
      exact ⟨lt_of_lt_of_le hm' (min_le_left _ _), by
        have h := lt_of_lt_of_le hm' (min_le_right _ _)
        linarith only [h]⟩
    · intro ht
      obtain ⟨m, ht⟩ := mem_iUnion.mp ht
      change 1 / ((m : ℝ)+3) < t ∧ t < 1-1/((m : ℝ)+3) at ht
      exact ⟨(hpos m).trans ht.1, by linarith only [ht.2, hpos m]⟩
  rw [hcover]
  apply (ae_restrict_iUnion_iff S Q).mpr
  intro m
  apply hQ _ _ (hpos m)
  · have hs := hsmall m
    linarith only [hs]
  · linarith only [hpos m]

/-- Existing Time-subtype local statements feed the same literal cover. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_time_windows {Q : ℝ → Prop}
    (hQ : ∀ w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1},
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2, Q t.val) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Q t := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_on_windows
  intro a c ha hac hc
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp (hQ ⟨(a,c), ha, hac, hc⟩)

end Wiener.LocalEnergy.Entropy.Estimate
