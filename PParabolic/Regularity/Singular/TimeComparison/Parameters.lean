/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The literal time-comparison amplitude and dilation identities. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.time_amplitude_parameters {p t τ : ℝ} (hp : p < 2)
    (ht : 0 < t) (htτ : t ≤ τ) :
    let A := (τ/t)^(1/(2-p))
    1 ≤ A ∧ 0 < A^(p-2) ∧ A^(p-2) ≤ 1 ∧ A^(p-2)*τ = t ∧
      A*A^(p-2) = A^(p-1) := by
  dsimp only
  have hτ : 0 < τ := ht.trans_le htτ
  have hr : 1 ≤ τ/t := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htτ)
  have hr0 : 0 < τ/t := div_pos hτ ht
  have hδ : 0 < 1/(2-p) := one_div_pos.mpr (sub_pos.mpr hp)
  have hA1 := Real.one_le_rpow hr hδ.le
  have hA0 : 0 < (τ/t)^(1/(2-p)) := Real.rpow_pos_of_pos hr0 _
  have hpow : ((τ/t)^(1/(2-p)))^(p-2) = t/τ := by
    have he : 1/(2-p)*(p-2) = (-1:ℝ) := by field_simp [(sub_pos.mpr hp).ne']; ring
    rw [← Real.rpow_mul hr0.le, he, Real.rpow_neg_one, inv_div]
  refine ⟨hA1, Real.rpow_pos_of_pos hA0 _,
    Real.rpow_le_one_of_one_le_of_nonpos hA1 (sub_nonpos.mpr hp.le), ?_, ?_⟩
  · rw [hpow, div_mul_cancel₀ _ hτ.ne']
  · calc
      _ = ((τ/t)^(1/(2-p)))^(1:ℝ) * ((τ/t)^(1/(2-p)))^(p-2) := by rw [Real.rpow_one]
      _ = ((τ/t)^(1/(2-p)))^(1+(p-2)) := (Real.rpow_add hA0 _ _).symm
      _ = _ := by congr 1; ring

end Wiener.LocalEnergy.Singular
