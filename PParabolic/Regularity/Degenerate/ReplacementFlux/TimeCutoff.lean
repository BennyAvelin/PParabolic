/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Power.Extension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set
namespace Wiener.Necessity

/-- A genuine C1 bottom-collared time power. Its source formula holds after
2*delta, and the collar removes the initial primitive without changing data. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_collared_time_power (b T gamma delta : ℝ)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    ∃ a : ℝ → ℝ, ContDiff ℝ 1 a ∧
      (∀ t, t ≤ b+delta → a t = 0) ∧
      (∀ t ∈ Icc b T, 0 ≤ a t ∧ a t ≤ (t-b)^gamma) ∧
      (∀ t ∈ Icc (b+2*delta) T, a t = (t-b)^gamma) := by
  obtain ⟨J,G,A,hJ,hG,hmono,hconv,hA,hbound,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension hgamma (le_max_left 1 ((T-b)/delta))
  let a : ℝ → ℝ := fun t => Real.smoothTransition ((t-b-delta)/delta) *
    (delta^gamma * G ((t-b)/delta))
  have hzero (t : ℝ) (ht : t ≤ b+delta) : a t = 0 := by
    dsimp only [a]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdelta.le)]
    exact zero_mul _
  have heq (t : ℝ) (ht : b+delta ≤ t) (htT : t ≤ T) :
      delta^gamma * G ((t-b)/delta) = (t-b)^gamma := by
    have h1 : 1 ≤ (t-b)/delta := (le_div_iff₀ hdelta).mpr (by linarith)
    have h2 : (t-b)/delta ≤ max 1 ((T-b)/delta) :=
      (div_le_div_of_nonneg_right (by linarith : t-b ≤ T-b) hdelta.le).trans (le_max_right _ _)
    rw [(hagree _ ⟨h1,h2⟩).2.1, ← Real.mul_rpow hdelta.le (by positivity : 0 ≤ (t-b)/delta)]
    congr 1
    field_simp
  refine ⟨a,?_,hzero,?_,?_⟩
  · have hx : ContDiff ℝ 1 (fun t : ℝ => (t-b-delta)/delta) :=
      ((contDiff_id.sub contDiff_const).sub contDiff_const).div_const delta
    have hy : ContDiff ℝ 1 (fun t : ℝ => (t-b)/delta) :=
      (contDiff_id.sub contDiff_const).div_const delta
    have hz : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hz.comp hx).mul
      (contDiff_const.mul (hG.comp hy))
  · intro t ht
    by_cases hc : t ≤ b+delta
    · rw [hzero t hc]
      exact ⟨le_rfl,Real.rpow_nonneg (by linarith [ht.1]) _⟩
    · have htpos : 0 ≤ t-b := by linarith [ht.1]
      dsimp only [a]
      rw [heq t (le_of_lt (lt_of_not_ge hc)) ht.2]
      exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.rpow_nonneg htpos _),
        mul_le_of_le_one_left (Real.rpow_nonneg htpos _) (Real.smoothTransition.le_one _)⟩
  · intro t ht
    dsimp only [a]
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hdelta).mpr (by linarith [ht.1])), one_mul]
    exact heq t (by linarith [ht.1]) ht.2
end Wiener.Necessity
