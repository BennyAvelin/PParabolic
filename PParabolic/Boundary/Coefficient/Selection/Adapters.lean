module

import PParabolic.Boundary.Selection.FiniteSelection
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import Mathlib.Tactic

/-!
# Intrinsic selection for coefficient fields

The operator-free selection in `lem:selection` uses the clock and radius
of `def:wiener`. Strict closure nesting supplies the geometric step at
`prop:saturation` for both receiving windows.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace PParabolic.Coefficient.Internal

/-- The dyadic clock of `def:wiener` in the real-power form used by `lem:selection`. -/
theorem intrinsicTime_eq_rpow (j : ℕ) :
    intrinsicTime j = (2 : ℝ) ^ (-(j : ℝ)) := by
  simp [intrinsicTime, Real.rpow_neg, Real.rpow_natCast, inv_pow]

/-- Apply `lem:selection` with the radii of `def:wiener`. -/
theorem select_intrinsic_trials (p : Exponent) (hp : p.val ≠ 2) (σ : ℝ) (hσ : 1 < σ)
    (lowerBound : ℤ) :
    ∃ m : ℕ, 0 < m ∧ lowerBound < (m : ℤ) ∧
      ∀ (a : ℝ) (I : Finset ℕ) (q : ℕ → ℝ),
      (∀ j ∈ I, 0 < q j ∧ q j ≤ a) →
      let r : ℕ → ℝ := fun j => (q j ^ (p.val - 2) * intrinsicTime j) ^ (1 / p.val)
      ∃ (N : ℕ) (indices : Fin N → ℕ),
      StrictMono indices ∧ (∀ k, indices k ∈ I) ∧
      (∀ u v : Fin N, v.val = u.val + 1 →
        m ≤ indices v - indices u ∧ r (indices v) ≤ σ⁻¹ * r (indices u)) ∧
      (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ k : Fin N, q (indices k) := by
  obtain ⟨m, hm, hB, hsel⟩ :=
    exists_sparse_intrinsic_selection p.val p.one_lt hp σ hσ lowerBound
  refine ⟨m, hm, hB, ?_⟩
  intro a I q hq r
  exact hsel a I q r hq
    (fun j hj => (Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) (hq j hj).1).2.1)
    (fun j hj =>
      (Equation.Internal.Sufficiency.intrinsic_radius_identity p j (q j) (hq j hj).1).2.2.trans
        (intrinsicTime_eq_rpow j))

/-- The dyadic-clock ratio of the selected indices in `lem:selection`. -/
theorem intrinsicTime_le_mul_of_gap {j k m : ℕ} (hm : 0 < m) (hgap : m ≤ k - j) :
    intrinsicTime k ≤ (2 : ℝ)⁻¹ ^ m * intrinsicTime j := by
  have hjk : j + m ≤ k := by omega
  calc
    intrinsicTime k ≤ intrinsicTime (j + m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
    _ = _ := by simp only [intrinsicTime, pow_add, mul_comm]

/-- Strict nesting of the next reference closure inside the open receiver in `prop:saturation`. -/
theorem closure_intrinsicCylinder_subset_receiver {n : ℕ}
    (L b cMinus cPlus rj rk : ℝ) (hs : 8 * L * rk < b * rj)
    {j k m : ℕ} (hm : 0 < m) (hgap : m ≤ k - j)
    (htMinus : 5 * (2 : ℝ)⁻¹ ^ m < cMinus) (htPlus : (2 : ℝ)⁻¹ ^ m < cPlus) :
    closure (euclideanBall (n := n) (8 * L * rk) ×ˢ Ioo (-5 * intrinsicTime k) (intrinsicTime k)) ⊆
      euclideanBall (b * rj) ×ˢ Ioo (-cMinus * intrinsicTime j) (cPlus * intrinsicTime j) := by
  have htk : 0 < intrinsicTime k := by unfold intrinsicTime; positivity
  have htj : 0 < intrinsicTime j := by unfold intrinsicTime; positivity
  have hclosed : closure (euclideanBall (n := n) (8 * L * rk)) ⊆
      {x | spatialLength x ≤ 8 * L * rk} :=
    closure_minimal (fun _ hx => (show spatialLength _ < 8 * L * rk from hx).le)
      (isClosed_le Analysis.continuous_spatialLength continuous_const)
  have ht := intrinsicTime_le_mul_of_gap hm hgap
  have hleft := mul_lt_mul_of_pos_right htMinus htj
  have hright := mul_lt_mul_of_pos_right htPlus htj
  rw [closure_prod_eq, closure_Ioo (by linarith : -5 * intrinsicTime k < intrinsicTime k).ne]
  intro z hz
  exact ⟨(hclosed hz.1).trans_lt hs,
    by linarith only [hz.2.1, ht, hleft], by linarith only [hz.2.2, ht, hright]⟩

/-- Apply `lem:selection` with the strict closure nesting used in `prop:saturation`. -/
theorem select_nested_intrinsic_trials {n : ℕ} (p : Exponent) (hp : p.val ≠ 2)
    (L b cMinus cPlus : ℝ) (hL : 0 < L) (hb : 0 < b)
    (hMinus : 0 < cMinus) (hPlus : 0 < cPlus) (lowerBound : ℕ) :
    ∃ m : ℕ, 0 < m ∧ lowerBound ≤ m ∧
      ∀ (a : ℝ) (I : Finset ℕ) (q : ℕ → ℝ), (∀ j ∈ I, 0 < q j ∧ q j ≤ a) →
      let r : ℕ → ℝ := fun j => (q j ^ (p.val - 2) * intrinsicTime j) ^ (1 / p.val)
      ∃ (N : ℕ) (indices : Fin N → ℕ),
        StrictMono indices ∧ (∀ k, indices k ∈ I) ∧
        (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ (∑ k : Fin N, q (indices k)) ∧
        (∀ u v : Fin N, v.val = u.val + 1 → m ≤ indices v - indices u ∧
          closure (euclideanBall (n := n) (8 * L * r (indices v)) ×ˢ
            Ioo (-5 * intrinsicTime (indices v)) (intrinsicTime (indices v))) ⊆
          euclideanBall (b * r (indices u)) ×ˢ
            Ioo (-cMinus * intrinsicTime (indices u)) (cPlus * intrinsicTime (indices u))) := by
  let σ : ℝ := max 2 (16 * L / b)
  have hσ : 1 < σ := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hσpos : 0 < σ := zero_lt_one.trans hσ
  have hσb : 16 * L ≤ σ * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  have htend : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (lt_min (div_pos hMinus (by norm_num : (0 : ℝ) < 5)) hPlus)))
  obtain ⟨m, hm, hmlt, hsel⟩ :=
    select_intrinsic_trials p hp σ hσ ((max M lowerBound : ℕ) : ℤ)
  have hmax : max M lowerBound ≤ m := by exact_mod_cast hmlt.le
  have hclock := hM m ((le_max_left _ _).trans hmax)
  refine ⟨m, hm, (le_max_right _ _).trans hmax, ?_⟩
  intro a I q hq r
  obtain ⟨N, indices, hmono, hmem, hpair, hgain⟩ := hsel a I q hq
  refine ⟨N, indices, hmono, hmem, hgain, ?_⟩
  intro u v huv
  obtain ⟨hgap, hrad⟩ := hpair u v huv
  have hru : 0 < r (indices u) :=
    (Equation.Internal.Sufficiency.intrinsic_radius_identity p _ _ (hq _ (hmem u)).1).2.1
  have hhalf : 8 * L * σ⁻¹ ≤ b / 2 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hσpos).2
    calc
      8 * L ≤ σ * b / 2 := by linarith only [hσb]
      _ = b / 2 * σ := by ring
  have hsp : 8 * L * r (indices v) < b * r (indices u) := by
    calc
      _ ≤ 8 * L * (σ⁻¹ * r (indices u)) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = (8 * L * σ⁻¹) * r (indices u) := by ring
      _ ≤ (b / 2) * r (indices u) := mul_le_mul_of_nonneg_right hhalf hru.le
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hru
  have hminus : 5 * (2 : ℝ)⁻¹ ^ m < cMinus := by
    have H := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp (hclock.trans_le (min_le_left _ _))
    simpa only [mul_comm] using H
  exact ⟨hgap, closure_intrinsicCylinder_subset_receiver L b cMinus cPlus _ _ hsp hm hgap
    hminus (hclock.trans_le (min_le_right _ _))⟩

/-- The retained-weight estimate of `lem:selection` reaches the height in `prop:saturation`. -/
theorem selected_weight_exceeds {m N : ℕ} (hm : 0 < m) (I : Finset ℕ) (q : ℕ → ℝ)
    (indices : Fin N → ℕ) (α B : ℝ) (hα : 0 ≤ α)
    (hgain : (1 / (2 * (m : ℝ))) * (∑ j ∈ I, q j) ≤ ∑ k : Fin N, q (indices k))
    (hlarge : 2 * (m : ℝ) * B < ∑ j ∈ I, α * q j) :
    B < ∑ k : Fin N, α * q (indices k) := by
  have hmpos : 0 < 2 * (m : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr hm)
  rw [← Finset.mul_sum] at hlarge ⊢
  calc
    B < (α * ∑ j ∈ I, q j) / (2 * (m : ℝ)) :=
      (lt_div_iff₀ hmpos).2 (by simpa only [mul_comm B] using hlarge)
    _ = α * ((1 / (2 * (m : ℝ))) * ∑ j ∈ I, q j) := by
      simp only [div_eq_mul_inv, one_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain hα

end PParabolic.Coefficient.Internal
