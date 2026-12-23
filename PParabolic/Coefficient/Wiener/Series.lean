/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm
import PParabolic.Coefficient.Wiener.Statements
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization

/-! Finite-prefix invariance and reciprocal height tests for the coefficient Wiener series. -/

public section

set_option autoImplicit false

open Filter
open scoped BigOperators

namespace PParabolic.Coefficient.Internal

/-- Positive-index real series with the same tail diverge to `+∞` simultaneously. -/
theorem diverges_wiener_series_congr_tail (f g : {j : ℕ // 0 < j} → ℝ)
    (h : ∀ᶠ j : ℕ in atTop, ∀ hj : 0 < j, f ⟨j, hj⟩ = g ⟨j, hj⟩) :
    DivergesWienerSeries f ↔ DivergesWienerSeries g := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  let term (u : {j : ℕ // 0 < j} → ℝ) (k : ℕ) := u ⟨k + 1, Nat.succ_pos k⟩
  let partialSum (u : {j : ℕ // 0 < j} → ℝ) (N : ℕ) := ∑ k ∈ Finset.range N, term u k
  let tailSum (N : ℕ) := ∑ k ∈ Finset.Ico K (N + K), term f k
  have diverges_iff_tail (u : {j : ℕ // 0 < j} → ℝ)
      (hu : ∀ k, K ≤ k → term u k = term f k) :
      DivergesWienerSeries u ↔ Tendsto tailSum atTop atTop := by
    change Tendsto (partialSum u) atTop atTop ↔ _
    rw [← tendsto_add_atTop_iff_nat (f := partialSum u) K]
    have hsplit : (fun N => partialSum u (N + K)) = (fun N => partialSum u K + tailSum N) := by
      funext N
      have hsum : (∑ k ∈ Finset.Ico K (N + K), term u k) = tailSum N :=
        Finset.sum_congr rfl fun k hk => hu k (Finset.mem_Ico.mp hk).1
      calc
        partialSum u (N + K) = partialSum u K + ∑ k ∈ Finset.Ico K (N + K), term u k :=
          (Finset.sum_range_add_sum_Ico (term u) (Nat.le_add_left K N)).symm
        _ = _ := congrArg (partialSum u K + ·) hsum
    rw [hsplit]
    exact (OrderIso.addLeft (partialSum u K)).tendsto_atTop_iff
  have hg : ∀ k, K ≤ k → term g k = term f k := by
    intro k hk
    exact (hK (k + 1) (hk.trans (Nat.le_succ k)) (Nat.succ_pos k)).symm
  exact (diverges_iff_tail f (fun _ _ => rfl)).trans (diverges_iff_tail g hg).symm

private theorem diverges_wiener_series_const_mul_iff (c : ℝ) (hc : 0 < c)
    (f : {j : ℕ // 0 < j} → ℝ) :
    DivergesWienerSeries (fun j => c * f j) ↔ DivergesWienerSeries f := by
  simpa only [DivergesWienerSeries, Finset.mul_sum] using
    (tendsto_const_mul_atTop_of_pos (l := atTop)
      (f := fun N : ℕ => ∑ k ∈ Finset.range N, f ⟨k + 1, Nat.succ_pos k⟩) hc)

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

private theorem scaled_potential_term_mono {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (j : {j : ℕ // 0 < j}) :
    a * potentialWienerTerm hn p hp ν Λ ν₁ A Θ hΘ a ha j ≤
      b * potentialWienerTerm hn p hp ν Λ ν₁ A Θ hΘ b hb j := by
  let da := CapacityDatum.ofBall (potentialTestData p Θ hΘ a ha j.val)
  let db := CapacityDatum.ofBall (potentialTestData p Θ hΘ b hb j.val)
  let z := da.toReferenceCylinder.rayInclusion ⟨0, potential_origin_mem p Θ hΘ a ha j.val⟩
  have hψ (y : Space n × ℝ) : (compactObstacle da).function y ≤ (compactObstacle db).function y := by
    classical
    change (potentialTestSet p Θ j.val).indicator (fun _ => a) y ≤
      (potentialTestSet p Θ j.val).indicator (fun _ => b) y
    by_cases hy : y ∈ potentialTestSet p Θ j.val
    · simpa only [Set.indicator_of_mem hy] using hab
    · simp only [Set.indicator_of_notMem hy, le_refl]
  have horder : Internal.continuationReduction p A da z ≤
      Internal.continuationReduction p A db z :=
    balayage_mono (φ := compactObstacle da) (ψ := compactObstacle db) (fun y _ => hψ y) z
  have hreal (d : CapacityDatum n) (w : continuation d.domain d.bottom) :
      (compactPotential hn p hp ν Λ ν₁ A d w : EReal) = Internal.continuationReduction p A d w :=
    ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl w).1
  change a * (compactPotential hn p hp ν Λ ν₁ A da z / a) ≤
    b * (compactPotential hn p hp ν Λ ν₁ A db z / b)
  rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']
  exact EReal.coe_le_coe_iff.mp
    ((hreal da z).trans_le (horder.trans_eq (hreal db z).symm))

/-- Divergence of the potential Wiener series at all positive heights is equivalent to
divergence at the reciprocal positive natural heights. -/
theorem potential_reciprocal_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) :
    (∀ (a : ℝ) (ha : 0 < a),
      DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ hΘ a ha)) ↔
    (∀ (k : ℕ) (hk : 0 < k),
      DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ hΘ (1 / (k : ℝ))
        (by positivity))) := by
  constructor
  · intro h k hk
    exact h _ (by positivity)
  · intro h a ha
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
    have hpos : 0 < 1 / a := one_div_pos.mpr ha
    have hk0 : 0 < k := Nat.cast_pos.mp (hpos.trans hk)
    let b : ℝ := 1 / (k : ℝ)
    have hb : 0 < b := one_div_pos.mpr (Nat.cast_pos.mpr hk0)
    have hba : b ≤ a := by
      simpa only [b, one_div, inv_inv] using (one_div_lt_one_div_of_lt hpos hk).le
    have hscaled : DivergesWienerSeries
        (fun j => b * potentialWienerTerm hn p hp ν Λ ν₁ A Θ hΘ b hb j) :=
      (diverges_wiener_series_const_mul_iff b hb _).mpr (h k hk0)
    apply (diverges_wiener_series_const_mul_iff a ha _).mp
    exact tendsto_atTop_mono (fun _ => Finset.sum_le_sum fun j _ =>
      scaled_potential_term_mono hn p hp ν Λ ν₁ A Θ hΘ hb ha hba ⟨j + 1, Nat.succ_pos j⟩)
      hscaled

/-- At fixed test constants, the intrinsic Wiener term increases with the obstacle height. -/
theorem intrinsic_term_mono_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (Θ : Set (Space n × ℝ))
    (hΘ : IsOpen Θ) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) :
    ∀ j : {j : ℕ // 0 < j},
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ hΘ L Cstar hL hC a₁ ha₁ j ≤
        intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ hΘ L Cstar hL hC a₂ (ha₁.trans_le hle) j := by
  intro j
  have ha₂ := ha₁.trans_le hle
  unfold intrinsicWienerTerm
  apply csSup_le_csSup
  · refine ⟨a₂, ?_⟩
    rintro q (⟨_, hqa, _⟩ | hq)
    · exact hqa
    · rw [Set.mem_singleton_iff.mp hq]
      exact ha₂.le
  · exact ⟨0, Or.inr rfl⟩
  · rintro q (⟨hq, hqa, hstrict⟩ | hq)
    · have hqa₂ := hqa.trans hle
      let d₁ := CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ hΘ L hL a₁ ha₁ j q hq hqa)
      let d₂ := CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ hΘ L hL a₂ ha₂ j q hq hqa₂)
      have hcap := Internal.capacityMonoHeight hn p hp ν Λ ν₁ A d₁ d₂ rfl rfl
        (show d₁.height ≤ d₂.height from hle)
      exact Or.inl ⟨hq, hqa₂, hstrict.trans_le hcap⟩
    · exact Or.inr hq

/-- Divergence of the intrinsic Wiener series at every positive height is equivalent to
divergence at the reciprocal positive natural heights. -/
theorem intrinsic_reciprocal_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (Θ : Set (Space n × ℝ))
    (hΘ : IsOpen Θ) :
    (∀ (a : ℝ) (ha : 0 < a),
      DivergesWienerSeries (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha)) ↔
    (∀ (k : ℕ) (hk : 0 < k),
      DivergesWienerSeries (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ hΘ L Cstar hL hC
        (1 / (k : ℝ)) (by positivity))) := by
  constructor
  · intro h k hk
    exact h (1 / (k : ℝ)) (by positivity)
  · intro h a ha
    obtain ⟨k, hka⟩ := exists_nat_one_div_lt ha
    have hk : 0 < k.succ := Nat.succ_pos k
    have hle : 1 / (k.succ : ℝ) ≤ a := by
      simpa only [Nat.cast_succ] using hka.le
    exact tendsto_atTop_mono (fun _ => Finset.sum_le_sum fun j _ =>
      intrinsic_term_mono_height hn p hp ν Λ ν₁ A L Cstar hL hC Θ hΘ
        (1 / (k.succ : ℝ)) a (by positivity) hle ⟨j + 1, Nat.succ_pos j⟩) (h k.succ hk)


end PParabolic.Coefficient.Internal
