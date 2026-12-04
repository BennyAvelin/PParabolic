/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Perron.API.IsRegularBoundaryPoint
public import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion

import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The intrinsic Wiener criterion with constants shared by reception and both height tests. -/

@[expose] public section

open Set
open scoped BigOperators Topology
noncomputable section
namespace PParabolic


/-- Structural constants, reception, and both intrinsic Wiener criteria on a common witness. -/
structure IntrinsicWienerCertificate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) where
  /-- The spatial reception scale. -/
  L : ℝ
  /-- The capacity threshold. -/
  Cstar : ℝ
  /-- The singular reception coefficient. -/
  c₀ : ℝ
  /-- The time reception factor. -/
  η : ℝ
  /-- The reception scale exceeds four. -/
  hL : 4 < L
  /-- The capacity threshold is positive. -/
  hC : 0 < Cstar
  /-- The singular range uses spatial scale eight. -/
  singular_L : p.val < 2 → L = 8
  /-- The singular coefficient is positive. -/
  c₀_pos : 0 < c₀
  /-- The singular coefficient is at most one. -/
  c₀_le_one : c₀ ≤ 1
  /-- The time factor is positive. -/
  η_pos : 0 < η
  /-- The time factor is less than one quarter. -/
  η_lt_quarter : η < 1/4
  /-- Capacitary reception holds with these constants. -/
  reception : CapacitaryReception hn p hp L Cstar c₀ η hL
  /-- The criterion at every positive height, uniformly over admissible domains. -/
  all_heights : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
    let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha)
  /-- The criterion at reciprocal positive integer heights on the same data. -/
  reciprocal_heights : ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
    let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity))

/-- The intrinsic criterion supplies a certificate uniformly over all admissible domains. -/
theorem intrinsicWienerCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) : Nonempty (IntrinsicWienerCertificate hn p hp) := by
  have divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
    classical
    unfold Analysis.Internal.Selection.DivergesNonnegativeSeries
    constructor
    · intro hdiv hsum
      apply hdiv
      refine ⟨∑' j, f j, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact hsum.sum_le_tsum _ (fun i _ => hf i)
    · intro hsum hbounded
      obtain ⟨C, hC⟩ := hbounded
      apply hsum
      apply summable_of_sum_range_le hf (c := f 0 + C)
      intro N
      have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
      have hn : 0 ∉ Finset.Icc 1 N := by simp
      rw [Finset.sum_insert hn] at hle
      exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))
  have omega_divergence_iff (T : IntrinsicData n p) (a : ℝ) (ha : 0 < a) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries
        (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) ↔
      ¬ Summable (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) := by
    apply divergence_iff_not_summable
    intro j
    change 0 ≤ sSup (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
      hn p hp T a ha j ∪ {0})
    have hB : BddAbove (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
        hn p hp T a ha j ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  have regular_iff (U : Set (Space n × ℝ)) (ζ : frontier U) :
      Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ζ ↔
        IsRegularBoundaryPoint p U ζ := Iff.rfl
  obtain ⟨L,Cstar,c₀,η,hL,hC,hLs,hc₀,hc₁,hη,hηq,hr,hcrit⟩ :=
    Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p hp
  refine ⟨⟨L,Cstar,c₀,η,hL,hC,hLs,hc₀,hc₁,hη,hηq,hr,?_,?_⟩⟩
  · intro Θ hΘ hbΘ hzero
    simpa only [intrinsicWienerTerm, omega_divergence_iff, regular_iff] using (hcrit Θ hΘ hbΘ hzero).1
  · intro Θ hΘ hbΘ hzero
    simpa only [intrinsicWienerTerm, omega_divergence_iff, regular_iff] using (hcrit Θ hΘ hbΘ hzero).2

/-- The certificate constants satisfy capacitary reception. -/
theorem IntrinsicWienerCertificate.reception_on_same_witness {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp) :
    CapacitaryReception hn p hp c.L c.Cstar c.c₀ c.η c.hL := c.reception

/-- Both height tests characterize regularity for the same intrinsic data. -/
theorem IntrinsicWienerCertificate.criteria_on_same_witness {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha)) ∧
    (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity))) :=
  ⟨c.all_heights Θ hΘ hbΘ hzero, c.reciprocal_heights Θ hΘ hbΘ hzero⟩

/-- Recombine reception and both criteria using the certificate constants. -/
theorem IntrinsicWienerCertificate.reconstruct_joint {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {hp : IsWienerExponent n p}
 (c : IntrinsicWienerCertificate hn p hp) :
 ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      CapacitaryReception hn p hp L Cstar c₀ η hL ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
      (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ (∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha))) ∧ (IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔ (∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity)))) := by
  exact ⟨c.L,c.Cstar,c.c₀,c.η,c.hL,c.hC,c.singular_L,c.c₀_pos,c.c₀_le_one,
    c.η_pos,c.η_lt_quarter,c.reception,fun Θ hΘ hbΘ hzero => c.criteria_on_same_witness Θ hΘ hbΘ hzero⟩

/-- Regularity is equivalent to divergence at every positive height for this certificate. -/
theorem wienerCriterion_intrinsic {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p hp T a ha) :=
  c.all_heights Θ hΘ hbΘ hzero

/-- Regularity is equivalent to divergence at reciprocal positive integer heights. -/
theorem wienerCriterion_intrinsic_reciprocal {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : IsWienerExponent n p} (c : IntrinsicWienerCertificate hn p hp)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    let T : IntrinsicData n p := ⟨Θ,c.L,c.Cstar,hΘ,hbΘ,hzero,c.hL,c.hC,c.singular_L⟩
    IsRegularBoundaryPoint p Θ ⟨0,hzero⟩ ↔
      ∀ k : ℕ, ∀ hk : 0 < k, ¬ Summable (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity)) :=
  c.reciprocal_heights Θ hΘ hbΘ hzero

namespace Capacity.Sufficiency

/-- (manuscript, `def:wiener`): The literal supremum of zero and the genuine
intrinsic admissible increments is bounded, bounds every admissible increment
from above, vanishes at index zero, and is below every nonnegative common upper
bound for those increments. -/
theorem intrinsic_wiener_term_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j ∧
      PParabolic.intrinsicWienerTerm hn p hp T a ha j ≤ a ∧
      PParabolic.intrinsicWienerTerm hn p hp T a ha 0 = 0 ∧
      (∀ q : ℝ,
        q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j →
          q ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j) ∧
      (∀ M : ℝ, 0 ≤ M →
        (∀ q : ℝ,
          q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j →
            q ≤ M) →
        PParabolic.intrinsicWienerTerm hn p hp T a ha j ≤ M) := by
  let A : ℕ → Set ℝ :=
    fun k => PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha k
  have hA_bound (k : ℕ) (q : ℝ) (hq : q ∈ A k) : q ≤ a := by
    change 1 ≤ k ∧ ∃ hq_pos : 0 < q, q ≤ a ∧ _ at hq
    exact hq.2.2.1
  have hA_zero : A 0 = ∅ := by
    ext q
    constructor
    · intro hq
      change 1 ≤ (0 : ℕ) ∧ _ at hq
      exact False.elim ((not_le_of_gt Nat.zero_lt_one) hq.1)
    · intro hq
      exact False.elim hq
  have hBdd : BddAbove (A j ∪ {0}) := by
    refine ⟨a, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact hA_bound j x hx
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact le_of_lt ha
  have hnonneg : 0 ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j := by
    change 0 ≤ sSup (A j ∪ {0})
    exact le_csSup hBdd (Or.inr (Set.mem_singleton 0))
  have hle_a : PParabolic.intrinsicWienerTerm hn p hp T a ha j ≤ a := by
    change sSup (A j ∪ {0}) ≤ a
    apply csSup_le (s := A j ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro x hx
    rcases hx with hx | hx
    · exact hA_bound j x hx
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact le_of_lt ha
  have hzero : PParabolic.intrinsicWienerTerm hn p hp T a ha 0 = 0 := by
    change sSup (A 0 ∪ {0}) = 0
    rw [hA_zero, Set.empty_union, csSup_singleton]
  have hmem : ∀ q : ℝ,
      q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j →
        q ≤ PParabolic.intrinsicWienerTerm hn p hp T a ha j := by
    intro q hq
    change q ≤ sSup (A j ∪ {0})
    exact le_csSup hBdd (Or.inl hq)
  have hmajorant : ∀ M : ℝ, 0 ≤ M →
      (∀ q : ℝ,
        q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j →
          q ≤ M) →
      PParabolic.intrinsicWienerTerm hn p hp T a ha j ≤ M := by
    intro M hM hqM
    change sSup (A j ∪ {0}) ≤ M
    apply csSup_le (s := A j ∪ {0}) ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro x hx
    rcases hx with hx | hx
    · exact hqM x hx
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact hM
  exact ⟨hnonneg, hle_a, hzero, hmem, hmajorant⟩

end Capacity.Sufficiency

end PParabolic
