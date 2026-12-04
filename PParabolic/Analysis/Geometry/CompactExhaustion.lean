/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean

/-! Compact inner cores exhaust compact subsets of bounded open domains. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open Set
open scoped Topology
/-- The fixed compact inner core. -/
def compactInnerCore {n : ℕ} (D : Set (PParabolic.Space n)) (m : ℕ) :
    Set (PParabolic.Space n) :=
  closure D ∩ {x | (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Metric.infDist x Dᶜ}

/-- In positive-dimensional coordinate space, a bounded set cannot be the
whole space. -/
theorem ne_univ_of_is_bounded_space {n : ℕ} (hn : 2 ≤ n)
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D) : D ≠ univ := by
  intro hD
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : PParabolic.Space n)
  have h0ball : (0 : PParabolic.Space n) ∈ Metric.ball 0 R := by
    apply hR
    simp [hD]
  have hRpos : 0 < R := by simpa using h0ball
  let i : Fin n := ⟨0, by omega⟩
  let y : PParabolic.Space n := fun _ => R + 1
  have hyball : y ∈ Metric.ball (0 : PParabolic.Space n) R := by
    apply hR
    simp [hD, y]
  have hcoord : R + 1 ≤ ‖y‖ := by
    have hi := norm_le_pi_norm y i
    have hyi : ‖y i‖ = R + 1 := by
      simp [y, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
    rw [hyi] at hi
    exact hi
  have hyNorm : ‖y‖ = dist y 0 := by simp [dist_eq_norm]
  change dist y 0 < R at hyball
  rw [← hyNorm] at hyball
  linarith

/-- Compact increasing inner cores exhaust compact subsets of the domain, and
the points omitted from each core lie within its defining radius of the
frontier. -/
theorem compact_inner_core_exhausts {n : ℕ} (hn : 2 ≤ n)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    (∀ m, IsCompact (PParabolic.Analysis.compactInnerCore D m)) ∧
    (∀ m, PParabolic.Analysis.compactInnerCore D m ⊆ PParabolic.Analysis.compactInnerCore D (m + 1)) ∧
    (∀ K, IsCompact K → K ⊆ D →
      ∃ m₀, ∀ m ≥ m₀, K ⊆ PParabolic.Analysis.compactInnerCore D m) ∧
    (∀ m x, x ∈ D → x ∉ PParabolic.Analysis.compactInnerCore D m →
      Metric.infDist x (frontier D) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  have hDne : D ≠ univ := PParabolic.Analysis.ne_univ_of_is_bounded_space hn D hDb
  have hDcompl : (Dᶜ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hcompl
    apply hDne
    have := congrArg (fun s : Set (PParabolic.Space n) => sᶜ) hcompl
    simpa using this
  have hcoreClosed (m : ℕ) : IsClosed (PParabolic.Analysis.compactInnerCore D m) := by
    unfold PParabolic.Analysis.compactInnerCore
    exact isClosed_closure.inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    refine ⟨hcoreClosed m, ?_⟩
    exact hDb.closure.subset inter_subset_left
  · intro m x hx
    change x ∈ closure D ∧
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Metric.infDist x Dᶜ at hx
    refine ⟨hx.1, ?_⟩
    change (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤ Metric.infDist x Dᶜ
    have hden : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ (m + 1))
    exact (one_div_le_one_div_of_le (by positivity) hden).trans hx.2
  · intro K hK hKD
    by_cases hKne : K.Nonempty
    · obtain ⟨x, hxK, hxMin⟩ :=
        hK.exists_isMinOn hKne (Metric.continuous_infDist_pt (Dᶜ)).continuousOn
      have hxD : x ∈ D := hKD hxK
      have hxnot : x ∉ closure (Dᶜ) := by
        rw [(hD.isClosed_compl).closure_eq]
        simpa using hxD
      have hxpos : 0 < Metric.infDist x Dᶜ :=
        (Metric.infDist_pos_iff_notMem_closure hDcompl).mp hxnot
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((Metric.infDist x Dᶜ)⁻¹)
      have hden : (Metric.infDist x Dᶜ)⁻¹ < ((m₀ : ℝ) + 1) := by
        exact lt_trans hm₀ (by norm_num)
      have hsmall :
          (1 : ℝ) / ((m₀ : ℝ) + 1) < Metric.infDist x Dᶜ := by
        have := one_div_lt_one_div_of_lt (inv_pos.mpr hxpos) hden
        simpa using this
      have hsmall' :
          (1 : ℝ) / ((m₀ + 1 : ℕ) : ℝ) < Metric.infDist x Dᶜ := by
        simpa [Nat.cast_add, Nat.cast_one] using hsmall
      refine ⟨m₀, ?_⟩
      intro m hm y hyK
      have hthreshold :
          (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((m₀ + 1 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (Nat.add_le_add_right hm 1)
      have hmin : Metric.infDist x Dᶜ ≤ Metric.infDist y Dᶜ := hxMin hyK
      refine ⟨subset_closure (hKD hyK), ?_⟩
      exact hthreshold.trans (hsmall'.le.trans hmin)
    · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      refine ⟨0, ?_⟩
      intro m hm x hx
      rw [hKempty] at hx
      exact False.elim hx
  · intro m x hxD hxnotcore
    have hxclosure : x ∈ closure D := subset_closure hxD
    have hxnotdist :
        ¬ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Metric.infDist x Dᶜ := by
      intro hxdist
      exact hxnotcore ⟨hxclosure, hxdist⟩
    have hdistlt :
        Metric.infDist x Dᶜ < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      lt_of_not_ge hxnotdist
    obtain ⟨y, hyfrontier, hydist⟩ :=
      exists_mem_frontier_infDist_compl_eq_dist hxD hDne
    have hfrontier : Metric.infDist x (frontier D) ≤ dist x y :=
      Metric.infDist_le_dist_of_mem hyfrontier
    rw [← hydist] at hfrontier
    exact hfrontier.trans_lt hdistlt
end PParabolic.Analysis

end
