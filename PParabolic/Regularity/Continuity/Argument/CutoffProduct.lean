/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
public import PParabolic.Regularity.Continuity.Argument.CompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Monotone compactly supported cutoffs from a compact exhaustion. -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Wiener.Resolutivity

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.exists_source_cutoff_products {n : ℕ} {Θ Q : Set (PParabolic.Space n × ℝ)}
    (hΘ : IsOpen Θ) (hΘQ : Θ ⊆ Q) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ), ∃ η : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ ρ : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, IsCompact (K j) ∧ K j ⊆ Θ) ∧ Monotone K ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, E ⊆ interior (K j)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (η j) ∧ HasCompactSupport (η j) ∧
        tsupport (η j) ⊆ Θ ∧ (∀ z, η j z ∈ Icc 0 1) ∧
        ∀ᶠ z in 𝓝ˢ (K j), η j z = 1) ∧
      (∀ j, ρ j = (fun z => 1 - ∏ i ∈ Finset.range j, (1 - η i z)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ρ j) ∧ HasCompactSupport (ρ j) ∧
        tsupport (ρ j) ⊆ Θ ∧ (∀ z, ρ j z ∈ Icc 0 1)) ∧
      Monotone ρ ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, ∀ᶠ z in 𝓝ˢ E,
        ∀ m, j ≤ m → ρ m z = 1) ∧
      (∀ j, tsupport (ρ j) ⊆ Q) := by
  classical
  obtain ⟨K, hK, hKΘ, hKmono, hKcover⟩ := PParabolic.Regularity.Internal.Resolutivity.exists_compact_exhaustion Θ hΘ
  have hcut (j : ℕ) : ∃ ηj : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ηj ∧ HasCompactSupport ηj ∧ tsupport ηj ⊆ Θ ∧
      (∀ z, ηj z ∈ Icc 0 1) ∧ ∀ᶠ z in 𝓝ˢ (K j), ηj z = 1 :=
    PParabolic.Regularity.Internal.Resolutivity.compact_cutoff (hK j) hΘ (hKΘ j)
  choose η hη using hcut
  let ρ : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j z => 1 - ∏ i ∈ Finset.range j, (1 - η i z)
  have hρstep (j : ℕ) (z : PParabolic.Space n × ℝ) : ρ (j+1) z =
      ρ j z + η j z * (1 - ρ j z) := by
    simp only [ρ, Finset.prod_range_succ]
    ring
  have hρformula (j : ℕ) :
      ρ j = fun z => 1 - ∏ i ∈ Finset.range j, (1 - η i z) := by
    funext z
    rfl
  have hρrec (j : ℕ) : ρ (j+1) = ρ j + η j * (1 - ρ j) := by
    funext z
    exact hρstep j z
  have hρsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ρ j) := by
    induction j with
    | zero => simpa [ρ] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)))
    | succ j ih =>
      rw [hρrec j]
      exact ih.add ((hη j).1.mul (contDiff_const.sub ih))
  have hρcompact (j : ℕ) : HasCompactSupport (ρ j) := by
    induction j with
    | zero =>
      have hz : (ρ 0 : PParabolic.Space n × ℝ → ℝ) = 0 := by
        funext z
        simp [ρ]
      rw [hz]
      exact HasCompactSupport.zero
    | succ j ih =>
      rw [hρrec j]
      exact ih.add ((hη j).2.1.mul_right)
  have hρsupport (j : ℕ) : tsupport (ρ j) ⊆ Θ := by
    induction j with
    | zero => simp [ρ]
    | succ j ih =>
      rw [hρrec j]
      exact (tsupport_add (ρ j) (η j * (1 - ρ j))).trans (union_subset ih
        (tsupport_mul_subset_left.trans (hη j).2.2.1))
  have hρrange (j : ℕ) (z : PParabolic.Space n × ℝ) : ρ j z ∈ Icc 0 1 := by
    induction j with
    | zero => simp [ρ]
    | succ j ih =>
      have hη0 := ((hη j).2.2.2.1 z).1
      have hη1 := ((hη j).2.2.2.1 z).2
      have hr0 := ih.1
      have hr1 := ih.2
      rw [hρstep]
      constructor
      · exact add_nonneg hr0 (mul_nonneg hη0 (sub_nonneg.mpr hr1))
      · have hmul : η j z * (1 - ρ j z) ≤ 1 - ρ j z :=
          (mul_le_mul_of_nonneg_right hη1 (sub_nonneg.mpr hr1)).trans_eq (by ring)
        linarith
  have hρstep_le (j : ℕ) : ρ j ≤ ρ (j+1) := by
    intro z
    rw [hρstep]
    have hη0 := ((hη j).2.2.2.1 z).1
    have hρ1 := (hρrange j z).2
    exact le_add_of_nonneg_right (mul_nonneg hη0 (sub_nonneg.mpr hρ1))
  have hρmonotone : Monotone ρ := monotone_nat_of_le_succ hρstep_le
  refine ⟨K, η, ρ, ?_, hKmono, hKcover, ?_, ?_, hρmonotone, ?_, ?_⟩
  · intro j
    exact ⟨hK j, hKΘ j⟩
  · intro j
    exact ⟨(hη j).1, (hη j).2.1, (hη j).2.2.1,
      (hη j).2.2.2.1, (hη j).2.2.2.2⟩
  · intro j
    exact ⟨hρformula j, hρsmooth j, hρcompact j, hρsupport j, hρrange j⟩
  · intro E hE hEΘ
    obtain ⟨k, hk⟩ := hKcover E hE hEΘ
    refine ⟨k+1, ?_⟩
    have hplateau := (hη k).2.2.2.2
    have hnear := hplateau.filter_mono (nhdsSet_mono (hk.trans interior_subset))
    filter_upwards [hnear] with z hz
    intro m hm
    have hbase : ρ (k+1) z = 1 := by
      rw [hρstep, hz]
      ring
    have hmono : ρ (k+1) z ≤ ρ m z := (hρmonotone hm) z
    have hlow : 1 ≤ ρ m z := by
      rw [← hbase]
      exact hmono
    exact le_antisymm (hρrange m z).2 hlow
  · intro j z hz
    exact hΘQ (hρsupport j hz)

end Wiener.Resolutivity
