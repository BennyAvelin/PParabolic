/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace Wiener.Resolutivity.Regularity

/-- The source's ceiling partition has a positive number of cells and the asserted cell length. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.ceil_partition_length {H h : ℝ} (hH : 0 < H) (hh : 0 < h) (hle : h ≤ H) :
    0 < Nat.ceil (H / h) ∧ h / 2 < H / (Nat.ceil (H / h) : ℝ) ∧
      H / (Nat.ceil (H / h) : ℝ) ≤ h := by
  have hx : 0 < H / h := div_pos hH hh
  have hn : 0 < Nat.ceil (H / h) := Nat.ceil_pos.mpr hx
  have hn' : (0 : ℝ) < Nat.ceil (H / h) := Nat.cast_pos.mpr hn
  have hlo : H / h ≤ (Nat.ceil (H / h) : ℝ) := Nat.le_ceil _
  have hhi : (Nat.ceil (H / h) : ℝ) < H / h + 1 := Nat.ceil_lt_add_one hx.le
  have hxone : 1 ≤ H / h := (le_div_iff₀ hh).2 (by simpa using hle)
  refine ⟨hn, ?_, ?_⟩
  · apply (lt_div_iff₀ hn').2
    have hm := mul_lt_mul_of_pos_right hhi hh
    have hc : H / h * h = H := div_mul_cancel₀ H hh.ne'
    rw [add_mul, hc, one_mul] at hm
    nlinarith
  · apply (div_le_iff₀ hn').2
    have hm := (div_le_iff₀ hh).1 hlo
    nlinarith

/-- The open source cells are disjoint and miss only their finitely many right endpoints. -/
private theorem segment_geometry {a H h : ℝ} (hH : 0 < H) (hh : 0 < h) (hle : h ≤ H) :
    (↑(Finset.range (Nat.ceil (H / h))) : Set ℕ).PairwiseDisjoint
      (fun j => Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
        (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ)))) ∧
    Ioo a (a + H) ⊆
      (⋃ j ∈ Finset.range (Nat.ceil (H / h)),
        Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
          (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ)))) ∪
      (⋃ j ∈ Finset.range (Nat.ceil (H / h)),
        {a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ))}) := by
  let N := Nat.ceil (H / h)
  let d := H / (N : ℝ)
  have hn : 0 < N := (PParabolic.Regularity.Internal.Resolutivity.Regularity.ceil_partition_length hH hh hle).1
  have hd : 0 < d := div_pos hH (Nat.cast_pos.mpr hn)
  constructor
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    rcases lt_or_gt_of_ne hij with hij' | hij'
    · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
      have hm := mul_le_mul_of_nonneg_right hc hd.le
      linarith [hi.2, hj.1]
    · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij'
      have hm := mul_le_mul_of_nonneg_right hc hd.le
      linarith [hj.2, hi.1]
  · intro t ht
    have hab : a < a + H := by linarith
    let t' : PParabolic.FunctionSpaces.Evolution.Time a (a + H) := ⟨t, ht⟩
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hn t'
    have hk := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab hn t' k).mp rfl
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, add_sub_cancel_left] at hk
    change a + (k.val : ℝ) * d < t ∧ t ≤ a + ((k.val : ℝ) + 1) * d at hk
    rcases lt_or_eq_of_le hk.2 with hlt | heq
    · left
      simp only [mem_iUnion]
      exact ⟨k.val, Finset.mem_range.mpr k.isLt, hk.1, hlt⟩
    · right
      simp only [mem_iUnion, mem_singleton_iff]
      exact ⟨k.val, Finset.mem_range.mpr k.isLt, heq⟩

/-- The low-set estimate passes to a segment of the source ceiling partition. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.segment_low_measure {n : ℕ} (E : Set (PParabolic.Space n)) (A : Set (PParabolic.Space n × ℝ))
    (a H h ν : ℝ) (hE : MeasurableSet E) (hEf : volume E ≠ ⊤)
    (hA : MeasurableSet A) (hsub : A ⊆ E ×ˢ Ioo a (a + H))
    (hH : 0 < H) (hh : 0 < h) (_hν : 0 < ν) (hle : h ≤ H)
    (hbound : volume.real A ≤ ν * H * volume.real E) :
    ∃ j : ℕ, j < Nat.ceil (H / h) ∧
      volume.real (A ∩ (E ×ˢ Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
        (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ))))) ≤
          ν * (H / (Nat.ceil (H / h) : ℝ)) * volume.real E ∧
      h / 2 < H / (Nat.ceil (H / h) : ℝ) ∧
      H / (Nat.ceil (H / h) : ℝ) ≤ h ∧
      0 < Nat.ceil (H / h) ∧
      H / h ≤ (Nat.ceil (H / h) : ℝ) ∧
      1 ≤ H / h ∧
      (Nat.ceil (H / h) : ℝ) < H / h + 1 ∧
      H / h + 1 ≤ 2 * (H / h) ∧
      ((↑(Finset.range (Nat.ceil (H / h))) : Set ℕ).PairwiseDisjoint
        (fun j => Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
          (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ))))) ∧
      (Ioo a (a + H) ⊆
        (⋃ j ∈ Finset.range (Nat.ceil (H / h)),
          Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
            (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ)))) ∪
        (⋃ j ∈ Finset.range (Nat.ceil (H / h)),
          {a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ))})) ∧
      (∑ j ∈ Finset.range (Nat.ceil (H / h)), volume.real
        (A ∩ (E ×ˢ Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
          (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ)))))) = volume.real A ∧
      (Nat.ceil (H / h) : ℝ) * ν * (H / (Nat.ceil (H / h) : ℝ)) * volume.real E =
        ν * H * volume.real E ∧
      ((∀ j < Nat.ceil (H / h), ν * (H / (Nat.ceil (H / h) : ℝ)) * volume.real E <
        volume.real (A ∩ (E ×ˢ Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
          (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ)))))) →
        ν * H * volume.real E < volume.real A) ∧
      volume (⋃ j ∈ Finset.range (Nat.ceil (H / h)),
        (Set.univ ×ˢ {a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ))}) :
        Set (PParabolic.Space n × ℝ)) = 0 ∧
      (A \ (⋃ j ∈ Finset.range (Nat.ceil (H / h)),
        (Set.univ ×ˢ {a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ))}))) ⊆
        ⋃ j ∈ Finset.range (Nat.ceil (H / h)),
          A ∩ (E ×ˢ Ioo (a + j * (H / (Nat.ceil (H / h) : ℝ)))
            (a + (j + 1) * (H / (Nat.ceil (H / h) : ℝ)))) := by
  let N := Nat.ceil (H / h)
  let d := H / (N : ℝ)
  have hn : 0 < N := (PParabolic.Regularity.Internal.Resolutivity.Regularity.ceil_partition_length hH hh hle).1
  have hlen := (PParabolic.Regularity.Internal.Resolutivity.Regularity.ceil_partition_length hH hh hle).2
  have hratio : 1 ≤ H / h := (le_div_iff₀ hh).2 (by simpa using hle)
  have hd : 0 < d := div_pos hH (Nat.cast_pos.mpr hn)
  have hNd : (N : ℝ) * d = H := by
    dsimp [d]
    exact mul_div_cancel₀ H (Nat.cast_ne_zero.mpr hn.ne')
  have hAfinite : volume A ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hEf ENNReal.ofReal_ne_top
  let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    A ∩ (E ×ˢ Ioo (a + j * d) (a + (j + 1) * d))
  have hdis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hi' := hi.2.2
    have hj' := hj.2.2
    rcases lt_or_gt_of_ne hij with hij' | hij'
    · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
      have hm := mul_le_mul_of_nonneg_right hc hd.le
      linarith [hi'.2, hj'.1]
    · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij'
      have hm := mul_le_mul_of_nonneg_right hc hd.le
      linarith [hj'.2, hi'.1]
  have hmeas : ∀ j ∈ Finset.range N, MeasurableSet (F j) := by
    intro j _
    exact hA.inter (hE.prod measurableSet_Ioo)
  have hfin : ∀ j ∈ Finset.range N, volume (F j) ≠ ⊤ := by
    intro j _
    exact ne_top_of_le_ne_top hAfinite (measure_mono inter_subset_left)
  have hunion : (⋃ j ∈ Finset.range N, F j) ⊆ A := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨j, _, hz⟩ := hz
    exact hz.1
  let B : Set (PParabolic.Space n × ℝ) :=
    ⋃ j ∈ Finset.range N, (Set.univ ×ˢ {a + (j + 1) * d})
  have hB : volume B = 0 := by
    apply measure_iUnion_null
    intro j
    apply measure_iUnion_null
    intro _
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp only [measure_singleton, mul_zero]
  have hcover : A \ B ⊆ ⋃ j ∈ Finset.range N, F j := by
    intro z hz
    have ht : z.2 ∈ Ioo a (a + H) := (hsub hz.1).2
    have hab : a < a + H := by linarith
    let t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) := ⟨z.2, ht⟩
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hn t
    have hk := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab hn t k).mp rfl
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, add_sub_cancel_left] at hk
    change a + (k.val : ℝ) * d < z.2 ∧ z.2 ≤ a + ((k.val : ℝ) + 1) * d at hk
    have hne : z.2 ≠ a + ((k.val : ℝ) + 1) * d := by
      intro heq
      apply hz.2
      simp only [B, mem_iUnion, mem_prod, mem_univ, true_and, mem_singleton_iff]
      exact ⟨k.val, Finset.mem_range.mpr k.isLt, heq⟩
    simp only [mem_iUnion]
    refine ⟨k.val, Finset.mem_range.mpr k.isLt, hz.1, (hsub hz.1).1, hk.1, ?_⟩
    exact lt_of_le_of_ne hk.2 hne
  have hsum_eq : (∑ j ∈ Finset.range N, volume.real (F j)) = volume.real A := by
    rw [← measureReal_biUnion_finset hdis hmeas hfin, measureReal_def, measureReal_def]
    congr 1
    apply le_antisymm (measure_mono hunion)
    rw [← measure_sdiff_null hB]
    exact measure_mono hcover
  have hthreshold : (N : ℝ) * ν * d * volume.real E = ν * H * volume.real E := by
    rw [← hNd]
    ring
  have hconst : (∑ j ∈ Finset.range N, ν * d * volume.real E) =
      (N : ℝ) * (ν * d * volume.real E) := by simp
  have hsum_strict : ∀ m : ℕ, 0 < m →
      (∀ j < m, ν * d * volume.real E < volume.real (F j)) →
      (∑ j ∈ Finset.range m, ν * d * volume.real E) <
        (∑ j ∈ Finset.range m, volume.real (F j)) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm hall
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hlast := hall m (by omega)
      by_cases hmzero : m = 0
      · subst m
        simpa using hlast
      · have hprev := ih (by omega) (by intro j hj; exact hall j (by omega))
        linarith
  have hcontr :
      (∀ j < N, ν * d * volume.real E < volume.real (F j)) →
        ν * H * volume.real E < volume.real A := by
    intro hall
    have hsumlt := hsum_strict N hn hall
    have hleft : (∑ j ∈ Finset.range N, ν * d * volume.real E) =
        ν * H * volume.real E := by
      calc
        _ = (N : ℝ) * (ν * d * volume.real E) := hconst
        _ = (N : ℝ) * ν * d * volume.real E := by ring
        _ = _ := hthreshold
    rw [hleft, hsum_eq] at hsumlt
    exact hsumlt
  have hsum : ∑ j ∈ Finset.range N, volume.real (F j) ≤ ν * H * volume.real E := by
    rw [hsum_eq]
    exact hbound
  have htarget : ∑ j ∈ Finset.range N, volume.real (F j) ≤
      ∑ _j ∈ Finset.range N, ν * d * volume.real E := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (show (∑ j ∈ Finset.range N, volume.real (F j)) ≤
        (N : ℝ) * (ν * d * volume.real E) by
          calc
            _ ≤ ν * H * volume.real E := hsum
            _ = (N : ℝ) * (ν * d * volume.real E) := by rw [← hNd]; ring)
  obtain ⟨j, hj, hmeasure⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr hn.ne') htarget
  refine ⟨j, Finset.mem_range.mp hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmeasure
  · exact hlen.1
  · exact hlen.2
  · exact hn
  · exact Nat.le_ceil _
  · exact hratio
  · exact Nat.ceil_lt_add_one (div_nonneg hH.le hh.le)
  · linarith
  · exact (Wiener.Resolutivity.Regularity.segment_geometry hH hh hle).1
  · exact (Wiener.Resolutivity.Regularity.segment_geometry hH hh hle).2
  · exact hsum_eq
  · simpa only [N, d] using hthreshold
  · intro hall
    apply hcontr
    intro j' hj'
    simpa [N, d, F] using hall j' hj'
  · exact hB
  · exact hcover
end Wiener.Resolutivity.Regularity
