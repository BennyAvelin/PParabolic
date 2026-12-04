/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
open Set Wiener
namespace Wiener.Comparison
/-- Infinite endpoints are retained; the separator is real and continuous on P. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_compact_boundary_separator {n : ℕ} (P : Set (PParabolic.Space n × ℝ))
    (hP : IsCompact P) (v w : PParabolic.Space n × ℝ → EReal)
    (hv : LowerSemicontinuousOn v P) (hw : UpperSemicontinuousOn w P)
    (hvb : ∀ z ∈ P, v z ≠ ⊥) (hwt : ∀ z ∈ P, w z ≠ ⊤)
    (ε : ℝ) (hgap : ∀ z ∈ P, w z-v z < (ε : EReal)) :
    ∃ (δ : ℝ) (f : C(P,ℝ)), 0 < δ ∧
      (∀ z ∈ P, w z-v z ≤ ((ε-δ : ℝ) : EReal)) ∧
      ∀ z : P, w z ≤ (f z : EReal) ∧ (f z : EReal) ≤ v z+((ε-δ/2 : ℝ) : EReal) := by
  classical
  by_cases hne : P.Nonempty
  · have hneg : UpperSemicontinuousOn (fun z => -v z) P :=
      continuous_neg.comp_lowerSemicontinuousOn_antitone hv (fun _ _ h => EReal.neg_le_neg_iff.mpr h)
    have hd : UpperSemicontinuousOn (fun z => w z-v z) P := by
      simpa only [sub_eq_add_neg] using hw.add' hneg (fun z hz =>
        EReal.continuousAt_add (Or.inl (hwt z hz))
          (Or.inr (by simpa only [ne_eq, EReal.neg_eq_top_iff] using hvb z hz)))
    obtain ⟨z, hz, hmax⟩ := hd.exists_isMaxOn hne hP
    obtain ⟨c, hc, hcε⟩ := EReal.exists_between_coe_real (hgap z hz)
    have hδ : 0 < ε-c := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcε)
    have hbound (y) (hy : y ∈ P) : w y-v y ≤ ((ε-(ε-c):ℝ):EReal) := by
      simpa only [sub_sub_cancel] using (hmax hy).trans hc.le
    let η := ε-(ε-c)/2
    have hstrict (y : P) : w y.val < v y.val+(η:EReal) := by
      rw [add_comm]
      apply (EReal.sub_lt_iff (a := (η:EReal)) (b := v y.val) (c := w y.val)
        (Or.inl (hvb y.val y.property)) (Or.inr (hwt y.val y.property))).mp
      exact (hmax y.property).trans_lt (hc.trans (EReal.coe_lt_coe_iff.mpr (by dsimp [η]; linarith)))
    choose k hk using fun y : P => EReal.exists_between_coe_real (hstrict y)
    have hvR : LowerSemicontinuous (fun y : P => v y.val) := lowerSemicontinuous_restrict_iff.mpr hv
    have hwR : UpperSemicontinuous (fun y : P => w y.val) := (lowerSemicontinuous_restrict_iff (β := ERealᵒᵈ)).mpr hw
    have huR : LowerSemicontinuous (fun y : P => v y.val+(η:EReal)) :=
      hvR.add' lowerSemicontinuous_const (fun _ => EReal.continuousAt_add
        (Or.inr (EReal.coe_ne_bot η)) (Or.inr (EReal.coe_ne_top η)))
    let O := fun y : P => {x : P | w x.val < (k y:EReal) ∧ (k y:EReal) < v x.val+(η:EReal)}
    have hO (y) : IsOpen (O y) := (hwR.isOpen_preimage _).inter (huR.isOpen_preimage _)
    let : CompactSpace P := isCompact_iff_compactSpace.mp hP
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO
      (fun y _ => mem_iUnion.mpr ⟨y, hk y⟩)
    obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set P)) isClosed_univ
      (fun i : s => O i.val) (fun i => hO i.val) (by
        intro y _
        obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
        exact mem_iUnion.mpr ⟨⟨i,hi⟩,hy⟩)
    let F : C(P,ℝ) := ∑ i : s, (k i.val) • f i
    have hsum (y : P) : ∑ i : s, f i y = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ y)
    have hactive (i : s) (y : P) (hi : f i y ≠ 0) : y ∈ O i.val :=
      hf i (subset_closure hi)
    refine ⟨ε-c, F, hδ, hbound, ?_⟩
    intro y
    constructor
    · by_cases hb : w y.val = ⊥
      · rw [hb]; exact bot_le
      · rw [← EReal.coe_toReal (hwt y.val y.property) hb, EReal.coe_le_coe_iff]
        simp only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
        calc
          _ = ∑ i : s, (w y.val).toReal * f i y := by rw [← Finset.mul_sum, hsum, mul_one]
          _ ≤ _ := Finset.sum_le_sum (fun i _ => by
            by_cases hi : f i y = 0
            · simp only [hi, mul_zero, le_refl]
            · have hh := (hactive i y hi).1.le
              rw [← EReal.coe_toReal (hwt y.val y.property) hb, EReal.coe_le_coe_iff] at hh
              exact mul_le_mul_of_nonneg_right hh (f.nonneg i y))
    · by_cases ht : v y.val = ⊤
      · simp only [ht, EReal.top_add_coe, le_top]
      · rw [← EReal.coe_toReal ht (hvb y.val y.property), ← EReal.coe_add, EReal.coe_le_coe_iff]
        change F y ≤ (v y.val).toReal+η
        simp only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
        calc
          _ ≤ ∑ i : s, ((v y.val).toReal+η)*f i y := Finset.sum_le_sum (fun i _ => by
            by_cases hi : f i y = 0
            · simp only [hi, mul_zero, le_refl]
            · have hh := (hactive i y hi).2.le
              rw [← EReal.coe_toReal ht (hvb y.val y.property), ← EReal.coe_add,
                EReal.coe_le_coe_iff] at hh
              exact mul_le_mul_of_nonneg_right hh (f.nonneg i y))
          _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  · have he : P = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨1, 0, zero_lt_one, ?_, ?_⟩
    · intro z hz
      exact (he ▸ hz).elim
    · intro z
      exact (hne ⟨z.val,z.property⟩).elim
end Wiener.Comparison
