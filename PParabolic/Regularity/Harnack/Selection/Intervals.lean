/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Standard.Measure
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection
namespace Wiener.Selection.Hot
end Wiener.Selection.Hot

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener.Selection.Hot

private theorem open_bounded_connected_interval (S : Set ℝ) (ho : IsOpen S)
    (hc : IsConnected S) (hl : BddBelow S) (hu : BddAbove S) :
    S = Ioo (sInf S) (sSup S) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨y, hay, hyx⟩ := exists_between hab.1
    obtain ⟨z, hxz, hzb⟩ := exists_between hab.2
    exact ⟨lt_of_le_of_lt (csInf_le hl (hsub ⟨hay, hyx.trans hab.2⟩)) hyx,
      lt_of_lt_of_le hxz (le_csSup hu (hsub ⟨hab.1.trans hxz, hzb⟩))⟩
  · exact hc.Ioo_csInf_csSup_subset hl hu

private theorem finite_open_interval_components (J : ℕ) (l u : Fin J → ℝ)
    (hlu : ∀ j, l j < u j) :
    ∃ m : ℕ, ∃ α β : Fin m → ℝ, ∃ assignment : Fin J → Fin m,
      (∀ ν, α ν < β ν) ∧
      Pairwise (fun ν μ => Disjoint (Ioo (α ν) (β ν)) (Ioo (α μ) (β μ))) ∧
      (⋃ j, Ioo (l j) (u j)) = ⋃ ν, Ioo (α ν) (β ν) ∧
      (∀ j, Ioo (l j) (u j) ⊆ Ioo (α (assignment j)) (β (assignment j))) := by
  classical
  let U := ⋃ j, Ioo (l j) (u j)
  let c := fun j => (l j + u j) / 2
  have hc (j : Fin J) : c j ∈ Ioo (l j) (u j) := by
    dsimp [c]; constructor <;> linarith [hlu j]
  have hsub (j : Fin J) : Ioo (l j) (u j) ⊆ U := subset_iUnion (fun j : Fin J => Ioo (l j) (u j)) j
  let C := fun j => connectedComponentIn U (c j)
  have hIC (j : Fin J) : Ioo (l j) (u j) ⊆ C j :=
    isPreconnected_Ioo.subset_connectedComponentIn (hc j) (hsub j)
  have ho : IsOpen U := isOpen_iUnion (fun _ => isOpen_Ioo)
  have hbU : Bornology.IsBounded U := by
    exact Bornology.isBounded_iUnion.mpr (fun j => Metric.isBounded_Ioo (l j) (u j))
  have hC (j : Fin J) : C j = Ioo (sInf (C j)) (sSup (C j)) := by
    have hb := hbU.subset (connectedComponentIn_subset U (c j))
    exact open_bounded_connected_interval _ ho.connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr (hsub j (hc j)))
      hb.bddBelow hb.bddAbove
  let S := Set.range C
  have hS : S.Finite := Set.finite_range C
  let : Fintype S := hS.fintype
  let e := Fintype.equivFin S
  let V := fun i : Fin (Fintype.card S) => (e.symm i).val
  have hV (i : Fin (Fintype.card S)) : ∃ j, V i = C j := by
    obtain ⟨j, hj⟩ := (e.symm i).property
    exact ⟨j, hj.symm⟩
  let α := fun i => sInf (V i)
  let β := fun i => sSup (V i)
  have hVI (i) : V i = Ioo (α i) (β i) := by
    obtain ⟨j, hj⟩ := hV i
    simpa only [α, β, hj] using hC j
  let f := fun j => e ⟨C j, Set.mem_range_self j⟩
  have hf (j) : V (f j) = C j := by simp [V, f]
  refine ⟨Fintype.card S, α, β, f, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := hV i
    have hm : c j ∈ V i := hj ▸ mem_connectedComponentIn (hsub j (hc j))
    rw [hVI] at hm
    exact hm.1.trans hm.2
  · intro i k hik
    rw [← hVI i, ← hVI k]
    apply Set.disjoint_left.mpr
    intro x hxi hxk
    obtain ⟨j, hj⟩ := hV i
    obtain ⟨t, ht⟩ := hV k
    have heq : V i = V k := by
      rw [hj, ht]
      exact (connectedComponentIn_eq (show x ∈ C j from hj ▸ hxi)).trans
        (connectedComponentIn_eq (show x ∈ C t from ht ▸ hxk)).symm
    exact hik (e.symm.injective (Subtype.ext heq))
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨f j, by rw [← hVI, hf]; exact hIC j hxj⟩
    · apply iUnion_subset
      intro i
      obtain ⟨j, hj⟩ := hV i
      rw [← hVI, hj]
      exact connectedComponentIn_subset U (c j)
  · intro j
    rw [← hVI, hf]
    exact hIC j

-- Components, their assignment, the pointwise enlargement and both constants
-- occur in the conclusion; none are supplied as proof-shaped hypotheses.
theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.delayed_interval_components (J : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hAB : A < B)
    (a b τ : Fin J → ℝ) (hτ : ∀ j, τ j ∈ Ioo (a j) (b j)) :
    let q := fun j => (b j-a j)/2
    let I := fun j => Ioo (a j) (b j)
    let O := fun j => Ioo (τ j+A*q j) (τ j+B*q j)
    ∃ m : ℕ, ∃ α β : Fin m → ℝ, ∃ assignment : Fin J → Fin m,
      (∀ ν, α ν < β ν) ∧
      Pairwise (fun ν μ => Disjoint (Ioo (α ν) (β ν)) (Ioo (α μ) (β μ))) ∧
      (⋃ j, O j) = ⋃ ν, Ioo (α ν) (β ν) ∧
      (∀ j, O j ⊆ Ioo (α (assignment j)) (β (assignment j))) ∧
      (∀ j, (B-A)*q j ≤ β (assignment j)-α (assignment j)) ∧
      (∀ j, I j ⊆ Ioo
        (α (assignment j)-(A+2)*(β (assignment j)-α (assignment j))/(B-A))
        (β (assignment j)+2*(β (assignment j)-α (assignment j))/(B-A))) ∧
      volume (⋃ j, I j) ≤ ENNReal.ofReal ((B+4)/(B-A)) * volume (⋃ j, O j) ∧
      ENNReal.ofReal ((B-A)/(B+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) ∧
      0 < (B-A)/(2*B+4) ∧
      ENNReal.ofReal ((B-A)/(2*B+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) := by
  dsimp only
  let q := fun j => (b j-a j)/2
  let I := fun j => Ioo (a j) (b j)
  let O := fun j => Ioo (τ j+A*q j) (τ j+B*q j)
  have hq (j) : 0 < q j := by
    dsimp [q]; linarith [(hτ j).1, (hτ j).2]
  have hBA : 0 < B-A := sub_pos.mpr hAB
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hends (j) : τ j+A*q j < τ j+B*q j := by
    nlinarith [hq j]
  obtain ⟨m, α, β, f, hab, hd, hu, hf⟩ :=
    Wiener.Selection.Hot.finite_open_interval_components J (fun j => τ j+A*q j) (fun j => τ j+B*q j) hends
  have hbnd (j) : α (f j) ≤ τ j+A*q j ∧ τ j+B*q j ≤ β (f j) :=
    (Ioo_subset_Ioo_iff (hends j)).mp (hf j)
  have hlen (j) : (B-A)*q j ≤ β (f j)-α (f j) := by
    nlinarith [(hbnd j).1, (hbnd j).2]
  have hqle (j) : q j ≤ (β (f j)-α (f j))/(B-A) :=
    (le_div_iff₀ hBA).mpr (by nlinarith [hlen j])
  let l := fun ν => α ν-(A+2)*(β ν-α ν)/(B-A)
  let u := fun ν => β ν+2*(β ν-α ν)/(B-A)
  have henlarge (j) : I j ⊆ Ioo (l (f j)) (u (f j)) := by
    intro x hx
    have hx' : a j < x ∧ x < b j := hx
    have hqa : τ j-2*q j < x := by
      dsimp [q]; linarith [(hτ j).2]
    have hqb : x < τ j+2*q j := by
      dsimp [q]; linarith [(hτ j).1]
    have hmul := mul_le_mul_of_nonneg_left (hqle j) (show 0 ≤ A+2 by linarith)
    have hmul2 := mul_le_mul_of_nonneg_left (hqle j) (show (0:ℝ) ≤ 2 by norm_num)
    constructor
    · dsimp [l]
      rw [mul_div_assoc]
      nlinarith [(hbnd j).1]
    · dsimp [u]
      rw [mul_div_assoc]
      nlinarith [(hbnd j).2, mul_pos hB (hq j)]
  have hC : 0 < (B+4)/(B-A) := div_pos (by linarith) hBA
  have hlength (ν) : u ν-l ν = ((B+4)/(B-A))*(β ν-α ν) := by
    dsimp [u, l]
    field_simp
    ring
  have hmeasure : volume (⋃ j, I j) ≤ ENNReal.ofReal ((B+4)/(B-A)) * volume (⋃ j, O j) := by
    calc
      volume (⋃ j, I j) ≤ volume (⋃ ν, Ioo (l ν) (u ν)) := by
        apply measure_mono
        apply iUnion_subset
        intro j x hx
        exact mem_iUnion.mpr ⟨f j, henlarge j hx⟩
      _ ≤ ∑ ν, volume (Ioo (l ν) (u ν)) := measure_iUnion_fintype_le volume _
      _ = ∑ ν, ENNReal.ofReal ((B+4)/(B-A)) * volume (Ioo (α ν) (β ν)) := by
        apply Finset.sum_congr rfl
        intro ν _
        rw [Real.volume_Ioo, hlength, ENNReal.ofReal_mul (le_of_lt hC), Real.volume_Ioo]
      _ = ENNReal.ofReal ((B+4)/(B-A)) * volume (⋃ j, O j) := by
        rw [← Finset.mul_sum, hu, measure_iUnion hd (fun _ => measurableSet_Ioo), tsum_fintype]
  have hinv : ENNReal.ofReal ((B-A)/(B+4)) * ENNReal.ofReal ((B+4)/(B-A)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have heq : (B-A)/(B+4)*((B+4)/(B-A)) = 1 := by field_simp
    rw [heq, ENNReal.ofReal_one]
  have hcharge : ENNReal.ofReal ((B-A)/(B+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) := by
    calc
      _ ≤ ENNReal.ofReal ((B-A)/(B+4)) *
          (ENNReal.ofReal ((B+4)/(B-A)) * volume (⋃ j, O j)) := mul_le_mul_right hmeasure _
      _ = _ := by rw [← mul_assoc, hinv, one_mul]
  refine ⟨m, α, β, f, hab, hd, hu, hf, hlen, henlarge, hmeasure, hcharge, ?_, ?_⟩
  · exact div_pos hBA (by linarith)
  · apply le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) hcharge
    exact div_le_div_of_nonneg_left (le_of_lt hBA) (by linarith) (by linarith)


end Wiener.Selection.Hot
