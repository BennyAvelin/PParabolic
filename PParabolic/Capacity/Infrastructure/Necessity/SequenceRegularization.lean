/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
public import PParabolic.Analysis.Series.Geometric
public import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open scoped BigOperators
namespace Wiener.Necessity

-- a is N-1, k is j-(N-1), and d i is the source datum d_(N+i).
-- Finite source families are extended by zero. No canonical choice is made.
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.regularizationKernel (α : ℝ) (j i : ℤ) : ℝ := α ^ (j-i).natAbs
@[expose] def _root_.PParabolic.Capacity.Necessity.regularizedSequence (α K : ℝ) (d : ℕ → ℝ) (j : ℤ) : ℝ :=
  K * ∑' i : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) * d i
@[expose] def _root_.PParabolic.Capacity.Necessity.regularizationAlpha (p : ℝ) : ℝ := (2:ℝ)^(-1/(2*(2-p)))
@[expose] def _root_.PParabolic.Capacity.Necessity.regularizationGamma (p : ℝ) : ℝ := (2:ℝ)^(-(p+1)/(2-p))
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius (a : ℤ) (p K : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  2 * PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i) (a+i)
@[expose] def _root_.PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ (a : ℤ) (p K : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (PParabolic.Capacity.Necessity.dyadicTime (a+(i+1)) / PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p K d i ^ p) ^ (1/(2-p))

private theorem kernel_integer_summable (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    Summable (fun k : ℤ => α ^ k.natAbs) := by
  have hn : Summable (fun n : ℕ => α ^ n) := summable_geometric_of_abs_lt_one (by rwa [abs_of_pos hα])
  apply Summable.of_nat_of_neg (f := fun k : ℤ => α ^ k.natAbs)
  · simpa only [Int.natAbs_natCast] using hn
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hn

private theorem kernel_column (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (i : ℕ) :
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) ∧
    (∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) ≤ ∑' k : ℤ, α ^ k.natAbs := by
  have hs := kernel_integer_summable α hα hα1
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - (i+1)) := by
    intro j k h
    dsimp only at h
    have he : (j : ℤ) = (k : ℤ) := by linarith only [h]
    exact_mod_cast he
  have ht := hs.comp_injective hinj
  refine ⟨ht, ?_⟩
  exact tsum_comp_le_tsum_of_inj hs (fun k => (pow_pos hα _).le) hinj

private theorem kernel_row (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (j : ℤ) :
    Summable (fun i : ℕ => PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) * d i) := by
  apply hs.of_nonneg_of_le
  · intro i
    exact mul_nonneg (pow_nonneg hα.le _) (hd i)
  · intro i
    exact mul_le_of_le_one_left (hd i) (pow_le_one₀ hα.le hα1.le)

theorem _root_.PParabolic.Capacity.Internal.Necessity.regularization_weight_ratio (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (j i : ℤ) :
    α * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j i ≤ PParabolic.Capacity.Internal.Necessity.regularizationKernel α (j+1) i ∧
    PParabolic.Capacity.Internal.Necessity.regularizationKernel α (j+1) i ≤ α⁻¹ * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j i := by
  unfold PParabolic.Capacity.Internal.Necessity.regularizationKernel
  by_cases h : 0 ≤ j-i
  · have ha : (j+1-i).natAbs = (j-i).natAbs + 1 := by omega
    rw [ha, pow_succ]
    constructor
    · exact le_of_eq (mul_comm _ _)
    · have hsq : α * α ≤ 1 := by nlinarith
      apply (le_inv_mul_iff₀ hα).2
      nlinarith [pow_pos hα (j-i).natAbs]
  · have ha : (j-i).natAbs = (j+1-i).natAbs + 1 := by omega
    rw [ha, pow_succ]
    constructor
    · have hsq : α * α ≤ 1 := by nlinarith
      nlinarith [pow_pos hα (j+1-i).natAbs]
    · exact le_of_eq (by field_simp)

theorem _root_.PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive (α K : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    (∀ j : ℕ, 0 < PParabolic.Capacity.Necessity.regularizedSequence α K d j) ∧
    (∀ j : ℕ, α * PParabolic.Capacity.Necessity.regularizedSequence α K d j ≤ PParabolic.Capacity.Necessity.regularizedSequence α K d (j+1) ∧
      PParabolic.Capacity.Necessity.regularizedSequence α K d (j+1) ≤ α⁻¹ * PParabolic.Capacity.Necessity.regularizedSequence α K d j) := by
  have hr := Wiener.Necessity.kernel_row α hα hα1 d hd hs
  have hn : ∀ j : ℤ, ∀ i : ℕ, 0 ≤ PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) * d i :=
    fun j i => mul_nonneg (pow_nonneg hα.le _) (hd i)
  constructor
  · intro j
    obtain ⟨i, hi⟩ := hne
    apply mul_pos hK
    exact lt_of_lt_of_le (mul_pos (pow_pos hα _) hi) ((hr j).le_tsum i (fun k _ => hn j k))
  · intro j
    have hlo : α * (∑' i : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) * d i) ≤
        ∑' i : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α (j+1) (i+1) * d i := by
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum _ ((hr j).mul_left α) (hr (j+1))
      intro i
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (PParabolic.Capacity.Internal.Necessity.regularization_weight_ratio α hα hα1 j (i+1)).1 (hd i)
    have hhi : (∑' i : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α (j+1) (i+1) * d i) ≤
        α⁻¹ * ∑' i : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) * d i := by
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum _ (hr (j+1)) ((hr j).mul_left α⁻¹)
      intro i
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (PParabolic.Capacity.Internal.Necessity.regularization_weight_ratio α hα hα1 j (i+1)).2 (hd i)
    constructor <;> unfold PParabolic.Capacity.Necessity.regularizedSequence
    · nlinarith only [mul_le_mul_of_nonneg_left hlo hK.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hhi hK.le]

theorem _root_.PParabolic.Capacity.Internal.Necessity.regularization_kernel_sum (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (i : ℕ) :
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) ∧
    (∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) ≤
      (∑' k : ℤ, α ^ k.natAbs) ∧
    (∑' k : ℤ, α ^ k.natAbs) = 1 + 2 * (∑' k : ℕ, α ^ (k+1)) ∧
    1 + 2 * (∑' k : ℕ, α ^ (k+1)) = (1+α)/(1-α) := by
  obtain ⟨hc, hle⟩ := Wiener.Necessity.kernel_column α hα hα1 i
  have hn : Summable (fun n : ℕ => α ^ n) := summable_geometric_of_abs_lt_one (by rwa [abs_of_pos hα])
  have hn' : Summable (fun n : ℕ => α ^ (n+1)) := (summable_nat_add_iff 1).2 hn
  have hab : ∀ n : ℕ, ((n : ℤ)+1).natAbs = n+1 := by
    intro n
    omega
  have hz : (∑' k : ℤ, α ^ k.natAbs) = 1 + 2 * (∑' k : ℕ, α ^ (k+1)) := by
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => α ^ k.natAbs) (by simpa only [Int.natAbs_natCast] using hn)
      (by simpa only [Int.natAbs_neg, hab] using hn')]
    simp only [Int.natAbs_natCast, Int.natAbs_neg, hab]
    rw [hn.tsum_eq_zero_add]
    simp only [pow_zero]
    ring
  refine ⟨hc, hle, hz, ?_⟩
  rw [show (∑' k : ℕ, α ^ (k+1)) = α * (1-α)⁻¹ by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_of_pos hα])]]
  field_simp [ne_of_gt (sub_pos.mpr hα1)]
  ring

theorem _root_.PParabolic.Capacity.Internal.Necessity.regularized_sequence_sum (α K : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) :
    Summable (fun j : ℕ => PParabolic.Capacity.Necessity.regularizedSequence α K d j) ∧
    (∑' j : ℕ, PParabolic.Capacity.Necessity.regularizedSequence α K d j) =
      K * ∑' i : ℕ, d i * (∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) ∧
    (∑' j : ℕ, PParabolic.Capacity.Necessity.regularizedSequence α K d j) ≤ K * ((1+α)/(1-α)) * ∑' i : ℕ, d i := by
  have hc := PParabolic.Capacity.Internal.Necessity.regularization_kernel_sum α hα hα1
  have hn : ∀ i j : ℕ, 0 ≤ PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) := fun _ _ => (pow_pos hα _).le
  have hcol : ∀ i : ℕ, Summable (fun j : ℕ => d i * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) :=
    fun i => (hc i).1.mul_left (d i)
  have hb : Summable (fun i : ℕ => d i * ∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) := by
    apply (hs.mul_right ((1+α)/(1-α))).of_nonneg_of_le
    · intro i
      exact mul_nonneg (hd i) (tsum_nonneg (hn i))
    · intro i
      exact mul_le_mul_of_nonneg_left ((hc i).2.1.trans (by rw [(hc i).2.2.1, (hc i).2.2.2])) (hd i)
  have hp : Summable (fun z : ℕ × ℕ => d z.1 * PParabolic.Capacity.Internal.Necessity.regularizationKernel α z.2 (z.1+1)) := by
    apply (summable_prod_of_nonneg (f := fun z : ℕ × ℕ => d z.1 * PParabolic.Capacity.Internal.Necessity.regularizationKernel α z.2 (z.1+1)) (fun z => mul_nonneg (hd z.1) (hn z.1 z.2))).2
    refine ⟨hcol, ?_⟩
    simpa only [tsum_mul_left] using hb
  have hswap : (∑' j : ℕ, ∑' i : ℕ, d i * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) =
      ∑' i : ℕ, ∑' j : ℕ, d i * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1) := Summable.tsum_comm (f := fun (i j : ℕ) => d i * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) hp
  have hrows : Summable (fun j : ℕ => ∑' i : ℕ, d i * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) := hp.prod_symm.prod
  have heq : (fun j : ℕ => PParabolic.Capacity.Necessity.regularizedSequence α K d j) =
      (fun j : ℕ => K * ∑' i : ℕ, d i * PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) := by
    funext j
    simp only [PParabolic.Capacity.Necessity.regularizedSequence, mul_comm (d _) ]
  have he : (∑' j : ℕ, PParabolic.Capacity.Necessity.regularizedSequence α K d j) =
      K * ∑' i : ℕ, d i * (∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) := by
    rw [heq, tsum_mul_left, hswap]
    simp only [tsum_mul_left]
  refine ⟨heq ▸ hrows.mul_left K, he, ?_⟩
  rw [he]
  calc
    K * (∑' i : ℕ, d i * ∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i+1)) ≤
        K * ∑' i : ℕ, d i * ((1+α)/(1-α)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Summable.tsum_le_tsum _ hb (hs.mul_right _)
      intro i
      exact mul_le_mul_of_nonneg_left ((hc i).2.1.trans (by rw [(hc i).2.2.1, (hc i).2.2.2])) (hd i)
    _ = K * ((1+α)/(1-α)) * ∑' i : ℕ, d i := by rw [tsum_mul_right]; ring

theorem _root_.PParabolic.Capacity.Internal.Necessity.regularized_wider_scale (a : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hK : 0 < K) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (i : ℕ) :
    PParabolic.Capacity.Necessity.dyadicTime (a+(i+1)) / PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p K d i ^ p =
      (2:ℝ)^(-(p+1)) * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i ^ (2-p) ∧
    PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i =
      PParabolic.Capacity.Necessity.regularizationGamma p * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i := by
  have ha : 0 < PParabolic.Capacity.Necessity.regularizationAlpha p := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : PParabolic.Capacity.Necessity.regularizationAlpha p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  let b := PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i
  have hb : 0 < b := (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive _ _ ha ha1 hK d hd hs hne).1 i
  have hr : 0 < PParabolic.Capacity.Necessity.intrinsicRadius p b (a+i) := PParabolic.Capacity.Necessity.intrinsicRadius_pos p b _ hb
  have ht : 2 * PParabolic.Capacity.Necessity.dyadicTime (a+(i+1)) = PParabolic.Capacity.Necessity.dyadicTime (a+i) := by
    have ht' := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (a+(i+1))
    rwa [show a+(i+1)-1 = a+i by omega] at ht'
  have htwo : (0 : ℝ) < 2 := by norm_num
  have he : (2:ℝ)^(-(p+1)) = (2^p * 2)⁻¹ := by
    rw [Real.rpow_neg htwo.le, Real.rpow_add htwo, Real.rpow_one]
  have hbpow : b ^ (2-p) = (b ^ (p-2))⁻¹ := by
    rw [show 2-p = -(p-2) by ring, Real.rpow_neg hb.le]
  have hscale : PParabolic.Capacity.Necessity.dyadicTime (a+(i+1)) / PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius a p K d i ^ p =
      (2:ℝ)^(-(p+1)) * b ^ (2-p) := by
    change PParabolic.Capacity.Necessity.dyadicTime (a+(i+1)) / (2 * PParabolic.Capacity.Necessity.intrinsicRadius p b (a+i)) ^ p = _
    rw [Real.mul_rpow htwo.le hr.le, PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p b _ hp hb, he, hbpow]
    field_simp [(Real.rpow_pos_of_pos htwo p).ne',
      (Real.rpow_pos_of_pos hb (p-2)).ne', (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (a+i)).ne']
    nlinarith only [ht]
  refine ⟨hscale, ?_⟩
  unfold PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ
  rw [hscale, Real.mul_rpow (Real.rpow_nonneg htwo.le _) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul htwo.le, ← Real.rpow_mul hb.le,
    show (2-p) * (1/(2-p)) = 1 by field_simp [ne_of_gt (sub_pos.mpr hp2)], Real.rpow_one]
  unfold PParabolic.Capacity.Necessity.regularizationGamma
  congr 2
  ring

theorem _root_.PParabolic.Capacity.Internal.Necessity.regularized_dominates_d (a : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hK : 0 < K) (hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p * PParabolic.Capacity.Necessity.regularizationGamma p) ≤ K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (i : ℕ) (hi : 0 < d i) :
    K * PParabolic.Capacity.Necessity.regularizationAlpha p * d i ≤ PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i ∧
    PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i =
      PParabolic.Capacity.Necessity.regularizationGamma p * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i ∧
    PParabolic.Capacity.Necessity.regularizationGamma p * K * PParabolic.Capacity.Necessity.regularizationAlpha p * d i ≤ PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i ∧
    2 * d i ≤ PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i := by
  have ha : 0 < PParabolic.Capacity.Necessity.regularizationAlpha p := Real.rpow_pos_of_pos (by norm_num) _
  have hg : 0 < PParabolic.Capacity.Necessity.regularizationGamma p := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : PParabolic.Capacity.Necessity.regularizationAlpha p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hr := Wiener.Necessity.kernel_row (PParabolic.Capacity.Necessity.regularizationAlpha p) ha ha1 d hd hs i
  have hw : PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) i (i+1) = PParabolic.Capacity.Necessity.regularizationAlpha p := by
    unfold PParabolic.Capacity.Internal.Necessity.regularizationKernel
    rw [show ((i : ℤ) - (i+1)).natAbs = 1 by omega, pow_one]
  have hlo : K * PParabolic.Capacity.Necessity.regularizationAlpha p * d i ≤ PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i := by
    have ht := hr.le_tsum i (fun k _ => mul_nonneg (pow_nonneg ha.le _) (hd k))
    rw [hw] at ht
    unfold PParabolic.Capacity.Necessity.regularizedSequence
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hK.le
  have he := (PParabolic.Capacity.Internal.Necessity.regularized_wider_scale a p K hp hp2 hK d hd hs ⟨i, hi⟩ i).2
  have hmid : PParabolic.Capacity.Necessity.regularizationGamma p * K * PParabolic.Capacity.Necessity.regularizationAlpha p * d i ≤ PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i := by
    rw [he]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo hg.le
  refine ⟨hlo, he, hmid, le_trans ?_ hmid⟩
  have hk := (div_le_iff₀ (mul_pos ha hg)).mp hKlarge
  nlinarith only [mul_le_mul_of_nonneg_right hk (hd i)]

end Wiener.Necessity
