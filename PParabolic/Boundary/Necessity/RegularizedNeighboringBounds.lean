/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.SequenceRegularization
public import PParabolic.Boundary.Necessity.IntrinsicRadiusRatio
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener

/-- An iteration interval meets only the three neighboring enlarged bands. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands (i j : ℤ)
    (t : ℝ)
    (ht : t ∈ Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime j) (-2 * PParabolic.Capacity.Necessity.dyadicTime j))
    (hs : t ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime i / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime i / 2)) :
    j - 1 ≤ i ∧ i ≤ j + 1 := by
  have hmono (k l : ℤ) (hkl : k ≤ l) : PParabolic.Capacity.Necessity.dyadicTime l ≤ PParabolic.Capacity.Necessity.dyadicTime k := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -l ≤ -k by omega)
  have hquad (k : ℤ) : 4 * PParabolic.Capacity.Necessity.dyadicTime (k+2) = PParabolic.Capacity.Necessity.dyadicTime k := by
    have h1 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (k+2)
    have h2 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (k+1)
    have h1' : 2 * PParabolic.Capacity.Necessity.dyadicTime (k+2) = PParabolic.Capacity.Necessity.dyadicTime (k+1) := by
      simpa only [show k+2-1=k+1 by omega] using h1
    have h2' : 2 * PParabolic.Capacity.Necessity.dyadicTime (k+1) = PParabolic.Capacity.Necessity.dyadicTime k := by simpa using h2
    linarith
  constructor
  · by_contra hn
    have hij : i + 2 ≤ j := by omega
    have hb := hmono (i+2) j hij
    have hq := hquad i
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos i
    linarith [ht.1, hs.2]
  · by_contra hn
    have hij : j + 2 ≤ i := by omega
    have hb := hmono (j+2) i hij
    have hq := hquad j
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
    linarith [ht.2, hs.1]

/-- The source's regularized iteration radii decrease. Each outer remainder
outside three quarters of the wider radius avoids every later iteration ball. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_later_balls_source {n : ℕ}
    (base : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (L : ℕ → Set (PParabolic.Space n × ℝ))
    (hL : ∀ i z, z ∈ L i →
      3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i / 4 < PParabolic.spatialLength z.1) :
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p
    let r : ℕ → ℝ := fun i =>
      PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence α K d i) (base + i)
    Antitone r ∧
    ∀ i j, i ≤ j →
      Disjoint (L i) (PParabolic.euclideanBall (r j) ×ˢ
        Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime (base + j)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (base + j))) := by
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
  have hseq := PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne
  have hb : ∀ i, 0 < b i := hseq.1
  have hrat : ∀ i, α * b i ≤ b (i+1) ∧ b (i+1) ≤ α⁻¹ * b i := hseq.2
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base + i)
  have hrpos (i : ℕ) : 0 < r i := PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b i) (base+i) (hb i)
  have hratio := PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds base p hp hp2 b hb hrat
  have hmono : Antitone r := by
    apply antitone_nat_of_succ_le
    intro i
    have h : r (i+1) / r i < 1 := lt_of_le_of_lt (hratio.1 i).2 hratio.2
    exact le_of_lt ((div_lt_one (hrpos i)).mp h)
  refine ⟨hmono, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hzL hzball
  have houter := hL i z hzL
  have hinside : PParabolic.spatialLength z.1 < r j := hzball.1
  have hcomp : r j ≤ r i := hmono hij
  change 3 * (2 * r i) / 4 < PParabolic.spatialLength z.1 at houter
  linarith [hrpos i]

/-- The separated outer sets avoid every iteration cylinder, including those
whose time bands do not overlap. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_iteration_cylinders_source {n : ℕ}
    (base : ℤ) (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (L : ℕ → Set (PParabolic.Space n × ℝ))
    (hLspace : ∀ i z, z ∈ L i →
      3 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i / 4 < PParabolic.spatialLength z.1)
    (hLtime : ∀ i z, z ∈ L i →
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime (base + (i+1)) / 2)) :
    let r : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) (base + j)
    ∀ i j, Disjoint (L i) (PParabolic.euclideanBall (r j) ×ˢ
      Ioo (-4 * PParabolic.Capacity.Necessity.dyadicTime (base + j)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (base + j))) := by
  have hsep := PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_later_balls_source
    base p K hp hp2 hK d hd hs hne L hLspace
  dsimp only
  intro i j
  apply Set.disjoint_left.mpr
  intro z hzL hzQ
  have hn := PParabolic.Boundary.Internal.Necessity.dyadic_iteration_meets_only_neighboring_bands
    (base + (i+1)) (base+j) z.2 hzQ.2 (hLtime i z hzL)
  have hij : i ≤ j := by omega
  exact Set.disjoint_left.mp (hsep.2 i j hij) hzL hzQ

/-- Consecutive positive ratio bounds compare values at distance at most two. -/
private theorem two_step_ratio_bound (A : ℝ) (hA : 1 ≤ A)
    (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, b k ≤ A * b (k+1)) :
    ∀ k j, k ≤ j → j ≤ k+2 → b k ≤ A ^ 2 * b j := by
  intro k j hkj hjk
  have hA0 : 0 ≤ A := by linarith
  have h0 : b k ≤ A ^ 2 * b k := by
    have : 1 ≤ A ^ 2 := one_le_pow₀ hA
    nlinarith [hb k]
  have h1 : b k ≤ A ^ 2 * b (k+1) := by
    have hfirst := hstep k
    have hnext : A * b (k+1) ≤ A ^ 2 * b (k+1) := by
      have : A ≤ A ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (hb (k+1))
    exact hfirst.trans hnext
  have h2 : b k ≤ A ^ 2 * b (k+2) := by
    calc
      b k ≤ A * b (k+1) := hstep k
      _ ≤ A * (A * b (k+2)) := mul_le_mul_of_nonneg_left (hstep (k+1)) hA0
      _ = A ^ 2 * b (k+2) := by ring
  have hj : j = k ∨ j = k+1 ∨ j = k+2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- The source's regularized radii and increments at neighboring indices are
uniformly comparable with constants depending only on the exponent. -/
private theorem regularized_neighboring_values_source (base : ℤ) (p K : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p
    let β := (2:ℝ)^(-3/(2*p))
    let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base + i)
    ∀ k j, k ≤ j → j ≤ k+2 →
      b k ≤ (α⁻¹ + 1) ^ 2 * b j ∧
      r k ≤ (β⁻¹ + 1) ^ 2 * r j := by
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p
  let β := (2:ℝ)^(-3/(2*p))
  let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base+i)
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hseq := PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne
  have hb : ∀ i, 0 < b i := hseq.1
  have hrat : ∀ i, α*b i ≤ b (i+1) ∧ b (i+1) ≤ α⁻¹*b i := hseq.2
  have hrpos : ∀ i, 0 < r i := fun i => PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b i) (base+i) (hb i)
  have hratio := PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds base p hp hp2 b hb hrat
  have hbstep : ∀ i, b i ≤ (α⁻¹+1)*b (i+1) := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hrat i).1 (inv_nonneg.mpr hα.le)
    have h' : b i ≤ α⁻¹*b (i+1) := by simpa [← mul_assoc, ne_of_gt hα] using h
    nlinarith [hb (i+1)]
  have hrstep : ∀ i, r i ≤ (β⁻¹+1)*r (i+1) := by
    intro i
    have h : β * r i ≤ r (i+1) := (le_div_iff₀ (hrpos i)).mp (hratio.1 i).1
    have h' : r i ≤ β⁻¹ * r (i+1) := by
      have ht := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
      simpa [← mul_assoc, ne_of_gt hβ] using ht
    nlinarith [hrpos (i+1)]
  have hA : 1 ≤ α⁻¹ + 1 := by linarith [inv_pos.mpr hα]
  have hB : 1 ≤ β⁻¹ + 1 := by linarith [inv_pos.mpr hβ]
  exact fun k j hkj hjk =>
    ⟨two_step_ratio_bound (α⁻¹+1) hA b (fun i => (hb i).le) hbstep k j hkj hjk,
      two_step_ratio_bound (β⁻¹+1) hB r (fun i => (hrpos i).le) hrstep k j hkj hjk⟩

/-- Each neighboring source-capacity summand has the stated uniform bound. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_summand_source (n : ℕ) (base : ℤ)
    (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p
    let β := (2:ℝ)^(-3/(2*p))
    let γ := PParabolic.Capacity.Necessity.regularizationGamma p
    let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base + i)
    let C : ℝ := γ * (2:ℝ)^n * (α⁻¹ + 1)^2 * ((β⁻¹ + 1)^2)^n
    0 < C ∧ ∀ k j, k ≤ j → j ≤ k+2 →
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d k * (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d k)^n ≤
        C * b j * (r j)^n := by
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p
  let β := (2:ℝ)^(-3/(2*p))
  let γ := PParabolic.Capacity.Necessity.regularizationGamma p
  let A := (α⁻¹+1)^2
  let B := (β⁻¹+1)^2
  let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base+i)
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hγ : 0 < γ := by dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : ∀ i, 0 < b i :=
    (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne).1
  have hr : ∀ i, 0 < r i := fun i => PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b i) (base+i) (hb i)
  have hcomp := Wiener.Necessity.regularized_neighboring_values_source base p K hp hp2 hK d hd hs hne
  refine ⟨by positivity, ?_⟩
  intro k j hkj hjk
  obtain ⟨hbcomp, hrcomp⟩ := hcomp k j hkj hjk
  have hscale := (PParabolic.Capacity.Internal.Necessity.regularized_wider_scale base p K hp hp2 hK d hd hs hne k).2
  have hrpow : (r k)^n ≤ (B * r j)^n := by
    gcongr
    exact (hr k).le
  calc
    PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d k * (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d k)^n =
        γ * b k * ((2:ℝ) * r k)^n := by rw [hscale]; rfl
    _ = (γ * (2:ℝ)^n) * b k * (r k)^n := by rw [mul_pow]; ring
    _ ≤ (γ * (2:ℝ)^n) * (A * b j) * ((B * r j)^n) := by
      gcongr
      · exact pow_nonneg (hr k).le _
      · exact mul_nonneg (mul_nonneg hγ.le (by positivity)) (mul_nonneg hA.le (hb j).le)
    _ = (γ * (2:ℝ)^n * A * B^n) * b j * (r j)^n := by rw [mul_pow]; ring


/-- The sum of the at most three neighboring intrinsic capacity terms has
one constant depending only on dimension and exponent. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_sum_source (n : ℕ) (base : ℤ)
    (p K : ℝ) (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p
    let β := (2:ℝ)^(-3/(2*p))
    let γ := PParabolic.Capacity.Necessity.regularizationGamma p
    let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base + i)
    let C : ℝ := γ * (2:ℝ)^n * (α⁻¹ + 1)^2 * ((β⁻¹ + 1)^2)^n
    0 < C ∧
    (∀ k, PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d k * (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d k)^n =
      γ * (2:ℝ)^n * b k * (r k)^n) ∧ ∀ j,
      (∑ k ∈ Finset.Icc (j-2) j,
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d k * (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d k)^n) ≤
          3 * C * b j * (r j)^n := by
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p
  let β := (2:ℝ)^(-3/(2*p))
  let γ := PParabolic.Capacity.Necessity.regularizationGamma p
  let b : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.regularizedSequence α K d i
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p (b i) (base+i)
  let C : ℝ := γ * (2:ℝ)^n * (α⁻¹+1)^2 * ((β⁻¹+1)^2)^n
  have hpoint := PParabolic.Boundary.Internal.Necessity.regularized_neighboring_capacity_summand_source n base p K hp hp2 hK d hd hs hne
  have hC : 0 < C := hpoint.1
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hb : ∀ i, 0 < b i :=
    (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne).1
  have hr : ∀ i, 0 < r i := fun i => PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b i) (base+i) (hb i)
  refine ⟨hC, ?_, ?_⟩
  · intro k
    have hscale := (PParabolic.Capacity.Internal.Necessity.regularized_wider_scale base p K hp hp2 hK d hd hs hne k).2
    change PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d k * ((2:ℝ) * r k)^n = _
    rw [hscale, mul_pow]
    ring
  · intro j
    have hcard : (Finset.Icc (j-2) j).card ≤ 3 := by
      simp only [Nat.card_Icc]
      omega
    have hterm : 0 ≤ C * b j * r j ^ n :=
      mul_nonneg (mul_nonneg hC.le (hb j).le) (pow_nonneg (hr j).le _)
    calc
      (∑ k ∈ Finset.Icc (j-2) j,
          PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p K d k * (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d k)^n) ≤
          ∑ _k ∈ Finset.Icc (j-2) j, C * b j * r j^n := by
            apply Finset.sum_le_sum
            intro k hk
            have h := Finset.mem_Icc.mp hk
            exact hpoint.2 k j h.2 (by omega)
      _ = ((Finset.Icc (j-2) j).card : ℝ) * (C * b j * r j^n) := by simp
      _ ≤ 3 * C * b j * r j ^ n := by
        have hc : ((Finset.Icc (j-2) j).card : ℝ) ≤ 3 := by exact_mod_cast hcard
        nlinarith


end Wiener.Necessity
end
