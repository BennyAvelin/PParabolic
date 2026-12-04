/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Equation.Evolution.CellReaction
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Function.Floor

/-! Measurable rational sections and dyadic repair for scalar reactions.-/

public section
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace PParabolic.Equation.Reaction
/-- Choose measurable rational sections that agree with the original sections
outside one measurable null set; continuity on a full set then gives
almost-everywhere strong measurability for every real section.-/
theorem exists_measurable_rat_sections
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ → ℝ)
    (hm : ∀ q : ℚ, AEStronglyMeasurable (fun x => g x q) μ)
    (E0 : Set X) (hE0 : μ E0ᶜ = 0)
    (hcont : ∀ x ∈ E0, Continuous (g x)) :
    ∃ (h : ℚ → X → ℝ) (B : Set X),
      (∀ q, Measurable (h q)) ∧
      MeasurableSet B ∧ μ B = 0 ∧
      (E0ᶜ ∪ ⋃ q : ℚ, {x | h q x ≠ g x q}) ⊆ B ∧
      ∀ r : ℝ, AEStronglyMeasurable (fun x => g x r) μ := by
  classical
  let h : ℚ → X → ℝ := fun q => (hm q).mk (fun x => g x q)
  have hmeas : ∀ q : ℚ, Measurable (h q) := by
    intro q
    exact (hm q).measurable_mk
  have hrat : ∀ᵐ x ∂μ, ∀ q : ℚ, h q x = g x q := by
    exact eventually_countable_forall.mpr fun q => (hm q).ae_eq_mk.symm
  have hE0ae : ∀ᵐ x ∂μ, x ∈ E0 := ae_iff.mpr hE0
  have hgood : ∀ᵐ x ∂μ, x ∈ E0 ∧ ∀ q : ℚ, h q x = g x q := by
    filter_upwards [hE0ae, hrat] with x hxE hxrat
    exact ⟨hxE, hxrat⟩
  let bad : Set X := E0ᶜ ∪ ⋃ q : ℚ, {x | h q x ≠ g x q}
  have hbadAE : ∀ᵐ x ∂μ, x ∉ bad := by
    filter_upwards [hgood] with x hx
    intro hxbad
    change x ∈ E0ᶜ ∪ ⋃ q : ℚ, {x | h q x ≠ g x q} at hxbad
    rcases hxbad with hxE | hxq
    · exact hxE hx.1
    · obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hxq
      exact hxq (hx.2 q)
  have hbad : μ bad = 0 := by
    change μ {x | x ∈ bad} = 0
    simpa only [not_not] using (ae_iff.mp hbadAE)
  obtain ⟨B, hbadB, hBmeas, hBnull⟩ := exists_measurable_superset_of_null hbad
  have hc : ∀ᵐ x ∂μ, Continuous (g x) := by
    filter_upwards [hE0ae] with x hx
    exact hcont x hx
  have hall : ∀ r : ℝ, AEStronglyMeasurable (fun x => g x r) μ :=
    PParabolic.Equation.Internal.Evolution.aestronglyMeasurable_all_scalar_of_rat
      μ g hm hc
  refine ⟨h, B, hmeas, hBmeas, hBnull, ?_, hall⟩
  exact hbadB

private def dyadicRadius (j : ℕ) : ℕ := j + 1

private def dyadicDenom (j : ℕ) : ℕ := 2 ^ dyadicRadius j

private def dyadicRadiusDenom (j : ℕ) : ℕ := dyadicRadius j * dyadicDenom j

private def dyadicLower (j : ℕ) : ℤ := -((dyadicRadiusDenom j : ℕ) : ℤ)

private def dyadicUpper (j : ℕ) : ℤ := ((dyadicRadiusDenom j : ℕ) : ℤ) - 1

private def dyadicNode (j : ℕ) (k : ℤ) : ℚ := (k : ℚ) / (dyadicDenom j : ℚ)

private def dyadicIndex (j : ℕ) (r : ℝ) : ℤ :=
  max (dyadicLower j) (min (dyadicUpper j) (Int.floor ((dyadicDenom j : ℝ) * r)))

private def dyadicWeight (j : ℕ) (r : ℝ) : ℝ :=
  (dyadicDenom j : ℝ) * r - (dyadicIndex j r : ℝ)

private def dyadicInterpolation {X : Type*} (j : ℕ) (h : ℚ → X → ℝ)
    (x : X) (r : ℝ) : ℝ :=
  if r ≤ -(dyadicRadius j : ℝ) then h (-(dyadicRadius j : ℚ)) x
  else if (dyadicRadius j : ℝ) ≤ r then h (dyadicRadius j : ℚ) x
  else
    (1 - dyadicWeight j r) * h (dyadicNode j (dyadicIndex j r)) x +
      dyadicWeight j r * h (dyadicNode j (dyadicIndex j r + 1)) x

private theorem dyadicLower_le_upper (j : ℕ) : dyadicLower j ≤ dyadicUpper j := by
  have hR : 0 < (dyadicRadiusDenom j : ℤ) := by
    dsimp [dyadicRadiusDenom, dyadicRadius, dyadicDenom]
    exact_mod_cast Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos (by decide))
  dsimp [dyadicLower, dyadicUpper]
  omega

private theorem dyadicIndex_mem (j : ℕ) (r : ℝ) :
    dyadicIndex j r ∈ Finset.Icc (dyadicLower j) (dyadicUpper j) := by
  apply Finset.mem_Icc.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (dyadicLower_le_upper j) (min_le_left _ _)

private theorem dyadicIndex_eq_floor_of_inner {j : ℕ} {r : ℝ}
    (hlo : -(dyadicRadius j : ℝ) < r) (hhi : r < dyadicRadius j) :
    dyadicIndex j r = Int.floor ((dyadicDenom j : ℝ) * r) := by
  have hden : 0 < (dyadicDenom j : ℝ) := by
    dsimp [dyadicDenom]
    positivity
  have hfloorLo : dyadicLower j ≤ Int.floor ((dyadicDenom j : ℝ) * r) := by
    have hmul : -((dyadicRadius j : ℝ) * (dyadicDenom j : ℝ)) ≤
        (dyadicDenom j : ℝ) * r := by
      calc
        -((dyadicRadius j : ℝ) * (dyadicDenom j : ℝ)) =
            (dyadicDenom j : ℝ) * (-(dyadicRadius j : ℝ)) := by ring
        _ ≤ (dyadicDenom j : ℝ) * r :=
          mul_le_mul_of_nonneg_left (le_of_lt hlo) hden.le
    have hcast : (dyadicLower j : ℝ) =
        -((dyadicRadius j : ℝ) * (dyadicDenom j : ℝ)) := by
      simp [dyadicLower, dyadicRadiusDenom, Nat.cast_mul]
    calc
      dyadicLower j = Int.floor (dyadicLower j : ℝ) := by simp
      _ ≤ Int.floor ((dyadicDenom j : ℝ) * r) := by
        apply Int.floor_mono
        rw [hcast]
        exact hmul
  have hfloorHi : Int.floor ((dyadicDenom j : ℝ) * r) <
      (dyadicRadiusDenom j : ℤ) := by
    apply Int.floor_lt.mpr
    have hmul : (dyadicDenom j : ℝ) * r <
        (dyadicRadius j : ℝ) * (dyadicDenom j : ℝ) := by
      simpa only [mul_comm] using mul_lt_mul_of_pos_right hhi hden
    simpa [dyadicRadiusDenom, Nat.cast_mul, mul_comm] using hmul
  have hfloorLe : Int.floor ((dyadicDenom j : ℝ) * r) ≤ dyadicUpper j := by
    dsimp [dyadicUpper]
    omega
  have hidx : dyadicIndex j r = min (dyadicUpper j)
      (Int.floor ((dyadicDenom j : ℝ) * r)) := by
    dsimp [dyadicIndex]
    rw [max_eq_right (le_min (dyadicLower_le_upper j) hfloorLo)]
  rw [hidx, min_eq_right hfloorLe]

private theorem dyadicIndex_weight_bounds {j : ℕ} {r : ℝ}
    (hlo : -(dyadicRadius j : ℝ) < r) (hhi : r < dyadicRadius j) :
    0 ≤ dyadicWeight j r ∧ dyadicWeight j r ≤ 1 := by
  rw [dyadicWeight, dyadicIndex_eq_floor_of_inner hlo hhi]
  constructor
  · exact sub_nonneg.mpr (Int.floor_le _)
  · have h := Int.lt_floor_add_one ((dyadicDenom j : ℝ) * r)
    linarith

private theorem dyadicNode_gap (j : ℕ) (k : ℤ) :
    ((dyadicNode j (k + 1) : ℚ) : ℝ) - ((dyadicNode j k : ℚ) : ℝ) =
      1 / (dyadicDenom j : ℝ) := by
  have hcast (i : ℤ) : ((dyadicNode j i : ℚ) : ℝ) =
      (i : ℝ) / (dyadicDenom j : ℝ) := by
    simp [dyadicNode, Rat.cast_div]
  rw [hcast, hcast]
  field_simp
  simp only [Int.cast_add, Int.cast_one]
  ring_nf

private theorem dyadicNode_brackets {j : ℕ} {r : ℝ}
    (hlo : -(dyadicRadius j : ℝ) < r) (hhi : r < dyadicRadius j) :
    ((dyadicNode j (dyadicIndex j r) : ℚ) : ℝ) ≤ r ∧
      r ≤ ((dyadicNode j (dyadicIndex j r + 1) : ℚ) : ℝ) := by
  have hidx := dyadicIndex_eq_floor_of_inner hlo hhi
  have hden : 0 < (dyadicDenom j : ℝ) := by
    dsimp [dyadicDenom]
    positivity
  have hcast (k : ℤ) : ((dyadicNode j k : ℚ) : ℝ) =
      (k : ℝ) / (dyadicDenom j : ℝ) := by
    simp [dyadicNode, Rat.cast_div]
  constructor
  · rw [hcast, hidx]
    apply (div_le_iff₀ hden).2
    simpa only [mul_comm] using Int.floor_le ((dyadicDenom j : ℝ) * r)
  · rw [hcast, hidx]
    apply le_of_lt
    apply (lt_div_iff₀ hden).2
    simpa only [mul_comm, Int.cast_add, Int.cast_one] using
      Int.lt_floor_add_one ((dyadicDenom j : ℝ) * r)

private theorem dyadicDenom_tendsto :
    Tendsto (fun j : ℕ => (dyadicDenom j : ℝ)) atTop atTop := by
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  simpa [dyadicDenom, dyadicRadius, Nat.cast_pow] using hpow

private theorem dyadicDenom_inv_tendsto :
    Tendsto (fun j : ℕ => 1 / (dyadicDenom j : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp dyadicDenom_tendsto
  convert h using 1
  ext j
  simp [one_div]

private theorem dyadic_interior_eventually (r : ℝ) :
    ∀ᶠ j : ℕ in atTop, -(dyadicRadius j : ℝ) < r ∧ r < dyadicRadius j := by
  obtain ⟨N, hN⟩ := exists_nat_gt |r|
  have hrad : ∀ᶠ j : ℕ in atTop, (N : ℝ) ≤ (dyadicRadius j : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with j hj
    change (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ_of_le hj
  filter_upwards [hrad] with j hj
  exact abs_lt.mp (lt_of_lt_of_le hN hj)

private theorem dyadicNode_left_tendsto (r : ℝ) :
    Tendsto (fun j : ℕ => ((dyadicNode j (dyadicIndex j r) : ℚ) : ℝ))
      atTop (𝓝 r) := by
  have hinv := dyadicDenom_inv_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : ∀ᶠ j : ℕ in atTop, 1 / (dyadicDenom j : ℝ) < ε :=
    hinv.eventually (Iio_mem_nhds hε)
  have hboth := (dyadic_interior_eventually r).and hsmall
  obtain ⟨N, hN⟩ := eventually_atTop.1 hboth
  refine ⟨N, ?_⟩
  intro j hj
  obtain ⟨hjInt, hsmall⟩ := hN j hj
  have hb := dyadicNode_brackets hjInt.1 hjInt.2
  have hgap := dyadicNode_gap j (dyadicIndex j r)
  have hdist : dist ((dyadicNode j (dyadicIndex j r) : ℚ) : ℝ) r ≤
      1 / (dyadicDenom j : ℝ) := by
    rw [Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith [hb.1, hb.2, hgap]
  simpa only [Real.dist_eq] using hdist.trans_lt hsmall

private theorem dyadicNode_right_tendsto (r : ℝ) :
    Tendsto (fun j : ℕ => ((dyadicNode j (dyadicIndex j r + 1) : ℚ) : ℝ))
      atTop (𝓝 r) := by
  have hinv := dyadicDenom_inv_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : ∀ᶠ j : ℕ in atTop, 1 / (dyadicDenom j : ℝ) < ε :=
    hinv.eventually (Iio_mem_nhds hε)
  have hboth := (dyadic_interior_eventually r).and hsmall
  obtain ⟨N, hN⟩ := eventually_atTop.1 hboth
  refine ⟨N, ?_⟩
  intro j hj
  obtain ⟨hjInt, hsmall⟩ := hN j hj
  have hb := dyadicNode_brackets hjInt.1 hjInt.2
  have hgap := dyadicNode_gap j (dyadicIndex j r)
  have hdist : dist ((dyadicNode j (dyadicIndex j r + 1) : ℚ) : ℝ) r ≤
      1 / (dyadicDenom j : ℝ) := by
    rw [Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith [hb.1, hb.2, hgap]
  simpa only [Real.dist_eq] using hdist.trans_lt hsmall

private theorem weighted_average_dist_le (a b c θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    dist ((1 - θ) * a + θ * b) c ≤ dist a c + dist b c := by
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have hleft : |1 - θ| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hθ1)]
    linarith
  have hright : |θ| ≤ 1 := by
    rw [abs_of_nonneg hθ0]
    exact hθ1
  have halg : (1 - θ) * a + θ * b - c =
      (1 - θ) * (a - c) + θ * (b - c) := by ring
  rw [halg]
  calc
    |(1 - θ) * (a - c) + θ * (b - c)| ≤
        |(1 - θ) * (a - c)| + |θ * (b - c)| := abs_add_le _ _
    _ = |1 - θ| * |a - c| + |θ| * |b - c| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |a - c| + 1 * |b - c| := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hleft (abs_nonneg (a - c)))
        (mul_le_mul_of_nonneg_right hright (abs_nonneg (b - c)))
    _ = |a - c| + |b - c| := by ring

private theorem dyadicInterpolation_tendsto {X : Type*} (h : ℚ → X → ℝ) (x : X)
    (g : ℝ → ℝ) (hagree : ∀ q : ℚ, h q x = g q)
    (hcont : Continuous g) (r : ℝ) :
    Tendsto (fun j : ℕ => dyadicInterpolation j h x r) atTop (𝓝 (g r)) := by
  let q₀ : ℕ → ℝ := fun j => ((dyadicNode j (dyadicIndex j r) : ℚ) : ℝ)
  let q₁ : ℕ → ℝ := fun j => ((dyadicNode j (dyadicIndex j r + 1) : ℚ) : ℝ)
  let mix : ℕ → ℝ := fun j =>
    (1 - dyadicWeight j r) * g (q₀ j) + dyadicWeight j r * g (q₁ j)
  have hq₀ : Tendsto q₀ atTop (𝓝 r) := dyadicNode_left_tendsto r
  have hq₁ : Tendsto q₁ atTop (𝓝 r) := dyadicNode_right_tendsto r
  have hg₀ : Tendsto (fun j => g (q₀ j)) atTop (𝓝 (g r)) :=
    hcont.continuousAt.tendsto.comp hq₀
  have hg₁ : Tendsto (fun j => g (q₁ j)) atTop (𝓝 (g r)) :=
    hcont.continuousAt.tendsto.comp hq₁
  have hsmall₀ (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j : ℕ in atTop, dist (g (q₀ j)) (g r) < ε :=
    hg₀.eventually (Metric.ball_mem_nhds _ hε)
  have hsmall₁ (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j : ℕ in atTop, dist (g (q₁ j)) (g r) < ε :=
    hg₁.eventually (Metric.ball_mem_nhds _ hε)
  have hform (j : ℕ) (hj : -(dyadicRadius j : ℝ) < r ∧ r < dyadicRadius j) :
      dyadicInterpolation j h x r = mix j := by
    have hq₀j : h (dyadicNode j (dyadicIndex j r)) x = g (q₀ j) := by
      exact hagree _
    have hq₁j : h (dyadicNode j (dyadicIndex j r + 1)) x = g (q₁ j) := by
      exact hagree _
    dsimp [dyadicInterpolation, mix, q₀, q₁]
    rw [if_neg (not_le_of_gt hj.1), if_neg (not_le_of_gt hj.2), hq₀j, hq₁j]
  have hmix : Tendsto mix atTop (𝓝 (g r)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have heps : 0 < ε / 2 := by positivity
    have h0 := hsmall₀ (ε / 2) heps
    have h1 := hsmall₁ (ε / 2) heps
    have hboth := (dyadic_interior_eventually r).and (h0.and h1)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hboth
    refine ⟨N, ?_⟩
    intro j hj
    obtain ⟨hjInt, hjSmall⟩ := hN j hj
    obtain ⟨h0j, h1j⟩ := hjSmall
    have hθ := dyadicIndex_weight_bounds hjInt.1 hjInt.2
    calc
      dist (mix j) (g r) ≤ dist (g (q₀ j)) (g r) + dist (g (q₁ j)) (g r) := by
        dsimp [mix]
        exact weighted_average_dist_le _ _ _ _ hθ.1 hθ.2
      _ < ε := by linarith
  have heq : (fun j : ℕ => dyadicInterpolation j h x r) =ᶠ[atTop] mix := by
    filter_upwards [dyadic_interior_eventually r] with j hj
    exact hform j hj
  exact Filter.Tendsto.congr' heq.symm hmix

private theorem measurable_eval_finite_int_index {X : Type*} [MeasurableSpace X]
    (k : ℝ → ℤ) (hk : Measurable k) (S : Finset ℤ) (hkS : ∀ r, k r ∈ S)
    (f : ℤ → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun z : X × ℝ => f (k z.2) z.1) := by
  classical
  have hset (i : ℤ) : MeasurableSet {z : X × ℝ | k z.2 = i} := by
    apply (measurableSet_singleton i).preimage
    exact hk.comp measurable_snd
  have hterm (i : ℤ) :
      Measurable (fun z : X × ℝ => if k z.2 = i then f i z.1 else 0) := by
    apply Measurable.ite (hset i)
    · exact (hf i).comp measurable_fst
    · exact measurable_const
  have heq : (fun z : X × ℝ => f (k z.2) z.1) =
      fun z => ∑ i ∈ S, (if k z.2 = i then f i z.1 else 0) := by
    funext z
    symm
    rw [Finset.sum_eq_single (k z.2)]
    · simp
    · intro i hi hne
      simp [hne.symm]
    · intro hnot
      exact (hnot (hkS z.2)).elim
  rw [heq]
  exact Finset.measurable_sum S (by intro i hi; exact hterm i)

private theorem dyadicIndex_measurable (j : ℕ) : Measurable (dyadicIndex j) := by
  unfold dyadicIndex
  have hfloor : Measurable (fun r : ℝ => Int.floor ((dyadicDenom j : ℝ) * r)) := by
    exact Int.measurable_floor.comp (measurable_const.mul measurable_id)
  exact measurable_const.max (measurable_const.min hfloor)

private theorem dyadicInterpolation_joint_measurable {X : Type*} [MeasurableSpace X]
    (h : ℚ → X → ℝ) (hh : ∀ q, Measurable (h q)) (j : ℕ) :
    Measurable (fun z : X × ℝ => dyadicInterpolation j h z.1 z.2) := by
  classical
  have hS : ∀ r, dyadicIndex j r ∈ Finset.Icc (dyadicLower j) (dyadicUpper j) :=
    dyadicIndex_mem j
  let f : ℤ → X → ℝ := fun k => h (dyadicNode j k)
  have hf : ∀ k, Measurable (f k) := fun k => hh _
  have hev0 := measurable_eval_finite_int_index (fun r => dyadicIndex j r)
    (dyadicIndex_measurable j) (Finset.Icc (dyadicLower j) (dyadicUpper j)) hS f hf
  have hS1 : ∀ r, dyadicIndex j r + 1 ∈
      Finset.Icc (dyadicLower j + 1) (dyadicUpper j + 1) := by
    intro r
    rcases Finset.mem_Icc.mp (hS r) with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hk1 : Measurable (fun r : ℝ => dyadicIndex j r + 1) := by
    exact (dyadicIndex_measurable j).add measurable_const
  have hev1 := measurable_eval_finite_int_index (fun r => dyadicIndex j r + 1) hk1
    (Finset.Icc (dyadicLower j + 1) (dyadicUpper j + 1)) hS1
    (fun k => h (dyadicNode j k)) (fun k => hh _)
  have hweight : Measurable (fun z : X × ℝ => dyadicWeight j z.2) := by
    unfold dyadicWeight
    have hki : Measurable (fun r : ℝ => (dyadicIndex j r : ℝ)) := by
      exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (dyadicIndex_measurable j)
    exact (measurable_const.mul measurable_snd).sub (hki.comp measurable_snd)
  have hinner : Measurable (fun z : X × ℝ =>
      (1 - dyadicWeight j z.2) * h (dyadicNode j (dyadicIndex j z.2)) z.1 +
        dyadicWeight j z.2 * h (dyadicNode j (dyadicIndex j z.2 + 1)) z.1) := by
    have hev0' : Measurable (fun z : X × ℝ => f (dyadicIndex j z.2) z.1) := by
      simpa [f] using hev0
    have hev1' : Measurable (fun z : X × ℝ =>
        h (dyadicNode j (dyadicIndex j z.2 + 1)) z.1) := by
      simpa using hev1
    exact (measurable_const.sub hweight).mul hev0' |>.add (hweight.mul hev1')
  have hradius : MeasurableSet {z : X × ℝ | (dyadicRadius j : ℝ) ≤ z.2} := by
    exact measurableSet_Ici.preimage measurable_snd
  have hleft : MeasurableSet {z : X × ℝ | z.2 ≤ -(dyadicRadius j : ℝ)} := by
    exact measurableSet_Iic.preimage measurable_snd
  unfold dyadicInterpolation
  apply Measurable.ite hleft
  · exact (hh _).comp measurable_fst
  · apply Measurable.ite hradius
    · exact (hh _).comp measurable_fst
    · exact hinner

/-- (manuscript, `supp:lem:reaction-repair`): Construct an original-base measurable
repair from finitely many dyadic interpolants, retaining the common full set,
simultaneous scalar equality, continuous antitone sections, and the `max M 0` bound
even when `M` is negative.
-/
theorem exists_measurable_antitone_repair {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r : ℝ, AEStronglyMeasurable (fun x => g x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (g x) ∧ Antitone (g x) ∧ ∀ r, |g x r| ≤ M) :
    ∃ (E : Set X) (gtilde : X → ℝ → ℝ),
      MeasurableSet E ∧ μ Eᶜ = 0 ∧
      (∀ x ∈ E, ∀ r, gtilde x r = g x r ∧ |gtilde x r| ≤ M) ∧
      (∀ x, Continuous (gtilde x) ∧ Antitone (gtilde x) ∧
        ∀ r, |gtilde x r| ≤ max M 0) ∧
      (∀ x ∉ E, ∀ r, gtilde x r = 0) ∧
      (∀ r, Measurable (fun x => gtilde x r)) ∧
      Measurable (fun z : X × ℝ => gtilde z.1 z.2) := by
  classical
  let E₀ : Set X := {x | Continuous (g x) ∧ Antitone (g x) ∧ ∀ r, |g x r| ≤ M}
  have hcE₀ : ∀ᵐ x ∂μ, x ∈ E₀ := hc
  have hE₀ : μ E₀ᶜ = 0 := by
    exact ae_iff.mp hcE₀
  have hmq : ∀ q : ℚ, AEStronglyMeasurable (fun x => g x q) μ := by
    intro q
    exact hm (q : ℝ)
  obtain ⟨h, B, hhmeas, hBmeas, hBnull, hbad, _hall⟩ :=
    exists_measurable_rat_sections μ g hmq E₀ hE₀ (fun x hx => hx.1)
  let E : Set X := Bᶜ
  let seq (x : X) (r : ℝ) (j : ℕ) : ℝ :=
    if x ∈ E then dyadicInterpolation j h x r else 0
  let gtilde (x : X) (r : ℝ) : ℝ := limsup (seq x r) atTop
  have hEmeas : MeasurableSet E := by
    dsimp [E]
    exact hBmeas.compl
  have hEnull : μ Eᶜ = 0 := by
    simpa [E] using hBnull
  have hEdata (x : X) (hx : x ∈ E) :
      x ∈ E₀ ∧ ∀ q : ℚ, h q x = g x q := by
    have hxB : x ∉ B := by simpa [E] using hx
    have hxnotbad : x ∉ E₀ᶜ ∪ ⋃ q : ℚ, {x | h q x ≠ g x q} := by
      intro hxbad
      exact hxB (hbad hxbad)
    have hxgood : x ∉ E₀ᶜ := fun hxc => hxnotbad (Or.inl hxc)
    have hx₀ : x ∈ E₀ := by
      by_contra hx₀
      exact hxgood (by simpa using hx₀)
    refine ⟨hx₀, ?_⟩
    intro q
    by_contra hneq
    exact hxnotbad (Or.inr (Set.mem_iUnion.mpr ⟨q, hneq⟩))
  have hseq_meas (j : ℕ) : Measurable (fun z : X × ℝ => seq z.1 z.2 j) := by
    dsimp [seq]
    apply Measurable.ite (hEmeas.preimage measurable_fst)
    · exact dyadicInterpolation_joint_measurable h hhmeas j
    · exact measurable_const
  have hjoint : Measurable (fun z : X × ℝ => gtilde z.1 z.2) := by
    dsimp [gtilde]
    exact Measurable.limsup hseq_meas
  have hsection (r : ℝ) : Measurable (fun x => gtilde x r) := by
    change Measurable (fun x => limsup (seq x r) atTop)
    have hseq (j : ℕ) : Measurable (fun x => seq x r j) := by
      dsimp [seq]
      apply Measurable.ite (hEmeas.preimage measurable_id)
      · have hinterp := dyadicInterpolation_joint_measurable h hhmeas j
        exact hinterp.comp (measurable_id.prodMk measurable_const)
      · exact measurable_const
    exact Measurable.limsup hseq
  have hrepair_eq (x : X) (hx : x ∈ E) (r : ℝ) : gtilde x r = g x r := by
    have hxdata := hEdata x hx
    have hlim : Tendsto (fun j : ℕ => dyadicInterpolation j h x r) atTop (𝓝 (g x r)) := by
      exact dyadicInterpolation_tendsto h x (g x) hxdata.2 hxdata.1.1 r
    have hlimsup : limsup (fun j : ℕ => dyadicInterpolation j h x r) atTop = g x r :=
      hlim.limsup_eq
    simpa [gtilde, seq, hx] using hlimsup
  have hrepair_zero (x : X) (hx : x ∉ E) (r : ℝ) : gtilde x r = 0 := by
    simp [gtilde, seq, hx]
  refine ⟨E, gtilde, hEmeas, hEnull, ?_, ?_, ?_, ?_, hjoint⟩
  · intro x hx r
    rw [hrepair_eq x hx r]
    exact ⟨rfl, (hEdata x hx).1.2.2 r⟩
  · intro x
    by_cases hx : x ∈ E
    · have hfunc : gtilde x = g x := funext (hrepair_eq x hx)
      rw [hfunc]
      exact ⟨(hEdata x hx).1.1, (hEdata x hx).1.2.1,
        fun r => ((hEdata x hx).1.2.2 r).trans (le_max_left M 0)⟩
    · have hfunc : gtilde x = fun _ => 0 := funext (hrepair_zero x hx)
      rw [hfunc]
      exact ⟨continuous_const, antitone_const,
        fun _ => by simpa only [abs_zero] using (le_max_right M 0)⟩
  · exact hrepair_zero
  · exact hsection

end PParabolic.Equation.Reaction
