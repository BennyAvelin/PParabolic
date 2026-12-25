/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Series.DyadicRadius
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Wiener.StationaryCylinder.NotSummableEllipticWienerDensityOfIntrinsicStationary.DyadicClock

import PParabolic.Boundary.API.IntrinsicCriterion
import PParabolic.Boundary.Wiener.IntrinsicTail
import PParabolic.Capacity.Product.StationaryUpper
import PParabolic.Elliptic.Capacity.ComplementBall
import PParabolic.Elliptic.Capacity.WienerDensityBounds
import PParabolic.GeneralReference.Capacity.EllipticComparison
import PParabolic.GeneralReference.EllipticCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reverse row and series transfer estimates for the stationary intrinsic Wiener criterion. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary

private noncomputable def complementBallEllipticCapacity {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (r : ℝ) (hr : 0 < r) : ℝ≥0∞ :=
  PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
    (PParabolic.Elliptic.closedComplementBall D r) (PParabolic.Elliptic.closed_complement_ball_properties D hD r hr).1
    (Set.subset_univ (PParabolic.Elliptic.closedComplementBall D r))

private theorem capacity_ratio_bin_le {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (k : ℕ) (r : ℝ) (hr : 0 < r)
    (hlow : PParabolic.Analysis.dyadicRadius (k + 1) < r)
    (hhigh : r ≤ PParabolic.Analysis.dyadicRadius k) :
    (complementBallEllipticCapacity p hp D hD r hr).toReal /
        r ^ ((n : ℝ) - p.val) ≤
      (2 : ℝ) ^ ((n : ℝ) - p.val) *
        ((complementBallEllipticCapacity p hp D hD
          (PParabolic.Analysis.dyadicRadius k)
          ((PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k)).toReal /
          PParabolic.Analysis.dyadicRadius k ^ ((n : ℝ) - p.val)) := by
  let R := PParabolic.Analysis.dyadicRadius k
  let β := (n : ℝ) - p.val
  have hR : 0 < R :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k
  have hstep : PParabolic.Analysis.dyadicRadius (k + 1) = R / 2 := by
    dsimp [R, PParabolic.Analysis.dyadicRadius]
    rw [pow_succ]
    norm_num [div_eq_mul_inv]
  have hhalf : 0 < R / 2 := div_pos hR (by norm_num)
  have hhalf_lt : R / 2 < r := by
    rw [← hstep]
    exact hlow
  have hβ : 0 < β := by dsimp [β]; linarith
  have hRpow : 0 < R ^ β := Real.rpow_pos_of_pos hR β
  have hhalfPow : 0 < (R / 2) ^ β := Real.rpow_pos_of_pos hhalf β
  have hrPow : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  have hpow : (R / 2) ^ β < r ^ β :=
    Real.rpow_lt_rpow hhalf.le hhalf_lt hβ
  have hcapReal :
      (complementBallEllipticCapacity p hp D hD r hr).toReal ≤
        (complementBallEllipticCapacity p hp D hD R hR).toReal := by
    dsimp [complementBallEllipticCapacity]
    exact (PParabolic.GeneralReference.elliptic_capacity_univ_mono p hp (PParabolic.Elliptic.closedComplementBall D r)
      (PParabolic.Elliptic.closedComplementBall D R) (PParabolic.Elliptic.closed_complement_ball_properties D hD r hr).1
      (PParabolic.Elliptic.closed_complement_ball_properties D hD R hR).1
      ((PParabolic.Elliptic.closed_complement_ball_properties D hD r hr).2.2.1 R hhigh)).2
  have hnum :
      (complementBallEllipticCapacity p hp D hD r hr).toReal / r ^ β ≤
        (complementBallEllipticCapacity p hp D hD R hR).toReal / r ^ β :=
    div_le_div_of_nonneg_right hcapReal hrPow.le
  have hdenom :
      (complementBallEllipticCapacity p hp D hD R hR).toReal / r ^ β ≤
        (complementBallEllipticCapacity p hp D hD R hR).toReal / (R / 2) ^ β := by
    apply (div_le_div_iff₀ hrPow hhalfPow).2
    exact mul_le_mul_of_nonneg_left hpow.le ENNReal.toReal_nonneg
  have hdivPow : (R / 2) ^ β = R ^ β / (2 : ℝ) ^ β :=
    Real.div_rpow hR.le (by norm_num) β
  have hquot :
      (complementBallEllipticCapacity p hp D hD R hR).toReal / (R / 2) ^ β =
        (2 : ℝ) ^ β *
          ((complementBallEllipticCapacity p hp D hD R hR).toReal / R ^ β) := by
    rw [hdivPow]
    field_simp [ne_of_gt hRpow,
      ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β)]
  calc
    (complementBallEllipticCapacity p hp D hD r hr).toReal / r ^ β ≤
        (complementBallEllipticCapacity p hp D hD R hR).toReal / r ^ β := hnum
    _ ≤ (complementBallEllipticCapacity p hp D hD R hR).toReal / (R / 2) ^ β := hdenom
    _ = (2 : ℝ) ^ β *
          ((complementBallEllipticCapacity p hp D hD R hR).toReal / R ^ β) := hquot

/-- The fixed bin threshold
`A_k = C₁ a b_k`, with the coefficient from the product upper bound. -/
def dyadicBinThreshold {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (C Cstar a : ℝ) (k : ℕ) : ℝ :=
  (C / Cstar) ^ (1 / (p.val - 1)) *
    (2 : ℝ) ^ (((n : ℝ) - p.val) / (p.val - 1)) * a *
      PParabolic.Elliptic.wienerDensity p hp D hD k

/-- One frame-independent product
constant defines a single sequence `A_k = C₁ a b_k`, and every admissible
increment in its canonical bin is bounded by that sequence. -/
theorem admissible_increment_le_dyadic_bin_threshold {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L Cstar : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D)
        (hDb : Bornology.IsBounded D)
        (h0 : (0 : PParabolic.Space n) ∈ frontier D)
        (a : ℝ) (ha : 0 < a),
        ∃ A : ℕ → ℝ,
          (∀ k : ℕ, A k = dyadicBinThreshold p hp D hD C Cstar a k) ∧
          ∀ (j : ℕ) (_hj : 3 ≤ j) (q : ℝ) (hq : 0 < q),
            q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p
              (Or.inr hp)
              (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
                D hD hDb h0) a ha j →
            PParabolic.intrinsicRadius p j q hq ≤ 1 →
            ∃! k : ℕ,
              PParabolic.Analysis.dyadicRadius (k + 1) < PParabolic.intrinsicRadius p j q hq ∧
                PParabolic.intrinsicRadius p j q hq ≤ PParabolic.Analysis.dyadicRadius k ∧
                q ≤ A k := by
  obtain ⟨C, hC, hAdmissibleBound⟩ :=
    PParabolic.GeneralReference.admissibleIncrement_lt_normalized_ellipticCapacity hn p hp hpn
  refine ⟨C, hC, ?_⟩
  intro L Cstar hL hCstar D hD hDb h0 a ha
  refine ⟨fun k => dyadicBinThreshold p hp D hD C Cstar a k, ?_⟩
  constructor
  · intro k
    rfl
  · intro j hj q hq hadm hr1
    let r := PParabolic.intrinsicRadius p j q hq
    let α := 1 / (p.val - 1)
    let β := (n : ℝ) - p.val
    have hr : 0 < r :=
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity
        p j q hq).2.1
    obtain ⟨k, hbin, hbin_unique⟩ :=
      PParabolic.Analysis.dyadic_radius_exists_unique_bin r hr hr1
    have hR : 0 < PParabolic.Analysis.dyadicRadius k :=
      (PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k
    have hcapacityRatio :=
      capacity_ratio_bin_le p hp hpn D hD k r hr hbin.1 hbin.2
    have hdensity := PParabolic.Elliptic.wiener_density_eq_capacity_and_nonneg p hp D hD k
    have hα : 0 < α := by
      dsimp [α]
      exact one_div_pos.mpr (by linarith [hp])
    have hratioNonneg :
        0 ≤ (complementBallEllipticCapacity p hp D hD r hr).toReal / r ^ β :=
      div_nonneg ENNReal.toReal_nonneg (Real.rpow_pos_of_pos hr β).le
    have hscaledDensity :
        ((complementBallEllipticCapacity p hp D hD r hr).toReal / r ^ β) ^ α ≤
          (2 : ℝ) ^ (β * α) *
            PParabolic.Elliptic.wienerDensity p hp D hD k := by
      calc
        _ ≤ ((2 : ℝ) ^ β *
              ((complementBallEllipticCapacity p hp D hD
                (PParabolic.Analysis.dyadicRadius k) hR).toReal /
                PParabolic.Analysis.dyadicRadius k ^ β)) ^ α :=
          Real.rpow_le_rpow hratioNonneg hcapacityRatio hα.le
        _ = (2 : ℝ) ^ (β * α) *
              PParabolic.Elliptic.wienerDensity p hp D hD k := by
          rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) β)
            (div_nonneg ENNReal.toReal_nonneg
              (Real.rpow_pos_of_pos hR β).le)]
          rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
          have hFormula :
              PParabolic.Elliptic.wienerDensity p hp D hD k =
                ((complementBallEllipticCapacity p hp D hD
                    (PParabolic.Analysis.dyadicRadius k) hR).toReal /
                  PParabolic.Analysis.dyadicRadius k ^ β) ^ α := by
            simpa only [complementBallEllipticCapacity, β, α] using hdensity.1
          rw [← hFormula]
    have hcoeff : 0 ≤ (C / Cstar) ^ α :=
      (Real.rpow_pos_of_pos (div_pos hC hCstar) α).le
    have hqBound :
        q < a * (C / Cstar) ^ α *
          ((complementBallEllipticCapacity p hp D hD r hr).toReal / r ^ β) ^ α := by
      have h := hAdmissibleBound L Cstar hL hCstar D hD hDb h0 a ha j hj q hq hadm
      simpa only [r, α, β, complementBallEllipticCapacity] using h
    have hβexp :
        β * α = ((n : ℝ) - p.val) / (p.val - 1) := by
      dsimp [α, β]
      field_simp [ne_of_gt (show 0 < p.val - 1 by linarith [hp])]
    have hqThreshold : q ≤
        dyadicBinThreshold p hp D hD C Cstar a k := by
      exact le_of_lt (calc
        q < a * (C / Cstar) ^ α *
            ((complementBallEllipticCapacity p hp D hD r hr).toReal / r ^ β) ^ α := hqBound
        _ ≤ a * (C / Cstar) ^ α *
              ((2 : ℝ) ^ (β * α) *
                PParabolic.Elliptic.wienerDensity p hp D hD k) :=
          mul_le_mul_of_nonneg_left hscaledDensity
            (mul_nonneg ha.le hcoeff)
        _ = dyadicBinThreshold p hp D hD C Cstar a k := by
          dsimp [dyadicBinThreshold]
          rw [hβexp]
          ring)
    refine ⟨k, ⟨hbin.1, hbin.2, hqThreshold⟩, ?_⟩
    intro l hl
    exact hbin_unique l ⟨hl.1, hl.2.1⟩

/-- One fixed dyadic threshold sequence
majorizes each retained intrinsic Wiener term by the corresponding ENNReal
row, including when that row is infinite. -/
theorem intrinsic_wiener_term_le_tsum_clock_row {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L Cstar : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D)
        (hDb : Bornology.IsBounded D)
        (h0 : (0 : PParabolic.Space n) ∈ frontier D)
        (a : ℝ) (ha : 0 < a),
        ∃ J : ℕ, 3 ≤ J ∧
          (∀ j : ℕ, J ≤ j → PParabolic.intrinsicRadius p j a ha ≤ 1) ∧
          ∃ A : ℕ → ℝ,
            (∀ k : ℕ, A k = dyadicBinThreshold p hp D hD C Cstar a k) ∧
            (∀ (j : ℕ), 3 ≤ j →
              PParabolic.intrinsicRadius p j a ha ≤ 1 →
              ENNReal.ofReal (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
                (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
                  D hD hDb h0) a ha j) ≤
                ∑' k : ℕ, clockColumnTerm p j k (A k)) := by

  obtain ⟨C, hC, hBinBound⟩ := admissible_increment_le_dyadic_bin_threshold hn p hp hpn
  refine ⟨C, hC, ?_⟩
  intro L Cstar hL hCstar D hD hDb h0 a ha
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
    D hD hDb h0
  obtain ⟨J, hJ, hJradius, hRadiusMono, _⟩ := PParabolic.exists_intrinsic_radius_bound_and_summable_of_tail hn p hp T a ha
  obtain ⟨A, hA, hBin⟩ := hBinBound L Cstar hL hCstar D hD hDb h0 a ha
  refine ⟨J, hJ, hJradius, A, hA, ?_⟩
  intro j hj hr
  have hsup := PParabolic.Capacity.Sufficiency.intrinsic_wiener_term_bounds hn p (Or.inr hp) T a ha j
  let row : ℝ≥0∞ := ∑' k : ℕ, clockColumnTerm p j k (A k)
  have hqrow : ∀ q : ℝ,
      q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p
        (Or.inr hp) T a ha j → ENNReal.ofReal q ≤ row := by
    intro q hqmem
    have hqa : q ≤ a := by
      change 1 ≤ j ∧ ∃ hq' : 0 < q, q ≤ a ∧ _ at hqmem
      rcases hqmem with ⟨_, ⟨_, hqa, _⟩⟩
      exact hqa
    have hqpos : 0 < q := by
      rcases hqmem with ⟨_, ⟨hq', _, _⟩⟩
      exact hq'
    have hqradius : PParabolic.intrinsicRadius p j q hqpos ≤ 1 :=
      (hRadiusMono j q hqpos hqa).trans hr
    obtain ⟨k, hk, _hkUnique⟩ := hBin j hj q hqpos hqmem hqradius
    obtain ⟨l, hl, _hlUnique⟩ :=
      PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary.intrinsic_radius_mem_dyadic_clock_bin (p := p) hp j q hqpos hqradius
    obtain ⟨k₀, hk₀, hk₀Unique⟩ :=
      PParabolic.Analysis.dyadic_radius_exists_unique_bin
        (PParabolic.intrinsicRadius p j q hqpos)
        (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity
          p j q hqpos).2.1 hqradius
    have hkl₀ : k = k₀ := hk₀Unique k ⟨hk.1, hk.2.1⟩
    have hl₀ : l = k₀ := hk₀Unique l ⟨hl.1, hl.2.1⟩
    have hkl : k = l := hkl₀.trans hl₀.symm
    have hclockLower : clockLowerEndpoint p j k < q := by
      simpa [hkl] using hl.2.2.1
    have hclockUpper : q ≤ clockBinFactor p * clockLowerEndpoint p j k := by
      simpa [hkl] using hl.2.2.2
    have hactive : clockLowerEndpoint p j k < A k := hclockLower.trans_le hk.2.2
    have hterm : ENNReal.ofReal q ≤ clockColumnTerm p j k (A k) := by
      rw [clockColumnTerm, if_pos hactive]
      exact ENNReal.ofReal_le_ofReal hclockUpper
    change ENNReal.ofReal q ≤ ∑' k : ℕ, clockColumnTerm p j k (A k)
    exact hterm.trans (le_tsum (fun i => clockColumnTerm p j i (A i)) k)
  change ENNReal.ofReal
    (PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j) ≤ row
  by_cases hfinite : row < ⊤
  · have hqreal : ∀ q : ℝ,
        q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p
          (Or.inr hp) T a ha j → q ≤ row.toReal := by
      intro q hqmem
      exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hfinite)).1 (hqrow q hqmem)
    have hmajor : PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j ≤ row.toReal :=
      hsup.2.2.2.2 row.toReal ENNReal.toReal_nonneg hqreal
    have hconvert :=
      (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hfinite)).2 hmajor
    exact hconvert
  · have hrowTop : row = ⊤ := le_antisymm le_top (le_of_not_gt hfinite)
    rw [hrowTop]
    exact le_top

/-- Summability of the fixed elliptic density implies summability of every retained intrinsic Wiener tail. -/
theorem summable_intrinsic_tail_of_elliptic_density {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a) (J : ℕ)
    (hJ : ∀ j : ℕ, J ≤ j →
      3 ≤ j ∧ PParabolic.intrinsicRadius p j a ha ≤ 1)
    (hdensity : Summable (PParabolic.Elliptic.wienerDensity p hp D hD)) :
    Summable (fun m : ℕ =>
      PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
        (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
          D hD hDb h0) a ha (J + m)) := by

  obtain ⟨C, hC, hRows⟩ := intrinsic_wiener_term_le_tsum_clock_row hn p hp hpn
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
    D hD hDb h0
  obtain ⟨J₀, _hJ₀, _hJ₀radius, A, hA, hrow⟩ :=
    hRows L Cstar hL hCstar D hD hDb h0 a ha
  have hdensity_nonneg (k : ℕ) :
      0 ≤ PParabolic.Elliptic.wienerDensity p hp D hD k :=
    (PParabolic.Elliptic.wiener_density_eq_capacity_and_nonneg p hp D hD k).2.1
  have hA_nonneg (k : ℕ) : 0 ≤ A k := by
    rw [hA k]
    unfold dyadicBinThreshold
    have hbase : 0 < C / Cstar := div_pos hC hCstar
    have hpow₁ : 0 < (C / Cstar) ^ (1 / (p.val - 1)) :=
      Real.rpow_pos_of_pos hbase _
    have hpow₂ : 0 < (2 : ℝ) ^ (((n : ℝ) - p.val) / (p.val - 1)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact mul_nonneg (mul_nonneg (mul_nonneg hpow₁.le hpow₂.le) ha.le)
      (hdensity_nonneg k)
  have hp2 : 0 < p.val - 2 := by linarith
  have hrho : (2 : ℝ) ^ (-1 / (p.val - 2)) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    exact div_neg_of_neg_of_pos (by norm_num) hp2
  have hdenom :
      0 < 1 - (2 : ℝ) ^ (-1 / (p.val - 2)) := by linarith
  have hclock : 0 < clockBinFactor p := by
    unfold clockBinFactor
    exact Real.rpow_pos_of_pos (by norm_num) _
  let B : ℝ :=
    (clockBinFactor p /
        (1 - (2 : ℝ) ^ (-1 / (p.val - 2)))) *
      ((C / Cstar) ^ (1 / (p.val - 1)) *
        (2 : ℝ) ^ (((n : ℝ) - p.val) / (p.val - 1)) * a)
  have hB : 0 < B := by
    dsimp [B]
    have hbase : 0 < C / Cstar := div_pos hC hCstar
    have hpow₁ : 0 < (C / Cstar) ^ (1 / (p.val - 1)) :=
      Real.rpow_pos_of_pos hbase _
    have hpow₂ : 0 < (2 : ℝ) ^ (((n : ℝ) - p.val) / (p.val - 1)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (div_pos hclock hdenom)
      (mul_pos (mul_pos hpow₁ hpow₂) ha)
  have hBsum :
      (∑' k : ℕ,
        ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k)) < ⊤ := by
    calc
      (∑' k : ℕ,
        ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k)) =
          ∑' k : ℕ,
            ENNReal.ofReal B *
              ENNReal.ofReal (PParabolic.Elliptic.wienerDensity p hp D hD k) := by
        apply tsum_congr
        intro k
        exact ENNReal.ofReal_mul hB.le
      _ = ENNReal.ofReal B *
          ∑' k : ℕ, ENNReal.ofReal (PParabolic.Elliptic.wienerDensity p hp D hD k) :=
        ENNReal.tsum_mul_left
      _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdensity.tsum_ofReal_lt_top
  have hcolumn (k : ℕ) :
      (∑' m : ℕ, clockColumnTerm p (J + m) k (A k)) ≤
        ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k) := by
    calc
      (∑' m : ℕ, clockColumnTerm p (J + m) k (A k)) ≤
          ∑' j : ℕ, clockColumnTerm p j k (A k) :=
        tsum_comp_le_tsum_of_injective (f := fun m : ℕ => J + m)
          (fun _ _ hij => Nat.add_left_cancel hij) (fun j => clockColumnTerm p j k (A k))
      _ ≤
          ENNReal.ofReal
            (clockBinFactor p * A k /
              (1 - (2 : ℝ) ^ (-1 / (p.val - 2)))) :=
        tsum_clock_column_le p hp k (A k) (hA_nonneg k)
      _ = ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k) := by
        rw [hA k]
        congr 1
        dsimp [B, dyadicBinThreshold]
        ring
  have hdouble :
      (∑' m : ℕ, ∑' k : ℕ, clockColumnTerm p (J + m) k (A k)) ≤
        ∑' k : ℕ,
          ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k) := by
    calc
      (∑' m : ℕ, ∑' k : ℕ, clockColumnTerm p (J + m) k (A k)) =
          ∑' k : ℕ, ∑' m : ℕ, clockColumnTerm p (J + m) k (A k) :=
        ENNReal.tsum_comm
      _ ≤ ∑' k : ℕ,
          ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k) :=
        ENNReal.tsum_le_tsum hcolumn
  have htail_ennreal :
      (∑' m : ℕ,
        ENNReal.ofReal
          (PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (J + m))) < ⊤ := by
    have hrow_bound (m : ℕ) :
        ENNReal.ofReal
            (PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (J + m)) ≤
          ∑' k : ℕ, clockColumnTerm p (J + m) k (A k) := by
      have hj := hJ (J + m) (Nat.le_add_right J m)
      exact hrow (J + m) hj.1 hj.2
    calc
      (∑' m : ℕ,
        ENNReal.ofReal
          (PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (J + m))) ≤
          ∑' m : ℕ, ∑' k : ℕ, clockColumnTerm p (J + m) k (A k) :=
        ENNReal.tsum_le_tsum hrow_bound
      _ ≤ ∑' k : ℕ,
          ENNReal.ofReal (B * PParabolic.Elliptic.wienerDensity p hp D hD k) :=
        hdouble
      _ < ⊤ := hBsum
  have htail_real := ENNReal.summable_toReal htail_ennreal.ne
  have hterm_nonneg (m : ℕ) :
      0 ≤ PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (J + m) :=
    (PParabolic.Capacity.Sufficiency.intrinsic_wiener_term_bounds hn p (Or.inr hp) T a ha (J + m)).1
  simpa only [ENNReal.toReal_ofReal (hterm_nonneg _)] using htail_real

end PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary
