/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Series.DyadicRadius

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Reverse-clock dyadic bin estimates for the intrinsic stationary Wiener density proof. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology
open scoped ENNReal

namespace PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary

/-- The strict lower clock endpoint. -/
def clockLowerEndpoint (p : PParabolic.Exponent) (j k : ℕ) : ℝ :=
  (2 : ℝ) ^ (((j : ℝ) - p.val * ((k + 1 : ℕ) : ℝ)) / (p.val - 2))

/-- The fixed multiplicative clock factor. -/
def clockBinFactor (p : PParabolic.Exponent) : ℝ :=
  (2 : ℝ) ^ (p.val / (p.val - 2))

private theorem dyadic_radius_eq_rpow (k : ℕ) :
    PParabolic.Analysis.dyadicRadius k = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [PParabolic.Analysis.dyadicRadius,
    ← Real.rpow_natCast,
    Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]

private theorem dyadic_radius_pow (pval : ℝ) (k : ℕ) :
    PParabolic.Analysis.dyadicRadius k ^ pval =
      (2 : ℝ) ^ (-(k : ℝ) * pval) := by
  rw [dyadic_radius_eq_rpow, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]

private theorem time_eq_rpow (j : ℕ) :
    PParabolic.intrinsicTime j = (2 : ℝ) ^ (-(j : ℝ)) := by
  change PParabolic.Analysis.dyadicRadius j = (2 : ℝ) ^ (-(j : ℝ))
  exact dyadic_radius_eq_rpow j

private theorem radius_pow (p : PParabolic.Exponent) (j : ℕ) (q : ℝ)
    (hq : 0 < q) :
    PParabolic.intrinsicRadius p j q hq ^ p.val =
      q ^ (p.val - 2) * PParabolic.intrinsicTime j := by
  dsimp [PParabolic.intrinsicRadius]
  have hbase : 0 < q ^ (p.val - 2) * PParabolic.intrinsicTime j := by
    exact mul_pos (Real.rpow_pos_of_pos hq _)
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hexp : (1 / p.val) * p.val = 1 := by
    field_simp [ne_of_gt p.pos]
  rw [← Real.rpow_mul hbase.le, hexp, Real.rpow_one]

private theorem clock_lower_pow (p : PParabolic.Exponent) (hp : 2 < p.val)
    (j k : ℕ) :
    clockLowerEndpoint p j k ^ (p.val - 2) =
      (2 : ℝ) ^ ((j : ℝ) - p.val * ((k + 1 : ℕ) : ℝ)) := by
  unfold clockLowerEndpoint
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  field_simp [ne_of_gt (show 0 < p.val - 2 by linarith [hp])]

private theorem clock_upper_pow (p : PParabolic.Exponent) (hp : 2 < p.val)
    (j k : ℕ) :
    (clockBinFactor p * clockLowerEndpoint p j k) ^ (p.val - 2) =
      (2 : ℝ) ^ ((j : ℝ) - p.val * (k : ℝ)) := by
  unfold clockBinFactor clockLowerEndpoint
  rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  field_simp [ne_of_gt (show 0 < p.val - 2 by linarith [hp])]
  push_cast
  ring

/-- For the intrinsic radius, the unique
dyadic bin has clock coordinate `t_{jk}` strictly below `q`, and `q` is at most
`Λ t_{jk}` with `Λ = 2^(p/(p-2))`. -/
theorem intrinsic_radius_mem_dyadic_clock_bin {p : PParabolic.Exponent} (hp : 2 < p.val)
    (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hr1 : PParabolic.intrinsicRadius p j q hq ≤ 1) :
    ∃! k : ℕ,
      PParabolic.Analysis.dyadicRadius (k + 1) < PParabolic.intrinsicRadius p j q hq ∧
        PParabolic.intrinsicRadius p j q hq ≤ PParabolic.Analysis.dyadicRadius k ∧
        clockLowerEndpoint p j k < q ∧
        q ≤ clockBinFactor p * clockLowerEndpoint p j k := by
  have hrad := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hbin : ∃! k : ℕ,
      PParabolic.Analysis.dyadicRadius (k + 1) < PParabolic.intrinsicRadius p j q hq ∧
        PParabolic.intrinsicRadius p j q hq ≤ PParabolic.Analysis.dyadicRadius k := by
    exact PParabolic.Analysis.dyadic_radius_exists_unique_bin (PParabolic.intrinsicRadius p j q hq) hrad.2.1 hr1
  obtain ⟨k, hk, hkunique⟩ := hbin
  have hp2 : 0 < p.val - 2 := by linarith [hp]
  have hclockLowerPow :
      (2 : ℝ) ^ ((j : ℝ) - p.val * ((k + 1 : ℕ) : ℝ)) < q ^ (p.val - 2) := by
    have hRlow : 0 < PParabolic.Analysis.dyadicRadius (k + 1) := by
      unfold PParabolic.Analysis.dyadicRadius
      positivity
    have h := Real.rpow_lt_rpow hRlow.le hk.1 p.pos
    rw [dyadic_radius_pow p.val (k + 1), radius_pow p j q hq,
      time_eq_rpow] at h
    have hmul := mul_lt_mul_of_pos_right h
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (j : ℝ))
    have hcancel : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      simp
    rw [mul_assoc, hcancel, mul_one] at hmul
    have hpow : (2 : ℝ) ^ ((j : ℝ) - p.val * ((k + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * p.val) * (2 : ℝ) ^ (j : ℝ) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      ring
    rw [hpow]
    exact hmul
  have hclockUpperPow :
      q ^ (p.val - 2) ≤ (2 : ℝ) ^ ((j : ℝ) - p.val * (k : ℝ)) := by
    have h := Real.rpow_le_rpow (le_of_lt hrad.2.1) hk.2 p.pos.le
    rw [dyadic_radius_pow p.val k, radius_pow p j q hq,
      time_eq_rpow] at h
    have hmul := mul_le_mul_of_nonneg_right h
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (j : ℝ)))
    have hcancel : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      simp
    rw [mul_assoc, hcancel, mul_one] at hmul
    have hpow : (2 : ℝ) ^ ((j : ℝ) - p.val * (k : ℝ)) =
        (2 : ℝ) ^ (-(k : ℝ) * p.val) * (2 : ℝ) ^ (j : ℝ) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      ring
    rw [hpow]
    exact hmul
  have htpos : 0 < clockLowerEndpoint p j k := by
    unfold clockLowerEndpoint
    positivity
  have hlowerPow : clockLowerEndpoint p j k ^ (p.val - 2) < q ^ (p.val - 2) := by
    rw [clock_lower_pow p hp]
    exact hclockLowerPow
  have hlower : clockLowerEndpoint p j k < q :=
    (Real.rpow_lt_rpow_iff htpos.le hq.le hp2).mp hlowerPow
  have hupperPos : 0 < clockBinFactor p * clockLowerEndpoint p j k :=
    mul_pos (by unfold clockBinFactor; positivity) htpos
  have hupperPow : q ^ (p.val - 2) ≤
      (clockBinFactor p * clockLowerEndpoint p j k) ^ (p.val - 2) := by
    rw [clock_upper_pow p hp]
    exact hclockUpperPow
  have hupper : q ≤ clockBinFactor p * clockLowerEndpoint p j k :=
    (Real.rpow_le_rpow_iff hq.le hupperPos.le hp2).mp hupperPow
  refine ⟨k, ⟨hk.1, hk.2, hlower, hupper⟩, ?_⟩
  intro l hl
  exact hkunique l ⟨hl.1, hl.2.1⟩


/-- The nonnegative clock-bin majorant
`M_{jk}(A)` used in the reverse column estimate. -/
def clockColumnTerm (p : PParabolic.Exponent) (j k : ℕ) (A : ℝ) : ℝ≥0∞ :=
  if clockLowerEndpoint p j k < A then
    ENNReal.ofReal (clockBinFactor p * clockLowerEndpoint p j k)
  else 0

private theorem clock_lower_pos (p : PParabolic.Exponent)
    (j k : ℕ) : 0 < clockLowerEndpoint p j k := by
  unfold clockLowerEndpoint
  exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _

private theorem clock_factor_pos (p : PParabolic.Exponent) :
    0 < clockBinFactor p := by
  unfold clockBinFactor
  exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _

private theorem clock_lower_pow_factor (p : PParabolic.Exponent)
    (hp : 2 < p.val) (j k : ℕ) :
    clockLowerEndpoint p j k = clockLowerEndpoint p 0 k *
      ((2 : ℝ) ^ (1 / (p.val - 2))) ^ j := by
  have hp2 : 0 < p.val - 2 := by linarith
  have hpow : ((2 : ℝ) ^ (1 / (p.val - 2))) ^ j =
      (2 : ℝ) ^ ((1 / (p.val - 2)) * (j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold clockLowerEndpoint
  rw [hpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  field_simp [ne_of_gt hp2]
  ring

private theorem clock_lower_shift (p : PParabolic.Exponent)
    (hp : 2 < p.val) (j m k : ℕ) :
    clockLowerEndpoint p j k = clockLowerEndpoint p (j + m) k *
      ((2 : ℝ) ^ (-1 / (p.val - 2))) ^ m := by
  have hp2 : 0 < p.val - 2 := by linarith
  have hpow : ((2 : ℝ) ^ (-1 / (p.val - 2))) ^ m =
      (2 : ℝ) ^ ((-1 / (p.val - 2)) * (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold clockLowerEndpoint
  rw [hpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  field_simp [ne_of_gt hp2]
  ring

/-- For every fixed dyadic column, the
sum of the active clock terms is bounded by the backwards geometric sum. -/
theorem tsum_clock_column_le (p : PParabolic.Exponent) (hp : 2 < p.val)
    (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    (∑' j : ℕ, clockColumnTerm p j k A) ≤
      ENNReal.ofReal
        (clockBinFactor p * A /
          (1 - (2 : ℝ) ^ (-1 / (p.val - 2)))) := by
  let t : ℕ → ℝ := fun j => clockLowerEndpoint p j k
  let lam : ℝ := clockBinFactor p
  let rho : ℝ := (2 : ℝ) ^ (-1 / (p.val - 2))
  let alpha : ℝ := (2 : ℝ) ^ (1 / (p.val - 2))
  have hp2 : 0 < p.val - 2 := by linarith
  have hlam : 0 < lam := clock_factor_pos p
  have hrho : 0 < rho := by
    dsimp [rho]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hAlpha : 1 < alpha := by
    dsimp [alpha]
    apply Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
    positivity
  have hrho_eq : rho = alpha⁻¹ := by
    dsimp [rho, alpha]
    rw [show -1 / (p.val - 2) = -(1 / (p.val - 2)) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hrho_lt : rho < 1 := by
    rw [hrho_eq]
    exact inv_lt_one_of_one_lt₀ hAlpha
  have htpos (j : ℕ) : 0 < t j := by
    exact clock_lower_pos p j k
  have htFactor (j : ℕ) : t j = t 0 * alpha ^ j := by
    simpa [t, alpha] using clock_lower_pow_factor p hp j k
  have htMono : Monotone t := by
    intro i j hij
    rw [htFactor i, htFactor j]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hAlpha.le hij) (le_of_lt (htpos 0))
  have htend : Filter.Tendsto t Filter.atTop Filter.atTop := by
    have hpow : Tendsto (fun j : ℕ => alpha ^ j) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hAlpha
    have hfunc : (fun j : ℕ => t j) = fun j => alpha ^ j * t 0 := by
      funext j
      rw [htFactor j]
      ring
    change Filter.Tendsto (fun j : ℕ => t j) Filter.atTop Filter.atTop
    rw [hfunc]
    exact hpow.atTop_mul_const (htpos 0)
  by_cases hAzero : A = 0
  · subst A
    have hzero (j : ℕ) : clockColumnTerm p j k 0 = 0 := by
      have hnot : ¬ clockLowerEndpoint p j k < 0 :=
        not_lt_of_ge (le_of_lt (htpos j))
      simp [clockColumnTerm, hnot]
    simp [hzero]
  · have _hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAzero)
    have heventually : ∀ᶠ j : ℕ in Filter.atTop, A ≤ t j :=
      htend.eventually (Filter.eventually_ge_atTop A)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 heventually
    have hExists : ∃ n : ℕ, A ≤ t n := ⟨N, hN N le_rfl⟩
    let N₀ : ℕ := Nat.find hExists
    have hN₀ : A ≤ t N₀ := Nat.find_spec hExists
    have hBefore (j : ℕ) (hj : j < N₀) : t j < A := by
      exact lt_of_not_ge (Nat.find_min hExists hj)
    have hAfter (j : ℕ) (hj : N₀ ≤ j) : A ≤ t j :=
      hN₀.trans (htMono hj)
    have hfinite :
        (∑' j : ℕ, clockColumnTerm p j k A) =
          ∑ j ∈ Finset.range N₀, clockColumnTerm p j k A := by
      rw [tsum_eq_sum]
      intro j hj
      have hjN : N₀ ≤ j := by
        simpa only [Finset.mem_range, not_lt] using hj
      have hnot : ¬ clockLowerEndpoint p j k < A := by
        simpa [t] using not_lt_of_ge (hAfter j hjN)
      simp [clockColumnTerm, hnot]
    rw [hfinite]
    by_cases hNzero : N₀ = 0
    · simp [hNzero]
    · have hNpos : 0 < N₀ := Nat.pos_of_ne_zero hNzero
      let J : ℕ := N₀ - 1
      have hJdef : J = N₀ - 1 := rfl
      have hJadd : J + 1 = N₀ := by
        dsimp [J]
        exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hNpos)
      have hJ : t J < A := by
        apply hBefore
        rw [← hJadd]
        exact Nat.lt_succ_self J
      have hsum_reflect :
          (∑ j ∈ Finset.range N₀, rho ^ (J - j)) =
            ∑ j ∈ Finset.range N₀, rho ^ j := by
        rw [hJdef]
        exact Finset.sum_range_reflect (fun j => rho ^ j) N₀
      have hsum_rhs :
          (∑ j ∈ Finset.range N₀, ENNReal.ofReal (lam * A * rho ^ (J - j))) =
            ENNReal.ofReal (lam * A * ∑ j ∈ Finset.range N₀, rho ^ j) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range N₀)
          (f := fun j => lam * A * rho ^ (J - j)) (by intro j hj; positivity)]
        congr 1
        rw [← Finset.mul_sum, hsum_reflect]
      have hsum_le :
          (∑ j ∈ Finset.range N₀, clockColumnTerm p j k A) ≤
            ENNReal.ofReal
              (lam * A * ∑ j ∈ Finset.range N₀, rho ^ j) := by
        calc
          (∑ j ∈ Finset.range N₀, clockColumnTerm p j k A) ≤
              ∑ j ∈ Finset.range N₀, ENNReal.ofReal (lam * A * rho ^ (J - j)) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjN : j < N₀ := Finset.mem_range.mp hj
            have hactive : t j < A := hBefore j hjN
            have hjleJ : j ≤ J := by omega
            have hm : j + (J - j) = J := Nat.add_sub_of_le hjleJ
            have htshift : t j = t J * rho ^ (J - j) := by
              simpa [t, rho, hm] using clock_lower_shift p hp j (J - j) k
            rw [clockColumnTerm, if_pos hactive]
            apply ENNReal.ofReal_le_ofReal
            have hlamt : lam * t J ≤ lam * A :=
              mul_le_mul_of_nonneg_left hJ.le hlam.le
            calc
              lam * t j = (lam * t J) * rho ^ (J - j) := by rw [htshift]; ring
              _ ≤ (lam * A) * rho ^ (J - j) :=
                mul_le_mul_of_nonneg_right hlamt (pow_nonneg hrho.le _)
              _ = lam * A * rho ^ (J - j) := by ring
          _ = ENNReal.ofReal (lam * A * ∑ j ∈ Finset.range N₀, rho ^ j) := hsum_rhs
      have hgeom : Summable (fun j : ℕ => rho ^ j) :=
        summable_geometric_of_lt_one hrho.le hrho_lt
      have hpartial :
          (∑ j ∈ Finset.range N₀, rho ^ j) ≤ ∑' j : ℕ, rho ^ j :=
        hgeom.sum_le_tsum (Finset.range N₀) (fun j hj => by positivity)
      have hgeom_eq : (∑' j : ℕ, rho ^ j) = (1 - rho)⁻¹ :=
        tsum_geometric_of_lt_one hrho.le hrho_lt
      have hreal :
          lam * A * ∑ j ∈ Finset.range N₀, rho ^ j ≤
            lam * A / (1 - rho) := by
        calc
          lam * A * ∑ j ∈ Finset.range N₀, rho ^ j ≤
              lam * A * ∑' j : ℕ, rho ^ j :=
            mul_le_mul_of_nonneg_left hpartial (mul_nonneg hlam.le hA)
          _ = lam * A / (1 - rho) := by rw [hgeom_eq]; simp [div_eq_mul_inv]
      have hsum_le' :
          (∑ j ∈ Finset.range N₀, clockColumnTerm p j k A) ≤
            ENNReal.ofReal (lam * A / (1 - rho)) := by
        exact hsum_le.trans (ENNReal.ofReal_le_ofReal hreal)
      simpa [lam, rho] using hsum_le'


end PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary
