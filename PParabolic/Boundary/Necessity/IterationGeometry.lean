/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteIntrinsicRecurrence
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
open Filter
open scoped Topology
namespace Wiener.Necessity

theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2)
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
    (hratio : ∀ j, (2 : ℝ)^(-1/(2*(2-p))) * b j ≤ b (j+1) ∧
      b (j+1) ≤ ((2 : ℝ)^(-1/(2*(2-p))))⁻¹ * b j) :
    (∀ j : ℕ,
      (PParabolic.Capacity.Necessity.intrinsicRadius p (b (j+1)) (j+1) / PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j)^p =
        (1/2 : ℝ) * (b (j+1)/b j)^(p-2)) ∧
    (∀ j : ℕ,
      (2 : ℝ)^(-3/(2*p)) ≤
        PParabolic.Capacity.Necessity.intrinsicRadius p (b (j+1)) (j+1) / PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j ∧
      PParabolic.Capacity.Necessity.intrinsicRadius p (b (j+1)) (j+1) / PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j ≤
        (2 : ℝ)^(-1/(2*p))) ∧
    (2 : ℝ)^(-1/(2*p)) < 1 ∧
    Tendsto (fun j : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p (b j) j) atTop (𝓝 0) ∧
    (∀ j : ℤ, -2 * PParabolic.Capacity.Necessity.dyadicTime (j-1) = -4 * PParabolic.Capacity.Necessity.dyadicTime j ∧
      (-2 * PParabolic.Capacity.Necessity.dyadicTime j) - (-2 * PParabolic.Capacity.Necessity.dyadicTime (j-1)) =
        2 * PParabolic.Capacity.Necessity.dyadicTime j ∧ 2 * PParabolic.Capacity.Necessity.dyadicTime j = PParabolic.Capacity.Necessity.dyadicTime (j-1)) := by
  have hpne : p ≠ 0 := hp0.ne'
  have htwo : (0 : ℝ) < 2 := by norm_num
  let q : ℝ := (2 : ℝ)^(-1/(2*(2-p)))
  let L : ℝ := (2 : ℝ)^(-3/(2*p))
  let U : ℝ := (2 : ℝ)^(-1/(2*p))
  let r (j : ℕ) := PParabolic.Capacity.Necessity.intrinsicRadius p (b j) (j : ℤ)
  have hr (j : ℕ) : 0 < r j := PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b j) _ (hb j)
  have ht (j : ℕ) : PParabolic.Capacity.Necessity.dyadicTime ((j+1 : ℕ) : ℤ) = (1/2 : ℝ)*PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by
    have hh := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((j+1 : ℕ) : ℤ)
    have he : ((j+1 : ℕ) : ℤ)-1 = (j : ℤ) := by omega
    rw [he] at hh
    linarith
  have hpow (j : ℕ) : (r (j+1)/r j)^p = (1/2 : ℝ)*(b (j+1)/b j)^(p-2) := by
    rw [Real.div_rpow (hr (j+1)).le (hr j).le,
      PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p (b (j+1)) _ hp0 (hb (j+1)),
      PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p (b j) _ hp0 (hb j), ht j,
      Real.div_rpow (hb (j+1)).le (hb j).le]
    field_simp [(Real.rpow_pos_of_pos (hb j) (p-2)).ne', (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j : ℤ)).ne']
  have hq : 0 < q := Real.rpow_pos_of_pos htwo _
  have hL : 0 < L := Real.rpow_pos_of_pos htwo _
  have hU : 0 < U := Real.rpow_pos_of_pos htwo _
  have hqpow : q^(p-2) = (2 : ℝ)^(1/2 : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_mul htwo.le]
    congr 1
    field_simp [hpne, (sub_pos.mpr hp2).ne']
    ring
  have hiqpow : (q⁻¹)^(p-2) = (2 : ℝ)^(-1/2 : ℝ) := by
    rw [Real.inv_rpow hq.le, hqpow, ← Real.rpow_neg htwo.le]
    norm_num
  have hLp : L^p = (2 : ℝ)^(-3/2 : ℝ) := by
    dsimp [L]
    rw [← Real.rpow_mul htwo.le]
    congr 1
    field_simp [hpne, (sub_pos.mpr hp2).ne']
  have hUp : U^p = (2 : ℝ)^(-1/2 : ℝ) := by
    dsimp [U]
    rw [← Real.rpow_mul htwo.le]
    congr 1
    field_simp [hpne, (sub_pos.mpr hp2).ne']
  have hhalf (x : ℝ) : (1/2 : ℝ)*(2 : ℝ)^x = (2 : ℝ)^(x-1) := by
    rw [Real.rpow_sub htwo, Real.rpow_one]
    ring
  have hbounds (j : ℕ) : L ≤ r (j+1)/r j ∧ r (j+1)/r j ≤ U := by
    have hbq : q ≤ b (j+1)/b j := (le_div_iff₀ (hb j)).mpr (hratio j).1
    have hbqi : b (j+1)/b j ≤ q⁻¹ := (div_le_iff₀ (hb j)).mpr (hratio j).2
    have hbpos : 0 < b (j+1)/b j := div_pos (hb (j+1)) (hb j)
    have hlo := Real.rpow_le_rpow_of_nonpos hbpos hbqi (sub_nonpos.mpr hp2.le)
    have hhi := Real.rpow_le_rpow_of_nonpos hq hbq (sub_nonpos.mpr hp2.le)
    rw [hiqpow] at hlo
    rw [hqpow] at hhi
    constructor
    · apply (Real.rpow_le_rpow_iff hL.le (div_pos (hr (j+1)) (hr j)).le hp0).mp
      rw [hLp, hpow j]
      have hh := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1/2)
      rw [hhalf] at hh
      norm_num at hh ⊢
      exact hh
    · apply (Real.rpow_le_rpow_iff (div_pos (hr (j+1)) (hr j)).le hU.le hp0).mp
      rw [hUp, hpow j]
      have hh := mul_le_mul_of_nonneg_left hhi (by norm_num : (0 : ℝ) ≤ 1/2)
      rw [hhalf] at hh
      norm_num at hh ⊢
      exact hh
  have hU1 : U < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos htwo hp0))
  have hdec (j : ℕ) : r (j+1) ≤ U*r j := (div_le_iff₀ (hr j)).mp (hbounds j).2
  have hgeom (j : ℕ) : r j ≤ r 0 * U^j := by
    induction j with
    | zero => simp only [pow_zero, mul_one, le_refl]
    | succ j ih =>
      calc
        _ ≤ U*r j := hdec j
        _ ≤ U*(r 0*U^j) := mul_le_mul_of_nonneg_left ih hU.le
        _ = r 0*U^(j+1) := by rw [pow_succ]; ring
  have hlim : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (fun j => (hr j).le) hgeom
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hU.le hU1).const_mul (r 0)
  refine ⟨hpow, hbounds, hU1, hlim, ?_⟩
  intro j
  have hh := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor j
  constructor
  · linarith
  constructor
  · linarith
  · exact hh
end Wiener.Necessity

