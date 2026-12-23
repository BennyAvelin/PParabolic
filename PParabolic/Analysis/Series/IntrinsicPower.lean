/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection


/-! Intrinsic real-power algebra in both exponent regimes. -/
public section
namespace Wiener.Selection

/-- Taking logarithms of the positive intrinsic relation. -/
private theorem intrinsic_log (p q r : ℝ) (j : ℕ) (hq : 0 < q) (hr : 0 < r)
    (h : q ^ (2 - p) * r ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    (2 - p) * Real.log q + p * Real.log r = -(j : ℝ) * Real.log 2 := by
  have hlog := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hq,
    Real.log_rpow hr, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  exact hlog

/-- Rearrangement of the intrinsic relation used in the backwards branch. -/
private theorem intrinsic_degenerate_identity (p q r : ℝ) (j : ℕ) (hq : 0 < q)
    (h : q ^ (2 - p) * r ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    q ^ (p - 2) * (2 : ℝ) ^ (-(j : ℝ)) = r ^ p := by
  have he : 2 - p = -(p - 2) := by ring
  rw [he, Real.rpow_neg hq.le] at h
  rw [← h]
  exact mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hq _).ne' _

/-- Rearrangement of the intrinsic relation used in the forwards branch. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity (p q r : ℝ) (j : ℕ) (hr : 0 < r)
    (h : q ^ (2 - p) * r ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    q ^ (2 - p) = (2 : ℝ) ^ (-(j : ℝ)) * r ^ (-p) := by
  rw [Real.rpow_neg hr.le, ← h]
  exact (mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hr _).ne' _).symm

/-- The exact backwards power inequality, before taking the positive root. -/
private theorem degenerate_assignment_power (p Λ qi qj ri rj : ℝ) (i j : ℕ)
    (hp : 2 < p) (hΛ : 0 < Λ) (hqi : 0 < qi) (hqj : 0 < qj)
    (hri : 0 < ri) (hrj : 0 < rj)
    (hi : qi ^ (2 - p) * ri ^ p = (2 : ℝ) ^ (-(i : ℝ)))
    (hj : qj ^ (2 - p) * rj ^ p = (2 : ℝ) ^ (-(j : ℝ)))
    (hrad : ri < Λ * rj) :
    qi ^ (p - 2) * (2 : ℝ) ^ (-(i : ℝ)) <
      Λ ^ p * qj ^ (p - 2) * (2 : ℝ) ^ (-(j : ℝ)) := by
  have hriq := intrinsic_degenerate_identity p qi ri i hqi hi
  have hrjq := intrinsic_degenerate_identity p qj rj j hqj hj
  rw [hriq]
  have hpow := Real.rpow_lt_rpow hri.le hrad (lt_trans (by norm_num : (0 : ℝ) < 2) hp)
  rw [Real.mul_rpow hΛ.le hrj.le] at hpow
  calc
    ri ^ p < Λ ^ p * rj ^ p := hpow
    _ = Λ ^ p * qj ^ (p - 2) * (2 : ℝ) ^ (-(j : ℝ)) := by rw [← hrjq]; ring

/-- Normalize the backwards inequality to the positive index gap. -/
private theorem degenerate_gap_power (p Λ qi qj : ℝ) (i j : ℕ) (hij : i < j)
    (hΛ : 0 < Λ) (hqi : 0 < qi) (hqj : 0 < qj)
    (hpow : qi ^ (p - 2) * (2 : ℝ) ^ (-(i : ℝ)) <
      Λ ^ p * qj ^ (p - 2) * (2 : ℝ) ^ (-(j : ℝ))) :
    qi ^ (p - 2) < Λ ^ p * (2 : ℝ) ^ (-((j - i : ℕ) : ℝ)) * qj ^ (p - 2) := by
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hqi, Real.log_rpow hqj, Real.log_rpow hΛ,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hqi, Real.log_rpow hqj, Real.log_rpow hΛ,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hij.le]
  linarith only [hlog]

/-- The exact forwards power inequality on the intrinsic positive exponent. -/
private theorem singular_assignment_power (p Λ qk qi rk ri : ℝ) (k i : ℕ)
    (hp : 1 < p) (hΛ : 0 < Λ) (_hqk : 0 < qk) (_hqi : 0 < qi)
    (hrk : 0 < rk) (hri : 0 < ri) (hik : i < k)
    (hk : qk ^ (2 - p) * rk ^ p = (2 : ℝ) ^ (-(k : ℝ)))
    (hi : qi ^ (2 - p) * ri ^ p = (2 : ℝ) ^ (-(i : ℝ)))
    (hrad : Λ⁻¹ * ri < rk) :
    qk ^ (2 - p) < Λ ^ p * (2 : ℝ) ^ (-((k - i : ℕ) : ℝ)) * qi ^ (2 - p) := by
  have hkiq := PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity p qk rk k hrk hk
  have hiiq := PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity p qi ri i hri hi
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpow := Real.rpow_lt_rpow_of_neg (mul_pos (inv_pos.mpr hΛ) hri) hrad
    (neg_neg_of_pos hp0)
  rw [Real.mul_rpow (inv_nonneg.mpr hΛ.le) hri.le,
    ← Real.rpow_neg_eq_inv_rpow, neg_neg] at hpow
  have hdyad : (2 : ℝ) ^ (-(k : ℝ)) =
      (2 : ℝ) ^ (-((k - i : ℕ) : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Nat.cast_sub hik.le]
    ring
  calc
    qk ^ (2 - p) = (2 : ℝ) ^ (-(k : ℝ)) * rk ^ (-p) := hkiq
    _ < (2 : ℝ) ^ (-(k : ℝ)) * (Λ ^ p * ri ^ (-p)) :=
      mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos (by norm_num) _)
    _ = Λ ^ p * (2 : ℝ) ^ (-((k - i : ℕ) : ℝ)) * qi ^ (2 - p) := by
      rw [hdyad, hiiq]
      ring

/-- Taking the positive root, retaining exactly the source exponents and constants. -/
private theorem positive_root_decay (d p Λ qk qi : ℝ) (gap : ℕ)
    (hd : 0 < d) (hΛ : 0 < Λ) (hqk : 0 < qk) (hqi : 0 < qi)
    (hpow : qk ^ d < Λ ^ p * (2 : ℝ) ^ (-(gap : ℝ)) * qi ^ d) :
    qk < Λ ^ (p / d) * (2 : ℝ) ^ (-(gap : ℝ) / d) * qi := by
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hqk, Real.log_rpow hqi, Real.log_rpow hΛ,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  apply (Real.log_lt_log_iff hqk (by positivity)).mp
  rw [Real.log_mul (by positivity) hqi.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hΛ, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  apply (mul_lt_mul_iff_right₀ hd).mp
  have heq : d * (p / d * Real.log Λ + -(gap : ℝ) / d * Real.log 2 + Real.log qi) =
      p * Real.log Λ + -(gap : ℝ) * Real.log 2 + d * Real.log qi := by
    field_simp
  rw [heq]
  linarith only [hlog]

/-- Backwards skipped weights decay with their positive backwards gap. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.degenerate_assignment_weight (p Λ qi qj ri rj : ℝ) (i j : ℕ)
    (hp : 2 < p) (hΛ : 0 < Λ) (hqi : 0 < qi) (hqj : 0 < qj)
    (hri : 0 < ri) (hrj : 0 < rj) (hij : i < j)
    (hi : qi ^ (2 - p) * ri ^ p = (2 : ℝ) ^ (-(i : ℝ)))
    (hj : qj ^ (2 - p) * rj ^ p = (2 : ℝ) ^ (-(j : ℝ)))
    (hrad : ri < Λ * rj) :
    qi < Λ ^ (p / (p - 2)) * (2 : ℝ) ^ (-((j - i : ℕ) : ℝ) / (p - 2)) * qj := by
  exact Wiener.Selection.positive_root_decay (p - 2) p Λ qi qj (j - i) (sub_pos.mpr hp) hΛ hqi hqj
    (Wiener.Selection.degenerate_gap_power p Λ qi qj i j hij hΛ hqi hqj
      (Wiener.Selection.degenerate_assignment_power p Λ qi qj ri rj i j hp hΛ hqi hqj hri hrj hi hj hrad))

/-- Forwards skipped weights decay with their positive forwards gap. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.singular_assignment_weight (p Λ qk qi rk ri : ℝ) (k i : ℕ)
    (hp : 1 < p) (hp2 : p < 2) (hΛ : 0 < Λ) (hqk : 0 < qk) (hqi : 0 < qi)
    (hrk : 0 < rk) (hri : 0 < ri) (hik : i < k)
    (hk : qk ^ (2 - p) * rk ^ p = (2 : ℝ) ^ (-(k : ℝ)))
    (hi : qi ^ (2 - p) * ri ^ p = (2 : ℝ) ^ (-(i : ℝ)))
    (hrad : Λ⁻¹ * ri < rk) :
    qk < Λ ^ (p / (2 - p)) * (2 : ℝ) ^ (-((k - i : ℕ) : ℝ) / (2 - p)) * qi := by
  exact Wiener.Selection.positive_root_decay (2 - p) p Λ qk qi (k - i) (sub_pos.mpr hp2) hΛ hqk hqi
    (Wiener.Selection.singular_assignment_power p Λ qk qi rk ri k i hp hΛ hqk hqi hrk hri hik hk hi hrad)

/-- For `p > 2`, a later index `i ≥ j + m` with `q_i ≤ q_j` on the intrinsic scale has radius `r_i ≤ Λ⁻¹ r_j`
when `Λ^p ≤ 2^m`: the nesting of the selected cylinders in the proof of `lem:selection`. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.degenerate_later_radius (p Λ qi qj ri rj : ℝ) (i j m : ℕ)
    (hp : 2 < p) (hΛ : 0 < Λ) (hqi : 0 < qi) (hqj : 0 < qj) (hri : 0 < ri) (hrj : 0 < rj)
    (hji : j + m ≤ i) (hqij : qi ≤ qj) (hspace : Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ))
    (hi : qi ^ (2 - p) * ri ^ p = (2 : ℝ) ^ (-(i : ℝ)))
    (hj : qj ^ (2 - p) * rj ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    ri ≤ Λ⁻¹ * rj := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hp0 : 0 < p := htwo.trans hp
  have hqi_pow := Real.rpow_le_rpow hqi.le hqij (sub_nonneg.mpr hp.le)
  have hji_real : (j : ℝ) + (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
  have hdyad : (2 : ℝ) ^ (-(i : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [← Real.rpow_add htwo]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hji_real])
  have hspace_inv : (2 : ℝ) ^ (-(m : ℝ)) ≤ (Λ ^ p)⁻¹ := by
    rw [Real.rpow_neg htwo.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hΛ _) hspace
  have hΛ_inv : 0 ≤ Λ⁻¹ := inv_nonneg.mpr hΛ.le
  apply (Real.rpow_le_rpow_iff hri.le (mul_nonneg hΛ_inv hrj.le) hp0).mp
  calc
    ri ^ p = qi ^ (p - 2) * (2 : ℝ) ^ (-(i : ℝ)) :=
      (intrinsic_degenerate_identity p qi ri i hqi hi).symm
    _ ≤ qj ^ (p - 2) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(j : ℝ))) :=
      mul_le_mul hqi_pow hdyad (Real.rpow_nonneg htwo.le _) (Real.rpow_nonneg hqj.le _)
    _ = (2 : ℝ) ^ (-(m : ℝ)) * rj ^ p := by
      rw [← intrinsic_degenerate_identity p qj rj j hqj hj]
      ring
    _ ≤ (Λ ^ p)⁻¹ * rj ^ p := mul_le_mul_of_nonneg_right hspace_inv (Real.rpow_nonneg hrj.le _)
    _ = (Λ⁻¹ * rj) ^ p := by rw [Real.mul_rpow hΛ_inv hrj.le, Real.inv_rpow hΛ.le]

/-- For `1 < p < 2`, an earlier index `i ≤ j - m` with `q_i ≤ q_j` on the intrinsic scale gives `r_j ≤ Λ⁻¹ r_i`
when `Λ^p ≤ 2^m`: the nesting of the selected cylinders in the proof of `lem:selection`. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.singular_earlier_radius (p Λ qi qj ri rj : ℝ) (i j m : ℕ)
    (hp : 1 < p) (hp2 : p < 2) (hΛ : 0 < Λ) (hqi : 0 < qi) (hqj : 0 < qj) (hri : 0 < ri) (hrj : 0 < rj)
    (hij : i + m ≤ j) (hqij : qi ≤ qj) (hspace : Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ))
    (hi : qi ^ (2 - p) * ri ^ p = (2 : ℝ) ^ (-(i : ℝ)))
    (hj : qj ^ (2 - p) * rj ^ p = (2 : ℝ) ^ (-(j : ℝ))) :
    rj ≤ Λ⁻¹ * ri := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hri_pow := Real.rpow_pos_of_pos hri p
  have hrj_pow := Real.rpow_pos_of_pos hrj p
  have hqpow := (Real.rpow_le_rpow_iff hqi.le hqj.le (sub_pos.mpr hp2)).mpr hqij
  rw [PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity p qi ri i hri hi,
    PParabolic.Analysis.Internal.Selection.intrinsic_singular_identity p qj rj j hrj hj,
    Real.rpow_neg hri.le, Real.rpow_neg hrj.le, ← div_eq_mul_inv, ← div_eq_mul_inv] at hqpow
  have hcross := (div_le_div_iff₀ hri_pow hrj_pow).mp hqpow
  have hdyad : (2 : ℝ) ^ ((j : ℝ) - (i : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) =
      (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [← Real.rpow_add htwo]
    congr 1
    ring
  have hrad : (2 : ℝ) ^ ((j : ℝ) - (i : ℝ)) * rj ^ p ≤ ri ^ p := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos htwo (-(j : ℝ)))).mp
    rwa [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(j : ℝ))) ((2 : ℝ) ^ ((j : ℝ) - (i : ℝ))), hdyad]
  have hij_real : (i : ℝ) + (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hgap : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) - (i : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hij_real])
  apply (le_inv_mul_iff₀ hΛ).mpr
  apply (Real.rpow_le_rpow_iff (mul_nonneg hΛ.le hrj.le) hri.le hp0).mp
  rw [Real.mul_rpow hΛ.le hrj.le]
  exact (mul_le_mul_of_nonneg_right (hspace.trans hgap) hrj_pow.le).trans hrad

end Wiener.Selection
