/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Wiener
end Wiener


/-! The Euclidean p-energy midpoint modulus for every finite exponent greater than one. -/

public section

open Set

namespace Wiener

/-- The manuscript's Euclidean p-energy. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.euclideanPEnergy {n : ℕ} (p : PParabolic.Exponent)
    (a : PParabolic.HilbertVec n) : ℝ := ‖a‖ ^ p.val / p.val

/-- The midpoint defect with the manuscript's factor 1/p. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.euclideanMidpointDefect {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) : ℝ :=
  (PParabolic.Analysis.Internal.euclideanPEnergy p a + PParabolic.Analysis.Internal.euclideanPEnergy p b) / 2 -
    PParabolic.Analysis.Internal.euclideanPEnergy p ((1 / 2 : ℝ) • (a + b))

theorem _root_.PParabolic.Analysis.Internal.euclidean_midpoint_defect_eq {n : ℕ} (p : PParabolic.Exponent) (a b : PParabolic.HilbertVec n) :
    PParabolic.Analysis.Internal.euclideanMidpointDefect p a b =
      ((‖a‖ ^ p.val + ‖b‖ ^ p.val) / 2 - ‖(1 / 2 : ℝ) • (a + b)‖ ^ p.val) /
        p.val := by
  unfold PParabolic.Analysis.Internal.euclideanMidpointDefect PParabolic.Analysis.Internal.euclideanPEnergy
  ring

private theorem norm_midpoint_le {n : ℕ} (a b : PParabolic.HilbertVec n) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ≤ (‖a‖ + ‖b‖) / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [norm_add_le a b]

private theorem scalar_midpoint_rpow_le (p : PParabolic.Exponent) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) / 2) ^ p.val ≤ (x ^ p.val + y ^ p.val) / 2 := by
  have h := (convexOn_rpow p.one_lt.le).2 (mem_Ici.mpr hx) (mem_Ici.mpr hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_eq_mul, ← add_div, one_div_mul_eq_div] using h

/-- Convexity makes the Euclidean midpoint defect nonnegative. -/
theorem _root_.PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) : 0 ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
  rw [PParabolic.Analysis.Internal.euclidean_midpoint_defect_eq]
  apply div_nonneg _ p.pos.le
  have hmono := Real.rpow_le_rpow (norm_nonneg _) (Wiener.norm_midpoint_le a b) p.pos.le
  have hscalar := Wiener.scalar_midpoint_rpow_le p (norm_nonneg a) (norm_nonneg b)
  linarith only [hmono, hscalar]

/-- The defect is bounded by the average of the two energies. -/
private theorem euclidean_midpoint_defect_le {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) :
    PParabolic.Analysis.Internal.euclideanMidpointDefect p a b ≤ (‖a‖ ^ p.val + ‖b‖ ^ p.val) / (2 * p.val) := by
  rw [PParabolic.Analysis.Internal.euclidean_midpoint_defect_eq]
  have h := Real.rpow_nonneg (norm_nonneg ((1 / 2 : ℝ) • (a + b))) p.val
  have hd := div_nonneg h p.pos.le
  have heq : ((‖a‖ ^ p.val + ‖b‖ ^ p.val) / 2 -
      ‖(1 / 2 : ℝ) • (a + b)‖ ^ p.val) / p.val =
      (‖a‖ ^ p.val + ‖b‖ ^ p.val) / (2 * p.val) -
      ‖(1 / 2 : ℝ) • (a + b)‖ ^ p.val / p.val := by ring
  rw [heq]
  exact sub_le_self _ hd

/-- Strict positivity holds for every pair of distinct Euclidean vectors. -/
theorem _root_.PParabolic.Analysis.Internal.euclidean_midpoint_defect_pos_of_ne {n : ℕ} (p : PParabolic.Exponent)
    {a b : PParabolic.HilbertVec n} (hab : a ≠ b) : 0 < PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
  rw [PParabolic.Analysis.Internal.euclidean_midpoint_defect_eq]
  apply div_pos _ p.pos
  have hmono := Real.strictMonoOn_rpow_Ici_of_exponent_pos p.pos
  by_cases hxy : ‖a‖ = ‖b‖
  · have hdiff : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hpara := parallelogram_law_with_norm ℝ a b
    have hhalf : ‖(1 / 2 : ℝ) • (a + b)‖ = ‖a + b‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    have hmlt : ‖(1 / 2 : ℝ) • (a + b)‖ < ‖a‖ := by
      rw [hhalf]
      rw [hxy] at hpara ⊢
      nlinarith only [hpara, sq_pos_of_pos hdiff, norm_nonneg (a + b), norm_nonneg b]
    have hpstrict := hmono (mem_Ici.mpr (norm_nonneg _))
      (mem_Ici.mpr (norm_nonneg a)) hmlt
    rw [hxy] at hpstrict ⊢
    linarith only [hpstrict]
  · have hf := (strictConvexOn_rpow p.one_lt).2 (mem_Ici.mpr (norm_nonneg a))
      (mem_Ici.mpr (norm_nonneg b)) hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hscalar : ((‖a‖ + ‖b‖) / 2) ^ p.val < (‖a‖ ^ p.val + ‖b‖ ^ p.val) / 2 := by
      simpa only [smul_eq_mul, ← add_div, one_div_mul_eq_div] using hf
    have hmpow := Real.rpow_le_rpow (norm_nonneg _) (Wiener.norm_midpoint_le a b) p.pos.le
    linarith only [hscalar, hmpow]

theorem _root_.PParabolic.Analysis.Internal.continuous_euclideanPEnergy {n : ℕ} (p : PParabolic.Exponent) :
    Continuous (PParabolic.Analysis.Internal.euclideanPEnergy (n := n) p) :=
  ((Real.continuous_rpow_const p.pos.le).comp continuous_norm).div_const p.val

theorem _root_.PParabolic.Analysis.Internal.continuous_euclideanMidpointDefect {n : ℕ} (p : PParabolic.Exponent) :
    Continuous (fun z : PParabolic.HilbertVec n × PParabolic.HilbertVec n => PParabolic.Analysis.Internal.euclideanMidpointDefect p z.1 z.2) := by
  have he := PParabolic.Analysis.Internal.continuous_euclideanPEnergy (n := n) p
  exact (((he.comp continuous_fst).add (he.comp continuous_snd)).div_const 2).sub
    (he.comp ((continuous_const : Continuous (fun _ : PParabolic.HilbertVec n × PParabolic.HilbertVec n => (1 / 2 : ℝ))).smul
      (continuous_fst.add continuous_snd)))

theorem _root_.PParabolic.Analysis.Internal.euclidean_midpoint_defect_smul {n : ℕ} (p : PParabolic.Exponent) {c : ℝ}
    (hc : 0 ≤ c) (a b : PParabolic.HilbertVec n) :
    PParabolic.Analysis.Internal.euclideanMidpointDefect p (c • a) (c • b) = c ^ p.val * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
  have hm : (1 / 2 : ℝ) • (c • a + c • b) = c • ((1 / 2 : ℝ) • (a + b)) := by
    rw [← smul_add, smul_comm]
  have he (x : PParabolic.HilbertVec n) : PParabolic.Analysis.Internal.euclideanPEnergy p (c • x) = c ^ p.val * PParabolic.Analysis.Internal.euclideanPEnergy p x := by
    unfold PParabolic.Analysis.Internal.euclideanPEnergy
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, Real.mul_rpow hc (norm_nonneg x)]
    ring
  unfold PParabolic.Analysis.Internal.euclideanMidpointDefect
  rw [hm, he, he, he]
  ring

@[simp] theorem _root_.PParabolic.Analysis.Internal.euclidean_midpoint_defect_zero_zero {n : ℕ} (p : PParabolic.Exponent) :
    PParabolic.Analysis.Internal.euclideanMidpointDefect p (0 : PParabolic.HilbertVec n) 0 = 0 := by
  simp only [PParabolic.Analysis.Internal.euclideanMidpointDefect, PParabolic.Analysis.Internal.euclideanPEnergy, add_zero, smul_zero, norm_zero,
    Real.zero_rpow p.pos.ne', zero_div, sub_zero]

private def energyPairSet {n : ℕ} (p : PParabolic.Exponent) (ε : ℝ) :
    Set (PParabolic.HilbertVec n × PParabolic.HilbertVec n) :=
  {z | ‖z.1‖ ^ p.val + ‖z.2‖ ^ p.val = 1 ∧ ε ≤ ‖z.1 - z.2‖ ^ p.val}

private theorem norm_le_one_of_energy_sum_one {n : ℕ} (p : PParabolic.Exponent)
    {a b : PParabolic.HilbertVec n} (h : ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
  have ha : ‖a‖ ^ p.val ≤ (1 : ℝ) ^ p.val := by
    rw [Real.one_rpow]
    linarith only [h, Real.rpow_nonneg (norm_nonneg b) p.val]
  have hb : ‖b‖ ^ p.val ≤ (1 : ℝ) ^ p.val := by
    rw [Real.one_rpow]
    linarith only [h, Real.rpow_nonneg (norm_nonneg a) p.val]
  exact ⟨(Real.rpow_le_rpow_iff (norm_nonneg a) zero_le_one p.pos).mp ha,
    (Real.rpow_le_rpow_iff (norm_nonneg b) zero_le_one p.pos).mp hb⟩

private theorem isCompact_energyPairSet {n : ℕ} (p : PParabolic.Exponent) (ε : ℝ) :
    IsCompact (energyPairSet (n := n) p ε) := by
  have hpow : Continuous (fun a : PParabolic.HilbertVec n => ‖a‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp continuous_norm
  have hclosed : IsClosed (energyPairSet (n := n) p ε) :=
    (isClosed_eq ((hpow.comp continuous_fst).add (hpow.comp continuous_snd))
      continuous_const).inter
      (isClosed_le continuous_const (hpow.comp (continuous_fst.sub continuous_snd)))
  apply ((isCompact_closedBall (0 : PParabolic.HilbertVec n) 1).prod
    (isCompact_closedBall (0 : PParabolic.HilbertVec n) 1)).of_isClosed_subset hclosed
  intro z hz
  have h := norm_le_one_of_energy_sum_one p hz.1
  simpa only [mem_prod, Metric.mem_closedBall, dist_zero_right] using h

private theorem exists_normalized_midpoint_modulus {n : ℕ} (p : PParabolic.Exponent)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : PParabolic.HilbertVec n,
      ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1 →
      ‖a - b‖ ^ p.val ≤ ε + C * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
  let K := energyPairSet (n := n) p ε
  by_cases hK : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := (isCompact_energyPairSet (n := n) p ε).exists_isMinOn
      hK (PParabolic.Analysis.Internal.continuous_euclideanMidpointDefect p).continuousOn
    have hne : z.1 ≠ z.2 := by
      intro heq
      have hsep := hz.2
      rw [heq, sub_self, norm_zero, Real.zero_rpow p.pos.ne'] at hsep
      exact (not_le_of_gt hε) hsep
    let δ := PParabolic.Analysis.Internal.euclideanMidpointDefect p z.1 z.2
    have hδ : 0 < δ := PParabolic.Analysis.Internal.euclidean_midpoint_defect_pos_of_ne p hne
    refine ⟨(2 : ℝ) ^ p.val / δ, (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hδ).le, ?_⟩
    intro a b hab
    by_cases hsep : ε ≤ ‖a - b‖ ^ p.val
    · have hm : δ ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
        have hmin' : ∀ y ∈ K,
            PParabolic.Analysis.Internal.euclideanMidpointDefect p z.1 z.2 ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p y.1 y.2 := by
          simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal] using hmin
        exact hmin' (a, b) ⟨hab, hsep⟩
      have hn := norm_le_one_of_energy_sum_one p hab
      have hdiff : ‖a - b‖ ≤ 2 := by
        have ht := norm_sub_le a b
        linarith only [ht, hn.1, hn.2]
      have hp := Real.rpow_le_rpow (norm_nonneg _) hdiff p.pos.le
      have hc : (2 : ℝ) ^ p.val ≤ (2 : ℝ) ^ p.val / δ * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
        calc
          (2 : ℝ) ^ p.val = (2 : ℝ) ^ p.val / δ * δ := by
            exact (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hm (div_nonneg (Real.rpow_nonneg (by norm_num) _) hδ.le)
      linarith only [hp, hc, hε]
    · have hc := mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.val) hδ.le)
        (PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p a b)
      linarith only [lt_of_not_ge hsep, hc]
  · refine ⟨0, le_refl 0, ?_⟩
    intro a b hab
    have hsep : ¬ ε ≤ ‖a - b‖ ^ p.val := fun h => hK ⟨(a, b), hab, h⟩
    simpa only [zero_mul, add_zero] using (lt_of_not_ge hsep).le

/-- The manuscript's finite-dimensional midpoint modulus. The constant is chosen
before the vectors, for every p > 1, including singular exponents below two. -/
theorem _root_.PParabolic.Analysis.Internal.exists_euclidean_midpoint_modulus {n : ℕ} (p : PParabolic.Exponent)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : PParabolic.HilbertVec n,
      ‖a - b‖ ^ p.val ≤ ε * (‖a‖ ^ p.val + ‖b‖ ^ p.val) +
        C * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
  obtain ⟨C, hC, hnormalized⟩ := Wiener.exists_normalized_midpoint_modulus (n := n) p ε hε
  refine ⟨C, hC, ?_⟩
  intro a b
  let S := ‖a‖ ^ p.val + ‖b‖ ^ p.val
  have hS : 0 ≤ S := add_nonneg (Real.rpow_nonneg (norm_nonneg a) _)
    (Real.rpow_nonneg (norm_nonneg b) _)
  by_cases hSzero : S = 0
  · have ha : ‖a‖ ^ p.val = 0 := by
      have hb := Real.rpow_nonneg (norm_nonneg b) p.val
      dsimp [S] at hSzero
      linarith only [hSzero, hb, Real.rpow_nonneg (norm_nonneg a) p.val]
    have hb : ‖b‖ ^ p.val = 0 := by
      dsimp [S] at hSzero
      linarith only [hSzero, ha]
    have ha0 : a = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg a) p.pos.ne').mp ha)
    have hb0 : b = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg b) p.pos.ne').mp hb)
    subst a
    subst b
    simp only [sub_self, norm_zero, Real.zero_rpow p.pos.ne', add_zero, mul_zero,
      PParabolic.Analysis.Internal.euclidean_midpoint_defect_zero_zero, le_refl]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hSzero)
    let c := (S⁻¹) ^ p.val⁻¹
    have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hSpos) _
    have hcp : c ^ p.val = S⁻¹ := Real.rpow_inv_rpow (inv_nonneg.mpr hS) p.pos.ne'
    have hcpS : c ^ p.val * S = 1 := by rw [hcp, inv_mul_cancel₀ hSzero]
    have hpow (x : PParabolic.HilbertVec n) : ‖c • x‖ ^ p.val = c ^ p.val * ‖x‖ ^ p.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg x)]
    have hpair : ‖c • a‖ ^ p.val + ‖c • b‖ ^ p.val = 1 := by
      rw [hpow, hpow, ← mul_add]
      exact hcpS
    have h := hnormalized (c • a) (c • b) hpair
    rw [← smul_sub, hpow, PParabolic.Analysis.Internal.euclidean_midpoint_defect_smul p hc.le] at h
    have hmul := mul_le_mul_of_nonneg_right h hS
    have hleft : (c ^ p.val * ‖a - b‖ ^ p.val) * S = ‖a - b‖ ^ p.val := by
      calc
        _ = ‖a - b‖ ^ p.val * (c ^ p.val * S) := by ring
        _ = _ := by rw [hcpS, mul_one]
    have hright : (ε + C * (c ^ p.val * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b)) * S =
        ε * S + C * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
      calc
        _ = ε * S + C * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b * (c ^ p.val * S) := by ring
        _ = _ := by rw [hcpS, mul_one]
    rw [hleft, hright] at hmul
    exact hmul

end Wiener
