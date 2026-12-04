/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The manuscript's compact normalized midpoint argument, with its exact constant. -/
module

public import PParabolic.Analysis.EuclideanMidpoint
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener


/-! The separated normalized surface and its attained positive defect minimum. -/

public section

open Set

namespace Wiener

/-- Degree-p homogeneity of the literal Euclidean norm power, for every scalar. -/
theorem _root_.PParabolic.Analysis.Internal.euclidean_norm_rpow_smul {n : ℕ} (p : PParabolic.Exponent)
    (c : ℝ) (a : PParabolic.HilbertVec n) :
    ‖c • a‖ ^ p.val = |c| ^ p.val * ‖a‖ ^ p.val := by
  rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]

/-- Degree-p homogeneity of the literal normalized energy, for every scalar. -/
theorem _root_.PParabolic.Analysis.Internal.euclideanPEnergy_smul {n : ℕ} (p : PParabolic.Exponent)
    (c : ℝ) (a : PParabolic.HilbertVec n) :
    PParabolic.Analysis.Internal.euclideanPEnergy p (c • a) = |c| ^ p.val * PParabolic.Analysis.Internal.euclideanPEnergy p a := by
  simp only [PParabolic.Analysis.Internal.euclideanPEnergy, PParabolic.Analysis.Internal.euclidean_norm_rpow_smul]
  ring

/-- The normalized separated surface appearing literally in the midpoint proof. -/
@[expose] def _root_.PParabolic.Analysis.Internal.normalizedMidpointSet {n : ℕ} (p : PParabolic.Exponent) (ε : ℝ) :
    Set (PParabolic.HilbertVec n × PParabolic.HilbertVec n) :=
  {z | ‖z.1‖ ^ p.val + ‖z.2‖ ^ p.val = 1 ∧ ε ≤ ‖z.1 - z.2‖ ^ p.val}

/-- Strict convexity of the genuine normalized Euclidean power for every p>1. -/
theorem _root_.PParabolic.Analysis.Internal.strictConvexOn_euclideanPEnergy {n : ℕ} (p : PParabolic.Exponent) :
    StrictConvexOn ℝ univ (PParabolic.Analysis.Internal.euclideanPEnergy (n := n) p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  have hpow : ‖a • x + b • y‖ ^ p.val < a * ‖x‖ ^ p.val + b * ‖y‖ ^ p.val := by
    by_cases hnorm : ‖x‖ = ‖y‖
    · have hstrict := norm_combo_lt_of_ne (le_refl ‖x‖) hnorm.ge hxy ha hb hab
      have h := (Real.strictMonoOn_rpow_Ici_of_exponent_pos p.pos)
        (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg x)) hstrict
      calc
        _ < ‖x‖ ^ p.val := h
        _ = _ := by rw [hnorm, ← add_mul, hab, one_mul]
    · have hs := (strictConvexOn_rpow p.one_lt).2
        (mem_Ici.mpr (norm_nonneg x)) (mem_Ici.mpr (norm_nonneg y)) hnorm ha hb hab
      exact (Real.rpow_le_rpow (norm_nonneg _) hn p.pos.le).trans_lt hs
  change ‖a • x + b • y‖ ^ p.val / p.val <
    a * (‖x‖ ^ p.val / p.val) + b * (‖y‖ ^ p.val / p.val)
  calc
    _ < (a * ‖x‖ ^ p.val + b * ‖y‖ ^ p.val) / p.val :=
      div_lt_div_of_pos_right hpow p.pos
    _ = _ := by ring

/-- Zero defect characterizes equality, including the zero-dimensional carrier. -/
private theorem euclidean_midpoint_defect_eq_zero_iff {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) : PParabolic.Analysis.Internal.euclideanMidpointDefect p a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    exact (PParabolic.Analysis.Internal.euclidean_midpoint_defect_pos_of_ne p hne).ne' h
  · intro hab
    subst b
    have hm : (1 / 2 : ℝ) • (a + a) = a := by
      rw [← two_smul ℝ a, smul_smul]; norm_num
    simp only [PParabolic.Analysis.Internal.euclideanMidpointDefect, hm]
    ring

private theorem norms_le_one_of_normalized {n : ℕ} (p : PParabolic.Exponent)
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

/-- The literal normalized separated surface is compact. -/
private theorem isCompact_normalizedMidpointSet {n : ℕ} (p : PParabolic.Exponent) (ε : ℝ) :
    IsCompact (PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε) := by
  have hpow : Continuous (fun a : PParabolic.HilbertVec n => ‖a‖ ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).comp continuous_norm
  have hclosed : IsClosed (PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε) :=
    (isClosed_eq ((hpow.comp continuous_fst).add (hpow.comp continuous_snd))
      continuous_const).inter
      (isClosed_le continuous_const (hpow.comp (continuous_fst.sub continuous_snd)))
  apply ((isCompact_closedBall (0 : PParabolic.HilbertVec n) 1).prod
    (isCompact_closedBall (0 : PParabolic.HilbertVec n) 1)).of_isClosed_subset hclosed
  intro z hz
  have h := norms_le_one_of_normalized p hz.1
  simpa only [mem_prod, Metric.mem_closedBall, dist_zero_right] using h

/-- The sharp universal difference-power bound, before normalization. -/
private theorem euclidean_difference_rpow_le {n : ℕ} (p : PParabolic.Exponent) (a b : PParabolic.HilbertVec n) :
    ‖a - b‖ ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) * (‖a‖ ^ p.val + ‖b‖ ^ p.val) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖a‖₊ ‖b‖₊ p.one_lt.le
  have hreal : (‖a‖ + ‖b‖) ^ p.val ≤
      (2 : ℝ) ^ (p.val - 1) * (‖a‖ ^ p.val + ‖b‖ ^ p.val) := by
    exact_mod_cast h
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le a b) p.pos.le).trans hreal

/-- On the normalized surface the sharp difference-power bound is 2^(p-1). -/
private theorem normalized_euclidean_difference_rpow_le {n : ℕ} (p : PParabolic.Exponent)
    (a b : PParabolic.HilbertVec n) (hab : ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1) :
    ‖a - b‖ ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) := by
  simpa only [hab, mul_one] using euclidean_difference_rpow_le p a b

/-- A nonempty separated surface has a genuine attained positive minimum of the defect. -/
private theorem exists_positive_min_normalizedMidpointDefect {n : ℕ} (p : PParabolic.Exponent)
    (ε : ℝ) (hε : 0 < ε) (hK : (PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ z ∈ PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε,
      PParabolic.Analysis.Internal.euclideanMidpointDefect p z.1 z.2 = δ ∧
        ∀ y ∈ PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε,
          δ ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p y.1 y.2 := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_normalizedMidpointSet (n := n) p ε).exists_isMinOn
    hK (PParabolic.Analysis.Internal.continuous_euclideanMidpointDefect p).continuousOn
  have hne : z.1 ≠ z.2 := by
    intro heq
    have hs := hz.2
    rw [heq, sub_self, norm_zero, Real.zero_rpow p.pos.ne'] at hs
    exact (not_le_of_gt hε) hs
  refine ⟨PParabolic.Analysis.Internal.euclideanMidpointDefect p z.1 z.2,
    PParabolic.Analysis.Internal.euclidean_midpoint_defect_pos_of_ne p hne, z, hz, rfl, ?_⟩
  simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal] using hmin

private theorem normalized_midpoint_modulus_from_minimum {n : ℕ} (p : PParabolic.Exponent)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ)
    (hmin : ∀ y ∈ PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε,
      δ ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p y.1 y.2) :
    ∀ a b : PParabolic.HilbertVec n, ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1 →
      ‖a - b‖ ^ p.val ≤ ε +
        ((2 : ℝ) ^ (p.val - 1) / δ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
  intro a b hab
  have hC : 0 ≤ (2 : ℝ) ^ (p.val - 1) / δ :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) hδ.le
  by_cases hs : ε ≤ ‖a - b‖ ^ p.val
  · have hd := hmin (a, b) ⟨hab, hs⟩
    have hb := normalized_euclidean_difference_rpow_le p a b hab
    have hmul : (2 : ℝ) ^ (p.val - 1) ≤
        ((2 : ℝ) ^ (p.val - 1) / δ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
      calc
        _ = ((2 : ℝ) ^ (p.val - 1) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hd hC
    linarith only [hb, hmul, hε]
  · have hmul := mul_nonneg hC (PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p a b)
    linarith only [lt_of_not_ge hs, hmul]

/-- Homogeneity transports any normalized estimate with its very same constant
to all pairs, including the zero pair. -/
private theorem euclidean_midpoint_modulus_of_normalized {n : ℕ} (p : PParabolic.Exponent)
    (ε C : ℝ)
    (hnormalized : ∀ a b : PParabolic.HilbertVec n, ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1 →
      ‖a - b‖ ^ p.val ≤ ε + C * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b) :
    ∀ a b : PParabolic.HilbertVec n, ‖a - b‖ ^ p.val ≤
      ε * (‖a‖ ^ p.val + ‖b‖ ^ p.val) + C * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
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

/-- The positive minimum, its attaining pair, and the manuscript's exact
constant jointly produce both the normalized and global estimates. -/
private theorem exists_exact_midpoint_modulus_of_nonempty {n : ℕ} (p : PParabolic.Exponent)
    (ε : ℝ) (hε : 0 < ε) (hK : (PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ z ∈ PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε,
      PParabolic.Analysis.Internal.euclideanMidpointDefect p z.1 z.2 = δ ∧
      (∀ y ∈ PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε,
        δ ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p y.1 y.2) ∧
      (∀ a b : PParabolic.HilbertVec n, ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1 →
        ‖a - b‖ ^ p.val ≤ ε +
          ((2 : ℝ) ^ (p.val - 1) / δ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b) ∧
      (∀ a b : PParabolic.HilbertVec n, ‖a - b‖ ^ p.val ≤
        ε * (‖a‖ ^ p.val + ‖b‖ ^ p.val) +
          ((2 : ℝ) ^ (p.val - 1) / δ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b) := by
  obtain ⟨δ, hδ, z, hz, heq, hmin⟩ :=
    exists_positive_min_normalizedMidpointDefect p ε hε hK
  have hn := normalized_midpoint_modulus_from_minimum p ε hε δ hδ hmin
  exact ⟨δ, hδ, z, hz, heq, hmin, hn,
    euclidean_midpoint_modulus_of_normalized p ε _ hn⟩

/-- If the separated normalized surface is empty, the manuscript's constant
is exactly zero; the first term already controls every pair. -/
private theorem midpoint_modulus_of_normalized_set_empty {n : ℕ} (p : PParabolic.Exponent)
    (ε : ℝ) (hK : ¬ (PParabolic.Analysis.Internal.normalizedMidpointSet (n := n) p ε).Nonempty) :
    (∀ a b : PParabolic.HilbertVec n, ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1 →
      ‖a - b‖ ^ p.val ≤ ε + (0 : ℝ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b) ∧
    (∀ a b : PParabolic.HilbertVec n, ‖a - b‖ ^ p.val ≤
      ε * (‖a‖ ^ p.val + ‖b‖ ^ p.val) + (0 : ℝ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b) := by
  have hn : ∀ a b : PParabolic.HilbertVec n, ‖a‖ ^ p.val + ‖b‖ ^ p.val = 1 →
      ‖a - b‖ ^ p.val ≤ ε + (0 : ℝ) * PParabolic.Analysis.Internal.euclideanMidpointDefect p a b := by
    intro a b hab
    have hs : ¬ ε ≤ ‖a - b‖ ^ p.val := fun hs => hK ⟨(a, b), hab, hs⟩
    simpa only [zero_mul, add_zero] using (lt_of_not_ge hs).le
  exact ⟨hn, euclidean_midpoint_modulus_of_normalized p ε 0 hn⟩

end Wiener
