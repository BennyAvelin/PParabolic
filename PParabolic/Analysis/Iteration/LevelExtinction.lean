/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar volume recurrence forces the level masses to vanish. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Filter Topology

namespace PParabolic.Analysis.Internal

private theorem scalar_step {α β γ B A K : ℝ} (m : ℕ)
    (hγrel : γ * (α - 1) = β) (hA : 0 < A) (hK : 0 < K)
    (hscale : B * A ^ (α - 1) * K ^ (-β) * (2 : ℝ) ^ (β + γ) ≤ 1) :
    B * (K * (2 : ℝ) ^ (-((m : ℝ) + 1))) ^ (-β) *
        (A * (2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α ≤
      A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))) := by
  have hcoef : β - γ * α = -γ := by nlinarith [hγrel]
  have hdenom :
      (K * (2 : ℝ) ^ (-((m : ℝ) + 1))) ^ (-β) =
        K ^ (-β) * (2 : ℝ) ^ (β * ((m : ℝ) + 1)) := by
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg (by norm_num) _)]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  have hmass :
      (A * (2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α =
        A ^ α * (2 : ℝ) ^ (-(γ * (m : ℝ) * α)) := by
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg (by norm_num) _)]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  have hA_split : A ^ α = A * A ^ (α - 1) := by
    calc
      A ^ α = A ^ (1 + (α - 1)) := by congr 1; ring
      _ = A ^ (1 : ℝ) * A ^ (α - 1) := Real.rpow_add hA _ _
      _ = A * A ^ (α - 1) := by rw [Real.rpow_one]
  have hpow :
      (2 : ℝ) ^ (β * ((m : ℝ) + 1)) * (2 : ℝ) ^ (-(γ * (m : ℝ) * α)) =
        (2 : ℝ) ^ (β + γ) * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))) := by
    rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    congr 1
    calc
      β * ((m : ℝ) + 1) - γ * (m : ℝ) * α = β + (β - γ * α) * (m : ℝ) := by ring
      _ = β + (-γ) * (m : ℝ) := by rw [hcoef]
      _ = β + γ - γ * ((m : ℝ) + 1) := by ring
  calc
    B * (K * (2 : ℝ) ^ (-((m : ℝ) + 1))) ^ (-β) *
        (A * (2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α =
      (B * A ^ (α - 1) * K ^ (-β)) *
        ((2 : ℝ) ^ (β + γ) *
          (A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))))) := by
          rw [hdenom, hmass, hA_split]
          calc
            B * (K ^ (-β) * (2 : ℝ) ^ (β * ((m : ℝ) + 1))) *
                (A * A ^ (α - 1) * (2 : ℝ) ^ (-(γ * (m : ℝ) * α))) =
              (B * A ^ (α - 1) * K ^ (-β)) *
                (A * ((2 : ℝ) ^ (β * ((m : ℝ) + 1)) *
                  (2 : ℝ) ^ (-(γ * (m : ℝ) * α)))) := by ring
            _ = (B * A ^ (α - 1) * K ^ (-β)) *
                (A * ((2 : ℝ) ^ (β + γ) *
                  (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))))) := by rw [hpow]
            _ = (B * A ^ (α - 1) * K ^ (-β)) *
                ((2 : ℝ) ^ (β + γ) *
                  (A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))))) := by ring
    _ = (B * A ^ (α - 1) * K ^ (-β) * (2 : ℝ) ^ (β + γ)) *
        (A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1)))) := by ring
    _ ≤ 1 * (A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1)))) :=
      mul_le_mul_of_nonneg_right hscale
        (mul_nonneg hA.le (Real.rpow_nonneg (by norm_num) _))
    _ = A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))) := one_mul _

private theorem scalar_iteration {α β q C F : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hq : 0 < q)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (μ : ℝ → ℝ)
    (hμnonneg : ∀ k, 0 ≤ k → 0 ≤ μ k)
    (hμmono : ∀ k l, 0 ≤ k → k ≤ l → μ l ≤ μ k)
    (hrec : ∀ k l, 0 ≤ k → k < l →
      μ l ≤ C * F ^ q * (l - k) ^ (-β) * μ k ^ α) :
    ∀ δ, 0 < δ →
      μ (((2 : ℝ) ^ (1 + 1 / (α - 1)) *
        (C * F ^ q * μ 0 ^ (α - 1)) ^ (1 / β)) + δ) = 0 := by
  let A : ℝ := μ 0
  let γ : ℝ := β / (α - 1)
  let H : ℝ := C * F ^ q * A ^ (α - 1)
  let K : ℝ := (2 : ℝ) ^ ((β + γ) / β) * H ^ (1 / β)
  have hA : 0 ≤ A := by
    exact hμnonneg 0 (le_of_eq rfl)
  have hαm : 0 < α - 1 := by linarith
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hγrel : γ * (α - 1) = β := by
    dsimp [γ]
    field_simp [ne_of_gt hαm]
  have hDexp : (β + γ) / β = 1 + 1 / (α - 1) := by
    dsimp [γ]
    field_simp [ne_of_gt hβ, ne_of_gt hαm]
  have hK_eq : K = (2 : ℝ) ^ (1 + 1 / (α - 1)) *
      (C * F ^ q * μ 0 ^ (α - 1)) ^ (1 / β) := by
    dsimp [K, H, A]
    rw [hDexp]
  have hKnonneg : 0 ≤ K := by
    positivity [hA, hC, hF]
  by_cases hAzero : A = 0
  · intro δ hδ
    have hμ0zero : μ 0 = 0 := by simpa [A] using hAzero
    have hbasezero : C * F ^ q * μ 0 ^ (α - 1) = 0 := by
      rw [hμ0zero, Real.zero_rpow (ne_of_gt hαm)]
      ring
    have hKzero : K = 0 := by
      rw [hK_eq, hbasezero, Real.zero_rpow (by positivity : (1 / β : ℝ) ≠ 0)]
      ring
    have htarget : 0 ≤ K + δ := by positivity
    have hle := hμmono 0 (K + δ) (by norm_num) htarget
    have hnonneg := hμnonneg (K + δ) htarget
    rw [hμ0zero] at hle
    have hz : μ (K + δ) = 0 := le_antisymm hle hnonneg
    rw [← hK_eq]
    simpa [hKzero] using hz
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAzero)
    by_cases hCzero : C = 0
    · have hKzero : K = 0 := by
        rw [hK_eq]
        have hbasezero : C * F ^ q * μ 0 ^ (α - 1) = 0 := by simp [hCzero]
        rw [hbasezero, Real.zero_rpow (by positivity : (1 / β : ℝ) ≠ 0)]
        ring
      intro δ hδ
      have hrec0 := hrec 0 δ (by norm_num) hδ
      have hle : μ δ ≤ 0 := by simpa [hCzero] using hrec0
      have hnonneg := hμnonneg δ (le_of_lt hδ)
      have hz : μ δ = 0 := le_antisymm hle hnonneg
      rw [← hK_eq]
      simpa [hKzero] using hz
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCzero)
      by_cases hFzero : F = 0
      · have hKzero : K = 0 := by
          rw [hK_eq]
          have hFpow : F ^ q = 0 := by rw [hFzero]; exact Real.zero_rpow (ne_of_gt hq)
          have hbasezero : C * F ^ q * μ 0 ^ (α - 1) = 0 := by rw [hFpow]; ring
          rw [hbasezero, Real.zero_rpow (by positivity : (1 / β : ℝ) ≠ 0)]
          ring
        intro δ hδ
        have hrec0 := hrec 0 δ (by norm_num) hδ
        have hle : μ δ ≤ 0 := by
          simpa [hFzero, Real.zero_rpow (ne_of_gt hq)] using hrec0
        have hnonneg := hμnonneg δ (le_of_lt hδ)
        have hz : μ δ = 0 := le_antisymm hle hnonneg
        rw [← hK_eq]
        simpa [hKzero] using hz
      · have hFpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hFzero)
        have hHpos : 0 < H := by
          dsimp [H]
          positivity
        have hKpos : 0 < K := by
          dsimp [K]
          positivity
        have hscale :
            C * F ^ q * A ^ (α - 1) * K ^ (-β) *
              (2 : ℝ) ^ (β + γ) = 1 := by
          have hKpow :
              K ^ (-β) =
                (2 : ℝ) ^ (-(β + γ)) * H ^ (-1 : ℝ) := by
            dsimp [K]
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hHpos.le _)]
            rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
              ← Real.rpow_mul (le_of_lt hHpos)]
            have he₁ : ((β + γ) / β) * (-β) = -(β + γ) := by
              field_simp
            have he₂ : (1 / β) * (-β) = -1 := by
              field_simp
            rw [he₁, he₂]
          have hneg : -(β + γ) = -β - γ := by ring
          have h2pow :
              (2 : ℝ) ^ (-β - γ) * (2 : ℝ) ^ (β + γ) = 1 := by
            rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
            have hz : -β - γ + (β + γ) = 0 := by ring
            rw [hz]
            simp
          rw [hKpow, hneg, Real.rpow_neg_one]
          calc
            C * F ^ q * A ^ (α - 1) *
                ((2 : ℝ) ^ (-β - γ) * H⁻¹) * (2 : ℝ) ^ (β + γ) =
              (H * H⁻¹) *
                ((2 : ℝ) ^ (-β - γ) * (2 : ℝ) ^ (β + γ)) := by
                  dsimp [H]
                  ring
            _ = 1 := by simp [h2pow, hHpos.ne']
        let level : ℕ → ℝ := fun m => K * (1 - (2 : ℝ) ^ (-(m : ℝ)))
        have hdyadpos (m : ℕ) : 0 < (2 : ℝ) ^ (-(m : ℝ)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have hdyad_le (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (Nat.cast_nonneg m))
        have hlevel_nonneg (m : ℕ) : 0 ≤ level m := by
          dsimp [level]
          exact mul_nonneg hKpos.le (by linarith [hdyad_le m])
        have hdyad_step (m : ℕ) :
            (2 : ℝ) ^ (-((m : ℝ) + 1)) =
              (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ)⁻¹ := by
          calc
            (2 : ℝ) ^ (-((m : ℝ) + 1)) =
                (2 : ℝ) ^ (-(m : ℝ) + (-1 : ℝ)) := by congr 1; ring
            _ = (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_add (by norm_num : 0 < (2 : ℝ)) _ _
            _ = (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
        have hdyad_curr (m : ℕ) :
            (2 : ℝ) ^ (-(m : ℝ)) = 2 * (2 : ℝ) ^ (-((m : ℝ) + 1)) := by
          rw [hdyad_step]
          field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
        have hlevel_gap (m : ℕ) :
            level (m + 1) - level m = K * (2 : ℝ) ^ (-((m : ℝ) + 1)) := by
          dsimp only [level]
          simp only [Nat.cast_add, Nat.cast_one]
          change K * (1 - (2 : ℝ) ^ (-((m : ℝ) + 1))) -
              K * (1 - (2 : ℝ) ^ (-(m : ℝ))) = _
          rw [hdyad_curr]
          ring
        have hlevel_step (m : ℕ) : level m < level (m + 1) := by
          have hgap := hlevel_gap m
          have hpos : 0 < K * (2 : ℝ) ^ (-((m : ℝ) + 1)) :=
            mul_pos hKpos (Real.rpow_pos_of_pos (by norm_num) _)
          linarith
        have hscale' :
            C * F ^ q * A ^ (α - 1) * K ^ (-β) *
              (2 : ℝ) ^ (β + γ) ≤ 1 := by linarith [hscale]
        have hbound : ∀ m : ℕ,
            μ (level m) ≤ A * (2 : ℝ) ^ (-(γ * (m : ℝ))) := by
          intro m
          induction m with
          | zero =>
              simp [level, A]
          | succ m ih =>
              have hrec' := hrec (level m) (level (m + 1))
                (hlevel_nonneg m) (hlevel_step m)
              rw [hlevel_gap m] at hrec'
              have hmasspow := Real.rpow_le_rpow
                (hμnonneg (level m) (hlevel_nonneg m)) ih
                (le_of_lt (lt_trans (by norm_num) hα))
              have hcoef_nonneg :
                  0 ≤ C * F ^ q * (K * (2 : ℝ) ^ (-((m : ℝ) + 1))) ^ (-β) := by
                positivity
              calc
                μ (level (m + 1)) ≤
                    C * F ^ q * (K * (2 : ℝ) ^ (-((m : ℝ) + 1))) ^ (-β) *
                      μ (level m) ^ α := hrec'
                _ ≤ C * F ^ q * (K * (2 : ℝ) ^ (-((m : ℝ) + 1))) ^ (-β) *
                      (A * (2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α :=
                    mul_le_mul_of_nonneg_left hmasspow hcoef_nonneg
                _ ≤ A * (2 : ℝ) ^ (-(γ * ((m : ℝ) + 1))) :=
                    scalar_step m hγrel hApos hKpos hscale'
                _ = A * (2 : ℝ) ^ (-(γ * ((m + 1 : ℕ) : ℝ))) := by
                    congr 1
                    norm_num [Nat.cast_add]
        have htarget_nonneg (δ : ℝ) (hδ : 0 < δ) : 0 ≤ K + δ := by
          positivity
        have hdecayBase : 0 < (2 : ℝ) ^ (-(γ * α)) ∧
            (2 : ℝ) ^ (-(γ * α)) < 1 := by
          constructor
          · positivity
          · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
              (by have hαpos : 0 < α := lt_trans (by norm_num) hα
                  exact neg_neg_of_pos (mul_pos hγ hαpos))
        let r : ℝ := (2 : ℝ) ^ (-(γ * α))
        have hdecay : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (Real.rpow_nonneg (by norm_num) _) hdecayBase.2
        intro δ hδ
        let target : ℝ := K + δ
        have hgap_target (m : ℕ) :
            target - level m = δ + K * (2 : ℝ) ^ (-(m : ℝ)) := by
          dsimp [target, level]
          ring
        have htarget_level (m : ℕ) : level m < target := by
          rw [← sub_pos]
          rw [hgap_target]
          exact add_pos hδ (mul_pos hKpos (hdyadpos m))
        have hrec_target (m : ℕ) :=
          hrec (level m) target (hlevel_nonneg m) (htarget_level m)
        have hgap_lower (m : ℕ) :
            δ ≤ target - level m := by
          rw [hgap_target]
          exact le_add_of_nonneg_right
            (mul_nonneg hKpos.le (Real.rpow_nonneg (by norm_num) _))
        have htarget_bound (m : ℕ) :
            μ target ≤ C * F ^ q * δ ^ (-β) * A ^ α * r ^ m := by
          have hdenom := Real.rpow_le_rpow_of_nonpos hδ (hgap_lower m)
            (neg_nonpos.mpr hβ.le)
          have hmasspow := Real.rpow_le_rpow
            (hμnonneg (level m) (hlevel_nonneg m)) (hbound m)
            (le_of_lt (lt_trans (by norm_num) hα))
          have hcoef_nonneg : 0 ≤ C * F ^ q := by positivity
          calc
            μ target ≤
                C * F ^ q * (target - level m) ^ (-β) * μ (level m) ^ α :=
              hrec_target m
            _ ≤ C * F ^ q * δ ^ (-β) * μ (level m) ^ α := by
              calc
                C * F ^ q * (target - level m) ^ (-β) * μ (level m) ^ α =
                    (C * F ^ q) * ((target - level m) ^ (-β) * μ (level m) ^ α) := by ring
                _ ≤ (C * F ^ q) * (δ ^ (-β) * μ (level m) ^ α) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hdenom
                        (Real.rpow_nonneg (hμnonneg (level m) (hlevel_nonneg m)) _))
                      hcoef_nonneg
                _ = C * F ^ q * δ ^ (-β) * μ (level m) ^ α := by ring
            _ ≤ C * F ^ q * δ ^ (-β) *
                (A * (2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α := by
              exact mul_le_mul_of_nonneg_left hmasspow (by positivity)
            _ = C * F ^ q * δ ^ (-β) * A ^ α *
                ((2 : ℝ) ^ (-(γ * α))) ^ m := by
              have hdyadpow :
                  ((2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α =
                    r ^ m := by
                calc
                  ((2 : ℝ) ^ (-(γ * (m : ℝ)))) ^ α =
                      (2 : ℝ) ^ ((-(γ * (m : ℝ))) * α) := by
                        rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
                  _ = (2 : ℝ) ^ ((-(γ * α)) * (m : ℝ)) := by
                        congr 1
                        ring
                  _ = r ^ m := by
                        dsimp [r]
                        exact (Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))
                          (-(γ * α)) m)
              rw [Real.mul_rpow hA
                (Real.rpow_nonneg (by norm_num) _), hdyadpow]
              ring
        have hlim : Tendsto
            (fun m : ℕ => C * F ^ q * δ ^ (-β) * A ^ α *
              r ^ m) atTop (𝓝 0) := by
          convert hdecay.const_mul (C * F ^ q * δ ^ (-β) * A ^ α) using 1
          ext m
          ring
        have hzero : μ target = 0 := by
          by_contra hne
          have hnonneg := hμnonneg target (htarget_nonneg δ hδ)
          have hposTarget : 0 < μ target := lt_of_le_of_ne hnonneg (Ne.symm hne)
          have hevent : ∀ᶠ m : ℕ in atTop,
              C * F ^ q * δ ^ (-β) * A ^ α * r ^ m < μ target :=
            hlim.eventually (Iio_mem_nhds hposTarget)
          obtain ⟨m, hm⟩ := hevent.exists
          exact (not_le_of_gt hm) (htarget_bound m)
        rw [← hK_eq]
        simpa [target] using hzero

/-- For decreasing nonnegative level masses satisfying the level recurrence with
prefactor `C₀`, the supercritical Sobolev recurrence forces extinction above
the source-sized threshold. The iteration uses `kₘ = K(1 - 2⁻ᵐ)`; the cases
of zero initial mass and zero load are included. -/
theorem level_mass_eq_zero_of_volume_recurrence {n : ℕ} (hn : 2 ≤ n) {p C₀ F₀ : ℝ}
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hC₀ : 0 ≤ C₀) (hF₀ : 0 ≤ F₀)
    (μ : ℝ → ℝ)
    (hμnonneg : ∀ k, 0 ≤ k → 0 ≤ μ k)
    (hμmono : ∀ k l, 0 ≤ k → k ≤ l → μ l ≤ μ k)
    (hrec : ∀ k l, 0 ≤ k → k < l →
      μ l ≤ C₀ * F₀ ^ (((n : ℝ) * p / ((n : ℝ) - p)) / (p - 1)) *
        (l - k) ^ (-((n : ℝ) * p / ((n : ℝ) - p))) *
        μ k ^ ((((n : ℝ) * p / ((n : ℝ) - p)) - 1) / (p - 1))) :
    let pStar : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
    let α : ℝ := (pStar - 1) / (p - 1)
    let Cnp : ℝ := (2 : ℝ) ^ (1 + 1 / (α - 1)) * C₀ ^ (1 / pStar)
    ∀ δ, 0 < δ →
      μ (Cnp * F₀ ^ (1 / (p - 1)) *
        μ 0 ^ (p / ((n : ℝ) * (p - 1))) + δ) = 0 := by
  dsimp only
  let β : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  let α : ℝ := (β - 1) / (p - 1)
  let q : ℝ := β / (p - 1)
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hnm : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hp1 : 0 < p - 1 := by linarith
  have hβ : 0 < β := by
    dsimp [β]
    exact div_pos (mul_pos hnR hp0) hnm
  have hβp : p < β := by
    dsimp [β]
    rw [lt_div_iff₀ hnm]
    nlinarith [mul_pos hp0 hp0]
  have hα : 1 < α := by
    dsimp [α]
    rw [lt_div_iff₀ hp1]
    nlinarith [hβp]
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hβ hp1
  have hload : q / β = 1 / (p - 1) := by
    dsimp [q]
    field_simp
  have hmass : (α - 1) / β = p / ((n : ℝ) * (p - 1)) := by
    dsimp [α, β]
    field_simp
    ring
  have hroot :
      (C₀ * F₀ ^ q * μ 0 ^ (α - 1)) ^ (1 / β) =
        C₀ ^ (1 / β) * F₀ ^ (q / β) * μ 0 ^ ((α - 1) / β) := by
    have hCF : 0 ≤ C₀ * F₀ ^ q :=
      mul_nonneg hC₀ (Real.rpow_nonneg hF₀ q)
    have hFpower : (F₀ ^ q) ^ (1 / β) = F₀ ^ (q / β) := by
      calc
        (F₀ ^ q) ^ (1 / β) = F₀ ^ (q * (1 / β)) := by
          rw [← Real.rpow_mul hF₀]
        _ = F₀ ^ (q / β) := by congr 1; field_simp [ne_of_gt hβ]
    have hμpower : (μ 0 ^ (α - 1)) ^ (1 / β) =
        μ 0 ^ ((α - 1) / β) := by
      calc
        (μ 0 ^ (α - 1)) ^ (1 / β) = μ 0 ^ ((α - 1) * (1 / β)) := by
          rw [← Real.rpow_mul (hμnonneg 0 (by norm_num))]
        _ = μ 0 ^ ((α - 1) / β) := by congr 1; field_simp [ne_of_gt hβ]
    rw [Real.mul_rpow hCF (Real.rpow_nonneg (hμnonneg 0 (by norm_num)) _)]
    rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hF₀ _)]
    rw [hFpower, hμpower]
  have hK :
      (2 : ℝ) ^ (1 + 1 / (α - 1)) *
          (C₀ * F₀ ^ q * μ 0 ^ (α - 1)) ^ (1 / β) =
        ((2 : ℝ) ^ (1 + 1 / (α - 1)) * C₀ ^ (1 / β)) *
          F₀ ^ (1 / (p - 1)) * μ 0 ^ (p / ((n : ℝ) * (p - 1))) := by
    rw [hroot, hload, hmass]
    ring
  have hcore := scalar_iteration hα hβ hq hC₀ hF₀ μ
    hμnonneg hμmono
    (by simpa [β, α, q] using hrec)
  rw [hK] at hcore
  simpa [β, α, q] using hcore

end PParabolic.Analysis.Internal

end
