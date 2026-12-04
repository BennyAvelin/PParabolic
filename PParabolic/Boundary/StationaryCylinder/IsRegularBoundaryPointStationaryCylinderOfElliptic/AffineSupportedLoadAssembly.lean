/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Elliptic.Comparison.AffineLoadBounds

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineExcessLevelRecurrence
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineExcessScalarExtinction
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.OrderedAffineTruncationGradient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff

namespace PParabolic.Internal.TierE

private theorem c_te_e2a_supported_load_rpow_recurrence
    (p C F d q : ℝ) (_hp : 0 < p) (hC : 0 ≤ C) (hF : 0 ≤ F) (hd : 0 < d) :
    (C * F ^ (1 / p) / d) ^ q = C ^ q * F ^ (q / p) * d ^ (-q) := by
  rw [Real.div_rpow (mul_nonneg hC (Real.rpow_nonneg hF _)) hd.le]
  rw [Real.mul_rpow hC (Real.rpow_nonneg hF _)]
  rw [← Real.rpow_mul hF]
  rw [Real.rpow_neg hd.le]
  congr 1
  field_simp [ne_of_gt _hp]

private theorem c_te_e2a_supported_load_ordered
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpn : p.val < (n : ℝ)) (Clevel : ℝ) (hClevel : 0 < Clevel)
    (hlevel : ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
      (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁) (_hg₂ : ContDiff ℝ ∞ g₂)
      (f₁ f₂ : ℝ) (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
      (_hb₁ : te_e2a_load_pred p D g₁ f₁ b₁)
      (_hb₂ : te_e2a_load_pred p D g₂ f₂ b₂)
      (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
      (ℓ k : ℝ) (_hk : 0 ≤ k) (_hkℓ : k < ℓ),
      let pstar : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
      (volume (OrderedAffineTruncationGradient.excessSet p b₁ b₂ ℓ)).toReal ≤
        (Clevel * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) / (ℓ - k)) ^ pstar *
          (volume (OrderedAffineTruncationGradient.excessSet p b₁ b₂ k)).toReal ^
            ((pstar - 1) / (p.val - 1))) :
    ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
      (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁) (_hg₂ : ContDiff ℝ ∞ g₂)
      (f₁ f₂ : ℝ) (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
      (_hb₁ : te_e2a_load_pred p D g₁ f₁ b₁)
      (_hb₂ : te_e2a_load_pred p D g₂ f₂ b₂)
      (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
      (V : ℝ) (_hV : 0 ≤ V)
      (_hA : (volume (OrderedAffineTruncationGradient.excessSet p b₁ b₂ 0)).toReal ≤ V),
      ∀ᵐ x ∂volume.restrict D,
        b₁.toFun x - b₂.toFun x ≤
          (2 : ℝ) ^ (1 + 1 / (((n : ℝ) * p.val / ((n : ℝ) - p.val) - 1) /
            (p.val - 1) - 1)) * Clevel *
            (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) *
            V ^ (p.val / ((n : ℝ) * (p.val - 1))) := by
  intro D hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder V hV hA
  classical
  let pStar : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
  let alpha : ℝ := (pStar - 1) / (p.val - 1)
  let rootExp : ℝ := 1 / (p.val - 1)
  let massExp : ℝ := p.val / ((n : ℝ) * (p.val - 1))
  let C₀ : ℝ := Clevel ^ pStar
  let F₀ : ℝ := max (f₁ - f₂) 0
  let Cext : ℝ := (2 : ℝ) ^ (1 + 1 / (alpha - 1)) * Clevel
  let A : ℝ → Set (Space n) :=
    fun k => OrderedAffineTruncationGradient.excessSet p b₁ b₂ k
  let μ : ℝ → ℝ := fun k => (volume (A k)).toReal
  have hpval : 0 < p.val := p.pos
  have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hngap : 0 < (n : ℝ) - p.val := sub_pos.mpr hpn
  have hPstar : 0 < pStar := by
    dsimp [pStar]
    exact div_pos (mul_pos hnreal hpval) hngap
  have hPstar_gt : p.val < pStar := by
    dsimp [pStar]
    rw [lt_div_iff₀ hngap]
    nlinarith [mul_pos hpval hpval]
  have hAlpha : 1 < alpha := by
    dsimp [alpha]
    rw [lt_div_iff₀ hpden]
    linarith
  have hRootExp : 0 < rootExp := by
    dsimp [rootExp]
    positivity
  have hMassExp : 0 < massExp := by
    dsimp [massExp]
    exact div_pos hpval (mul_pos hnreal hpden)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀]; positivity
  have hCext : 0 < Cext := by
    dsimp [Cext]
    positivity
  have hpowC : (Clevel ^ pStar) ^ (1 / pStar) = Clevel := by
    calc
      (Clevel ^ pStar) ^ (1 / pStar) = Clevel ^ (pStar * (1 / pStar)) := by
        rw [← Real.rpow_mul (le_of_lt hClevel)]
      _ = Clevel ^ (1 : ℝ) := by congr 1; field_simp [ne_of_gt hPstar]
      _ = Clevel := Real.rpow_one _
  have hzeroMeasureControl : ∀ k : ℝ, volume (A k) < ⊤ := by
    intro k
    calc
      volume (A k) ≤ volume D := measure_mono (by
        intro x hx
        exact hx.1)
      _ < ⊤ := hDb.measure_lt_top
  have hμnonneg : ∀ k, 0 ≤ k → 0 ≤ μ k := by
    intro k _
    exact ENNReal.toReal_nonneg
  have hμmono : ∀ k l, 0 ≤ k → k ≤ l → μ l ≤ μ k := by
    intro k l _ hkl
    dsimp [μ]
    apply ENNReal.toReal_mono (ne_of_lt (hzeroMeasureControl k))
    apply measure_mono
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt hkl hx.2⟩
  have wlevel := hlevel hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder
  have hrec : ∀ k l, 0 ≤ k → k < l →
      μ l ≤ C₀ * F₀ ^ (pStar / (p.val - 1)) *
        (l - k) ^ (-pStar) * μ k ^ alpha := by
    intro k l hk hkl
    have hraw := wlevel l k hk hkl
    change μ l ≤
      (Clevel * F₀ ^ rootExp / (l - k)) ^ pStar * μ k ^ alpha at hraw
    calc
      μ l ≤ (Clevel * F₀ ^ rootExp / (l - k)) ^ pStar * μ k ^ alpha := hraw
      _ = C₀ * F₀ ^ (pStar / (p.val - 1)) *
          (l - k) ^ (-pStar) * μ k ^ alpha := by
        rw [c_te_e2a_supported_load_rpow_recurrence (p.val - 1) Clevel F₀
          (l - k) pStar hpden hClevel.le hF₀ (sub_pos.mpr hkl)]
  have hext := te_e2a_extinction hn hp hpn hC₀ hF₀ μ hμnonneg hμmono hrec
  have hext' : ∀ δ, 0 < δ →
      μ (Cext * F₀ ^ rootExp * μ 0 ^ massExp + δ) = 0 := by
    change ∀ δ, 0 < δ →
      μ (((2 : ℝ) ^ (1 + 1 / (alpha - 1)) * C₀ ^ (1 / pStar)) *
        F₀ ^ (1 / (p.val - 1)) *
        μ 0 ^ (p.val / ((n : ℝ) * (p.val - 1))) + δ) = 0 at hext
    rw [hpowC] at hext
    simpa [Cext, rootExp, massExp] using hext
  have hmass0 : μ 0 ≤ V := by
    dsimp [μ, A]
    exact hA
  have hVpow : μ 0 ^ massExp ≤ V ^ massExp :=
    Real.rpow_le_rpow (ENNReal.toReal_nonneg) hmass0 hMassExp.le
  have hmulnonneg : 0 ≤ Cext * F₀ ^ rootExp :=
    mul_nonneg hCext.le (Real.rpow_nonneg hF₀ _)
  have hthreshold : Cext * F₀ ^ rootExp * μ 0 ^ massExp ≤
      Cext * F₀ ^ rootExp * V ^ massExp :=
    mul_le_mul_of_nonneg_left hVpow hmulnonneg
  have htail : ∀ δ, 0 < δ →
      μ (Cext * F₀ ^ rootExp * V ^ massExp + δ) = 0 := by
    intro δ hδ
    have hz := hext' ((Cext * F₀ ^ rootExp * V ^ massExp -
        Cext * F₀ ^ rootExp * μ 0 ^ massExp) + δ)
      (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hthreshold) hδ)
    convert hz using 1
    ring_nf
  have hdiffMeas : AEStronglyMeasurable
      (fun x => b₁.toFun x - b₂.toFun x) (volume.restrict D) :=
    b₁.memLp.aestronglyMeasurable.sub b₂.memLp.aestronglyMeasurable
  have hbadNullMeas (t : ℝ) : NullMeasurableSet
      {x | b₁.toFun x - b₂.toFun x > t} (volume.restrict D) := by
    exact nullMeasurableSet_lt
      (aemeasurable_const : AEMeasurable (fun _ : Space n => t) (volume.restrict D))
      hdiffMeas.aemeasurable
  have htailAE (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ x ∂volume.restrict D,
      b₁.toFun x - b₂.toFun x ≤ Cext * F₀ ^ rootExp * V ^ massExp + δ := by
    rw [ae_iff]
    have hz := htail δ hδ
    change (volume (A (Cext * F₀ ^ rootExp * V ^ massExp + δ))).toReal = 0 at hz
    have hvolzero : volume (A (Cext * F₀ ^ rootExp * V ^ massExp + δ)) = 0 := by
      rw [ENNReal.toReal_eq_zero_iff] at hz
      rcases hz with h | h
      · exact h
      · exact False.elim ((ne_of_lt (hzeroMeasureControl _)) h)
    have hrestricted : (volume.restrict D)
        {x | b₁.toFun x - b₂.toFun x >
          Cext * F₀ ^ rootExp * V ^ massExp + δ} = 0 := by
      rw [Measure.restrict_apply₀ (hbadNullMeas _)]
      have hset :
          {x | b₁.toFun x - b₂.toFun x >
            Cext * F₀ ^ rootExp * V ^ massExp + δ} ∩ D =
          A (Cext * F₀ ^ rootExp * V ^ massExp + δ) := by
        ext x
        simp [A, OrderedAffineTruncationGradient.excessSet, and_comm]
      rw [hset]
      exact hvolzero
    simpa only [not_le] using hrestricted
  have htailAEall : ∀ᵐ x ∂volume.restrict D, ∀ m : ℕ,
      b₁.toFun x - b₂.toFun x ≤
        Cext * F₀ ^ rootExp * V ^ massExp + 1 / ((m : ℝ) + 1) :=
    ae_all_iff.mpr fun m => htailAE _ (by positivity)
  filter_upwards [htailAEall] with x hx
  by_contra hnot
  have hgap : 0 < b₁.toFun x - b₂.toFun x -
      (Cext * F₀ ^ rootExp * V ^ massExp) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgap
  have hx' := hx m
  have hle : b₁.toFun x - b₂.toFun x -
      (Cext * F₀ ^ rootExp * V ^ massExp) ≤ 1 / ((m : ℝ) + 1) := by
    linarith
  linarith

/-- One constant chosen from only `n` and `p` controls the positive affine-load
excess from its support volume; for equal traces it controls both signs using
the full volume of the domain. -/
theorem te_e2a_supported_load {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁)
        (_hg₂ : ContDiff ℝ ∞ g₂) (f₁ f₂ : ℝ)
        (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
        (_hb₁ : te_e2a_load_pred p D g₁ f₁ b₁)
        (_hb₂ : te_e2a_load_pred p D g₂ f₂ b₂)
        (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
        (V : ℝ) (_hV : 0 ≤ V)
        (_hA : (volume
          (OrderedAffineTruncationGradient.excessSet p b₁ b₂ 0)).toReal ≤ V),
        ∀ᵐ x ∂volume.restrict D,
          b₁.toFun x - b₂.toFun x ≤
            C * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) *
              V ^ (p.val / ((n : ℝ) * (p.val - 1)))) ∧
      (∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (g : Space n → ℝ) (_hg : ContDiff ℝ ∞ g) (f₁ f₂ : ℝ)
        (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
        (_hb₁ : te_e2a_load_pred p D g f₁ b₁)
        (_hb₂ : te_e2a_load_pred p D g f₂ b₂),
        (∀ᵐ x ∂volume.restrict D,
          b₁.toFun x - b₂.toFun x ≤
            C * |f₁ - f₂| ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1)))) ∧
        (∀ᵐ x ∂volume.restrict D,
          b₂.toFun x - b₁.toFun x ≤
            C * |f₁ - f₂| ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))))) := @PParabolic.Elliptic.Internal.Comparison.exists_affine_load_difference_le n hn p hp hpn


end PParabolic.Internal.TierE

end
