/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Integrated background-error estimates for the regularized solutions. -/
module

public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Equation.Operator.Flux.Singular
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener

/-- The pointwise representative of the source's Lp background error. -/
private theorem backgroundError_coe_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (a b z : Lp (PParabolic.HilbertVec n) p.q μ) :
    (fun x => (PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a - PParabolic.Equation.Internal.pFluxLp p (b + z) + PParabolic.Equation.Internal.pFluxLp p b) x) =ᵐ[μ]
      (fun x => PParabolic.Equation.pFlux p (a x + z x) - PParabolic.Equation.pFlux p (a x) -
        PParabolic.Equation.pFlux p (b x + z x) + PParabolic.Equation.pFlux p (b x)) := by
  let q₁ := PParabolic.Equation.Internal.pFluxLp p (a + z)
  let q₂ := PParabolic.Equation.Internal.pFluxLp p a
  let q₃ := PParabolic.Equation.Internal.pFluxLp p (b + z)
  let q₄ := PParabolic.Equation.Internal.pFluxLp p b
  let d₁ := q₁ - q₂
  let d₂ := q₃ - q₄
  let e := q₁ - q₂ - q₃ + q₄
  have hA : (fun x => PParabolic.Equation.Internal.pFluxLp p (a + z) x) =ᵐ[μ]
      (fun x => PParabolic.Equation.pFlux p (a x + z x)) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (a + z), Lp.coeFn_add a z] with x hf hs
    calc
      PParabolic.Equation.Internal.pFluxLp p (a + z) x = PParabolic.Equation.pFlux p ((a + z) x) := hf
      _ = PParabolic.Equation.pFlux p (a x + z x) := by
        rw [hs]
        rfl
  have hB : (fun x => PParabolic.Equation.Internal.pFluxLp p (b + z) x) =ᵐ[μ]
      (fun x => PParabolic.Equation.pFlux p (b x + z x)) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (b + z), Lp.coeFn_add b z] with x hf hs
    calc
      PParabolic.Equation.Internal.pFluxLp p (b + z) x = PParabolic.Equation.pFlux p ((b + z) x) := hf
      _ = PParabolic.Equation.pFlux p (b x + z x) := by
        rw [hs]
        rfl
  have h12 : d₁ =ᵐ[μ] fun x => PParabolic.Equation.pFlux p (a x + z x) - PParabolic.Equation.pFlux p (a x) := by
    dsimp only [d₁, q₁, q₂]
    exact (Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + z)) (PParabolic.Equation.Internal.pFluxLp p a)).trans
      (hA.sub (PParabolic.Equation.Internal.coeFn_pFluxLp p a))
  have h34 : d₂ =ᵐ[μ] fun x => PParabolic.Equation.pFlux p (b x + z x) - PParabolic.Equation.pFlux p (b x) := by
    dsimp only [d₂, q₃, q₄]
    exact (Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (b + z)) (PParabolic.Equation.Internal.pFluxLp p b)).trans
      (hB.sub (PParabolic.Equation.Internal.coeFn_pFluxLp p b))
  have he : e = d₁ - d₂ := by
    dsimp only [e, d₁, d₂]
    abel
  change (fun x => e x) =ᵐ[μ] _
  rw [he]
  have hdiff :
      (fun x => (PParabolic.Equation.pFlux p (a x + z x) - PParabolic.Equation.pFlux p (a x)) -
        (PParabolic.Equation.pFlux p (b x + z x) - PParabolic.Equation.pFlux p (b x))) =ᵐ[μ]
      (fun x => PParabolic.Equation.pFlux p (a x + z x) - PParabolic.Equation.pFlux p (a x) -
        PParabolic.Equation.pFlux p (b x + z x) + PParabolic.Equation.pFlux p (b x)) := by
    filter_upwards with x
    abel
  exact (Lp.coeFn_sub d₁ d₂).trans ((h12.sub h34).trans hdiff)

/-- The integrated estimate, with the actual flux representatives and constants selected before the
measure, dimension and data. -/
theorem _root_.PParabolic.Obstacle.Internal.background_error_C25 (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α]
      {μ : Measure α} {n : ℕ} (_hn : 1 ≤ n)
      (a b z : Lp (PParabolic.HilbertVec n) p.q μ),
      (p.val ≤ 2 →
        ‖PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a - PParabolic.Equation.Internal.pFluxLp p (b + z) + PParabolic.Equation.Internal.pFluxLp p b‖ ≤
          C * ‖a - b‖ ^ (p.val - 1)) ∧
      (2 < p.val →
        ‖PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a - PParabolic.Equation.Internal.pFluxLp p (b + z) + PParabolic.Equation.Internal.pFluxLp p b‖ ≤
          C * ‖a - b‖ * (‖a‖ + ‖b‖ + ‖z‖) ^ (p.val - 2)) := by
  let C : ℝ := max ((2 : ℝ) ^ (3 - p.val)) (2 * (p.val - 1))
  have hCsing : 0 < (2 : ℝ) ^ (3 - p.val) := Real.rpow_pos_of_pos (by norm_num) _
  have hCdeg : 0 < 2 * (p.val - 1) := mul_pos (by norm_num) (sub_pos.mpr p.one_lt)
  have hC : 0 < C := lt_of_lt_of_le hCsing (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro α _ μ n _hn a b z
  constructor
  · intro hp
    let E : Lp (PParabolic.HilbertVec n) p.dual.q μ :=
      PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a - PParabolic.Equation.Internal.pFluxLp p (b + z) + PParabolic.Equation.Internal.pFluxLp p b
    have hpoint : ∀ᵐ x ∂μ,
        ‖E x‖ ≤ (2 : ℝ) ^ (3 - p.val) * ‖(b - a) x‖ ^ (p.val - 1) := by
      filter_upwards [Wiener.backgroundError_coe_ae p a b z, Lp.coeFn_sub b a] with x hx hba
      rw [hx]
      have h := PParabolic.Equation.Internal.singular_background_difference p hp _hn (a x) (b x) (z x)
      have he : PParabolic.Equation.pFlux p (a x + z x) - PParabolic.Equation.pFlux p (a x) -
          PParabolic.Equation.pFlux p (b x + z x) + PParabolic.Equation.pFlux p (b x) =
          -(PParabolic.Equation.pFlux p (b x + z x) - PParabolic.Equation.pFlux p (b x) -
            PParabolic.Equation.pFlux p (a x + z x) + PParabolic.Equation.pFlux p (a x)) := by abel
      rw [he, norm_neg]
      rw [hba]
      exact h
    have hsmall := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (f := fun x => E x)
      (g := fun x => ‖(b - a) x‖ ^ (p.val - 1))
      (c := (2 : ℝ) ^ (3 - p.val))
      (Lp.aestronglyMeasurable E) (by
        filter_upwards [hpoint] with x hx
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx)
      p.dual.q
    have hexp : p.dual.q * ENNReal.ofReal (p.val - 1) = p.q := by
      rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q, ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))]
      congr 1
      dsimp [PParabolic.Exponent.conjugate]
      have hden : p.val - 1 ≠ 0 := ne_of_gt (sub_pos.mpr p.one_lt)
      field_simp
    have hpow := eLpNorm_norm_rpow (p := p.dual.q) (μ := μ)
      (fun x => (b - a) x) (Lp.aestronglyMeasurable (b - a)) (sub_pos.mpr p.one_lt)
    rw [hexp] at hpow
    have hsmall' :
        (eLpNorm (fun x => ‖(b - a) x‖ ^ (p.val - 1)) p.dual.q μ).toReal ≤
          ‖b - a‖ ^ (p.val - 1) := by
      rw [hpow, ← ENNReal.toReal_rpow, Lp.norm_def]
    have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
    have hsmalltop :
        ENNReal.ofReal ((eLpNorm E p.dual.q μ).toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (3 - p.val)) *
            eLpNorm (fun x => ‖(b - a) x‖ ^ (p.val - 1)) p.dual.q μ := by
      rw [ENNReal.ofReal_toReal hEtop]
      exact hsmall
    have hrighttop : eLpNorm (fun x => ‖(b - a) x‖ ^ (p.val - 1)) p.dual.q μ ≠ ⊤ := by
      rw [hpow]
      exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
        ((Lp.memLp (b - a)).eLpNorm_ne_top)
    have hreal := (ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrighttop) hsmalltop)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCsing.le] at hreal
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hreal
    rw [← Lp.norm_def E] at hreal
    change ‖E‖ ≤ C * ‖a - b‖ ^ (p.val - 1)
    calc
      ‖E‖ ≤ (2 : ℝ) ^ (3 - p.val) * ‖b - a‖ ^ (p.val - 1) :=
        hreal.trans (mul_le_mul_of_nonneg_left hsmall' hCsing.le)
      _ ≤ C * ‖a - b‖ ^ (p.val - 1) := by
        have hnorm : ‖b - a‖ = ‖a - b‖ := by rw [← norm_neg, neg_sub]
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro hp
    let E : Lp (PParabolic.HilbertVec n) p.dual.q μ :=
      PParabolic.Equation.Internal.pFluxLp p (a + z) - PParabolic.Equation.Internal.pFluxLp p a - PParabolic.Equation.Internal.pFluxLp p (b + z) + PParabolic.Equation.Internal.pFluxLp p b
    let S : α → ℝ := fun x => ‖a x‖ + ‖b x‖ + ‖z x‖
    let d : Lp (PParabolic.HilbertVec n) p.q μ := b - a
    let e : ℝ := p.val - 2
    have hepos : 0 < e := by dsimp [e]; linarith
    have hSnon : ∀ x, 0 ≤ S x := by intro x; dsimp [S]; positivity
    have hS : MemLp S p.q μ := by
      dsimp [S]
      exact ((Lp.memLp a).norm.add (Lp.memLp b).norm).add (Lp.memLp z).norm
    have hsval : 1 < p.val / e := by
      apply (lt_div_iff₀ hepos).2
      dsimp [e]
      nlinarith
    let s : PParabolic.Exponent := ⟨p.val / e, hsval⟩
    have hdiv : p.q / ENNReal.ofReal e = s.q := by
      dsimp [s, e, PParabolic.Exponent.q]
      rw [← ENNReal.ofReal_div_of_pos (sub_pos.mpr hp)]
    have hsExp : s.q * ENNReal.ofReal e = p.q := by
      dsimp [s, e, PParabolic.Exponent.q]
      rw [← ENNReal.ofReal_mul (div_nonneg p.pos.le (sub_nonneg.mpr hp.le))]
      congr 1
      field_simp [show p.val - 2 ≠ 0 by linarith]
    have htriple : ENNReal.HolderTriple p.q s.q p.dual.q := by
      refine ⟨?_⟩
      change (ENNReal.ofReal p.val)⁻¹ +
        (ENNReal.ofReal (p.val / e))⁻¹ = (ENNReal.ofReal p.conjugate)⁻¹
      rw [← ENNReal.ofReal_inv_of_pos p.pos,
        ← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one hsval),
        ← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one p.one_lt_conjugate)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [s, PParabolic.Exponent.conjugate, e]
      rw [inv_div, inv_div, ← one_div p.val]
      change 1 / p.val + (p.val - 2) / p.val = (p.val - 1) / p.val
      field_simp [ne_of_gt p.pos]
      ring
    have hSpow : MemLp (fun x => S x ^ e) s.q μ := by
      have hbase := hS.norm_rpow_div (q := ENNReal.ofReal e) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
      rw [hdiv, ENNReal.toReal_ofReal hepos.le] at hbase
      have hsm : AEStronglyMeasurable (fun x => S x ^ e) μ := by
        have hcont := Real.continuous_rpow_const (le_of_lt hepos)
        exact ((hcont.measurable.comp_aemeasurable hS.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      apply hbase.mono hsm
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSnon x) e),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (S x)) e),
        Real.norm_of_nonneg (hSnon x)]
    have hSbound : eLpNorm S p.q μ ≤ ENNReal.ofReal (‖a‖ + ‖b‖ + ‖z‖) := by
      have haN : eLpNorm (fun x => ‖a x‖) p.q μ = ENNReal.ofReal ‖a‖ := by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable a), Lp.norm_def a, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top a)]
      have hbN : eLpNorm (fun x => ‖b x‖) p.q μ = ENNReal.ofReal ‖b‖ := by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable b), Lp.norm_def b, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top b)]
      have hzN : eLpNorm (fun x => ‖z x‖) p.q μ = ENNReal.ofReal ‖z‖ := by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable z), Lp.norm_def z, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top z)]
      have hsum1 := eLpNorm_add_le (f := fun x => ‖a x‖) (g := fun x => ‖b x‖)
        (μ := μ) (show 1 ≤ p.q from Fact.out)
      have hsum2 := eLpNorm_add_le (f := fun x => ‖a x‖ + ‖b x‖) (g := fun x => ‖z x‖)
        (μ := μ) (show 1 ≤ p.q from Fact.out)
      change eLpNorm (fun x => (‖a x‖ + ‖b x‖) + ‖z x‖) p.q μ ≤ _
      calc
        _ ≤ eLpNorm (fun x => ‖a x‖ + ‖b x‖) p.q μ + eLpNorm (fun x => ‖z x‖) p.q μ := hsum2
        _ ≤ (eLpNorm (fun x => ‖a x‖) p.q μ + eLpNorm (fun x => ‖b x‖) p.q μ) +
            eLpNorm (fun x => ‖z x‖) p.q μ := add_le_add hsum1 le_rfl
        _ = ENNReal.ofReal (‖a‖ + ‖b‖ + ‖z‖) := by
          rw [haN, hbN, hzN, ← ENNReal.ofReal_add (norm_nonneg a) (norm_nonneg b),
            ← ENNReal.ofReal_add (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg z)]
    have hSfinite := hS.eLpNorm_ne_top
    have hSreal : (eLpNorm S p.q μ).toReal ≤ ‖a‖ + ‖b‖ + ‖z‖ := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSbound
      simpa only [ENNReal.toReal_ofReal (add_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg z))] using hh
    have hpowEq : eLpNorm (fun x => S x ^ e) s.q μ = eLpNorm S p.q μ ^ e := by
      have hbase := eLpNorm_norm_rpow (p := s.q) (μ := μ) S hS.aestronglyMeasurable hepos
      have hae : (fun x => S x ^ e) =ᵐ[μ] fun x => ‖S x‖ ^ e := by
        filter_upwards with x
        rw [Real.norm_of_nonneg (hSnon x)]
      calc
        eLpNorm (fun x => S x ^ e) s.q μ = eLpNorm (fun x => ‖S x‖ ^ e) s.q μ :=
          eLpNorm_congr_ae hae
        _ = eLpNorm S (s.q * ENNReal.ofReal e) μ ^ e := hbase
        _ = eLpNorm S p.q μ ^ e := by rw [hsExp]
    have hpoint : ∀ᵐ x ∂μ,
        ‖E x‖ ≤ (2 * (p.val - 1)) * (‖d x‖ * S x ^ e) := by
      filter_upwards [Wiener.backgroundError_coe_ae p a b z, Lp.coeFn_sub b a] with x hx hba
      rw [hx]
      have h := PParabolic.Existence.Internal.Resolutivity.pFlux_background_difference p (le_of_lt hp) (a x) (b x) (z x)
      have he : PParabolic.Equation.pFlux p (a x + z x) - PParabolic.Equation.pFlux p (a x) -
          PParabolic.Equation.pFlux p (b x + z x) + PParabolic.Equation.pFlux p (b x) =
          -(PParabolic.Equation.pFlux p (b x + z x) - PParabolic.Equation.pFlux p (b x) -
            PParabolic.Equation.pFlux p (a x + z x) + PParabolic.Equation.pFlux p (a x)) := by abel
      rw [he, norm_neg, hba]
      dsimp [S, d, e]
      simpa only [mul_assoc] using h
    have hEprod := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (f := fun x => E x)
      (g := fun x => ‖d x‖ * S x ^ e)
      (c := 2 * (p.val - 1))
      (Lp.aestronglyMeasurable E) (by
        filter_upwards [hpoint] with x hx
        have hnon : 0 ≤ ‖d x‖ * S x ^ e := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hSnon x) _)
        simpa only [Real.norm_eq_abs, abs_of_nonneg hnon] using hx)
      p.dual.q
    have hHolder := by
      haveI : ENNReal.HolderTriple p.q s.q p.dual.q := htriple
      exact eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm
        (p := p.q) (q := s.q) (r := p.dual.q) (fun u v : ℝ => u * v) 1
        (fun hf hg => hf.mul hg) (Lp.aestronglyMeasurable d).norm hSpow.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simp [eNorm_mul])
    have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
    have hdtop : eLpNorm d p.q μ ≠ ⊤ := (Lp.memLp d).eLpNorm_ne_top
    have hSpowtop : eLpNorm (fun x => S x ^ e) s.q μ ≠ ⊤ := hSpow.eLpNorm_ne_top
    have hprodtop : eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ ≠ ⊤ :=
      ENNReal.mul_ne_top hdtop hSpowtop
    have hRtop : ENNReal.ofReal (2 * (p.val - 1)) *
        (eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hprodtop
    have htot : eLpNorm E p.dual.q μ ≤ ENNReal.ofReal (2 * (p.val - 1)) *
        (eLpNorm d p.q μ * eLpNorm (fun x => S x ^ e) s.q μ) := by
      calc
        _ ≤ ENNReal.ofReal (2 * (p.val - 1)) * eLpNorm (fun x => ‖d x‖ * S x ^ e) p.dual.q μ := hEprod
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hHolder
            (show (0 : ENNReal) ≤ ENNReal.ofReal (2 * (p.val - 1)) from bot_le)
          simpa only [one_mul, eLpNorm_norm _ (Lp.aestronglyMeasurable d)] using hh
    have hreal := ENNReal.toReal_mono hRtop htot
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCdeg.le,
      ENNReal.toReal_mul, hpowEq, ← ENNReal.toReal_rpow] at hreal
    rw [← Lp.norm_def d] at hreal
    have hpowBound : (eLpNorm S p.q μ).toReal ^ e ≤
        (‖a‖ + ‖b‖ + ‖z‖) ^ e :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hSreal (le_of_lt hepos)
    have hprodBound : ‖d‖ * (eLpNorm S p.q μ).toReal ^ e ≤
        ‖d‖ * (‖a‖ + ‖b‖ + ‖z‖) ^ e :=
      mul_le_mul_of_nonneg_left hpowBound (norm_nonneg d)
    have hEbound : (eLpNorm E p.dual.q μ).toReal ≤
        2 * (p.val - 1) * (‖d‖ * (‖a‖ + ‖b‖ + ‖z‖) ^ e) := by
      exact hreal.trans (mul_le_mul_of_nonneg_left hprodBound hCdeg.le)
    rw [← Lp.norm_def E] at hEbound
    change ‖E‖ ≤ C * ‖a - b‖ * (‖a‖ + ‖b‖ + ‖z‖) ^ (p.val - 2)
    calc
      ‖E‖ ≤ 2 * (p.val - 1) * ‖b - a‖ * (‖a‖ + ‖b‖ + ‖z‖) ^ (p.val - 2) := by
        simpa only [d, e, mul_assoc] using hEbound
      _ ≤ C * ‖a - b‖ * (‖a‖ + ‖b‖ + ‖z‖) ^ e := by
        have hnorm : ‖b - a‖ = ‖a - b‖ := by rw [← norm_neg, neg_sub]
        rw [hnorm]
        have hpowNonneg := Real.rpow_nonneg
          (add_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg z)) e
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hpowNonneg

end Wiener
