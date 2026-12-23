/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval

import PParabolic.Regularity.Degenerate.ReplacementFlux.ClosedRange
import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.WeightedShiftedPower
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
import PParabolic.Regularity.Power.Young

/-! The weighted shifted-power absorption estimate for arbitrary admissible paths and cutoffs. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- For p > 2 and 0 < β < 1 in dimension at least one, on a slab with bounded open base use the
nonnegative bounded p-Laplace energy data with measurable values and gradients, a dual
derivative and smooth cutoff. The weighted estimate retains the lower endpoint primitive after
absorbing the cutoff flux by Young's inequality. -/
theorem exists_weighted_power_bound_of_balance
    (p : Exponent) (hp2 : 2 < p.val) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε),
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∫ xt, L xt ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ xt, R xt ∂spaceTimeMeasure D δ τ) +
      C * γ * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) +
      C * δ ^ γ * P (initialTime hδτ) :=
by
  obtain ⟨CYoung, hCYoung, hYoung⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_flux_cutoff_young_constant p
  let Cabs : ℝ := max (2 / (β * (1 + β)))
    ((2 / β) * (CYoung * β ^ (1 - p.val)))
  have hCabs : 0 < Cabs := by
    have hden : 0 < β * (1 + β) := mul_pos hβ (by linarith)
    have hfirst : 0 < 2 / (β * (1 + β)) := div_pos (by norm_num) hden
    exact lt_of_lt_of_le hfirst (le_max_left _ _)
  refine ⟨Cabs, hCabs, ?_⟩
  intro γ hγ n hn D ho hb δ τ hδ hδτ U u d hu hd huU hderiv v G hv hG hvu hGu heq M hM hr η hη hcη hsη hη01 ε hε
  let μ : Measure (Space n × Time δ τ) := spaceTimeMeasure D δ τ
  let P : ClosedTime δ τ → ℝ := fun s =>
    ∫ x, (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
  let L : Space n × Time δ τ → ℝ := fun z =>
    z.2.val ^ γ * (v z + ε) ^ (β - 1) * ‖G z‖ ^ p.val * (η z.1) ^ p.val
  let X : Space n × Time δ τ → ℝ := fun z =>
    z.2.val ^ γ * (v z + ε) ^ β * (η z.1) ^ (p.val - 1) *
      inner ℝ (Equation.pFlux p (G z)) (smoothSpatialGradient η z.1)
  let Y : Space n × Time δ τ → ℝ := fun z =>
    z.2.val ^ (γ - 1) * (v z + ε) ^ (1 + β) * (η z.1) ^ p.val
  let R : Space n × Time δ τ → ℝ := fun z =>
    z.2.val ^ γ * (v z + ε) ^ (p.val - 1 + β) *
      ‖smoothSpatialGradient η z.1‖ ^ p.val
  change Integrable L μ ∧ Integrable X μ ∧ Integrable Y μ ∧ Integrable R μ ∧
    (∫ z, L z ∂μ) ≤ Cabs * (∫ z, R z ∂μ) +
      Cabs * γ * (∫ z, Y z ∂μ) + Cabs * δ ^ γ * P (initialTime hδτ)

  have hbalance := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial.weighted_shiftedPower_balance
    p hp2 β γ hβ hβ1 hγ hn ho hb δ τ hδ hδτ U u d hu hd huU hderiv v G hv hG
    hvu hGu heq M hM hr η hη hcη hsη hη01 ε hε
  rcases hbalance with ⟨hL, hX, hY, hR, _, hbalance⟩

  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hUrangeInput : ∀ᵐ t ∂timeMeasure δ τ,
      ∀ᵐ x ∂spatialMeasure D,
        0 ≤ U.interior t x ∧ U.interior t x ≤ M := by
    filter_upwards [hr, huU] with t hrt htu
    filter_upwards [hrt, htu] with x hx hxu
    rw [← hxu]
    exact hx
  have hUrange := PParabolic.Regularity.Internal.hPath_closed_range hδτ U hUrangeInput

  have hPnonneg (s : ClosedTime δ τ) : 0 ≤ P s := by
    dsimp [P]
    apply integral_nonneg_of_ae
    filter_upwards [hUrange s] with x hx
    exact mul_nonneg
      (Real.rpow_nonneg (by linarith [hx.1, hε]) _)
      (Real.rpow_nonneg (hη01 x).1 _)

  have hvnonnegSections : ∀ᵐ t ∂timeMeasure δ τ,
      ∀ᵐ x ∂spatialMeasure D, 0 ≤ v (x, t) := by
    filter_upwards [hr, hvu] with t hrt hvt
    filter_upwards [hrt, hvt] with x hx hxv
    rw [hxv]
    exact hx.1
  have hvnonneg : ∀ᵐ z ∂μ, 0 ≤ v z := by
    exact PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
      (spatialMeasure D) (timeMeasure δ τ) (fun _ => 0) v
      aestronglyMeasurable_const hv hvnonnegSections

  have htimePos (z : Space n × Time δ τ) : 0 < z.2.val :=
    lt_trans hδ z.2.property.1
  have htimeNonneg (z : Space n × Time δ τ) : 0 ≤ z.2.val ^ γ :=
    Real.rpow_nonneg (le_of_lt (htimePos z)) γ
  have hetaPowNonneg (x : Space n) : 0 ≤ (η x) ^ p.val :=
    Real.rpow_nonneg (hη01 x).1 p.val

  have hpoint : ∀ᵐ z ∂μ,
      |p.val * X z| ≤ (β / 2) * L z +
        CYoung * β ^ (1 - p.val) * R z := by
    filter_upwards [hvnonneg] with z hz
    have hwpos : 0 < v z + ε := by linarith
    have hflux := hYoung n (G z) (smoothSpatialGradient η z.1) β (v z + ε)
      (η z.1) hβ hwpos (hη01 z.1).1
    have hscaled := mul_le_mul_of_nonneg_left hflux (htimeNonneg z)
    calc
      |p.val * X z| =
          |z.2.val ^ γ *
            ((p.val * (η z.1) ^ (p.val - 1) * (v z + ε) ^ β) *
              inner ℝ (Equation.pFlux p (G z)) (smoothSpatialGradient η z.1))| := by
          apply congrArg abs
          dsimp [X]
          ring
      _ = z.2.val ^ γ *
          |(p.val * (η z.1) ^ (p.val - 1) * (v z + ε) ^ β) *
            inner ℝ (Equation.pFlux p (G z)) (smoothSpatialGradient η z.1)| := by
          rw [abs_mul, abs_of_nonneg (htimeNonneg z)]
      _ ≤ z.2.val ^ γ *
          ((β / 2) * (v z + ε) ^ (β - 1) * ‖G z‖ ^ p.val * (η z.1) ^ p.val +
            CYoung * β ^ (1 - p.val) * (v z + ε) ^ (p.val - 1 + β) *
              ‖smoothSpatialGradient η z.1‖ ^ p.val) := hscaled
      _ = (β / 2) * L z + CYoung * β ^ (1 - p.val) * R z := by
          dsimp [L, R]
          ring

  have hLnonneg : 0 ≤ ∫ z, L z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hvnonneg] with z hz
    dsimp [L]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (htimeNonneg z)
        (Real.rpow_nonneg (add_nonneg hz hε.le) _))
        (Real.rpow_nonneg (norm_nonneg (G z)) _))
      (hetaPowNonneg z.1)
  have hYnonneg : 0 ≤ ∫ z, Y z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hvnonneg] with z hz
    dsimp [Y]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (le_of_lt (htimePos z)) _)
        (Real.rpow_nonneg (add_nonneg hz hε.le) _))
      (hetaPowNonneg z.1)
  have hRnonneg : 0 ≤ ∫ z, R z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hvnonneg] with z hz
    dsimp [R]
    exact mul_nonneg
      (mul_nonneg (htimeNonneg z)
        (Real.rpow_nonneg (add_nonneg hz hε.le) _))
      (Real.rpow_nonneg (norm_nonneg (smoothSpatialGradient η z.1)) _)

  have hAbsX : Integrable (fun z => |p.val * X z|) μ :=
    (hX.const_mul p.val).abs
  have hLscale : Integrable (fun z => (β / 2) * L z) μ := by
    apply (hL.const_mul (β / 2)).congr
    filter_upwards [] with z
    dsimp [L]
  have hRscale : Integrable (fun z => CYoung * β ^ (1 - p.val) * R z) μ := by
    apply (hR.const_mul (CYoung * β ^ (1 - p.val))).congr
    filter_upwards [] with z
    dsimp [R]
  have hYoungRhs : Integrable
      (fun z => (β / 2) * L z + CYoung * β ^ (1 - p.val) * R z) μ :=
    hLscale.add hRscale
  have hYoungIntegral :
      (∫ z, |p.val * X z| ∂μ) ≤
        (β / 2) * (∫ z, L z ∂μ) +
          CYoung * β ^ (1 - p.val) * (∫ z, R z ∂μ) := by
    calc
      _ ≤ ∫ z, (β / 2) * L z + CYoung * β ^ (1 - p.val) * R z ∂μ :=
        integral_mono_ae hAbsX hYoungRhs hpoint
      _ = _ := by
        rw [integral_add hLscale hRscale, integral_const_mul, integral_const_mul]

  have hXintegrable : Integrable (fun z => p.val * X z) μ := hX.const_mul p.val
  have hXabsIntegral :
      |p.val * (∫ z, X z ∂μ)| ≤ ∫ z, |p.val * X z| ∂μ := by
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs

  have hterminal : 0 ≤ τ ^ γ / (1 + β) * P (terminalTime hδτ) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans hδ hδτ)) γ)
      (by linarith)) (hPnonneg _)
  have hXupper :
      -(p.val * (∫ z, X z ∂μ)) ≤
        (β / 2) * (∫ z, L z ∂μ) +
          CYoung * β ^ (1 - p.val) * (∫ z, R z ∂μ) := by
    calc
      _ ≤ |p.val * (∫ z, X z ∂μ)| := neg_le_abs _
      _ ≤ ∫ z, |p.val * X z| ∂μ := hXabsIntegral
      _ ≤ _ := hYoungIntegral

  have hhalf :
      (β / 2) * (∫ z, L z ∂μ) ≤
        δ ^ γ / (1 + β) * P (initialTime hδτ) +
          γ / (1 + β) * (∫ z, Y z ∂μ) +
            CYoung * β ^ (1 - p.val) * (∫ z, R z ∂μ) := by
    linarith [hbalance, hterminal, hXupper]

  have hdiv :
      (∫ z, L z ∂μ) ≤
        (2 / β) * (δ ^ γ / (1 + β) * P (initialTime hδτ) +
          γ / (1 + β) * (∫ z, Y z ∂μ) +
            CYoung * β ^ (1 - p.val) * (∫ z, R z ∂μ)) := by
    have hfactor : 0 ≤ 2 / β := le_of_lt (div_pos (by norm_num) hβ)
    have hmul := mul_le_mul_of_nonneg_left hhalf hfactor
    have hcoef : (2 / β) * (β / 2) = 1 := by
      field_simp [ne_of_gt hβ]
    calc
      _ = (2 / β) * ((β / 2) * (∫ z, L z ∂μ)) := by
        rw [← mul_assoc, hcoef, one_mul]
      _ ≤ _ := hmul

  have hExpansion :
      (∫ z, L z ∂μ) ≤
        (2 / (β * (1 + β))) * δ ^ γ * P (initialTime hδτ) +
          (2 / (β * (1 + β))) * γ * (∫ z, Y z ∂μ) +
            ((2 / β) * (CYoung * β ^ (1 - p.val))) * (∫ z, R z ∂μ) := by
    calc
      _ ≤ _ := hdiv
      _ = _ := by
        field_simp [ne_of_gt hβ, ne_of_gt (by linarith : 0 < 1 + β)]

  have hcoeff : 2 / (β * (1 + β)) ≤ Cabs := le_max_left _ _
  have herrcoeff : (2 / β) * (CYoung * β ^ (1 - p.val)) ≤ Cabs :=
    le_max_right _ _
  have hdeltaPow : 0 ≤ δ ^ γ := Real.rpow_nonneg hδ.le γ
  have hRcmp :
      ((2 / β) * (CYoung * β ^ (1 - p.val))) * (∫ z, R z ∂μ) ≤
        Cabs * (∫ z, R z ∂μ) :=
    mul_le_mul_of_nonneg_right herrcoeff hRnonneg
  have hcoeffγ :
      (2 / (β * (1 + β))) * γ ≤ Cabs * γ :=
    mul_le_mul_of_nonneg_right hcoeff hγ.le
  have hYcmp :
      (2 / (β * (1 + β))) * γ * (∫ z, Y z ∂μ) ≤
        Cabs * γ * (∫ z, Y z ∂μ) :=
    mul_le_mul_of_nonneg_right hcoeffγ hYnonneg
  have hcoeffδ :
      (2 / (β * (1 + β))) * δ ^ γ ≤ Cabs * δ ^ γ :=
    mul_le_mul_of_nonneg_right hcoeff hdeltaPow
  have hPcmp :
      (2 / (β * (1 + β))) * δ ^ γ * P (initialTime hδτ) ≤
        Cabs * δ ^ γ * P (initialTime hδτ) :=
    mul_le_mul_of_nonneg_right hcoeffδ (hPnonneg _)
  refine ⟨hL, hX, hY, hR, ?_⟩
  dsimp [P, L, X, Y, R] at hExpansion ⊢
  linarith [hExpansion, hRcmp, hYcmp, hPcmp]


end PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Spatial

end
