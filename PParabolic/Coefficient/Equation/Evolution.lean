/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Topology.Algebra.Module.Equiv.Submodule

public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.Coefficient.Equation.MixedSlab
public import PParabolic.Coefficient.Equation.Reaction
import PParabolic.Coefficient.Equation.EnergyPaths
import PParabolic.Comparison.DifferenceEnergy.JointRepresentation
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual
public import PParabolic.Coefficient.Penalty.Definitions
import PParabolic.Analysis.Monotone.Nemytskii.AEAdapter
import PParabolic.Analysis.Monotone.Surjectivity
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Equation.Operator.VectorMinty
import PParabolic.Existence.Rothe.EulerOperator
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyPath
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakCompactness
import Mathlib.Tactic
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy

/-!
Constructs mixed energy evolutions for shifted coefficient fields with bounded monotone reaction.
The positive-part energy identity yields weak cylinder order, and
`exists_smooth_data_weak_evolution` constructs weak solutions with smooth data.
-/

namespace PParabolic.Coefficient.Internal

section BoundedReactionEvolution

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology ContDiff

open FunctionSpaces
open FunctionSpaces.Internal
open FunctionSpaces.Evolution
open FunctionSpaces.Internal.Evolution
open Existence.Internal.Resolutivity.Dirichlet (dd12GradientProjection)
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply)
open Existence.Internal.Existence.Rothe (evolution_rpow_sum_estimate)

private abbrev Point (n : ℕ) := Space n × ℝ
private abbrev VectorField (n : ℕ) := Point n → HilbertVec n

private theorem conjugate_power (p : Exponent) (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (p.val - 1)) ^ p.conjugate = x ^ p.val := by
  rw [← Real.rpow_mul hx]
  congr 1
  unfold Exponent.conjugate
  field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]

/-- Young absorption of the two cross terms (forthcoming revision of arXiv:2610.26466,
`eq:resol-coefficient-correction`). -/
private theorem mixed_powers (p : Exponent) (ε x y : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (p.val - 1) * y + x * y ^ (p.val - 1) ≤ 2 * ε * x ^ p.val +
      (((p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val) +
        ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate)) * y ^ p.val := by
  have h₁ := Analysis.Internal.young_epsilon_reciprocal_power
    p.conjugate p.val ε (x ^ (p.val - 1)) y p.real_holder_conjugate.symm hε (by positivity) hy
  have h₂ := Analysis.Internal.young_epsilon_reciprocal_power
    p.val p.conjugate ε x (y ^ (p.val - 1)) p.real_holder_conjugate hε hx (by positivity)
  rw [conjugate_power p x hx] at h₁
  rw [conjugate_power p y hy] at h₂
  linarith only [h₁, h₂]

section

variable {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
  [hA : IsPStructure p ν Λ A] {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
  (a : Space n × ℝ → HilbertVec n)
include hA hμ
/-- Strict monotonicity on one full-measure set (forthcoming revision of arXiv:2610.26466,
`eq:resol-coefficient-correction`). -/
public theorem shiftedField_strict_mono :
    ∀ᵐ z ∂μ, ∀ ξ η, ξ ≠ η →
      0 < inner ℝ (shiftedField A a z ξ - shiftedField A a z η) (ξ - η) := by
  filter_upwards [ae_mono hμ hA.strictMono] with z hz
  intro ξ η h
  have hw := hz (a z + ξ) (a z + η) (by simpa using h)
  simpa only [shiftedField, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hw
/-- Almost-everywhere continuity of the shifted gradient fibers (forthcoming revision of
arXiv:2610.26466, `eq:resol-coefficient-correction`). -/
private theorem shifted_field_continuous : ∀ᵐ z ∂μ, Continuous (shiftedField A a z) := by
  filter_upwards [ae_mono hμ hA.continuous] with z hz
  exact (hz.comp (continuous_const.add continuous_id)).sub continuous_const
/-- Almost-everywhere strong measurability of each gradient section (forthcoming revision of
arXiv:2610.26466, `eq:resol-coefficient-correction`). -/
private theorem aestronglyMeasurable_shifted_field (ha : AEStronglyMeasurable a μ) (ξ : HilbertVec n) :
    AEStronglyMeasurable (fun z => shiftedField A a z ξ) μ :=
  (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ (ha.add aestronglyMeasurable_const)).sub
    (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ ha)
/-- Conjugate integrability of the shifted flux (forthcoming revision of arXiv:2610.26466,
`eq:resol-coefficient-correction`). -/
public theorem memLp_shiftedField {G : Space n × ℝ → HilbertVec n}
    (ha : MemLp a p.q μ) (hG : MemLp G p.q μ) :
    MemLp (fun z => shiftedField A a z (G z)) p.dual.q μ :=
  (memLp_flux p (ν := ν) (Λ := Λ) A hμ (ha.add hG)).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμ ha)

end
/-- Structural shifted growth constant for `eq:coefficient-growth` (forthcoming revision of
arXiv:2610.26466). -/
private noncomputable def shiftedGrowthConstant (p : Exponent) (Λ : ℝ) : ℝ :=
  Λ * ((2 : ℝ) ^ (p.val - 1) + 1)

/-- Positivity of the structural growth constant for `eq:coefficient-growth` (forthcoming revision
of arXiv:2610.26466). -/
private theorem shifted_growth_constant_pos (p : Exponent) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < shiftedGrowthConstant p Λ := by
  unfold shiftedGrowthConstant
  positivity

section
variable {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
  [hA : IsPStructure p ν Λ A] {μ : Measure (Point n)} (hμ : μ ≤ volume)
include hA hμ

/-- Shifted growth with a background-gradient defect (forthcoming revision of arXiv:2610.26466,
`eq:resol-coefficient-correction`). -/
private theorem shifted_field_growth_uniform :
    ∀ᵐ z ∂μ, ∀ b ξ, ‖A z (b + ξ) - A z b‖ ≤
      shiftedGrowthConstant p Λ * (‖b‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) := by
  let r := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let k := (2 : ℝ) ^ r
  filter_upwards [ae_mono hμ hA.growth] with z hz
  intro b ξ
  have hpow : ‖b + ξ‖ ^ r ≤ k * (‖b‖ ^ r + ‖ξ‖ ^ r) :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr.le).trans
      (evolution_rpow_sum_estimate r ‖b‖ ‖ξ‖ hr (norm_nonneg _) (norm_nonneg _))
  calc
    ‖A z (b + ξ) - A z b‖ ≤ ‖A z (b + ξ)‖ + ‖A z b‖ := norm_sub_le _ _
    _ ≤ Λ * ‖b + ξ‖ ^ r + Λ * ‖b‖ ^ r := add_le_add (hz _) (hz _)
    _ ≤ Λ * (k + 1) * (‖b‖ ^ r + ‖ξ‖ ^ r) := by
      calc
        _ ≤ Λ * (k * (‖b‖ ^ r + ‖ξ‖ ^ r)) + Λ * (‖b‖ ^ r + ‖ξ‖ ^ r) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow hA.Λ_pos.le)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA.Λ_pos.le)
        _ = _ := by ring
variable (a : VectorField n)

/-- Local shifted growth with the same structural constant (forthcoming revision of
arXiv:2610.26466, `eq:coefficient-growth`). -/
private theorem shifted_field_growth :
    ∀ᵐ z ∂μ, ∀ ξ, ‖shiftedField A a z ξ‖ ≤
      shiftedGrowthConstant p Λ * (‖a z‖ ^ (p.val - 1) + ‖ξ‖ ^ (p.val - 1)) :=
  (shifted_field_growth_uniform p (ν := ν) (Λ := Λ) A hμ).mono
    (fun z hz ξ => hz (a z) ξ)

/-- The shifted flux norm is controlled by the background and gradient norms raised to the growth
power (forthcoming revision of arXiv:2610.26466, `eq:resol-coefficient-correction`). -/
private theorem eLpNorm_shifted_field_le :
    ∀ {G : VectorField n},
      MemLp a p.q μ → MemLp G p.q μ →
      eLpNorm (fun z => shiftedField A a z (G z)) p.dual.q μ ≤
        ENNReal.ofReal (shiftedGrowthConstant p Λ) *
          (eLpNorm a p.q μ ^ (p.val - 1) + eLpNorm G p.q μ ^ (p.val - 1)) := by
  let C := shiftedGrowthConstant p Λ
  have hC := shifted_growth_constant_pos p hA.Λ_pos
  have hbound := shifted_field_growth p (ν := ν) (Λ := Λ) A hμ a
  let r := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hqr : p.dual.q * ENNReal.ofReal r = p.q := by
    rw [p.dual_q, ← ENNReal.ofReal_mul p.real_holder_conjugate.symm.pos.le]
    congr 1
    dsimp [r, Exponent.conjugate]
    exact div_mul_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
  intro G ha hG
  let Da : Point n → ℝ := fun z => ‖a z‖ ^ r
  let DG : Point n → ℝ := fun z => ‖G z‖ ^ r
  have hFlux := memLp_shiftedField p (ν := ν) (Λ := Λ) A hμ a ha hG
  calc
    _ ≤ eLpNorm (C • (Da + DG)) p.dual.q μ :=
      eLpNorm_mono_ae_real hFlux.aestronglyMeasurable (hbound.mono fun z hz => hz (G z))
    _ = ENNReal.ofReal C * eLpNorm (Da + DG) p.dual.q μ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC.le]
    _ ≤ ENNReal.ofReal C * (eLpNorm Da p.dual.q μ + eLpNorm DG p.dual.q μ) :=
      mul_le_mul_of_nonneg_left (eLpNorm_add_le p.dual.q_one_lt.le) bot_le
    _ = _ := by
      rw [show eLpNorm Da p.dual.q μ = _ from (eLpNorm_norm_rpow a ha.aestronglyMeasurable hr).trans (by rw [hqr]),
        show eLpNorm DG p.dual.q μ = _ from (eLpNorm_norm_rpow G hG.aestronglyMeasurable hr).trans (by rw [hqr])]
end

/-- The shifted gradient coercivity coefficient in `eq:resol-coefficient-correction` (forthcoming
revision of arXiv:2610.26466). -/
public noncomputable abbrev shiftedCoercivityConstant (p : Exponent) (ν : ℝ) : ℝ :=
  (ν / 2) / (2 : ℝ) ^ p.val

/-- The background defect coefficient in `eq:resol-coefficient-correction` (forthcoming revision of
arXiv:2610.26466). -/
public noncomputable abbrev shiftedDefectConstant (p : Exponent) (ν Λ : ℝ) : ℝ :=
  let ε := ν / (4 * Λ)
  let M := ((p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val) +
    ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate)
  ν / 2 + Λ * (M + 1)

/-- The explicit shifted coercivity coefficients work on a common full-measure set for all
backgrounds and gradients in `eq:resol-coefficient-correction` (forthcoming revision of
arXiv:2610.26466). -/
public theorem shiftedField_coercivity_constants (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    0 < shiftedCoercivityConstant p ν ∧ 0 < shiftedDefectConstant p ν Λ ∧
      ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
        {μ : Measure (Space n × ℝ)}, μ ≤ volume →
        ∀ᵐ z ∂μ, ∀ b ξ,
          shiftedCoercivityConstant p ν * ‖ξ‖ ^ p.val -
            shiftedDefectConstant p ν Λ * ‖b‖ ^ p.val ≤ inner ℝ (A z (b + ξ) - A z b) ξ := by
  let ε := ν / (4 * Λ)
  have hε : 0 < ε := div_pos hν (mul_pos (by norm_num) hΛ)
  let M := ((p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val) +
    ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate)
  have hM : 0 ≤ M := by
    dsimp [M]
    have hp' : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    positivity [p.pos]
  let K := (2 : ℝ) ^ p.val
  have hK : 0 < K := by positivity
  let c := (ν / 2) / K
  have hc : 0 < c := by positivity [hν]
  have hcK : c * K = ν / 2 := div_mul_cancel₀ _ hK.ne'
  have hΛε : Λ * (2 * ε) = ν / 2 := by
    dsimp [ε]
    field_simp [hΛ.ne']
    ring
  refine ⟨hc, ?_, ?_⟩
  · change 0 < ν / 2 + Λ * (M + 1)
    positivity [hν, hΛ]
  intro n A hA μ hμ
  filter_upwards [ae_mono hμ hA.coercive, ae_mono hμ hA.growth] with z hco hg
  intro b ξ
  let v := b + ξ
  have hξ : v - b = ξ := add_sub_cancel_left b ξ
  have hnorm : ‖ξ‖ ≤ ‖v‖ + ‖b‖ := by rw [← hξ]; exact norm_sub_le _ _
  have hξp : ‖ξ‖ ^ p.val ≤ K * (‖v‖ ^ p.val + ‖b‖ ^ p.val) :=
    (Real.rpow_le_rpow (norm_nonneg _) hnorm p.pos.le).trans
      (evolution_rpow_sum_estimate p.val ‖v‖ ‖b‖ p.pos (norm_nonneg _) (norm_nonneg _))
  have herror₁ : inner ℝ (A z v) b ≤ Λ * ‖v‖ ^ (p.val - 1) * ‖b‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg v) (norm_nonneg _))
  have herror₂ : inner ℝ (A z b) ξ ≤ (Λ * ‖b‖ ^ (p.val - 1)) * (‖v‖ + ‖b‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul (hg b) hnorm (norm_nonneg _) (by positivity [hΛ]))
  have hrpow : ‖b‖ ^ (p.val - 1) * ‖b‖ = ‖b‖ ^ p.val := by
    rw [← Real.rpow_add_one' (norm_nonneg b) (by linarith only [p.one_lt]), sub_add_cancel]
  have herrors : inner ℝ (A z v) b + inner ℝ (A z b) ξ ≤
      (ν / 2) * ‖v‖ ^ p.val + Λ * (M + 1) * ‖b‖ ^ p.val := by
    have hbnd := mul_le_mul_of_nonneg_left
      (mixed_powers p ε ‖v‖ ‖b‖ hε (norm_nonneg _) (norm_nonneg _)) hΛ.le
    change Λ * (‖v‖ ^ (p.val - 1) * ‖b‖ + ‖v‖ * ‖b‖ ^ (p.val - 1)) ≤
      Λ * (2 * ε * ‖v‖ ^ p.val + M * ‖b‖ ^ p.val) at hbnd
    conv at hbnd =>
      rhs
      rw [mul_add, ← mul_assoc, hΛε]
    calc
      _ ≤ Λ * ‖v‖ ^ (p.val - 1) * ‖b‖ + (Λ * ‖b‖ ^ (p.val - 1)) * (‖v‖ + ‖b‖) :=
        add_le_add herror₁ herror₂
      _ = Λ * (‖v‖ ^ (p.val - 1) * ‖b‖ + ‖v‖ * ‖b‖ ^ (p.val - 1)) + Λ * ‖b‖ ^ p.val := by
        rw [mul_add, mul_assoc Λ (‖b‖ ^ (p.val - 1)) ‖b‖, hrpow]
        ring
      _ ≤ _ := by linarith only [hbnd]
  have hmain : inner ℝ (A z (b + ξ) - A z b) ξ =
      inner ℝ (A z v) v - (inner ℝ (A z v) b + inner ℝ (A z b) ξ) := by
    change inner ℝ (A z v - A z b) ξ = _
    rw [inner_sub_left, ← hξ, inner_sub_right, hξ]
    ring
  have hdiff := mul_le_mul_of_nonneg_left hξp hc.le
  rw [← mul_assoc, hcK, mul_add] at hdiff
  change c * ‖ξ‖ ^ p.val - (ν / 2 + Λ * (M + 1)) * ‖b‖ ^ p.val ≤ _
  rw [hmain]
  linarith only [hdiff, herrors, hco v]

section
variable {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
  [hA : IsPStructure p ν Λ A] {μ : Measure (Point n)} (hμ : μ ≤ volume)
  (a : VectorField n)
include hA hμ

/-- Coercivity with the integrable background-gradient defect (forthcoming revision of
arXiv:2610.26466, `eq:resol-coefficient-correction`). -/
private theorem shifted_field_coercive :
    ∀ᵐ z ∂μ, ∀ ξ,
      shiftedCoercivityConstant p ν * ‖ξ‖ ^ p.val -
        shiftedDefectConstant p ν Λ * ‖a z‖ ^ p.val ≤
        inner ℝ (shiftedField A a z ξ) ξ :=
  ((shiftedField_coercivity_constants p hA.ν_pos hA.Λ_pos).2.2 A hμ).mono
    (fun z hz ξ => hz (a z) ξ)

end
private theorem cell_flux_superposition {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    ∃ B : Lp (HilbertVec n) p.q μ → Lp (HilbertVec n) p.dual.q μ,
      Continuous B ∧
        ∀ v, (B v : Space n × ℝ → HilbertVec n) =ᵐ[μ] fun z => A z (v z) := by
  let hmem (v : Lp (HilbertVec n) p.q μ) : MemLp (fun z => A z (v z)) p.dual.q μ :=
    memLp_flux p (ν := ν) (Λ := Λ) A hμ (Lp.memLp v)
  let B (v : Lp (HilbertVec n) p.q μ) := (hmem v).toLp _
  have hB (v : Lp (HilbertVec n) p.q μ) :
      (B v : Space n × ℝ → HilbertVec n) =ᵐ[μ] fun z => A z (v z) := (hmem v).coeFn_toLp
  refine ⟨B, continuous_iff_seqContinuous.mpr ?_, hB⟩
  intro u v huv
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp huv
  have hpow : (p.q / p.dual.q).toReal = p.val - 1 := by
    rw [ENNReal.toReal_div, p.q_toReal, p.dual.q_toReal, p.dual_val]
    change p.val / (p.val / (p.val - 1)) = p.val - 1
    field_simp [p.pos.ne', (sub_pos.mpr p.one_lt).ne']
  have hbound : ∀ᵐ z ∂μ, ∀ ξ, ‖A z ξ‖ ≤ |(0 : ℝ)| + Λ * ‖ξ‖ ^ (p.q / p.dual.q).toReal := by
    filter_upwards [ae_mono hμ hA.growth] with z hz ξ
    simpa only [abs_zero, zero_add, hpow] using hz ξ
  have hlim := Analysis.Internal.seqContinuous_nemytskii_of_aeStronglyMeasurable
    (fun ξ => (hA.measurable ξ).aestronglyMeasurable (μ := μ)) (ae_mono hμ hA.continuous)
    (Fact.out : 1 ≤ p.q) p.q_lt_top.ne (Fact.out : 1 ≤ p.dual.q) p.dual.q_lt_top.ne
    (memLp_const (μ := μ) (p := p.dual.q) (0 : ℝ)) hA.Λ_pos.le hbound
    (fun i => Lp.aestronglyMeasurable (u i)) (Lp.memLp v) he
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  exact hlim.congr fun i => eLpNorm_congr_ae ((hB (u i)).sub (hB v)).symm

private theorem exists_continuous_shifted_nemytskii {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure (Point n)} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    (a : VectorField n) (ha : MemLp a p.q μ) :
    ∃ B : Lp (HilbertVec n) p.q μ → Lp (HilbertVec n) p.dual.q μ,
      Continuous B ∧ ∀ v, B v =ᵐ[μ] fun z => shiftedField A a z (v z) := by
  obtain ⟨N, hN, hrep⟩ := cell_flux_superposition p (ν := ν) (Λ := Λ) A hμ
  let a₀ := ha.toLp a
  let B (v : Lp (HilbertVec n) p.q μ) := N (a₀ + v) - N a₀
  refine ⟨B, (hN.comp (continuous_const.add continuous_id)).sub continuous_const, fun v => ?_⟩
  filter_upwards [Lp.coeFn_sub (N (a₀ + v)) (N a₀), hrep (a₀ + v), hrep a₀,
    Lp.coeFn_add a₀ v, ha.coeFn_toLp] with z hB hz hs hadd ha'
  change B v z = _
  rw [show B v z = (N (a₀ + v) - N a₀) z by rfl, hB]
  simp only [Pi.sub_apply, hz, hs, hadd, Pi.add_apply, a₀, ha', shiftedField]

private theorem graph_power_coercivity (p a c C A M : ℝ)
    (hp : 1 < p) (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ A * y + z → R ≤ x →
        M * x ≤ a * z ^ 2 + c * y ^ p - C * (1 + z) := by
  let m := max M 0
  have hm : 0 ≤ m := le_max_right _ _
  have hMm : M ≤ m := le_max_left _ _
  let B := (C + m) ^ 2 / a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have haB : a * B = (C + m) ^ 2 := by dsimp [B]; field_simp
  have hquad (z : ℝ) (hz : 0 ≤ z) :
      -B ≤ a * z ^ 2 - (C + m) * z := by
    by_contra hh
    have hs := sq_nonneg (a * z - (C + m))
    have hpos : 0 ≤ a * (C + m) * z := by positivity
    have hneg : a * (a * z ^ 2 - (C + m) * z + B) < 0 :=
      mul_neg_of_pos_of_neg ha (by linarith)
    nlinarith only [hs, haB, hpos, hneg]
  let D := (m * A + B + C + 1) / c
  have hpow : ∀ᶠ y : ℝ in Filter.atTop, D ≤ y ^ (p - 1) :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop (sub_pos.mpr hp)) D
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.1 hpow
  let Q := max Q0 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have hQ0' : Q0 ≤ Q := le_max_left _ _
  let S := (m * A * Q + 2 * C + m + 1) / a + 1
  have hS : 1 ≤ S := by
    have hh : 0 ≤ (m * A * Q + 2 * C + m + 1) / a :=
      div_nonneg (by positivity) ha.le
    dsimp [S]
    linarith
  have hSbound : m * A * Q + 2 * C + m + 1 ≤ a * S := by
    dsimp [S]
    have hx : a * ((m * A * Q + 2 * C + m + 1) / a) =
        m * A * Q + 2 * C + m + 1 := by field_simp
    nlinarith only [hx, ha]
  refine ⟨A * Q + S, by positivity, ?_⟩
  intro x y z hx hy hz hgraph hlarge
  have hMx : M * x ≤ m * x := mul_le_mul_of_nonneg_right hMm hx
  have hmx : m * x ≤ m * (A * y + z) :=
    mul_le_mul_of_nonneg_left hgraph hm
  have hcy : 0 ≤ c * y ^ p := mul_nonneg hc.le (Real.rpow_nonneg hy p)
  by_cases hyQ : Q ≤ y
  · have hy1 : 1 ≤ y := hQ.trans hyQ
    have hQ0y : Q0 ≤ y := hQ0'.trans hyQ
    have hpy := hQ0 y hQ0y
    have hpowmul : m * A + B + C + 1 ≤ c * y ^ (p - 1) := by
      have h := mul_le_mul_of_nonneg_left hpy hc.le
      dsimp [D] at h
      have he : c * ((m * A + B + C + 1) / c) = m * A + B + C + 1 := by
        field_simp
      linarith only [h, he]
    have hpyeq : y ^ p = y ^ (p - 1) * y := by
      rw [← Real.rpow_add_one (by linarith : y ≠ 0)]
      congr 1
      ring
    have hpyprod := mul_le_mul_of_nonneg_right hpowmul hy
    rw [mul_assoc, ← hpyeq] at hpyprod
    have hquadratic := hquad z hz
    have hbig : 0 ≤ (B + C + 1) * (y - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith only [hMx, hmx, hpyprod, hquadratic, hbig]
  · have hyQ' : y ≤ Q := le_of_not_ge hyQ
    have hzS : S ≤ z := by nlinarith only [hlarge, hgraph, hyQ', hA]
    have hz1 : 1 ≤ z := hS.trans hzS
    have haSz : m * A * Q + 2 * C + m + 1 ≤ a * z :=
      hSbound.trans (mul_le_mul_of_nonneg_left hzS ha.le)
    have hzprod := mul_le_mul_of_nonneg_right haSz hz
    have hmy : m * A * y ≤ m * A * Q :=
      mul_le_mul_of_nonneg_left hyQ' (mul_nonneg hm hA.le)
    have hbig : 0 ≤ (m * A * Q) * (z - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hbigC : 0 ≤ C * (z - 1) := mul_nonneg hC (by linarith)
    nlinarith only [hMx, hmx, hzprod, hmy, hcy, hbig, hbigC, hz1]

private theorem finite_step_recursion {V : Type*} [Zero V]
    (N : ℕ) (hN : 1 ≤ N) (P : Fin N → V → V → Prop)
    (hstep : ∀ k : Fin N, ∀ v : V, ∃ w : V, P k v w) :
    ∃ u : Fin (N+1) → V, u 0 = 0 ∧
      ∀ k : Fin N, P k (u k.castSucc) (u k.succ) := by
  classical
  let chooseStep : Fin N → V → V := fun k v => Classical.choose (hstep k v)
  have chooseSpec : ∀ k v, P k v (chooseStep k v) :=
    fun k v => Classical.choose_spec (hstep k v)
  let f : ℕ → V := Nat.rec 0
    (fun m v => chooseStep ⟨min m (N-1), by omega⟩ v)
  refine ⟨fun j => f j.val, rfl, ?_⟩
  intro k
  have he : (⟨min k.val (N-1), by omega⟩ : Fin N) = k := by
    apply Fin.ext
    exact Nat.min_eq_left (by omega)
  change P k (f k.val) (f (k.val+1))
  change P k (f k.val)
    (chooseStep ⟨min k.val (N-1), by omega⟩ (f k.val))
  rw [he]
  exact chooseSpec k (f k.val)

open FunctionSpaces.Internal.Evolution (uniformTime uniformTime_castSucc_lt_succ)

set_option maxHeartbeats 1500000 in
private theorem stationary_with_pivot {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (L : V →L[ℝ] StrongDual ℝ V) (B : V → StrongDual ℝ V)
    (hL : ∀ v, 0 ≤ L v v)
    (hmono : ∀ v w, 0 ≤ (B v - B w) (v-w))
    (hcont : Continuous B)
    (hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : V, R ≤ ‖v‖ →
      M ≤ ((L v + B v) v) / ‖v‖) :
    ∀ f : StrongDual ℝ V, ∃ v : V, L v + B v = f := by
  apply PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution href (fun v => L v + B v)
  · intro v w
    have h1 := hL (v-w)
    have h2 := hmono v w
    have hLdiff : L v - L w = L (v-w) := (L.map_sub v w).symm
    have heq : (L v + B v - (L w + B w)) (v-w) =
        L (v-w) (v-w) + (B v - B w) (v-w) := by
      rw [show L v + B v - (L w + B w) =
          (L v - L w) + (B v - B w) by abel,
        hLdiff, add_apply]
    rw [heq]
    linarith only [h1, h2]
  · exact L.continuous.add hcont
  · intro R hR
    obtain ⟨C, hC⟩ := hbounded R hR
    refine ⟨‖L‖ * R + C, ?_⟩
    intro v hv
    calc
      ‖L v + B v‖ ≤ ‖L v‖ + ‖B v‖ := norm_add_le _ _
      _ ≤ ‖L‖ * R + C := add_le_add
        ((L.le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg L))) (hC v hv)
  · exact hcoercive
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The implicit cell inverse accepts an arbitrary previous pivot (forthcoming revision of
arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_implicit_cell [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (j : V →L[ℝ] H)
    (τ : ℝ) (hτ : 0 < τ) (B : V → StrongDual ℝ V)
    (hmono : ∀ v w, 0 ≤ (B v - B w) (v - w)) (hcont : Continuous B)
    (hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : V, R ≤ ‖v‖ →
      M ≤ ((τ⁻¹ • hToDual j (j v) + B v) v) / ‖v‖)
    (g : H) (F : StrongDual ℝ V) :
    ∃ v, τ⁻¹ • hToDual j (j v - g) + B v = F := by
  let T : H →L[ℝ] StrongDual ℝ V := τ⁻¹ • hToDual j
  let L : V →L[ℝ] StrongDual ℝ V := T.comp j
  have hL (v : V) : 0 ≤ L v v := by
    change 0 ≤ τ⁻¹ * hToDual j (j v) v
    rw [hToDual_apply, real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨v, hv⟩ := stationary_with_pivot href L B hL hmono hcont hbounded hcoercive (F + T g)
  refine ⟨v, ?_⟩
  change T (j v - g) + B v = F
  rw [map_sub]
  change T (j v) + B v = F + T g at hv
  calc
    T (j v) - T g + B v = T (j v) + B v - T g := by abel
    _ = F := by rw [hv, add_sub_cancel_right]

/-- Backward Euler pairing carries the terminal norm and the knot jump (forthcoming revision of
arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem inner_sub_left_self (a b : H) :
    inner ℝ (a - b) a = (‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring
omit [InnerProductSpace ℝ H] in
/-- Finite prefix energy bounds with scalar work controlled by the pivot
norm. The known load budgets can vary by cell and the initial knot is
an arbitrary pivot (forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem cell_energy_bounds {N : ℕ} (u : Fin (N + 1) → H)
    (V D Q : Fin N → ℝ)
    (hV : ∀ i, 0 ≤ V i) (hD : ∀ i, 0 ≤ D i) (hQ : ∀ i, 0 ≤ Q i)
    (hstep : ∀ i, ‖u i.succ‖ ^ 2 / 2 + ‖u i.succ - u i.castSucc‖ ^ 2 / 2 + V i ≤
      ‖u i.castSucc‖ ^ 2 / 2 + (D i + Q i * ‖u i.succ‖)) :
    let M := ‖u 0‖ ^ 2 / 2 + (∑ i, D i) + (∑ i, Q i) ^ 2
    (∀ i, ‖u i‖ ^ 2 ≤ 4 * M) ∧
      (∑ i : Fin N, ‖u i.succ - u i.castSucc‖ ^ 2) / 2 + (∑ i, V i) ≤ 2 * M := by
  let e (i : Fin (N + 1)) := ‖u i‖ ^ 2 / 2
  let jmp (i : Fin N) := ‖u i.succ - u i.castSucc‖ ^ 2 / 2
  let w (i : Fin N) := D i + Q i * ‖u i.succ‖
  let q := ∑ i, Q i
  let d := ∑ i, D i
  let M := e 0 + d + q ^ 2
  change (∀ i, ‖u i‖ ^ 2 ≤ 4 * M) ∧
    (∑ i : Fin N, ‖u i.succ - u i.castSucc‖ ^ 2) / 2 + (∑ i, V i) ≤ 2 * M
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1)))
    (fun i => ‖u i‖) Finset.univ_nonempty
  have hw (i : Fin N) : 0 ≤ w i := add_nonneg (hD i) (mul_nonneg (hQ i) (norm_nonneg _))
  have hp := Existence.Internal.Replacement.finite_energy_prefix e jmp V w hstep
  have hW : (∑ i, w i) ≤ d + q * ‖u k‖ := by
    simp only [w, d, q, Finset.sum_add_distrib, Finset.sum_mul]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hk i.succ (Finset.mem_univ _)) (hQ i))
  have hMax : ‖u k‖ ^ 2 ≤ 4 * M := by
    have hb := hp k
    have hJ₀ : 0 ≤ ∑ i ∈ Existence.Internal.Replacement.precedingCells k, jmp i :=
      Finset.sum_nonneg fun _ _ => by exact div_nonneg (sq_nonneg _) (by norm_num)
    have hV₀ : 0 ≤ ∑ i ∈ Existence.Internal.Replacement.precedingCells k, V i :=
      Finset.sum_nonneg fun i _ => hV i
    have hm : (∑ i ∈ Existence.Internal.Replacement.precedingCells k, w i) ≤ ∑ i, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
    have hy := sq_nonneg (‖u k‖ / 2 - q)
    dsimp only [e] at hb
    dsimp only [M, e]
    nlinarith only [hb, hJ₀, hV₀, hm, hW, hy]
  refine ⟨fun i => (pow_le_pow_left₀ (norm_nonneg _) (hk i (Finset.mem_univ _)) 2).trans hMax, ?_⟩
  have hb := hp (Fin.last N)
  rw [Existence.Internal.Replacement.precedingCells_last] at hb
  simp only [jmp, div_eq_mul_inv, ← Finset.sum_mul] at hb
  have he : 0 ≤ e (Fin.last N) := div_nonneg (sq_nonneg _) (by norm_num)
  have hy := sq_nonneg (‖u k‖ / 2 - q)
  dsimp only [M] at hMax ⊢
  nlinarith only [hb, he, hW, hy, hMax]

/-- Recursion keeps the initial pivot separate from its implicit graph states (forthcoming revision
of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_cell_family {X Y : Type*} [AddCommGroup Y] (j : X → Y) (g₀ : Y) (N : ℕ) (hN : 1 ≤ N)
    (R : Fin N → Y → X → Prop) (hstep : ∀ k g, ∃ v, R k g v) :
    ∃ (state : Fin N → X) (knots : Fin (N + 1) → Y), knots 0 = g₀ ∧
      ∀ k, knots k.succ = j (state k) ∧ R k (knots k.castSucc) (state k) := by
  let P (k : Fin N) (g h : Y) := ∃ v, h + g₀ = j v ∧ R k (g + g₀) v
  have hP (k : Fin N) (g : Y) : ∃ h, P k g h := by
    obtain ⟨v, hv⟩ := hstep k (g + g₀)
    exact ⟨j v - g₀, v, sub_add_cancel _ _, hv⟩
  obtain ⟨g, hg₀, hg⟩ := finite_step_recursion N hN P hP
  choose state hstate hrel using hg
  exact ⟨state, fun k => g k + g₀, by simp only [hg₀, zero_add], fun k => ⟨hstate k, hrel k⟩⟩

private theorem integral_norm_rpow_eq_lp_pow {n : ℕ} (p : Exponent)
    {μ : Measure (Point n)} (f : Lp (HilbertVec n) p.q μ) :
    (∫ z, ‖f z‖ ^ p.val ∂μ) = ‖f‖ ^ p.val := by
  have he := lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne
    (Lp.aestronglyMeasurable f)
  rw [← toReal_eLpNorm, ← Lp.norm_def, p.q_toReal] at he
  rw [he, Real.rpow_inv_rpow (integral_nonneg (fun _ => by positivity)) p.pos.ne']

set_option maxHeartbeats 1500000 in
/-- The physical shifted flux supplies the monotone cell inverse. The gradient map places a fixed
cell state on the entire space–time cell, and the dual load can include both scalar and vector
forcing. The term `R` is the cell average of a monotone reaction and may include damping
(forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`,
`eq:resol-coefficient-approximation`). -/
private theorem exists_shifted_flux_implicit_cell {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure (Point n)} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    (a : VectorField n) (ha : MemLp a p.q μ)
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (j : V →L[ℝ] H) (τ : ℝ) (hτ : 0 < τ)
    (G : V →L[ℝ] Lp (HilbertVec n) p.q μ)
    (L : ℝ) (hL : 0 < L) (hgraph : ∀ v, ‖v‖ ≤ L * ‖G v‖ + ‖j v‖)
    (R : V → StrongDual ℝ V) (hR : Continuous R)
    (hRmono : ∀ v w, 0 ≤ (R v - R w) (v - w))
    (hRb : ∀ r : ℝ, 0 ≤ r → ∃ M : ℝ, ∀ v, ‖v‖ ≤ r → ‖R v‖ ≤ M)
    (M : ℝ) (hM : 0 ≤ M) (hRlower : ∀ v, -(M * ‖j v‖) ≤ R v v)
    (g : H) (F : StrongDual ℝ V) :
    ∃ v, ∀ w, τ⁻¹ * hToDual j (j v - g) w +
      (∫ z, inner ℝ (shiftedField A a z (G v z)) (G w z) ∂μ) + R v w = F w := by
  obtain ⟨N, hN, hNa⟩ := exists_continuous_shifted_nemytskii p (ν := ν) (Λ := Λ) A hμ a ha
  let K := shiftedGrowthConstant p Λ
  have hK := shifted_growth_constant_pos p (show 0 < Λ from IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A))
  have hKb {G : VectorField n} := eLpNorm_shifted_field_le p (ν := ν) (Λ := Λ) A hμ a (G := G)
  let c := shiftedCoercivityConstant p ν
  let C := shiftedDefectConstant p ν Λ
  obtain ⟨hc, hC, _⟩ := shiftedField_coercivity_constants p
    (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hco := shifted_field_coercive p (ν := ν) (Λ := Λ) A hμ a
  let Q : Lp (HilbertVec n) p.dual.q μ →L[ℝ] StrongDual ℝ V :=
    ((ContinuousLinearMap.compL ℝ V (Lp (HilbertVec n) p.q μ) ℝ).flip G).comp
      (Analysis.Internal.fluxLpPairing p)
  let B : V → StrongDual ℝ V := fun v => Q (N (G v)) + R v
  have hpair (v w : V) :
      Q (N (G v)) w = ∫ z, inner ℝ (shiftedField A a z (G v z)) (G w z) ∂μ := by
    change Analysis.Internal.fluxLpPairing p (N (G v)) (G w) = _
    rw [Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hNa (G v)] with z hz
    rw [hz]
  have hI (v w : V) :
      Integrable (fun z => inner ℝ (shiftedField A a z (G v z)) (G w z)) μ :=
    Analysis.Internal.integrable_dual_inner p
      (memLp_shiftedField p (ν := ν) (Λ := Λ) A hμ a ha (Lp.memLp (G v))) (Lp.memLp (G w))
  have hmono (v w : V) : 0 ≤ (B v - B w) (v - w) := by
    have hgap : 0 ≤ Q (N (G v)) (v - w) - Q (N (G w)) (v - w) := by
      rw [hpair, hpair, ← integral_sub (hI v (v - w)) (hI w (v - w))]
      apply integral_nonneg_of_ae
      have hGsub : (G (v - w) : Point n → HilbertVec n) =ᵐ[μ]
          (fun z => G v z - G w z) := by
        rw [map_sub]
        exact Lp.coeFn_sub _ _
      filter_upwards [shiftedField_strict_mono p (ν := ν) (Λ := Λ) A hμ a, hGsub]
        with z hz hdiff
      simp only [hdiff, ← inner_sub_left]
      by_cases h : G v z = G w z
      · simp [h]
      · exact (hz _ _ h).le
    have hRgap := hRmono v w
    change 0 ≤ R v (v - w) - R w (v - w) at hRgap
    change 0 ≤ Q (N (G v)) (v - w) + R v (v - w) -
      (Q (N (G w)) (v - w) + R w (v - w))
    linarith only [hgap, hRgap]
  have hcont : Continuous B := (Q.continuous.comp (hN.comp G.continuous)).add hR
  have hnBound (v : V) :
      ‖N (G v)‖ ≤ K * ((eLpNorm a p.q μ).toReal ^ (p.val - 1) + ‖G v‖ ^ (p.val - 1)) := by
    have h := hKb ha (Lp.memLp (G v))
    rw [← eLpNorm_congr_ae (hNa (G v))] at h
    have haTop := (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
      ha.eLpNorm_ne_top).ne
    have hgTop := (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
      (Lp.eLpNorm_ne_top (G v))).ne
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨haTop, hgTop⟩)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_add haTop hgTop, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hK.le, ← Lp.norm_def (G v)] at ht
    exact ht
  have hbounded (r : ℝ) (hr : 0 ≤ r) : ∃ T : ℝ, ∀ v, ‖v‖ ≤ r → ‖B v‖ ≤ T := by
    obtain ⟨Jmax, hJmax⟩ := hRb r hr
    refine ⟨‖Q‖ * (K * ((eLpNorm a p.q μ).toReal ^ (p.val - 1) +
      (‖G‖ * r) ^ (p.val - 1))) + Jmax, fun v hv => ?_⟩
    have hGv := (G.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    have hNbound := (hnBound v).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.rpow_le_rpow (norm_nonneg _) hGv (sub_nonneg.mpr p.one_lt.le)) _) hK.le)
    exact (norm_add_le _ _).trans (add_le_add
      ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hNbound (norm_nonneg _))) (hJmax v hv))
  let D := C * (∫ z, ‖a z‖ ^ p.val ∂μ) + M
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hC.le (integral_nonneg (fun _ => by positivity))) hM
  have hdiag (v : V) : c * ‖G v‖ ^ p.val - D * (1 + ‖j v‖) ≤ B v v := by
    have haI : Integrable (fun z => ‖a z‖ ^ p.val) μ := by
      simpa only [p.q_toReal] using
        (integrable_norm_rpow_iff ha.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mpr ha
    have hGI : Integrable (fun z => ‖G v z‖ ^ p.val) μ := by
      simpa only [p.q_toReal] using
        (integrable_norm_rpow_iff (Lp.aestronglyMeasurable (G v)) p.q_ne_zero p.q_lt_top.ne).mpr
          (Lp.memLp (G v))
    have hlo := integral_mono_ae ((hGI.const_mul c).sub (haI.const_mul C)) (hI v v)
      (hco.mono fun z hz => hz (G v z))
    change (∫ z, c * ‖G v z‖ ^ p.val - C * ‖a z‖ ^ p.val ∂μ) ≤ _ at hlo
    rw [integral_sub (hGI.const_mul c) (haI.const_mul C), integral_const_mul, integral_const_mul,
      integral_norm_rpow_eq_lp_pow] at hlo
    have hD₁ : C * (∫ z, ‖a z‖ ^ p.val ∂μ) ≤ D := by dsimp [D]; linarith only [hM]
    have hD₂ : M ≤ D := by
      dsimp [D]
      exact le_add_of_nonneg_left (mul_nonneg hC.le (integral_nonneg fun _ => by positivity))
    have hDb := mul_le_mul_of_nonneg_right hD₂ (norm_nonneg (j v))
    change _ ≤ Q (N (G v)) v + R v v
    rw [hpair]
    rw [mul_add, mul_one]
    linarith only [hD₁, hDb, hlo, hRlower v]
  have hBco (q : ℝ) : ∃ S : ℝ, 0 < S ∧ ∀ v : V, S ≤ ‖v‖ →
      q ≤ ((τ⁻¹ • hToDual j (j v) + B v) v) / ‖v‖ := by
    obtain ⟨S, hS, hpower⟩ := graph_power_coercivity p.val τ⁻¹ c D L q
      p.one_lt (inv_pos.mpr hτ) hc hD hL
    refine ⟨S, hS, fun v hv => (le_div_iff₀ (hS.trans_le hv)).mpr ?_⟩
    change _ ≤ τ⁻¹ * hToDual j (j v) v + B v v
    rw [hToDual_apply, real_inner_self_eq_norm_sq]
    have hbase := hpower ‖v‖ ‖G v‖ ‖j v‖ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hgraph v) hv
    linarith only [hbase, hdiag v]
  obtain ⟨v, hv⟩ := exists_implicit_cell href j τ hτ B hmono hcont hbounded hBco g F
  refine ⟨v, fun w => ?_⟩
  have he := congrArg (fun q : StrongDual ℝ V => q w) hv
  change τ⁻¹ * hToDual j (j v - g) w + (Q (N (G v)) w + R v w) = F w at he
  rw [hpair] at he
  simpa only [add_assoc] using he

/-- The extension of a spatial class to a time-constant class on the physical cell, with its exact
norm factor (forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_constant_cell_profile {α β X : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (m : Measure β) [IsFiniteMeasure m]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    ∃ C : Lp X q μ →L[ℝ] Lp X q (μ.prod m),
      (∀ f, (C f : α × β → X) =ᵐ[μ.prod m] fun z => f z.1) ∧
      ∀ f, ‖C f‖ = (m univ).toReal ^ q.toReal⁻¹ * ‖f‖ := by
  let S : Lp X q μ → Lp X q (μ.prod m) := fun f => ((Lp.memLp f).comp_fst m).toLp _
  have hs (f : Lp X q μ) : (S f : α × β → X) =ᵐ[μ.prod m] fun z => f z.1 :=
    ((Lp.memLp f).comp_fst m).coeFn_toLp
  have hn (f : Lp X q μ) : ‖S f‖ = (m univ).toReal ^ q.toReal⁻¹ * ‖f‖ := by
    have hm : AEStronglyMeasurable (f : α → X) (Measure.map Prod.fst (μ.prod m)) := by
      rw [Measure.map_fst_prod]
      exact (Lp.aestronglyMeasurable f).smul_measure _
    rw [Lp.norm_def (S f), eLpNorm_congr_ae (hs f)]
    change (eLpNorm ((⇑f) ∘ Prod.fst) q (μ.prod m)).toReal = _
    rw [← eLpNorm_map_measure hm measurable_fst.aemeasurable, Measure.map_fst_prod,
      eLpNorm_smul_measure_of_ne_top hq _ _ (Lp.aestronglyMeasurable f), smul_eq_mul, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ← Lp.norm_def f, ENNReal.toReal_div, ENNReal.toReal_one, one_div]
  let L : Lp X q μ →ₗ[ℝ] Lp X q (μ.prod m) :=
    { toFun := S
      map_add' := fun f g => by
        apply Lp.ext
        have hprod := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := m)).ae (Lp.coeFn_add f g)
        filter_upwards [hs (f + g), hs f, hs g, hprod, Lp.coeFn_add (S f) (S g)] with z h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₄, h₅, Pi.add_apply, h₂, h₃]
      map_smul' := fun a f => by
        apply Lp.ext
        have hprod := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := m)).ae (Lp.coeFn_smul a f)
        filter_upwards [hs (a • f), hs f, hprod, Lp.coeFn_smul a (S f)] with z h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, h₁, h₃, h₄, Pi.smul_apply, h₂] }
  exact ⟨L.mkContinuous _ (fun f => (hn f).le), hs, hn⟩

/-- A bounded scalar reaction acts continuously on the cell's Hilbert
class, with a bound independent of the trial state
(forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_cell_reaction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → ℝ → ℝ)
    (hrm : ∀ s, AEStronglyMeasurable (fun z => r z s) μ)
    (hrc : ∀ᵐ z ∂μ, Continuous (r z)) {M : ℝ}
    (hrb : ∀ᵐ z ∂μ, ∀ s, |r z s| ≤ M) :
    ∃ N : Lp ℝ 2 μ → Lp ℝ 2 μ, Continuous N ∧
      (∀ f, (N f : Ω → ℝ) =ᵐ[μ] fun z => r z (f z)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖N f‖ ≤ C := by
  let h (f : Lp ℝ 2 μ) : MemLp (fun z => r z (f z)) 2 μ :=
    Analysis.Internal.memLp_superposition hrm hrc hrb (Lp.aestronglyMeasurable f) _
  let N (f : Lp ℝ 2 μ) := (h f).toLp _
  have hN (f : Lp ℝ 2 μ) : (N f : Ω → ℝ) =ᵐ[μ] fun z => r z (f z) := (h f).coeFn_toLp
  refine ⟨N, continuous_iff_seqContinuous.mpr ?_, hN, ?_⟩
  · intro f g hg
    have he := Analysis.Internal.tendsto_eLpNorm_superposition hrm hrc hrb
      (fun j => Lp.aestronglyMeasurable (f j)) (Lp.aestronglyMeasurable g)
      (tendstoInMeasure_of_tendsto_Lp hg) (show (1 : ℝ) ≤ 2 by norm_num)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    simp only [ENNReal.ofReal_ofNat] at he
    apply he.congr
    intro k
    exact eLpNorm_congr_ae ((hN (f k)).sub (hN g)).symm
  · let m : Lp ℝ 2 μ := (memLp_const M).toLp (fun _ => M)
    refine ⟨‖m‖, norm_nonneg _, fun f => ?_⟩
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hN f, (memLp_const (μ := μ) (p := 2) M).coeFn_toLp, hrb] with z h₁ h₂ hz
    exact h₁ ▸ h₂ ▸ (hz _).trans (le_abs_self _)

/-- The L² realization of the scalar source and the bounded monotone
reaction on a cell (forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_cell_scalar_duals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → ℝ → ℝ)
    (hrm : ∀ s, AEStronglyMeasurable (fun z => r z s) μ)
    (hrc : ∀ᵐ z ∂μ, Continuous (r z)) (hrmono : ∀ᵐ z ∂μ, Monotone (r z))
    (M : ℝ) (hrb : ∀ᵐ z ∂μ, ∀ s, |r z s| ≤ M) (f : Lp ℝ 2 μ)
    (U : V →L[ℝ] Lp ℝ 2 μ) (j : V →L[ℝ] H) (L : ℝ) (hL : 0 ≤ L)
    (hU : ∀ v, ‖U v‖ = L * ‖j v‖) :
    ∃ (R : V → StrongDual ℝ V) (q : StrongDual ℝ V),
      Continuous R ∧ (∀ v w, 0 ≤ (R v - R w) (v - w)) ∧
        (∀ r : ℝ, 0 ≤ r → ∃ K : ℝ, ∀ v, ‖v‖ ≤ r → ‖R v‖ ≤ K) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ v, -(C * ‖j v‖) ≤ R v v) ∧
        (∀ v w, R v w = ∫ z, r z (U v z) * U w z ∂μ) ∧
        ∀ w, q w = ∫ z, f z * U w z ∂μ := by
  obtain ⟨N, hN, hNae, B, hB, hNb⟩ := exists_cell_reaction μ r hrm hrc hrb
  let Q : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ V :=
    ((ContinuousLinearMap.compL ℝ V (Lp ℝ 2 μ) ℝ).flip U).comp (innerSL ℝ)
  let R : V → StrongDual ℝ V := fun v => Q (N (U v))
  have hRq (v w : V) : R v w = inner ℝ (N (U v)) (U w) := rfl
  have hR : Continuous R := Q.continuous.comp (hN.comp U.continuous)
  have hRmono (v w : V) : 0 ≤ (R v - R w) (v - w) := by
    rw [sub_apply, hRq, hRq, ← inner_sub_left, map_sub, L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hrmono, hNae (U v), hNae (U w), Lp.coeFn_sub (N (U v)) (N (U w)),
      Lp.coeFn_sub (U v) (U w)] with z hz hv hw hsub₁ hsub₂
    simp only [Pi.zero_apply, hsub₁, hsub₂, Pi.sub_apply, hv, hw, Real.inner_apply]
    by_cases h : U v z ≤ U w z
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hz (le_of_not_ge h))) (sub_nonneg.mpr (le_of_not_ge h))
  refine ⟨R, Q f, hR, hRmono,
    (fun _ _ => ⟨‖Q‖ * B, fun v _ => (Q.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hNb _) (norm_nonneg _))⟩),
    ⟨B * L, mul_nonneg hB hL, fun v => ?_⟩, ?_, ?_⟩
  · have hb := (norm_inner_le_norm (𝕜 := ℝ) (N (U v)) (U v)).trans
      (mul_le_mul_of_nonneg_right (hNb _) (norm_nonneg _))
    rw [← hRq, hU, ← mul_assoc] at hb
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb)).1
  · intro v w
    rw [hRq, L2.inner_def]
    exact integral_congr_ae ((hNae (U v)).mono fun z hz => by
      simp only [Real.inner_apply, hz])
  · intro w
    change inner ℝ f (U w) = _
    simp only [L2.inner_def, Real.inner_apply]

/-- The mixed graph carries its established norm in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466). -/
noncomputable local instance slabGraphNormedAddCommGroup {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (MixedGraph p hD) :=
  FunctionSpaces.mixedGraph_normedAddCommGroup p hD

/-- Scalar multiplication on the coefficient mixed graph of `thm:coefficient-comparison`
(forthcoming revision of arXiv:2610.26466). -/
noncomputable local instance slabGraphNormedSpace {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (MixedGraph p hD) :=
  FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- The dual graph carries the operator norm in `thm:coefficient-comparison` (forthcoming revision
of arXiv:2610.26466). -/
noncomputable local instance slabGraphDualNormedAddCommGroup {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (MixedGraph p hD) ℝ inferInstance inferInstance
    inferInstance inferInstance (slabGraphNormedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

/-- The coefficient mixed dual is a real normed space in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466). -/
noncomputable local instance mixedGraphDualNormedSpace {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (MixedGraph p hD) ℝ inferInstance inferInstance
    inferInstance inferInstance (slabGraphNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The linear damping term of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) stays bounded on each graph ball. -/
private theorem norm_dual_apply_le_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] StrongDual ℝ X) (x : X) {R : ℝ} (hR : ‖x‖ ≤ R) :
    ‖T x‖ ≤ ‖T‖ * R :=
  (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hR T.opNorm_nonneg)

set_option maxHeartbeats 1500000 in
/-- The physical implicit step on a bounded open section with arbitrary
initial pivot, full vector and scalar loads, and a bounded monotone
reaction and nonnegative damping on the left. The time integrals are over the actual cell
(forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_shifted_mixed_cell_of_damping {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (a : VectorField n) (ha : MemLp a p.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (r : Point n → ℝ → ℝ)
    (hrm : ∀ s, AEStronglyMeasurable (fun z => r z s) ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (hrc : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), Continuous (r z))
    (hrmono : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), Monotone (r z))
    (M : ℝ) (hrb : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), ∀ s, |r z s| ≤ M)
    (f : Lp ℝ 2 ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (F : Lp (HilbertVec n) p.dual.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (α : ℝ) (hα : 0 ≤ α) (g : FunctionSpaces.ValueLp D) :
    ∃ v : MixedGraph p hD, ∀ w : MixedGraph p hD,
      inner ℝ (v.val.snd - g) w.val.snd +
        (∫ z in D ×ˢ Ioo b c, inner ℝ (shiftedField A a z (v.val.fst.val.snd z.1))
          (w.val.fst.val.snd z.1)) +
        (∫ z in D ×ˢ Ioo b c, r z (v.val.snd z.1) * w.val.snd z.1) +
        (α * (c-b)) * inner ℝ v.val.snd w.val.snd =
        (∫ z in D ×ˢ Ioo b c, inner ℝ (F z) (w.val.fst.val.snd z.1)) +
        (∫ z in D ×ˢ Ioo b c, f z * w.val.snd z.1) := by
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let μ : Measure (Point n) := (volume.restrict D).prod m
  have hμ : μ = volume.restrict (D ×ˢ Ioo b c) := Measure.prod_restrict D (Ioo b c)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod m))
  let : NeZero n := ⟨by omega⟩
  let : CompleteSpace (MixedGraph p hD) := FunctionSpaces.Internal.sourceMixedGraph_complete p hD
  let : TopologicalSpace.SeparableSpace (MixedGraph p hD) :=
    (Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space hn p hD hDb).2.1
  let j := FunctionSpaces.Internal.sourceMixedInclusion p hD
  let J := FunctionSpaces.Internal.sourceMixedAdjoint p hD
  obtain ⟨G₀, hG₀, hGn⟩ := exists_constant_cell_profile (X := HilbertVec n)
    (volume.restrict D) m p.q p.q_lt_top.ne
  obtain ⟨V₀, hV₀, hVn⟩ := exists_constant_cell_profile (X := ℝ)
    (volume.restrict D) m 2 (by simp)
  let G := G₀.comp (Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD)
  let U := V₀.comp j
  have hG (v : MixedGraph p hD) : (G v : Point n → HilbertVec n) =ᵐ[μ]
      fun z => v.val.fst.val.snd z.1 := hG₀ _
  have hU (v : MixedGraph p hD) : (U v : Point n → ℝ) =ᵐ[μ] fun z => v.val.snd z.1 :=
    hV₀ _
  have hnorm (v : MixedGraph p hD) :
      ‖G v‖ = (c - b) ^ p.val⁻¹ * ‖v.val.fst.val.snd‖ := by
    change ‖G₀ _‖ = _
    rw [hGn, p.q_toReal]
    change (m univ).toReal ^ p.val⁻¹ * ‖v.val.fst.val.snd‖ = _
    simp [m, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hbc).le]
  obtain ⟨L, hL, hPoinc⟩ := FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p hD hDb
  let l := L + 1
  have hl : 0 < l := by dsimp [l]; linarith
  let s := (c - b) ^ p.val⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos (sub_pos.mpr hbc) _
  have hgraph (v : MixedGraph p hD) : ‖v‖ ≤ (l / s) * ‖G v‖ + ‖j v‖ := by
    rw [FunctionSpaces.Internal.sourceMixedGraph_norm p hD, hnorm]
    change _ ≤ (l / s) * (s * ‖v.val.fst.val.snd‖) + ‖v.val.snd‖
    rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
    exact add_le_add ((hPoinc v.val.fst).trans
      (mul_le_mul_of_nonneg_right (by dsimp [l]; linarith) (norm_nonneg _))) le_rfl
  let L₀ := (m univ).toReal ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hL₀ : 0 ≤ L₀ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hU₀ (v : MixedGraph p hD) : ‖U v‖ = L₀ * ‖j v‖ := hVn (j v)
  obtain ⟨R, fdual, hR, hRmono, hRb, ⟨B₀, hB₀, hRlow⟩, hRq, hfdual⟩ :=
    exists_cell_scalar_duals (V := MixedGraph p hD) (H := FunctionSpaces.ValueLp D)
      μ r hrm hrc hrmono M hrb f U j L₀ hL₀ hU₀
  let ατ := α * (c-b)
  have hατ : 0 ≤ ατ := mul_nonneg hα (sub_nonneg.mpr hbc.le)
  let damp : MixedGraph p hD →L[ℝ] StrongDual ℝ (MixedGraph p hD) := ατ • (J.comp j)
  let S : MixedGraph p hD → StrongDual ℝ (MixedGraph p hD) := fun v => R v + damp v
  have hdamp (v w : MixedGraph p hD) : damp v w = ατ * inner ℝ (j v) (j w) := rfl
  have hSn (v : MixedGraph p hD) : 0 ≤ damp v v := by
    rw [hdamp, real_inner_self_eq_norm_sq]
    exact mul_nonneg hατ (sq_nonneg _)
  have hSmono (v w : MixedGraph p hD) : 0 ≤ (S v-S w) (v-w) := by
    have he : S v - S w = (R v - R w) + damp (v-w) := by
      simp only [S, map_sub]
      abel
    rw [he, add_apply]
    exact add_nonneg (hRmono v w) (hSn (v-w))
  have hSbounded (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ K : ℝ, ∀ v, ‖v‖ ≤ ρ → ‖S v‖ ≤ K := by
    obtain ⟨K,hK⟩ := hRb ρ hρ
    exact ⟨K + ‖damp‖*ρ, fun v hv =>
      (norm_add_le _ _).trans (add_le_add (hK v hv)
        (@norm_dual_apply_le_of_le (MixedGraph p hD) (FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
          (FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) damp v ρ hv))⟩
  let load : StrongDual ℝ (MixedGraph p hD) := (Analysis.Internal.fluxLpPairing p F).comp G + fdual
  have hRphys (v w : MixedGraph p hD) :
      R v w = ∫ z, r z (v.val.snd z.1) * w.val.snd z.1 ∂μ := by
    exact (hRq v w).trans (integral_congr_ae ((hU v).and (hU w) |>.mono fun _ ⟨hv, hw⟩ => by
      simp only [hv, hw]))
  have hLoad (w : MixedGraph p hD) : load w =
      (∫ z, inner ℝ (F z) (w.val.fst.val.snd z.1) ∂μ) + ∫ z, f z * w.val.snd z.1 ∂μ := by
    change Analysis.Internal.fluxLpPairing p F (G w) + fdual w = _
    have hFpair : Analysis.Internal.fluxLpPairing p F (G w) =
        ∫ z, inner ℝ (F z) (w.val.fst.val.snd z.1) ∂μ :=
      (Analysis.Internal.fluxLpPairing_apply (μ := μ) p F (G w)).trans
        (integral_congr_ae ((hG w).mono fun _ hz => by simp only [hz]))
    have hfPair : fdual w = ∫ z, f z * w.val.snd z.1 ∂μ :=
      (hfdual w).trans (integral_congr_ae ((hU w).mono fun _ hz => by simp only [hz]))
    exact congrArg₂ (· + ·) hFpair hfPair
  have hμle : μ ≤ volume := hμ.le.trans Measure.restrict_le_self
  have hJ (h : FunctionSpaces.ValueLp D) (v : MixedGraph p hD) :
      J h v = inner ℝ h (j v) := rfl
  obtain ⟨v, hv⟩ := exists_shifted_flux_implicit_cell (V := MixedGraph p hD)
    (H := FunctionSpaces.ValueLp D) p (ν := ν) (Λ := Λ) A (μ := μ) hμle a ha
    (FunctionSpaces.Internal.sourceMixedGraph_reflexive p hD) j 1 zero_lt_one
    G (l / s) (div_pos hl hs) hgraph S (hR.add damp.continuous) hSmono hSbounded
      B₀ hB₀ (fun v => (hRlow v).trans (le_add_of_nonneg_right (hSn v))) g load
  refine ⟨v, fun w => ?_⟩
  have hFlux : (∫ z, inner ℝ (shiftedField A a z (G v z)) (G w z) ∂μ) =
      ∫ z, inner ℝ (shiftedField A a z (v.val.fst.val.snd z.1)) (w.val.fst.val.snd z.1) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hG v, hG w] with z h₁ h₂
    rw [h₁, h₂]
  rw [← hμ]
  calc
    _ = J (j v - g) w +
        (∫ z, inner ℝ (shiftedField A a z (G v z)) (G w z) ∂μ) + S v w := by
      simp only [S, add_apply, hdamp, hRphys, hJ, hFlux, add_assoc]
      rfl
    _ = load w := by
      have hvw : (1 : ℝ)⁻¹ * hToDual j (j v - g) w +
          (∫ z, inner ℝ (shiftedField A a z (G v z)) (G w z) ∂μ) + S v w = load w := hv w
      simpa only [inv_one, one_mul, hToDual_apply, hJ] using hvw
    _ = _ := hLoad w
private structure SlabData {n : ℕ} (p : Exponent) (D : Set (Space n)) (b c : ℝ) where
  /-- The background for the flux increment in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  background : VectorField n
  /-- The background has the energy exponent in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  background_memLp : MemLp background p.q ((volume.restrict D).prod (volume.restrict (Ioo b c)))
  /-- The scalar reaction in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
  reaction : Point n → ℝ → ℝ
  /-- Each scalar section is measurable in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  reaction_measurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
    ((volume.restrict D).prod (volume.restrict (Ioo b c)))
  /-- The scalar fibers are continuous in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  reaction_continuous : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)),
    Continuous (reaction z)
  /-- A reaction on the left is monotone in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  reaction_monotone : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)),
    Monotone (reaction z)
  /-- The uniform scalar reaction budget in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  reactionBound : ℝ
  /-- The reaction budget applies on a single full set in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466). -/
  reaction_bound : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)),
    ∀ s, |reaction z s| ≤ reactionBound
  /-- The Hilbert-class scalar load in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  source : Point n → ℝ
  /-- The scalar load is square integrable in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
  source_memLp : MemLp source 2 ((volume.restrict D).prod (volume.restrict (Ioo b c)))
  /-- The divergence load in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
  vectorLoad : VectorField n
  /-- The divergence load has the dual exponent in `thm:coefficient-comparison` (forthcoming revision
of arXiv:2610.26466). -/
  vectorLoad_memLp : MemLp vectorLoad p.dual.q ((volume.restrict D).prod (volume.restrict (Ioo b c)))

/-- The scalar load and reaction of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) can be represented by their iterated Hilbert classes. -/
private theorem exists_slab_L2_sections {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (hDb : Bornology.IsBounded D) {u : Point n → ℝ}
    (hu : MemLp u 2 ((volume.restrict D).prod (volume.restrict (Ioo b c)))) :
    ∃ U : ℝ → ValueLp D, MemLp U 2 (volume.restrict (Ioo b c)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b c), (U t : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let two : Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two, Exponent.q]
  have hu' : MemLp u two.q ((volume.restrict D).prod (volume.restrict (Ioo b c))) := htwo ▸ hu
  have h := Analysis.Internal.exists_lp_sections two u hu'
  let P (q : ℝ≥0∞) (hq : 1 ≤ q) : Prop :=
    letI : Fact (1 ≤ q) := ⟨hq⟩
    ∃ U : ℝ → Lp ℝ q (volume.restrict D), MemLp U q (volume.restrict (Ioo b c)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b c), (U t : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)
  have hc : ∀ (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r), q = r → P q hq → P r hr := by
    intro q r hq hr he
    subst r
    exact id
  exact hc two.q 2 two.q_one_lt.le (by norm_num) htwo h

/-- Product almost-everywhere properties restrict to almost every time slice
in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem ae_slab_sections {n : ℕ} {D : Set (Space n)} {b c : ℝ} {P : Point n → Prop}
    (h : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), P z) :
    ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂volume.restrict D, P (x,t) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- The common section event for continuous fibers in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) is obtained by testing at a countable dense set and taking limits on
each slice. -/
private theorem ae_slab_measurable_sections {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    {X Y : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [NormedAddCommGroup Y] {B : Point n → X → Y}
    (hB : ∀ v, AEStronglyMeasurable (fun z => B z v)
      ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (hc : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), Continuous (B z)) :
    ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ v,
      AEStronglyMeasurable (fun x => B (x,t) v) (volume.restrict D) := by
  let d := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  have hm : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ k : ℕ,
      AEStronglyMeasurable (fun x => B (x,t) (d k)) (volume.restrict D) :=
    ae_all_iff.mpr fun k => (hB (d k)).prodMk_right
  filter_upwards [hm, ae_slab_sections hc] with t ht hct
  intro v
  obtain ⟨s,hs,hsv⟩ := mem_closure_iff_seq_limit.mp (hd v)
  choose l hl using hs
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun j x => B (x,t) (s j)) (fun j => ?_) ?_
  · simpa only [hl j] using ht (l j)
  · filter_upwards [hct] with x hx
    exact hx.continuousAt.tendsto.comp hsv

set_option maxHeartbeats 1500000 in
/-- The actual spatial flux and reaction in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) belong to their respective spatial integrability classes on one full time set for
all mixed graph states. -/
private theorem ae_slab_state_flux_memLp {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (background : VectorField n) (hBackground : MemLp background p.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (reaction : Point n → ℝ → ℝ)
    (hReactionMeasurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
      ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (hReactionContinuous : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo b c))), Continuous (reaction z))
    (reactionBound : ℝ)
    (hReactionBound : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo b c))), ∀ s, |reaction z s| ≤ reactionBound) :
    let m : Measure ℝ := volume.restrict (Ioo b c)
    let μ := spatialMeasure D
    let A₀ := shiftedField A background
    ∀ᵐ t ∂m, ∀ v : MixedGraph p hD,
      MemLp (fun x => A₀ (x,t) (v.val.fst.val.snd x)) p.dual.q μ ∧
      MemLp (fun x => reaction (x,t) (v.val.snd x)) 2 μ := by
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let μ : Measure (Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : μ.prod m ≤ (volume : Measure (Point n)) :=
    (Measure.prod_restrict D (Ioo b c)).le.trans Measure.restrict_le_self
  let A₀ := shiftedField A background
  have hAm (v : HilbertVec n) : AEStronglyMeasurable (fun z => A₀ z v) (μ.prod m) :=
    aestronglyMeasurable_shifted_field p (ν := ν) (Λ := Λ) A hμ background
      hBackground.aestronglyMeasurable v
  have hAc := shifted_field_continuous p (ν := ν) (Λ := Λ) A hμ background
  let C := shiftedGrowthConstant p Λ
  have hAg := shifted_field_growth p (ν := ν) (Λ := Λ) A hμ background
  obtain ⟨a,_,hae⟩ := Analysis.Internal.exists_lp_sections (μ := μ) (ν := m) p _ hBackground
  filter_upwards [ae_slab_measurable_sections hAm hAc, ae_slab_sections hAc,
    ae_slab_sections hAg, hae, ae_slab_measurable_sections hReactionMeasurable hReactionContinuous,
    ae_slab_sections hReactionContinuous, ae_slab_sections hReactionBound]
    with t hm hc hg ha hrm hrc hrb
  have haLp : MemLp (fun x => background (x,t)) p.q μ := MemLp.ae_eq ha (Lp.memLp (a t))
  have hr := sub_pos.mpr p.one_lt
  have hp := haLp.norm_rpow_div (q := ENNReal.ofReal (p.val - 1)) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le,
    show p.q / ENNReal.ofReal (p.val - 1) = p.dual.q from (ENNReal.ofReal_div_of_pos hr).symm] at hp
  intro v
  exact ⟨Analysis.Internal.vector_superposition_memLp p (fun x => A₀ (x,t)) hm hc
    (fun x => ‖background (x,t)‖ ^ (p.val-1)) hp C hg (Lp.memLp v.val.fst.val.snd),
    Analysis.Internal.memLp_superposition hrm hrc hrb (Lp.aestronglyMeasurable v.val.snd) _⟩

set_option maxHeartbeats 1500000 in
/-- Solve the physical cell equations simultaneously on a uniform mesh, with the original
initial Hilbert knot and every later knot given by its right-hand cell state
(forthcoming revision of arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem exists_uniform_shifted_mixed_cells {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (data : SlabData p D b c) (α : ℝ) (hα : 0 ≤ α) (g₀ : ValueLp D) (N : ℕ) (hN : 0 < N) :
    ∃ (v : Fin N → MixedGraph p hD) (g : Fin (N + 1) → ValueLp D),
      g 0 = g₀ ∧ ∀ k, g k.succ = sourceMixedInclusion p hD (v k) ∧
      ∀ w : MixedGraph p hD,
      let I := D ×ˢ Ioo (uniformTime hbc hN k.castSucc).val (uniformTime hbc hN k.succ).val
      inner ℝ (g k.succ - g k.castSucc) w.val.snd +
        (∫ z in I, inner ℝ (shiftedField A data.background z ((v k).val.fst.val.snd z.1))
          (w.val.fst.val.snd z.1)) +
        (∫ z in I, data.reaction z ((v k).val.snd z.1) * w.val.snd z.1) +
        (α * ((uniformTime hbc hN k.succ).val - (uniformTime hbc hN k.castSucc).val)) *
          inner ℝ (g k.succ) w.val.snd =
        (∫ z in I, inner ℝ (data.vectorLoad z) (w.val.fst.val.snd z.1)) +
        (∫ z in I, data.source z * w.val.snd z.1) := by
  let a (k : Fin N) := (uniformTime hbc hN k.castSucc).val
  let t (k : Fin N) := (uniformTime hbc hN k.succ).val
  let μ (k : Fin N) := (volume.restrict D).prod (volume.restrict (Ioo (a k) (t k)))
  have hprod (k : Fin N) : μ k = volume.restrict (D ×ˢ Ioo (a k) (t k)) :=
    Measure.prod_restrict D (Ioo (a k) (t k))
  have hμ (k : Fin N) : μ k ≤ (volume.restrict D).prod (volume.restrict (Ioo b c)) := by
    rw [hprod k, Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono_right
      (Ioo_subset_Ioo_left (uniformTime hbc hN k.castSucc).property.1 |>.trans
        (Ioo_subset_Ioo_right (uniformTime hbc hN k.succ).property.2))) le_rfl
  let R (k : Fin N) (g : ValueLp D) (v : MixedGraph p hD) :=
    ∀ w : MixedGraph p hD,
      inner ℝ (v.val.snd - g) w.val.snd +
        (∫ z, inner ℝ (shiftedField A data.background z (v.val.fst.val.snd z.1))
          (w.val.fst.val.snd z.1) ∂μ k) +
        (∫ z, data.reaction z (v.val.snd z.1) * w.val.snd z.1 ∂μ k) +
        (α * (t k-a k)) * inner ℝ v.val.snd w.val.snd =
        (∫ z, inner ℝ (data.vectorLoad z) (w.val.fst.val.snd z.1) ∂μ k) +
        (∫ z, data.source z * w.val.snd z.1 ∂μ k)
  have hR (k : Fin N) (g : ValueLp D) : ∃ v, R k g v := by
    have hf := data.source_memLp.mono_measure (hμ k)
    have hF := data.vectorLoad_memLp.mono_measure (hμ k)
    obtain ⟨v,hv⟩ := exists_shifted_mixed_cell_of_damping hn p (ν := ν) (Λ := Λ) hD hDb
      (uniformTime_castSucc_lt_succ hbc hN k) A data.background
      (data.background_memLp.mono_measure (hμ k)) data.reaction
      (fun s => (data.reaction_measurable s).mono_measure (hμ k))
      (ae_mono (hμ k) data.reaction_continuous) (ae_mono (hμ k) data.reaction_monotone)
      data.reactionBound (ae_mono (hμ k) data.reaction_bound) (hf.toLp _) (hF.toLp _) α hα g
    refine ⟨v, fun w => ?_⟩
    have he := hv w
    rw [← hprod k] at he
    exact he.trans (congrArg₂ (· + ·)
      (integral_congr_ae (hF.coeFn_toLp.mono fun z hz => by dsimp only at hz ⊢; rw [hz]))
      (integral_congr_ae (hf.coeFn_toLp.mono fun z hz => by dsimp only at hz ⊢; rw [hz])))
  obtain ⟨v,g,hg₀,hg⟩ := exists_cell_family (sourceMixedInclusion p hD) g₀ N hN R hR
  refine ⟨v,g,hg₀,fun k => ⟨(hg k).1,fun w => ?_⟩⟩
  dsimp only
  rw [(hg k).1, ← hprod k]
  exact (hg k).2 w

/-- A physical cell integral in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) can be computed by its time-slice functional on that cell. -/
private theorem integral_cell_from_sections {n : ℕ} {D : Set (Space n)} {l r : ℝ}
    {L : Point n → ℝ}
    (hL : Integrable L ((volume.restrict D).prod (volume.restrict (Ioo l r))))
    {d : ℝ → ℝ}
    (hd : ∀ᵐ t ∂volume.restrict (Ioo l r), d t = ∫ x in D, L (x,t)) :
    (∫ z in D ×ˢ Ioo l r, L z) = ∫ t in Ioo l r, d t := by
  have hprod : (volume.restrict D).prod (volume.restrict (Ioo l r)) =
      (volume : Measure (Point n)).restrict (D ×ˢ Ioo l r) := Measure.prod_restrict D (Ioo l r)
  rw [← hprod, integral_prod_symm _ hL]
  exact integral_congr_ae (hd.mono fun _ ht => ht.symm)

open FunctionSpaces.Evolution (Time timeSliceMeasure)
open FunctionSpaces.Internal.Evolution (uniformStep uniformStep_pos integral_eq_sum_timeSlice)

omit [InnerProductSpace ℝ H] in
/-- A time-integrable coercivity defect and scalar work density give one pivot, jump and primal
energy budget for all meshes in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
private theorem uniform_cell_energy_bounds_of_integrable_work
    {X : Type*} [NormedAddCommGroup X] {b c : ℝ} (hbc : b < c)
    (p : Exponent) (coercivity : ℝ) (hc : 0 < coercivity)
    (state : ∀ n : ℕ, Fin (n+1) → X)
    (knots : ∀ n : ℕ, Fin (n+2) → H) (g₀ : H)
    (hinit : ∀ n, knots n 0 = g₀)
    (gradientNorm : X → ℝ) (hgrad : ∀ v, 0 ≤ gradientNorm v)
    (D Q : Time b c → ℝ)
    (hD : Integrable D (FunctionSpaces.Evolution.timeMeasure b c))
    (hQ : Integrable Q (FunctionSpaces.Evolution.timeMeasure b c))
    (hD₀ : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b c, 0 ≤ D t)
    (hQ₀ : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b c, 0 ≤ Q t)
    (hstep : ∀ n (k : Fin (n+1)),
      let s := uniformTime hbc (Nat.succ_pos n) k.castSucc
      let t := uniformTime hbc (Nat.succ_pos n) k.succ
      ‖knots n k.succ‖ ^ 2 / 2 + ‖knots n k.succ - knots n k.castSucc‖ ^ 2 / 2 +
          (coercivity * uniformStep b c (n+1)) * gradientNorm (state n k) ^ p.val ≤
        ‖knots n k.castSucc‖ ^ 2 / 2 +
          ((∫ τ, D τ ∂timeSliceMeasure s t) +
            (∫ τ, Q τ ∂timeSliceMeasure s t) * ‖knots n k.succ‖)) :
    let m := FunctionSpaces.Evolution.timeMeasure b c
    let B := ‖g₀‖ ^ 2 / 2 + (∫ t, D t ∂m) + (∫ t, Q t ∂m) ^ 2
    (∀ n k, ‖knots n k‖ ^ 2 ≤ 4 * B) ∧
    (∀ n, (∑ k : Fin (n+1), ‖knots n k.succ-knots n k.castSucc‖ ^ 2) ≤ 4 * B) ∧
    ∀ n, (∑ k : Fin (n+1), uniformStep b c (n+1) * gradientNorm (state n k) ^ p.val) ≤
      2 * B / coercivity := by
  let m := FunctionSpaces.Evolution.timeMeasure b c
  let B := ‖g₀‖ ^ 2 / 2 + (∫ t, D t ∂m) + (∫ t, Q t ∂m) ^ 2
  have hb (n : ℕ) :
      (∀ k, ‖knots n k‖ ^ 2 ≤ 4 * B) ∧
      (∑ k : Fin (n+1), ‖knots n k.succ-knots n k.castSucc‖ ^ 2)/2 +
        (∑ k : Fin (n+1), (coercivity * uniformStep b c (n+1)) *
          gradientNorm (state n k) ^ p.val) ≤ 2 * B := by
    let hN := Nat.succ_pos n
    let mₖ (k : Fin (n+1)) := timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)
    have hₖ (k : Fin (n+1)) : mₖ k ≤ m := Measure.restrict_le_self
    let E (k : Fin (n+1)) := (coercivity * uniformStep b c (n+1)) * gradientNorm (state n k) ^ p.val
    let Dₖ (k : Fin (n+1)) := ∫ t, D t ∂mₖ k
    let Qₖ (k : Fin (n+1)) := ∫ t, Q t ∂mₖ k
    have hE (k : Fin (n+1)) : 0 ≤ E k := mul_nonneg
      (mul_nonneg hc.le (uniformStep_pos hbc hN).le) (Real.rpow_nonneg (hgrad _) _)
    have hb := cell_energy_bounds (knots n) E Dₖ Qₖ hE
      (fun k => integral_nonneg_of_ae (ae_mono (hₖ k) hD₀))
      (fun k => integral_nonneg_of_ae (ae_mono (hₖ k) hQ₀)) (hstep n)
    have hDs : (∑ k, Dₖ k) = ∫ t, D t ∂m := (integral_eq_sum_timeSlice hbc hN D hD).symm
    have hQs : (∑ k, Qₖ k) = ∫ t, Q t ∂m := (integral_eq_sum_timeSlice hbc hN Q hQ).symm
    dsimp only at hb
    rw [hinit n, hDs, hQs] at hb
    exact hb
  refine ⟨fun n => (hb n).1,fun n => ?_,fun n => ?_⟩
  · have hE : 0 ≤ ∑ k : Fin (n+1), (coercivity * uniformStep b c (n+1)) *
        gradientNorm (state n k) ^ p.val :=
      Finset.sum_nonneg fun k _ => mul_nonneg
        (mul_nonneg hc.le (uniformStep_pos hbc (Nat.succ_pos n)).le) (Real.rpow_nonneg (hgrad _) _)
    change (∑ k : Fin (n+1), ‖knots n k.succ-knots n k.castSucc‖ ^ 2) ≤ 4 * B
    linarith only [(hb n).2,hE]
  · have hJ : 0 ≤ ∑ k : Fin (n+1), ‖knots n k.succ-knots n k.castSucc‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound := (hb n).2
    change (∑ k : Fin (n+1), uniformStep b c (n+1) * gradientNorm (state n k) ^ p.val) ≤ 2*B/coercivity
    simp only [mul_assoc, ← Finset.mul_sum] at hbound
    rw [← Finset.mul_sum, le_div_iff₀ hc, mul_comm _ coercivity]
    exact (le_add_of_nonneg_left (div_nonneg hJ (by norm_num))).trans hbound

set_option maxHeartbeats 1500000 in
/-- The diagonal of a physical coefficient cell in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) absorbs the vector work by Young's inequality. Its background and
vector budgets are literal integrals over that same cell. -/
private theorem shifted_cell_energy_le {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (a F : VectorField n)
    (ha : MemLp a p.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (hF : MemLp F p.dual.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (v : MixedGraph p hD) (g : ValueLp D) (q : ℝ)
    (heq : inner ℝ (v.val.snd-g) v.val.snd +
      (∫ z in D ×ˢ Ioo b c, inner ℝ (shiftedField A a z (v.val.fst.val.snd z.1))
        (v.val.fst.val.snd z.1)) ≤
      (∫ z in D ×ˢ Ioo b c, inner ℝ (F z) (v.val.fst.val.snd z.1)) + q * ‖v.val.snd‖) :
    let ν₀ := shiftedCoercivityConstant p ν
    let C₀ := shiftedDefectConstant p ν Λ
    let Y := (p.val * (ν₀/2)) ^ (-p.conjugate / p.val) / p.conjugate
    let m := (volume.restrict D).prod (volume.restrict (Ioo b c))
    ‖v.val.snd‖ ^ 2 / 2 + ‖v.val.snd-g‖ ^ 2 / 2 +
      ((ν₀/2) * (c-b)) * ‖v.val.fst.val.snd‖ ^ p.val ≤
      ‖g‖ ^ 2 / 2 + (∫ z, C₀ * ‖a z‖ ^ p.val + Y * ‖F z‖ ^ p.conjugate ∂m) +
        q * ‖v.val.snd‖ := by
  let ν₀ := shiftedCoercivityConstant p ν
  let C₀ := shiftedDefectConstant p ν Λ
  let m := (volume.restrict D).prod (volume.restrict (Ioo b c))
  let T : Measure ℝ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure T := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let G : VectorField n := fun z => v.val.fst.val.snd z.1
  let Y := (p.val * (ν₀/2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hm : m = volume.restrict (D ×ˢ Ioo b c) := Measure.prod_restrict D (Ioo b c)
  obtain ⟨hν₀, _, hcoercive⟩ := shiftedField_coercivity_constants p
    (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hco := (hcoercive A (hm.le.trans Measure.restrict_le_self)).mono
    (fun z hz ξ => hz (a z) ξ)
  have hg : MemLp G p.q m := (Lp.memLp v.val.fst.val.snd).comp_fst T
  have hB := memLp_shiftedField p (ν := ν) (Λ := Λ) A (hm.le.trans Measure.restrict_le_self) a ha hg
  have hBi := Analysis.Internal.integrable_dual_inner p hB hg
  have hFi := Analysis.Internal.integrable_dual_inner p hF hg
  have hpa : Integrable (fun z => ‖a z‖ ^ p.val) m := by
    simpa only [p.q_toReal] using ha.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpg : Integrable (fun z => ‖G z‖ ^ p.val) m := by
    simpa only [p.q_toReal] using hg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpF : Integrable (fun z => ‖F z‖ ^ p.conjugate) m := by
    simpa only [p.dual.q_toReal, Exponent.dual_val] using
      hF.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hlow := integral_mono_ae ((hpg.const_mul ν₀).sub (hpa.const_mul C₀))
    hBi (hco.mono fun z hz => hz (G z))
  simp only [Pi.sub_apply, integral_sub (hpg.const_mul _) (hpa.const_mul _), integral_const_mul] at hlow
  have hwork : (∫ z, inner ℝ (F z) (G z) ∂m) ≤
      (ν₀/2) * (∫ z, ‖G z‖ ^ p.val ∂m) + Y * (∫ z, ‖F z‖ ^ p.conjugate ∂m) := by
    have hh := integral_mono_ae hFi ((hpg.const_mul (ν₀/2)).add (hpF.const_mul Y))
      (Eventually.of_forall fun z => (real_inner_le_norm _ _).trans
        ((mul_comm _ _).le.trans (Analysis.Internal.young_epsilon_reciprocal_power
          p.val p.conjugate (ν₀/2) ‖G z‖ ‖F z‖ p.real_holder_conjugate (by positivity)
          (norm_nonneg _) (norm_nonneg _))))
    have hh' := integral_add (hpg.const_mul (ν₀/2)) (hpF.const_mul Y)
    change (∫ z, inner ℝ (F z) (G z) ∂m) ≤
      ∫ z, (ν₀/2) * ‖G z‖ ^ p.val + Y * ‖F z‖ ^ p.conjugate ∂m at hh
    rw [hh', integral_const_mul, integral_const_mul] at hh
    exact hh
  have hGtime : (∫ z, ‖G z‖ ^ p.val ∂m) = (c-b) * ‖v.val.fst.val.snd‖ ^ p.val := by
    rw [integral_prod_symm _ hpg]
    change (∫ _t : ℝ, (∫ x in D, ‖v.val.fst.val.snd x‖ ^ p.val) ∂T) = _
    rw [Analysis.Internal.lp_norm_rpow_integral, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hbc.le)]
  rw [← hm, inner_sub_left_self] at heq
  change (‖v.val.snd‖ ^ 2 - ‖g‖ ^ 2 + ‖v.val.snd-g‖ ^ 2)/2 + _ ≤ _ at heq
  dsimp only
  rw [show (∫ z, C₀ * ‖a z‖ ^ p.val + Y * ‖F z‖ ^ p.conjugate ∂m) =
      C₀ * (∫ z, ‖a z‖ ^ p.val ∂m) + Y * (∫ z, ‖F z‖ ^ p.conjugate ∂m) by
        simpa only [Pi.add_apply, integral_const_mul] using integral_add (hpa.const_mul C₀) (hpF.const_mul Y)]
  rw [hGtime] at hlow hwork
  linarith only [heq,hlow,hwork]

/-- The diagonal scalar work on a physical cell in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) has a norm bound from the slab scalar load and the bounded reaction.
-/
private theorem scalar_cell_work_le {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c l r : ℝ} (hI : Ioo l r ⊆ Ioo b c)
    (data : SlabData p D b c) (v : MixedGraph p hD)
    (f : ℝ → ValueLp D) (hf : MemLp f 2 (volume.restrict (Ioo b c)))
    (hfae : ∀ᵐ t ∂volume.restrict (Ioo b c),
      (f t : Space n → ℝ) =ᵐ[volume.restrict D] fun x => data.source (x,t)) :
    letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    let M := (memLp_const (μ := volume.restrict D) (p := 2) (max data.reactionBound 0)).toLp
      (fun _ => max data.reactionBound 0)
    (∫ z in D ×ˢ Ioo l r, data.source z * v.val.snd z.1) -
      (∫ z in D ×ˢ Ioo l r, data.reaction z (v.val.snd z.1) * v.val.snd z.1) ≤
      (∫ t in Ioo l r, ‖f t‖ + ‖M‖) * ‖v.val.snd‖ := by
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let μ : Measure (Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hM : MemLp (fun _ : Space n => max data.reactionBound 0) 2 μ := memLp_const _
  let M := hM.toLp _
  let u := v.val.snd
  have hu := (Lp.memLp u).comp_fst m
  have hr : MemLp (fun z : Point n => data.reaction z (u z.1)) 2 (μ.prod m) :=
    Analysis.Internal.memLp_superposition data.reaction_measurable data.reaction_continuous
      data.reaction_bound hu.aestronglyMeasurable _
  obtain ⟨R,hR,hRae⟩ := exists_slab_L2_sections hDb hr
  have hRnorm : ∀ᵐ t ∂m, ‖R t‖ ≤ ‖M‖ := by
    filter_upwards [hRae, ae_slab_sections data.reaction_bound] with t ht hb
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht, hM.coeFn_toLp, hb] with x hx hMx hbx
    have h := (hbx (u x)).trans (le_max_left data.reactionBound (0 : ℝ))
    change ‖R t x‖ ≤ ‖M x‖
    rw [hx, hMx, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact h
  have hB (q : ℝ → ValueLp D) (F : Point n → ℝ)
      (hq : ∀ᵐ t ∂m, (q t : Space n → ℝ) =ᵐ[μ] fun x => F (x,t)) :
      ∀ᵐ t ∂m, inner ℝ (q t) u = ∫ x in D, F (x,t) * u x := by
    filter_upwards [hq] with t ht
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [Real.inner_apply]
    rw [hx]
  change (∫ z in D ×ˢ Ioo l r, data.source z * u z.1) -
      (∫ z in D ×ˢ Ioo l r, data.reaction z (u z.1) * u z.1) ≤ _ * ‖u‖
  have hfi : Integrable (fun z : Point n => data.source z * u z.1) (μ.prod m) :=
    data.source_memLp.integrable_mul hu
  have hri : Integrable (fun z : Point n => data.reaction z (u z.1) * u z.1) (μ.prod m) :=
    hr.integrable_mul hu
  have hm := Measure.restrict_mono hI (le_refl (volume : Measure ℝ))
  have hμcell : μ.prod (volume.restrict (Ioo l r)) ≤ μ.prod m := Measure.prod_mono le_rfl hm
  have hff := integral_cell_from_sections (hfi.mono_measure hμcell)
    (ae_mono hm (hB f data.source hfae))
  have hrr := integral_cell_from_sections (hri.mono_measure hμcell)
    (ae_mono hm (hB R (fun z => data.reaction z (u z.1)) hRae))
  rw [hff,hrr]
  have hi (q : ℝ → ValueLp D) (hq : MemLp q 2 m) :
      Integrable (fun t => inner ℝ (q t) u) (volume.restrict (Ioo l r)) :=
    (((innerSL ℝ).flip u).integrable_comp (hq.integrable (by norm_num))).mono_measure hm
  rw [← integral_sub (hi f hf) (hi R hR), ← integral_mul_const]
  apply integral_mono_ae ((hi f hf).sub (hi R hR))
    ((((hf.integrable (by norm_num)).norm.add (integrable_const ‖M‖)).mul_const ‖u‖).mono_measure hm)
  filter_upwards [ae_mono hm hRnorm] with t ht
  change inner ℝ (f t) u - inner ℝ (R t) u ≤ (‖f t‖ + ‖M‖) * ‖u‖
  rw [← inner_sub_left]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add le_rfl ht)) (norm_nonneg _))

set_option maxHeartbeats 1500000 in
/-- Uniform pivot, squared-jump and spatial-gradient budgets for the actual shifted cell families of
`thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_uniform_shifted_mesh_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (data : SlabData p D b c) (α : ℝ) (hα : 0 ≤ α) (g₀ : ValueLp D) :
    ∃ (v : ∀ N : ℕ, Fin (N+1) → MixedGraph p hD) (g : ∀ N : ℕ, Fin (N+2) → ValueLp D)
      (B J P : ℝ),
      (∀ N, g N 0 = g₀ ∧ ∀ k, g N k.succ = sourceMixedInclusion p hD (v N k) ∧
        ∀ w : MixedGraph p hD,
        let I := D ×ˢ Ioo (uniformTime hbc (Nat.succ_pos N) k.castSucc).val
          (uniformTime hbc (Nat.succ_pos N) k.succ).val
        inner ℝ (g N k.succ - g N k.castSucc) w.val.snd +
          (∫ z in I, inner ℝ (shiftedField A data.background z ((v N k).val.fst.val.snd z.1))
            (w.val.fst.val.snd z.1)) +
          (∫ z in I, data.reaction z ((v N k).val.snd z.1) * w.val.snd z.1) +
          (α * uniformStep b c (N+1)) * inner ℝ (g N k.succ) w.val.snd =
          (∫ z in I, inner ℝ (data.vectorLoad z) (w.val.fst.val.snd z.1)) +
          ∫ z in I, data.source z * w.val.snd z.1) ∧
      (∀ N k, ‖g N k‖ ^ 2 ≤ B) ∧
      (∀ N, (∑ k : Fin (N+1), ‖g N k.succ - g N k.castSucc‖ ^ 2) ≤ J) ∧
      ∀ N, (∑ k : Fin (N+1), uniformStep b c (N+1) * ‖(v N k).val.fst.val.snd‖ ^ p.val) ≤ P := by
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let μ : Measure (Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  choose v g h using (fun N => exists_uniform_shifted_mixed_cells hn p (ν := ν) (Λ := Λ)
    hD hDb hbc A data α hα g₀ (N+1) (Nat.succ_pos N))
  let ν₀ := shiftedCoercivityConstant p ν
  let C₀ := shiftedDefectConstant p ν Λ
  obtain ⟨hν₀,hC₀,_⟩ := shiftedField_coercivity_constants p
    (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  obtain ⟨f,hf,hfae⟩ := exists_slab_L2_sections hDb data.source_memLp
  let M := (memLp_const (μ := μ) (p := 2) (max data.reactionBound 0)).toLp
    (fun _ => max data.reactionBound 0)
  let Q : ℝ → ℝ := fun t => ‖f t‖ + ‖M‖
  let Y := (p.val * (ν₀/2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hY : 0 ≤ Y := div_nonneg
    (Real.rpow_nonneg (mul_nonneg p.pos.le (div_nonneg hν₀.le (by norm_num))) _)
    p.real_holder_conjugate.symm.pos.le
  let W : Point n → ℝ := fun z => C₀ * ‖data.background z‖ ^ p.val +
    Y * ‖data.vectorLoad z‖ ^ p.conjugate
  have hW : Integrable W (μ.prod m) := by
    have ha := data.background_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hF := data.vectorLoad_memLp.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
    rw [p.q_toReal] at ha
    rw [p.dual.q_toReal, Exponent.dual_val] at hF
    exact (ha.const_mul C₀).add (hF.const_mul Y)
  let E : ℝ → ℝ := fun t => ∫ x in D, W (x,t)
  have hE : Integrable E m := hW.integral_prod_right
  have hQ : Integrable Q m := (hf.integrable (by norm_num)).norm.add (integrable_const _)
  have hEq : ∀ N, g N 0 = g₀ ∧ ∀ k, g N k.succ = sourceMixedInclusion p hD (v N k) ∧
      ∀ w : MixedGraph p hD,
        let l := (uniformTime hbc (Nat.succ_pos N) k.castSucc).val
        let r := (uniformTime hbc (Nat.succ_pos N) k.succ).val
        inner ℝ (g N k.succ - g N k.castSucc) w.val.snd +
          (∫ z in D ×ˢ Ioo l r, inner ℝ (shiftedField A data.background z ((v N k).val.fst.val.snd z.1))
            (w.val.fst.val.snd z.1)) +
          (∫ z in D ×ˢ Ioo l r, data.reaction z ((v N k).val.snd z.1) * w.val.snd z.1) +
          (α * uniformStep b c (N+1)) * inner ℝ (g N k.succ) w.val.snd =
          (∫ z in D ×ˢ Ioo l r, inner ℝ (data.vectorLoad z) (w.val.fst.val.snd z.1)) +
          ∫ z in D ×ˢ Ioo l r, data.source z * w.val.snd z.1 := by
    intro N
    refine ⟨(h N).1,fun k => ⟨((h N).2 k).1,fun w => ?_⟩⟩
    simpa only [FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] using ((h N).2 k).2 w
  let Es : Time b c → ℝ := fun t => E t.val
  let Qs : Time b c → ℝ := fun t => Q t.val
  have hts (S : ℝ → ℝ) (hS : Integrable S m) :
      Integrable (fun t : Time b c => S t.val) (FunctionSpaces.Evolution.timeMeasure b c) := by
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp
    change Integrable S (Measure.map Subtype.val (FunctionSpaces.Evolution.timeMeasure b c))
    rwa [Equation.Internal.LocalEnergy.Weak.map_timeMeasure]
  have hE₀ : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b c, 0 ≤ Es t :=
    Eventually.of_forall fun _ => integral_nonneg fun _ => by dsimp only [W]; positivity
  have hQ₀ : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b c, 0 ≤ Qs t :=
    Eventually.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK := uniform_cell_energy_bounds_of_integrable_work hbc p (ν₀/2) (by positivity) v g g₀
    (fun N => (h N).1) (fun w : MixedGraph p hD => ‖w.val.fst.val.snd‖) (fun _ => norm_nonneg _)
    Es Qs (hts E hE) (hts Q hQ) hE₀ hQ₀
  let C := ‖g₀‖ ^ 2 / 2 + (∫ t, Es t ∂FunctionSpaces.Evolution.timeMeasure b c) +
    (∫ t, Qs t ∂FunctionSpaces.Evolution.timeMeasure b c) ^ 2
  refine ⟨v,g,4*C,4*C,2*C/(ν₀/2),hEq,hK ?_⟩
  intro N k
  let s := uniformTime hbc (Nat.succ_pos N) k.castSucc
  let t := uniformTime hbc (Nat.succ_pos N) k.succ
  let K := D ×ˢ Ioo s.val t.val
  let w := v N k
  let μₖ := μ.prod (volume.restrict (Ioo s.val t.val))
  have hI : Ioo s.val t.val ⊆ Ioo b c := Ioo_subset_Ioo s.property.1 t.property.2
  have hμₖ : μₖ ≤ μ.prod m := by
    simp only [μₖ, μ, m, Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono_right hI) le_rfl
  have hst := uniformTime_castSucc_lt_succ hbc (Nat.succ_pos N) k
  have hg : g N k.succ = w.val.snd := ((h N).2 k).1
  have hq := scalar_cell_work_le p hD hDb hI data w f hf hfae
  have he := ((h N).2 k).2 w
  rw [hg, real_inner_self_eq_norm_sq] at he
  have hα₀ : 0 ≤ (α*(t.val-s.val))*‖w.val.snd‖^2 := mul_nonneg
    (mul_nonneg hα (sub_nonneg.mpr hst.le)) (sq_nonneg _)
  have heq : inner ℝ (w.val.snd - g N k.castSucc) w.val.snd +
      (∫ z in K, inner ℝ (shiftedField A data.background z (w.val.fst.val.snd z.1))
        (w.val.fst.val.snd z.1)) ≤
      (∫ z in K, inner ℝ (data.vectorLoad z) (w.val.fst.val.snd z.1)) +
        (∫ τ in Ioo s.val t.val, Q τ)*‖w.val.snd‖ := by
    dsimp only [Q] at hq ⊢
    linarith only [he,hq,hα₀]
  have henergy := shifted_cell_energy_le p (ν := ν) (Λ := Λ) A hD hDb hst data.background data.vectorLoad
    (data.background_memLp.mono_measure hμₖ) (data.vectorLoad_memLp.mono_measure hμₖ)
    w (g N k.castSucc) _ heq
  have hEI : (∫ z, W z ∂μₖ) = ∫ τ, Es τ ∂timeSliceMeasure s t := by
    have hprod : μₖ = (volume : Measure (Point n)).restrict K := Measure.prod_restrict D (Ioo s.val t.val)
    rw [hprod, integral_cell_from_sections (hW.mono_measure hμₖ)
      (Eventually.of_forall fun _ => rfl : ∀ᵐ τ ∂volume.restrict (Ioo s.val t.val),
        E τ = ∫ x in D, W (x,τ))]
    change (∫ τ in Ioo s.val t.val, E τ) = ∫ τ : Time b c, E τ.val ∂timeSliceMeasure s t
    rw [FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst.le E,
      intervalIntegral.integral_of_le hst.le]
    exact setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))
  have hQI : (∫ τ in Ioo s.val t.val, Q τ) = ∫ τ, Qs τ ∂timeSliceMeasure s t := by
    change (∫ τ in Ioo s.val t.val, Q τ) = ∫ τ : Time b c, Q τ.val ∂timeSliceMeasure s t
    rw [FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst.le Q,
      intervalIntegral.integral_of_le hst.le]
    exact setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))
  have hτ : t.val-s.val = uniformStep b c (N+1) :=
    FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbc (Nat.succ_pos N) k
  dsimp only at henergy ⊢
  change _ ≤ ‖g N k.castSucc‖ ^ 2 / 2 + (∫ z, W z ∂μₖ) + _ at henergy
  rw [hEI,hQI,hτ] at henergy
  rw [hg]
  linarith only [henergy]

/-- The Hölder estimate for a shifted vector test in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466). -/
private theorem abs_integral_inner_le_norm_powers {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure T}
    {f u : T → E} {r s : ℝ} (hrs : r.HolderConjugate s)
    (hf : MemLp f (ENNReal.ofReal r) μ) (hu : MemLp u (ENNReal.ofReal s) μ) :
    |∫ z, inner ℝ (f z) (u z) ∂μ| ≤
      (∫ z, ‖f z‖ ^ r ∂μ) ^ r⁻¹ * (∫ z, ‖u z‖ ^ s ∂μ) ^ s⁻¹ := by
  let : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal s) := hrs.ennrealOfReal
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae ?_ (hf.norm.integrable_mul hu.norm)
    (Eventually.of_forall fun z => norm_inner_le_norm (𝕜 := ℝ) (f z) (u z))).trans ?_)
  · exact ((hf.norm.integrable_mul hu.norm).mono' (hf.aestronglyMeasurable.inner hu.aestronglyMeasurable)
      (Eventually.of_forall fun z => norm_inner_le_norm (𝕜 := ℝ) (f z) (u z))).norm
  · simpa only [one_div, Pi.mul_apply] using integral_mul_norm_le_Lp_mul_Lq hrs hf hu

/-- The op-norm bound for the mixed slope in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466). -/
private theorem norm_dual_le_of_apply_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : StrongDual ℝ V) (C : ℝ) (hC : 0 ≤ C) (hL : ∀ v, ‖L v‖ ≤ C * ‖v‖) : ‖L‖ ≤ C :=
  L.opNorm_le_bound hC hL

set_option maxHeartbeats 1500000 in
/-- Applying the normalized physical balance in `thm:coefficient-comparison` (forthcoming revision
of arXiv:2610.26466) to a test bounds the pivot slope by the flux and the scalar loads on that cell.
-/
private theorem norm_mixed_slope_le_of_normalized_cell_balance {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {l r : ℝ} (hlr : l < r)
    (F : VectorField n) (f : Point n → ℝ) (M : ℝ) (α : ℝ) (u : ValueLp D)
    (d : StrongDual ℝ (MixedGraph p hD))
    (hF : MemLp F p.dual.q (volume.restrict (D ×ˢ Ioo l r)))
    (hf : AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo l r)))
    (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo l r), ‖f z‖ ≤ M)
    (heq : ∀ w : MixedGraph p hD,
      d w = (r - l)⁻¹ * ((∫ z in D ×ˢ Ioo l r, inner ℝ (F z) (w.val.fst.val.snd z.1)) +
        ∫ z in D ×ˢ Ioo l r, f z * w.val.snd z.1) - α * inner ℝ u w.val.snd) :
    ‖d‖ ≤ ((r-l)⁻¹ * ∫ z in D ×ˢ Ioo l r, ‖F z‖ ^ p.conjugate) ^ p.conjugate⁻¹ +
      (M^2 * (spatialMeasure D).real univ) ^ (2 : ℝ)⁻¹ + |α| * ‖u‖ := by
  let τ := r - l
  let μ := spatialMeasure D
  let ρ : Measure ℝ := ENNReal.ofReal τ⁻¹ • volume.restrict (Ioo l r)
  let σ := μ.prod ρ
  have hτ : 0 < τ := sub_pos.mpr hlr
  have hρ : ρ univ = 1 := by
    change ENNReal.ofReal τ⁻¹ * (volume.restrict (Ioo l r)) univ = 1
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,← ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le)]
    change ENNReal.ofReal (τ⁻¹ * τ) = 1
    rw [inv_mul_cancel₀ hτ.ne',ENNReal.ofReal_one]
  let : IsFiniteMeasure ρ := ⟨by rw [hρ]; exact ENNReal.one_lt_top⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hprod : μ.prod (volume.restrict (Ioo l r)) =
      (volume : Measure (Point n)).restrict (D ×ˢ Ioo l r) := Measure.prod_restrict D (Ioo l r)
  let : IsFiniteMeasure (volume.restrict (Ioo l r)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Point n)).restrict (D ×ˢ Ioo l r)) := by
    rw [← hprod]
    infer_instance
  have hσ : σ = ENNReal.ofReal τ⁻¹ • (volume : Measure (Point n)).restrict (D ×ˢ Ioo l r) := by
    change μ.prod (ENNReal.ofReal τ⁻¹ • volume.restrict (Ioo l r)) = _
    rw [Measure.prod_smul_right, hprod]
  have hσI (g : Point n → ℝ) : (∫ z, g z ∂σ) = τ⁻¹ * ∫ z in D ×ˢ Ioo l r, g z := by
    rw [hσ,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hτ.le),smul_eq_mul]
  have hFσ : MemLp F p.dual.q σ := by
    rw [hσ]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hfσ : MemLp f 2 σ := by
    rw [hσ]
    exact (MemLp.of_bound hf M hbound).smul_measure ENNReal.ofReal_ne_top
  have hFpow : (∫ z, ‖F z‖ ^ p.conjugate ∂σ) ^ p.conjugate⁻¹ =
      (τ⁻¹ * ∫ z in D ×ˢ Ioo l r, ‖F z‖ ^ p.conjugate) ^ p.conjugate⁻¹ := by rw [hσI]
  let Z := (∫ z, ‖F z‖ ^ p.conjugate ∂σ) ^ p.conjugate⁻¹
  let T := (M^2 * μ.real univ) ^ (2:ℝ)⁻¹
  rw [← hFpow]
  refine @norm_dual_le_of_apply_norm_le (MixedGraph p hD) (mixedGraph_normedAddCommGroup p hD)
    (mixedGraph_timeNormedSpace p hD) d (Z + T + |α| * ‖u‖) (by positivity) ?_
  intro w
  let Gw := w.val.fst.val.snd
  let Uw := w.val.snd
  have hwG := (Lp.memLp Gw).comp_fst ρ
  have hwU := (Lp.memLp Uw).comp_fst ρ
  have hg (g : Space n → ℝ) (hg : Integrable (fun z : Point n => g z.1) σ) :
      (∫ z : Point n, g z.1 ∂σ) = ∫ x, g x ∂μ := by
    rw [integral_prod_symm _ hg]
    change (∫ _ : ℝ, (∫ x, g x ∂μ) ∂ρ) = _
    rw [integral_const,Measure.real,hρ,ENNReal.toReal_one,one_smul]
  have hGp : (∫ z : Point n, ‖Gw z.1‖ ^ p.val ∂σ) ^ p.val⁻¹ = ‖Gw‖ := by
    have hi := hwG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    rw [p.q_toReal] at hi
    rw [hg (fun x => ‖Gw x‖ ^ p.val) hi, ← Analysis.Internal.lp_norm_rpow_integral p Gw,
      Real.rpow_rpow_inv (norm_nonneg Gw) p.pos.ne']
  have hUp : (∫ z : Point n, ‖Uw z.1‖ ^ (2 : ℝ) ∂σ) ^ (2 : ℝ)⁻¹ = ‖Uw‖ := by
    have hi := hwU.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    norm_num only [ENNReal.toReal_ofNat] at hi
    rw [hg (fun x => ‖Uw x‖ ^ (2 : ℝ)) hi]
    have he : (∫ x, ‖Uw x‖ ^ (2 : ℝ) ∂μ) = ‖Uw‖ ^ (2 : ℝ) := by
      calc
        _ = ∫ x, inner ℝ (Uw x) (Uw x) ∂μ := integral_congr_ae (Eventually.of_forall fun x =>
          (Real.rpow_two ‖Uw x‖).trans (real_inner_self_eq_norm_sq (Uw x)).symm)
        _ = _ := by rw [← L2.inner_def,real_inner_self_eq_norm_sq,Real.rpow_two]
    rw [he, Real.rpow_rpow_inv (norm_nonneg Uw) (by norm_num)]
  have hvec := abs_integral_inner_le_norm_powers (μ := σ) p.real_holder_conjugate.symm hFσ hwG
  rw [hGp] at hvec
  have hsc := abs_integral_inner_le_norm_powers (μ := σ) (E := ℝ) Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal (2 : ℝ)) σ by simpa using hfσ)
    (show MemLp (fun z : Point n => Uw z.1) (ENNReal.ofReal (2 : ℝ)) σ by simpa using hwU)
  simp only [Real.inner_apply,hUp] at hsc
  have hs : (∫ z, ‖f z‖ ^ (2 : ℝ) ∂σ) ^ (2 : ℝ)⁻¹ ≤ T := by
    have hbar : ∀ᵐ z ∂σ, ‖f z‖ ≤ M := by
      rw [hσ]
      exact Measure.ae_smul_measure hbound (ENNReal.ofReal τ⁻¹)
    have hz : (∫ z, ‖f z‖ ^ (2 : ℝ) ∂σ) ≤ ∫ _ : Point n, (max M 0) ^ (2 : ℝ) ∂σ :=
      integral_mono_ae (by simpa using hfσ.integrable_norm_rpow (by norm_num) (by norm_num))
        (integrable_const _) (hbar.mono fun z hz => Real.rpow_le_rpow (norm_nonneg _) (hz.trans (le_max_left _ _)) (by norm_num))
    have hup : σ univ = μ univ := by
      change (μ.prod ρ) univ = _
      rw [← univ_prod_univ, Measure.prod_prod, hρ,mul_one]
    rw [integral_const, Measure.real,hup,smul_eq_mul,Real.rpow_two,mul_comm] at hz
    have hcap : (max M 0) ^ 2 ≤ M ^ 2 := by
      by_cases h : 0 ≤ M
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h), zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact sq_nonneg _
    apply Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) _ (by positivity)
    exact hz.trans (mul_le_mul_of_nonneg_right hcap ENNReal.toReal_nonneg)
  have hw₁ : ‖Gw‖ ≤ ‖w‖ := by
    rw [FunctionSpaces.Internal.sourceMixedGraph_norm]
    exact (WithLp.norm_snd_le (α := Lp ℝ p.q μ) (p := p.q) w.val.fst.val).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hw₂ : ‖Uw‖ ≤ ‖w‖ := by
    rw [FunctionSpaces.Internal.sourceMixedGraph_norm]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Real.norm_eq_abs,heq w,mul_add,← hσI,← hσI]
  let a := ∫ z, inner ℝ (F z) (Gw z.1) ∂σ
  let d := ∫ z, f z * Uw z.1 ∂σ
  let e := α * inner ℝ u Uw
  change |a + d - e| ≤ (Z + T + |α| * ‖u‖) * ‖w‖
  have he : |e| ≤ |α| * (‖u‖ * ‖w‖) := by
    dsimp only [e]
    rw [abs_mul]
    have hi : |inner ℝ u Uw| ≤ ‖u‖ * ‖Uw‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u Uw
    exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hw₂ (norm_nonneg _))) (abs_nonneg _)
  have hZ : 0 ≤ Z := Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _
  have hT : 0 ≤ T := Real.rpow_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) _
  have ha : |a| ≤ Z * ‖w‖ :=
    hvec.trans (mul_le_mul_of_nonneg_left hw₁ hZ)
  have hd : |d| ≤ T * ‖w‖ :=
    hsc.trans ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hw₂ hT))
  calc
    _ ≤ |a + d| + |e| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (a + d) e
    _ ≤ (|a| + |d|) + |e| := add_le_add (abs_add_le a d) le_rfl
    _ ≤ (Z * ‖w‖ + T * ‖w‖) + |α| * (‖u‖ * ‖w‖) :=
      add_le_add (add_le_add ha hd) he
    _ = _ := by ring

open FunctionSpaces.Evolution (ClosedTime timeMeasure)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open FunctionSpaces.Internal.Evolution (timeSlice uniformTimeAverage)

/-- The physical product integral over a cell of `thm:coefficient-comparison` (forthcoming revision
of arXiv:2610.26466) is its spatially integrated time-slice integral. -/
private theorem integral_time_slice_eq_cell_product {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (s t : ClosedTime b c) (hst : s.val ≤ t.val) (F : Point n → ℝ)
    (hF : Integrable F (cylinderMeasure D s.val t.val)) :
    (∫ τ : Time b c, (∫ x in D, F (x,τ.val)) ∂timeSliceMeasure s t) =
      ∫ z in D ×ˢ Ioo s.val t.val, F z := by
  have hp : (volume.restrict D).prod (volume.restrict (Ioo s.val t.val)) =
      (volume : Measure (Point n)).restrict (D ×ˢ Ioo s.val t.val) := Measure.prod_restrict D (Ioo s.val t.val)
  rw [FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst (fun τ => ∫ x in D, F (x,τ)),
    intervalIntegral.integral_of_le hst, ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← hp, integral_prod_symm _ hF]

set_option maxHeartbeats 1500000 in
/-- For the physical realizations on the slab of `thm:coefficient-comparison` (forthcoming revision
of arXiv:2610.26466), the graph-dual difference has a nonnegative pairing with the same graph
difference. -/
private theorem ae_shifted_slab_dual_mono {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (background : VectorField n) (hBackground : MemLp background p.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (reaction : Point n → ℝ → ℝ)
    (hReactionMeasurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
      ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (hReactionContinuous : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo b c))), Continuous (reaction z))
    (hReactionMonotone : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo b c))), Monotone (reaction z))
    (reactionBound : ℝ)
    (hReactionBound : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo b c))), ∀ s, |reaction z s| ≤ reactionBound) (α : ℝ) (hα : 0 ≤ α)
    (u v : Time b c → MixedGraph p hD)
    (F G : Time b c → StrongDual ℝ (MixedGraph p hD)) :
    let m := timeMeasure b c
    let B (t : Time b c) (a w : MixedGraph p hD) :=
      (∫ x in D, inner ℝ (shiftedField A background (x,t.val) (a.val.fst.val.snd x))
        (w.val.fst.val.snd x)) + (∫ x in D, reaction (x,t.val) (a.val.snd x) * w.val.snd x) +
        α * inner ℝ a.val.snd w.val.snd
    (∀ᵐ t ∂m, ∀ w, F t w = B t (u t) w) →
    (∀ᵐ t ∂m, ∀ w, G t w = B t (v t) w) →
    ∀ᵐ t ∂m, 0 ≤ (F t - G t) (u t - v t) := by
  intro m B hF hG
  let μ := spatialMeasure D
  let η : Measure ℝ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμη : μ.prod η ≤ (volume : Measure (Point n)) :=
    (Measure.prod_restrict D (Ioo b c)).le.trans Measure.restrict_le_self
  let Φ := shiftedField A background
  have restrictSection {Q : Point n → Prop} (hq : ∀ᵐ z ∂μ.prod η, Q z) :
      ∀ᵐ t ∂m, ∀ᵐ x ∂μ, Q (x,t.val) := by
    exact Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hq))
  have hm := restrictSection (shiftedField_strict_mono p (ν := ν) (Λ := Λ) A hμη background)
  have hgood := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (ae_slab_state_flux_memLp p (ν := ν) (Λ := Λ) hD hDb A
      background hBackground reaction hReactionMeasurable
      hReactionContinuous reactionBound hReactionBound)
  filter_upwards [hF,hG,hm,hgood,restrictSection hReactionMonotone]
    with t hF hG hm hgood hmono
  let x := u t
  let y := v t
  let grad := dd12GradientProjection p hD
  let value := sourceMixedInclusion p hD
  have hΦ (w : MixedGraph p hD) :
      MemLp (fun z => Φ (z,t.val) (grad w z)) p.dual.q μ := (hgood w).1
  have hR (w : MixedGraph p hD) : MemLp (fun z => reaction (z,t.val) (value w z)) 2 μ :=
    (hgood w).2
  have hgrad : (grad (x-y) : Space n → HilbertVec n) =ᵐ[μ] fun z => grad x z - grad y z := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hval : (value (x-y) : Space n → ℝ) =ᵐ[μ] fun z => value x z - value y z := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hd : 0 ≤ (∫ z, inner ℝ (Φ (z,t.val) (grad x z)) (grad (x-y) z) ∂μ) -
      ∫ z, inner ℝ (Φ (z,t.val) (grad y z)) (grad (x-y) z) ∂μ := by
    rw [← integral_sub (Analysis.Internal.integrable_dual_inner p (hΦ x) (Lp.memLp (grad (x-y))))
      (Analysis.Internal.integrable_dual_inner p (hΦ y) (Lp.memLp (grad (x-y))))]
    apply integral_nonneg_of_ae
    filter_upwards [hm,hgrad] with z hm hg
    rw [hg,← inner_sub_left]
    by_cases h : grad x z = grad y z
    · simp [h]
    · exact (hm _ _ h).le
  have hr : 0 ≤ (∫ z, reaction (z,t.val) (value x z) * value (x-y) z ∂μ) -
      ∫ z, reaction (z,t.val) (value y z) * value (x-y) z ∂μ := by
    have hx : Integrable (fun z => reaction (z,t.val) (value x z) * value (x-y) z) μ :=
      (hR x).integrable_mul (Lp.memLp (value (x-y)))
    have hy : Integrable (fun z => reaction (z,t.val) (value y z) * value (x-y) z) μ :=
      (hR y).integrable_mul (Lp.memLp (value (x-y)))
    rw [← integral_sub hx hy]
    apply integral_nonneg_of_ae
    filter_upwards [hmono,hval] with z hm hv
    rw [hv,← sub_mul]
    rcases le_total (value x z) (value y z) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)
  have hmass : 0 ≤ α * inner ℝ (value x) (value (x-y)) -
      α * inner ℝ (value y) (value (x-y)) := by
    rw [← mul_sub,← inner_sub_left,← value.map_sub,real_inner_self_eq_norm_sq]
    exact mul_nonneg hα (sq_nonneg _)
  rw [sub_apply,hF,hG]
  change 0 ≤ B t x (x-y) - B t y (x-y)
  dsimp only [B]
  change 0 ≤ (∫ z, inner ℝ (Φ (z,t.val) (grad x z)) (grad (x-y) z) ∂μ) +
    (∫ z, reaction (z,t.val) (value x z) * value (x-y) z ∂μ) +
    α * inner ℝ (value x) (value (x-y)) -
    ((∫ z, inner ℝ (Φ (z,t.val) (grad y z)) (grad (x-y) z) ∂μ) +
    (∫ z, reaction (z,t.val) (value y z) * value (x-y) z ∂μ) +
    α * inner ℝ (value y) (value (x-y)))
  linarith only [hd,hr,hmass]

/-- Dividing the actual-time cell equation of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) by its positive width gives the literal dual averages. -/
private theorem uniform_cell_slope_add_average_of_time_slice_eq {H V : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N) (k : Fin N)
    (J : H →L[ℝ] StrongDual ℝ V) (u g : H)
    (B F : Time b c → StrongDual ℝ V)
    (hB : Integrable B (timeSliceMeasure (uniformTime hbc hN k.castSucc)
      (uniformTime hbc hN k.succ)))
    (hF : Integrable F (timeSliceMeasure (uniformTime hbc hN k.castSucc)
      (uniformTime hbc hN k.succ))) :
    let m := timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)
    (∀ w : V, J (u-g) w + (∫ t, B t w ∂m) = ∫ t, F t w ∂m) →
    (uniformStep b c N)⁻¹ • J (u-g) + uniformTimeAverage hbc hN B k =
      uniformTimeAverage hbc hN F k := by
  intro m he
  ext w
  let L := ContinuousLinearMap.apply ℝ ℝ w
  simp only [add_apply,smul_apply,smul_eq_mul,uniformTimeAverage]
  change (uniformStep b c N)⁻¹ * J (u-g) w + (uniformStep b c N)⁻¹ * L (∫ t, B t ∂m)
    = (uniformStep b c N)⁻¹ * L (∫ t, F t ∂m)
  rw [← L.integral_comp_comm hB,← L.integral_comp_comm hF,← mul_add]
  exact congrArg ((uniformStep b c N)⁻¹ * ·) (he w)

/-- The physical open cell has the same time measure as the image of the
subtype cell in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem map_time_slice_measure_subtype_val {b c : ℝ} (s z : ClosedTime b c) :
    Measure.map (Subtype.val : Time b c → ℝ) (timeSliceMeasure s z) =
      volume.restrict (Ioo s.val z.val) := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA]
  change (timeMeasure b c).restrict (timeSlice s z) (Subtype.val ⁻¹' A) = _
  rw [Measure.restrict_apply (measurable_subtype_coe hA), Measure.restrict_apply hA]
  rw [show (Subtype.val ⁻¹' A) ∩ timeSlice s z =
      Subtype.val ⁻¹' (A ∩ Ioc s.val z.val) by rfl]
  have hA' : MeasurableSet (A ∩ Ioc s.val z.val) := hA.inter measurableSet_Ioc
  rw [← Measure.map_apply measurable_subtype_coe hA',
    Equation.Internal.LocalEnergy.Weak.map_timeMeasure,
    Measure.restrict_apply hA']
  have hset : Ioc s.val z.val =ᵐ[(volume : Measure ℝ)] Ioo s.val z.val := Ioo_ae_eq_Ioc.symm
  calc
    volume ((A ∩ Ioc s.val z.val) ∩ Ioo b c) =
        volume ((A ∩ Ioo s.val z.val) ∩ Ioo b c) :=
      measure_congr (by
        filter_upwards [hset] with y hy
        simp only [mem_inter_iff, hy])
    _ = volume (A ∩ Ioo s.val z.val) := by
      rw [inter_eq_left.mpr]
      exact inter_subset_right.trans (Ioo_subset_Ioo s.property.1 z.property.2)

set_option maxHeartbeats 1500000 in
/-- The averaged nonlinear dual on a physical time cell of `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) is the averaged load minus the actual slope. -/
private theorem uniform_cell_slope_add_physical_dual_average {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n) [IsPStructure p ν Λ A]
    {N : ℕ} (hN : 0 < N) (k : Fin N)
    (background : VectorField n) (hBackground : MemLp background p.q
      (cylinderMeasure D (uniformTime hbc hN k.castSucc).val (uniformTime hbc hN k.succ).val))
    (reaction : Point n → ℝ → ℝ)
    (hReactionMeasurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
      (cylinderMeasure D (uniformTime hbc hN k.castSucc).val (uniformTime hbc hN k.succ).val))
    (hReactionContinuous : ∀ᵐ z ∂(cylinderMeasure D (uniformTime hbc hN k.castSucc).val
      (uniformTime hbc hN k.succ).val), Continuous (reaction z))
    (reactionBound : ℝ)
    (hReactionBound : ∀ᵐ z ∂(cylinderMeasure D (uniformTime hbc hN k.castSucc).val
      (uniformTime hbc hN k.succ).val), ∀ s, |reaction z s| ≤ reactionBound)
    (source : Point n → ℝ) (hSource : MemLp source 2 (cylinderMeasure D (uniformTime hbc hN k.castSucc).val (uniformTime hbc hN k.succ).val))
    (vectorLoad : VectorField n) (hVectorLoad : MemLp vectorLoad p.dual.q (cylinderMeasure D (uniformTime hbc hN k.castSucc).val (uniformTime hbc hN k.succ).val)) (α : ℝ)
    (QG : V →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D))
    (j : V →L[ℝ] ValueLp D)
    (u g : ValueLp D) (v : V) (hu : u = j v)
    (B F : Time b c → StrongDual ℝ V)
    (hB : Integrable B (timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)))
    (hF : Integrable F (timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)))
    (hBF : ∀ᵐ t ∂timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ),
      ∀ w : V,
        (B t w = (∫ x in D, inner ℝ
          (shiftedField A background (x,t.val) (QG v x))
          (QG w x)) + (∫ x in D, reaction (x,t.val) (j v x) * j w x)
          + α * inner ℝ (j v) (j w)) ∧
        (F t w = (∫ x in D, inner ℝ (vectorLoad (x,t.val)) (QG w x)) +
          ∫ x in D, source (x,t.val) * j w x))
    (hrow : ∀ w : V,
      let I := D ×ˢ Ioo (uniformTime hbc hN k.castSucc).val (uniformTime hbc hN k.succ).val
      inner ℝ (u - g) (j w) +
        (∫ z in I, inner ℝ (shiftedField A background z (QG v z.1))
          (QG w z.1)) +
        (∫ z in I, reaction z (j v z.1) * j w z.1) +
        (α * uniformStep b c N) * inner ℝ u (j w) =
        (∫ z in I, inner ℝ (vectorLoad z) (QG w z.1)) +
        ∫ z in I, source z * j w z.1) :
    (uniformStep b c N)⁻¹ • hToDual j (u-g) +
      uniformTimeAverage hbc hN B k = uniformTimeAverage hbc hN F k := by
  apply uniform_cell_slope_add_average_of_time_slice_eq hbc hN k (hToDual j) u g B F hB hF
  intro w
  rw [hToDual_apply]
  let l := uniformTime hbc hN k.castSucc
  let r := uniformTime hbc hN k.succ
  let I := D ×ˢ Ioo l.val r.val
  let m := timeSliceMeasure l r
  let : IsFiniteMeasure m := by
    dsimp only [m, timeSliceMeasure]
    infer_instance
  let τ := uniformStep b c N
  let μ := spatialMeasure D
  let η : Measure ℝ := volume.restrict (Ioo l.val r.val)
  let μ₀ := cylinderMeasure D l.val r.val
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ₀ := inferInstanceAs (IsFiniteMeasure (μ.prod η))
  have hmass : m.real univ = τ := by
    rw [FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ l r
      (uniformTime_castSucc_lt_succ hbc hN k).le]
    exact FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbc hN k
  have hμ : μ₀ ≤ (volume : Measure (Point n)) :=
    (Measure.prod_restrict D (Ioo l.val r.val)).le.trans Measure.restrict_le_self
  have hlp : volume.restrict I = μ₀ := (Measure.prod_restrict _ _).symm
  have hmap : Measure.map (Subtype.val : Time b c → ℝ) m = η := map_time_slice_measure_subtype_val l r
  let G (z : Point n) := QG v z.1
  let W (z : Point n) := QG w z.1
  let q (z : Point n) := j w z.1
  let S (z : Point n) := inner ℝ (shiftedField A background z (G z)) (W z)
  let R (z : Point n) := reaction z (j v z.1) * q z
  let L (z : Point n) := inner ℝ (vectorLoad z) (W z)
  let Q (z : Point n) := source z * q z
  have hG : MemLp G p.q μ₀ := (Lp.memLp (QG v)).comp_fst η
  have hW : MemLp W p.q μ₀ := (Lp.memLp (QG w)).comp_fst η
  have hq : MemLp q 2 μ₀ := (Lp.memLp (j w)).comp_fst η
  have hS : Integrable S μ₀ := Analysis.Internal.integrable_dual_inner p
    (memLp_shiftedField p (ν := ν) (Λ := Λ) A hμ background hBackground hG) hW
  have hr : MemLp (fun z : Point n => reaction z (j v z.1)) 2 μ₀ :=
    Analysis.Internal.memLp_superposition hReactionMeasurable hReactionContinuous
      hReactionBound (((Lp.memLp (j v)).comp_fst η).aestronglyMeasurable) 2
  have hR : Integrable R μ₀ := hr.integrable_mul hq
  have hL : Integrable L μ₀ := Analysis.Internal.integrable_dual_inner p hVectorLoad hW
  have hQ : Integrable Q μ₀ := hSource.integrable_mul hq
  have hs (f : Point n → ℝ) (hf : Integrable f μ₀) :
      ∀ᵐ t ∂m, Integrable (fun x => f (x,t.val)) μ := by
    have hreal : ∀ᵐ t : ℝ ∂Measure.map (Subtype.val : Time b c → ℝ) m,
        Integrable (fun x => f (x,t)) μ := by
      rw [hmap]
      exact hf.prod_left_ae
    exact (MeasurableEmbedding.subtype_coe
      (measurableSet_Ioo : MeasurableSet (Ioo b c))).ae_map_iff.mp hreal
  have hb : ∀ᵐ t ∂m, B t w = (∫ x in D, (S + R) (x,t.val)) + α * inner ℝ u (j w) := by
    filter_upwards [hBF,hs S hS,hs R hR] with t ht hs hr
    have he : (∫ x in D, (S + R) (x,t.val)) =
        (∫ x in D, S (x,t.val)) + ∫ x in D, R (x,t.val) := integral_add hs hr
    rw [he,hu]
    exact (ht w).1
  have hf : ∀ᵐ t ∂m, F t w = ∫ x in D, (L + Q) (x,t.val) := by
    filter_upwards [hBF,hs L hL,hs Q hQ] with t ht hl hq
    have he : (∫ x in D, (L + Q) (x,t.val)) =
        (∫ x in D, L (x,t.val)) + ∫ x in D, Q (x,t.val) := integral_add hl hq
    rw [he]
    exact (ht w).2
  have hBS : Integrable (fun t : ℝ => ∫ x in D, (S+R) (x,t)) η :=
    (hS.add hR).integral_prod_right
  have hBS' : Integrable (fun t : Time b c => ∫ x in D, (S+R) (x,t.val)) m := by
    rw [← hmap] at hBS
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp hBS
  rw [integral_congr_ae hb,integral_congr_ae hf,integral_add hBS' (integrable_const _),
    integral_const,smul_eq_mul,hmass,
    integral_time_slice_eq_cell_product l r (uniformTime_castSucc_lt_succ hbc hN k).le _ (hS.add hR),
    integral_time_slice_eq_cell_product l r (uniformTime_castSucc_lt_succ hbc hN k).le _ (hL.add hQ)]
  change inner ℝ (u-g) (j w) + ((∫ z in I, S z + R z) + τ * (α * inner ℝ u (j w))) =
    ∫ z in I, L z + Q z
  have hSR : (∫ z in I, S z + R z) = (∫ z in I, S z) + ∫ z in I, R z :=
    integral_add (hlp ▸ hS) (hlp ▸ hR)
  have hLQ : (∫ z in I, L z + Q z) = (∫ z in I, L z) + ∫ z in I, Q z :=
    integral_add (hlp ▸ hL) (hlp ▸ hQ)
  rw [hSR,hLQ]
  have he := hrow w
  change inner ℝ (u-g) (j w) + (∫ z in I, S z) + (∫ z in I, R z) +
    α * τ * inner ℝ u (j w) = (∫ z in I, L z) + ∫ z in I, Q z at he
  calc
    _ = inner ℝ (u-g) (j w) + (∫ z in I, S z) + (∫ z in I, R z) +
        α * τ * inner ℝ u (j w) := by ring
    _ = _ := he



open FunctionSpaces.Internal.Evolution.AbstractEnergy (existsUnique_energy_path integral_inner_mul_deriv_boundary_C1)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative sourceUniformCellAverageLp)

private theorem exists_mixed_energy_path {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (S : Time b c → MixedGraph p hD) (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hS : MemLp S p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hH : MemLp (fun t => sourceMixedInclusion p hD (S t)) ⊤ (timeMeasure b c))
    (hweak : ∀ (v : MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b c →
      (∫ t : Time b c, inner ℝ (sourceMixedInclusion p hD (S t)) (sourceMixedInclusion p hD v) *
        deriv φ t.val ∂timeMeasure b c) = -(∫ t : Time b c, d t v * φ t.val ∂timeMeasure b c)) :
    ∃ P : HPath D b c,
      (∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (S t) = P.interior t) ∧
      HasDD2GraphDerivative p hD P d ∧
      (∀ s t : ClosedTime b c, s ≤ t →
        (‖P t‖ ^ 2 - ‖P s‖ ^ 2) / 2 = ∫ τ, d τ (S τ) ∂timeSliceMeasure s t) := by
  obtain ⟨P, ⟨hP, _, htest, henergy, _⟩, _⟩ :=
    @existsUnique_energy_path (MixedGraph p hD) (ValueLp D)
      (mixedGraph_normedAddCommGroup p hD) (mixedGraph_timeNormedSpace p hD)
      inferInstance inferInstance b c inferInstance
      (sourceMixedInclusion p hD) (sourceMixedInclusion_injective p hD)
      (sourceMixedInclusion_dense p hD hDb) hbc p S d hS hd hH hweak
  refine ⟨P, hP, ⟨htest⟩, fun s t hst => ?_⟩
  rw [← henergy s t hst]
  ring

private theorem tendsto_affine_sub_step_l2 {n : ℕ} {D : Set (Space n)}
    {b c : ℝ} (hbc : b < c)
    (knots : (N : ℕ) → Fin ((N + 1) + 1) → ValueLp D) (A J : ℝ)
    (hA : ∀ N k, ‖knots N k‖ ^ 2 ≤ A)
    (hJ : ∀ N, (∑ k : Fin (N + 1), ‖knots N k.succ - knots N k.castSucc‖ ^ 2) ≤ J) :
    Tendsto (fun N => eLpNorm
      (fun t : Time b c =>
        affineProfile hbc (Nat.succ_pos N) (knots N) (Time.toClosed t) -
        uniformStepProfile hbc (Nat.succ_pos N) (fun k => knots N k.succ) t)
      2 (timeMeasure b c)) atTop (𝓝 0) := by
  simpa only [ENNReal.ofReal_ofNat] using
    Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero
      hbc knots A J hA hJ 2 (by norm_num)

private theorem mixed_energy_path_endpoints_of_smooth {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (P : HPath D b c)
    (d : Time b c → StrongDual ℝ (MixedGraph p hD)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hder : HasDD2GraphDerivative p hD P d) (g₀ g₁ : ValueLp D)
    (hboundary : ∀ (v : MixedGraph p hD) (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η →
      (∫ t : Time b c, inner ℝ (P.interior t) (sourceMixedInclusion p hD v) * deriv η t.val ∂timeMeasure b c) =
        inner ℝ g₁ (sourceMixedInclusion p hD v) * η c -
          inner ℝ g₀ (sourceMixedInclusion p hD v) * η b -
          ∫ t : Time b c, d t v * η t.val ∂timeMeasure b c) :
    P (initialTime hbc) = g₀ ∧ P (terminalTime hbc) = g₁ := by
  have actual v η (hη : ContDiffOn ℝ 1 η (Icc b c)) :=
    @integral_inner_mul_deriv_boundary_C1 (MixedGraph p hD) (ValueLp D)
      (mixedGraph_normedAddCommGroup p hD) (mixedGraph_timeNormedSpace p hD)
      inferInstance inferInstance inferInstance
      (sourceMixedInclusion p hD) (sourceMixedInclusion_injective p hD)
      (sourceMixedInclusion_dense p hD hDb) b c hbc p P d hd hder.test v η hη
  have hterminal (v : MixedGraph p hD) :
      inner ℝ (P (terminalTime hbc)) (sourceMixedInclusion p hD v) =
        inner ℝ g₁ (sourceMixedInclusion p hD v) := by
    have hη : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t - b) := contDiff_id.sub contDiff_const
    have he := (actual v _ (hη.of_le (by simp)).contDiffOn).symm.trans (hboundary v _ hη)
    simp only [sub_self, mul_zero, sub_zero] at he
    exact mul_right_cancel₀ (sub_pos.mpr hbc).ne' (sub_left_inj.mp he)
  have hinit (v : MixedGraph p hD) :
      inner ℝ (P (initialTime hbc)) (sourceMixedInclusion p hD v) =
        inner ℝ g₀ (sourceMixedInclusion p hD v) := by
    have hη : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ)) := contDiff_const
    have he := (actual v _ (hη.of_le (by simp)).contDiffOn).symm.trans (hboundary v _ hη)
    simp only [mul_one, hterminal v] at he
    exact sub_right_inj.mp (sub_left_inj.mp he)
  constructor
  · apply ext_inner_right ℝ
    intro h
    exact (sourceMixedInclusion_dense p hD hDb).induction_on h
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) hinit
  · apply ext_inner_right ℝ
    intro h
    exact (sourceMixedInclusion_dense p hD hDb).induction_on h
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) hterminal

private theorem hilbert_bidouble_surjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro F
  let R := InnerProductSpace.toDual ℝ H
  let g := R.symm (F.comp R.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨g, ContinuousLinearMap.ext fun L => ?_⟩
  obtain ⟨x,rfl⟩ := R.surjective L
  change inner ℝ x g = F (R x)
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The uniform pivot bound in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) survives weak Bochner convergence. The closed convex constraint is pointwise
almost everywhere. -/
private theorem ae_norm_le_of_weak_time_lp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {b c : ℝ} (p : Exponent)
    (u : ℕ → Lp H p.q (timeMeasure b c)) (v : Lp H p.q (timeMeasure b c))
    (hweak : ∀ L : StrongDual ℝ (Lp H p.q (timeMeasure b c)),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L v))) (M : ℝ)
    (hu : ∀ j, ∀ᵐ t ∂timeMeasure b c, ‖u j t‖ ≤ M) :
    ∀ᵐ t ∂timeMeasure b c, ‖v t‖ ≤ M := by
  let S : Set (Lp H p.q (timeMeasure b c)) := {w | ∀ᵐ t ∂timeMeasure b c, ‖w t‖ ≤ M}
  have hclosed : IsClosed S := IsSeqClosed.isClosed (by
    intro w x hw hx
    obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    have hm : ∀ᵐ t ∂timeMeasure b c, ∀ j, ‖w (σ j) t‖ ≤ M :=
      ae_all_iff.mpr fun j => hw (σ j)
    filter_upwards [hσ, hm] with t ht ht'
    exact le_of_tendsto ht.norm (Eventually.of_forall ht'))
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    filter_upwards [hx,hy,Lp.coeFn_smul a x,Lp.coeFn_smul b y,Lp.coeFn_add (a • x) (b • y)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₅,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply]
    calc
      _ ≤ ‖a • x t‖ + ‖b • y t‖ := norm_add_le _ _
      _ ≤ a*M + b*M := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  change v ∈ S
  by_contra hv
  obtain ⟨L, α, hL, hvL⟩ := geometric_hahn_banach_closed_point hconv hclosed hv
  exact hvL.not_ge (le_of_tendsto (hweak L) (Eventually.of_forall fun j => (hL (u j) (hu j)).le))

/-- Weak limits of the mixed states, derivative slopes and actual terminal knots are extracted on a
single subsequence in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_mixed_mesh_weak_limits {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {b c : ℝ} (hbc : b < c) (p : Exponent)
    (S : ℕ → Lp V p.q (timeMeasure b c))
    (d : ℕ → Lp (StrongDual ℝ V) p.dual.q (timeMeasure b c))
    (terminal : ℕ → H)
    (hS : ∃ C : ℝ, ∀ k, ‖S k‖ ≤ C)
    (hd : ∃ C : ℝ, ∀ k, ‖d k‖ ≤ C)
    (ht : ∃ C : ℝ, ∀ k, ‖terminal k‖ ≤ C) :
    ∃ (s : Lp V p.q (timeMeasure b c)) (e : Lp (StrongDual ℝ V) p.dual.q (timeMeasure b c))
      (g : H) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b c)),
        Tendsto (fun k => L (S (σ k))) atTop (𝓝 (L s))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (timeMeasure b c)),
        Tendsto (fun k => L (d (σ k))) atTop (𝓝 (L e))) ∧
      ∀ L : StrongDual ℝ H, Tendsto (fun k => L (terminal (σ k))) atTop (𝓝 (L g)) := by
  obtain ⟨s,σ,hσ,_,hs,_⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence hbc p href S hS
  obtain ⟨e,τ,hτ,_,he,_⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence hbc p.dual
      (Analysis.Internal.inclusionInDoubleDual_surjective_strongDual href)
      (fun k => d (σ k)) ⟨hd.choose, fun k => hd.choose_spec (σ k)⟩
  obtain ⟨g,ρ,hρ,hg,_⟩ :=
    Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hilbert_bidouble_surjective
      (fun k => terminal (σ (τ k))) ⟨ht.choose, fun k => ht.choose_spec (σ (τ k))⟩
  refine ⟨s,e,g,σ ∘ τ ∘ ρ,hσ.comp (hτ.comp hρ),?_,?_,hg⟩
  · intro L
    exact (hs L).comp (hτ.comp hρ).tendsto_atTop
  · intro L
    exact (he L).comp hρ.tendsto_atTop

open FunctionSpaces.Internal (sourceMixedAdjoint)
set_option maxHeartbeats 1500000 in
/-- The boundary identity for the affine pivot knots of `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) holds on the mixed graph and includes the arbitrary initial Hilbert
datum. -/
private theorem integral_inner_mixed_affine_mul_deriv_boundary {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N)
    (knots : Fin (N + 1) → ValueLp D) (v : MixedGraph p hD)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    let j := sourceMixedInclusion p hD
    let J := sourceMixedAdjoint p hD
    (∫ t, inner ℝ (HPath.interior (FunctionSpaces.Internal.Evolution.affinePath hbc hN knots) t) (j v) * deriv φ t.val ∂timeMeasure b c) =
      inner ℝ (knots (Fin.last N)) (j v) * φ c - inner ℝ (knots 0) (j v) * φ b -
      ∫ t, (uniformStepProfile hbc hN
        (fun k => (uniformStep b c N)⁻¹ • J (knots k.succ - knots k.castSucc)) t) v *
          φ t.val ∂timeMeasure b c := by
  dsimp only
  simp_rw [HPath.interior, inner_affinePath]
  rw [integral_affineProfile_mul_deriv_boundary hbc hN (fun k =>
    inner ℝ (knots k) (sourceMixedInclusion p hD v)) φ hφ]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [uniformStepProfile_apply, smul_apply, smul_eq_mul]
  change ((uniformStep b c N)⁻¹ * (_ - _)) * φ t.val =
    ((uniformStep b c N)⁻¹ * inner ℝ (_ - _) (sourceMixedInclusion p hD v)) * φ t.val
  rw [inner_sub_left]

/-- Test the weak Bochner dual limit against one vector and a smooth time
observation in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem tendsto_integral_dual_eval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b c : ℝ} (q : Exponent) (d : ℕ → Lp (StrongDual ℝ V) q.q (timeMeasure b c))
    (e : Lp (StrongDual ℝ V) q.q (timeMeasure b c))
    (hweak : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) q.q (timeMeasure b c)),
      Tendsto (fun j => L (d j)) atTop (𝓝 (L e))) (v : V) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun j => ∫ t, d j t v * φ t.val ∂timeMeasure b c) atTop
      (𝓝 (∫ t, e t v * φ t.val ∂timeMeasure b c)) := by
  have h := hweak (FunctionSpaces.Internal.Evolution.compactTimeObservation (b := b) (T := c)
    q (ContinuousLinearMap.apply ℝ ℝ v) φ hφ)
  simpa only [FunctionSpaces.Internal.Evolution.compactTimeObservation_apply,
    ContinuousLinearMap.apply_apply] using h

set_option maxHeartbeats 3000000 in
/-- The affine boundary passage in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) needs only convergence of the tested total slopes. -/
private theorem mixed_boundary_of_mesh_limits_of_tested_slopes {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    (knots : ∀ N : ℕ, Fin (N + 2) → ValueLp D) (g₀ g₁ : ValueLp D)
    (states : ∀ N : ℕ, Fin (N + 1) → MixedGraph p hD)
    (hinit : ∀ N, knots N 0 = g₀)
    (hstate : ∀ N k, sourceMixedInclusion p hD (states N k) = knots N k.succ)
    (S : ℕ → Lp (MixedGraph p hD) p.q (timeMeasure b c))
    (hS : ∀ N, (S N : Time b c → MixedGraph p hD) =ᵐ[timeMeasure b c]
      uniformStepProfile hbc (Nat.succ_pos N) (states N))
    (s : Lp (MixedGraph p hD) p.q (timeMeasure b c))
    (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hSwe : ∀ L : StrongDual ℝ (Lp (MixedGraph p hD) p.q (timeMeasure b c)),
      Tendsto (fun j => L (S (σ j))) atTop (𝓝 (L s)))
    (hg : ∀ L : StrongDual ℝ (ValueLp D),
      Tendsto (fun j => L (knots (σ j) (Fin.last (σ j+1)))) atTop (𝓝 (L g₁)))
    (B J : ℝ) (hB : ∀ N k, ‖knots N k‖ ^ 2 ≤ B)
    (hJ : ∀ N, (∑ k : Fin (N+1), ‖knots N k.succ - knots N k.castSucc‖ ^ 2) ≤ J)
    (v : MixedGraph p hD) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (he₁ : Tendsto (fun i => ∫ t, uniformStepProfile hbc (Nat.succ_pos (σ i))
      (fun k => (uniformStep b c (σ i+1))⁻¹ • sourceMixedAdjoint p hD
        (knots (σ i) k.succ - knots (σ i) k.castSucc)) t v * φ t.val ∂timeMeasure b c)
      atTop (𝓝 (∫ t, e t v * φ t.val ∂timeMeasure b c))) :
    let j := sourceMixedInclusion p hD
    (∫ t, inner ℝ (j (s t)) (j v) * deriv φ t.val ∂timeMeasure b c) =
      inner ℝ g₁ (j v) * φ c - inner ℝ g₀ (j v) * φ b -
        ∫ t, e t v * φ t.val ∂timeMeasure b c := by
  let m := timeMeasure b c
  let j := sourceMixedInclusion p hD
  let L : ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip (j v)
  have hc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hs₀ := hSwe (FunctionSpaces.Internal.Evolution.compactTimeObservation (b := b) (T := c)
    p (L.comp j) (deriv φ) hc)
  simp only [FunctionSpaces.Internal.Evolution.compactTimeObservation_apply] at hs₀
  let A (N : ℕ) (t : Time b c) := HPath.interior (FunctionSpaces.Internal.Evolution.affinePath hbc (Nat.succ_pos N) (knots N)) t
  let R (N : ℕ) := uniformStepProfile hbc (Nat.succ_pos N) (fun k => knots N k.succ)
  let dN (N : ℕ) := uniformStepProfile hbc (Nat.succ_pos N)
    (fun k => (uniformStep b c (N+1))⁻¹ • sourceMixedAdjoint p hD (knots N k.succ - knots N k.castSucc))
  have hs₁ :
      Tendsto (fun i => ∫ t, L (R (σ i) t) * deriv φ t.val ∂m) atTop
        (𝓝 (∫ t, L (j (s t)) * deriv φ t.val ∂m)) := by
    refine hs₀.congr fun i => integral_congr_ae ?_
    filter_upwards [hS (σ i)] with t ht
    dsimp only [ContinuousLinearMap.comp_apply,R]
    rw [ht,uniformStepProfile_apply, uniformStepProfile_apply,hstate]
  have hGap (N : ℕ) : MemLp (A N - R N) 2 m :=
    Existence.Internal.Evolution.memLp_affineProfile_sub_step hbc (Nat.succ_pos N) (knots N) 2
  have hgap : Tendsto (fun N => eLpNorm (A N - R N) 2 m) atTop (𝓝 0) :=
    tendsto_affine_sub_step_l2 hbc knots B J hB hJ
  let gap (N : ℕ) := (hGap N).toLp (A N - R N)
  have hgapt : Tendsto gap atTop (𝓝 0) := by
    have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun N => A N - R N) hGap 0 MemLp.zero).mpr
      (by simpa only [sub_zero] using hgap)
    simpa only [MemLp.toLp_zero] using hh
  have hη : MemLp (fun t : Time b c => deriv φ t.val • j v) 2 m :=
    FunctionSpaces.Internal.Evolution.memLp_time_restriction (hc.smul continuous_const) 2
  let η := hη.toLp _
  let M := (innerSL ℝ).flip η
  have hM (N : ℕ) : M (gap N) = ∫ t, L ((A N - R N) t) * deriv φ t.val ∂m := by
    change inner ℝ (gap N) η = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hGap N).coeFn_toLp, hη.coeFn_toLp] with t ht hs
    change inner ℝ (gap N t) (η t) = _
    rw [ht, hs, real_inner_smul_right, mul_comm]
    rfl
  have hgapObs : Tendsto (fun k => ∫ t, L ((A (σ k)-R (σ k)) t) * deriv φ t.val ∂m)
      atTop (𝓝 0) := by
    have hObs := (M.continuous.tendsto 0).comp (hgapt.comp hσ.tendsto_atTop)
    change Tendsto (fun k => M (gap (σ k))) atTop (𝓝 (M 0)) at hObs
    rw [map_zero] at hObs
    exact hObs.congr fun k => hM (σ k)
  have hleft : Tendsto (fun i => ∫ t, L (A (σ i) t) * deriv φ t.val ∂m) atTop
      (𝓝 (∫ t, L (j (s t)) * deriv φ t.val ∂m)) := by
    refine (by simpa only [zero_add] using hgapObs.add hs₁ : Tendsto
      (fun i => (∫ t, L ((A (σ i)-R (σ i)) t) * deriv φ t.val ∂m) +
        ∫ t, L (R (σ i) t) * deriv φ t.val ∂m) atTop _).congr ?_
    intro i
    have hA := Existence.Internal.Evolution.memLp_affineProfile hbc (Nat.succ_pos (σ i)) (knots (σ i)) 2
    have hR := FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbc (Nat.succ_pos (σ i))
      (fun k => (knots (σ i)) k.succ) 2
    have htest := FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := c) hc 2
    have hAi : Integrable (fun t => L (A (σ i) t) * deriv φ t.val) m :=
      (L.comp_memLp' hA).integrable_mul htest
    have hRi : Integrable (fun t => L (R (σ i) t) * deriv φ t.val) m :=
      (L.comp_memLp' hR).integrable_mul htest
    have hsub := integral_sub hAi hRi
    change (∫ t, L (A (σ i) t) * deriv φ t.val - L (R (σ i) t) * deriv φ t.val ∂m) = _ at hsub
    simp only [Pi.sub_apply,map_sub,sub_mul,hsub,sub_add_cancel]
  have hright := ((hg L).mul_const (φ c)).sub_const (L g₀ * φ b) |>.sub he₁
  have hBip (i : ℕ) : (∫ t, L (A (σ i) t) * deriv φ t.val ∂m) =
      L (knots (σ i) (Fin.last (σ i+1))) * φ c - L g₀ * φ b -
      ∫ t, dN (σ i) t v * φ t.val ∂m := by
    have hi := integral_inner_mixed_affine_mul_deriv_boundary p hD hbc (Nat.succ_pos (σ i))
      (knots (σ i)) v φ hφ
    dsimp only at hi
    rw [hinit] at hi
    exact hi
  exact tendsto_nhds_unique hleft (hright.congr fun i => (hBip i).symm)

set_option maxHeartbeats 1000000 in
/-- The weak state and derivative limits of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) inherit the full boundary identity with the original initial knot and the weak
limit of the actual terminal knots. -/
private theorem mixed_boundary_of_mesh_limits {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    (knots : ∀ N : ℕ, Fin (N + 2) → ValueLp D) (g₀ g₁ : ValueLp D)
    (states : ∀ N : ℕ, Fin (N + 1) → MixedGraph p hD)
    (hinit : ∀ N, knots N 0 = g₀)
    (hstate : ∀ N k, sourceMixedInclusion p hD (states N k) = knots N k.succ)
    (S : ℕ → Lp (MixedGraph p hD) p.q (timeMeasure b c))
    (d : ℕ → Lp (StrongDual ℝ (MixedGraph p hD)) p.dual.q (timeMeasure b c))
    (hS : ∀ N, (S N : Time b c → MixedGraph p hD) =ᵐ[timeMeasure b c]
      uniformStepProfile hbc (Nat.succ_pos N) (states N))
    (hd : ∀ N, (d N : Time b c → StrongDual ℝ (MixedGraph p hD)) =ᵐ[timeMeasure b c]
      uniformStepProfile hbc (Nat.succ_pos N)
        (fun k => (uniformStep b c (N+1))⁻¹ • sourceMixedAdjoint p hD (knots N k.succ - knots N k.castSucc)))
    (s : Lp (MixedGraph p hD) p.q (timeMeasure b c))
    (e : Lp (StrongDual ℝ (MixedGraph p hD)) p.dual.q (timeMeasure b c))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hSwe : ∀ L : StrongDual ℝ (Lp (MixedGraph p hD) p.q (timeMeasure b c)),
      Tendsto (fun j => L (S (σ j))) atTop (𝓝 (L s)))
    (hdwe : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (MixedGraph p hD)) p.dual.q (timeMeasure b c)),
      Tendsto (fun j => L (d (σ j))) atTop (𝓝 (L e)))
    (hg : ∀ L : StrongDual ℝ (ValueLp D),
      Tendsto (fun j => L (knots (σ j) (Fin.last (σ j+1)))) atTop (𝓝 (L g₁)))
    (B J : ℝ) (hB : ∀ N k, ‖knots N k‖ ^ 2 ≤ B)
    (hJ : ∀ N, (∑ k : Fin (N+1), ‖knots N k.succ - knots N k.castSucc‖ ^ 2) ≤ J)
    (v : MixedGraph p hD) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    let j := sourceMixedInclusion p hD
    (∫ t, inner ℝ (j (s t)) (j v) * deriv φ t.val ∂timeMeasure b c) =
      inner ℝ g₁ (j v) * φ c - inner ℝ g₀ (j v) * φ b -
        ∫ t, e t v * φ t.val ∂timeMeasure b c := by
  refine mixed_boundary_of_mesh_limits_of_tested_slopes p hD hbc knots g₀ g₁ states hinit hstate
    S hS s (fun t => e t) σ hσ hSwe hg B J hB hJ v φ hφ ?_
  have he₀ := @tendsto_integral_dual_eval (MixedGraph p hD) (mixedGraph_normedAddCommGroup p hD)
    (mixedGraph_timeNormedSpace p hD) b c p.dual (fun i => d (σ i)) e hdwe v φ hφ.continuous
  refine he₀.congr fun i => integral_congr_ae ?_
  filter_upwards [hd (σ i)] with t ht
  change d (σ i) t v * φ t.val = _
  rw [ht]

/-- The weak boundary identity in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) gives one closed Hilbert path with both endpoints and the exact mixed energy
identity. -/
private theorem exists_mixed_energy_path_of_boundary {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (S : Time b c → MixedGraph p hD) (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hS : MemLp S p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hH : MemLp (fun t => sourceMixedInclusion p hD (S t)) ⊤ (timeMeasure b c))
    (g₀ g₁ : ValueLp D)
    (hboundary : ∀ (v : MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      (∫ t, inner ℝ (sourceMixedInclusion p hD (S t)) (sourceMixedInclusion p hD v) *
        deriv φ t.val ∂timeMeasure b c) =
        inner ℝ g₁ (sourceMixedInclusion p hD v) * φ c -
          inner ℝ g₀ (sourceMixedInclusion p hD v) * φ b -
          ∫ t, d t v * φ t.val ∂timeMeasure b c) :
    ∃ P : HPath D b c, P (initialTime hbc) = g₀ ∧ P (terminalTime hbc) = g₁ ∧
      (∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (S t) = P.interior t) ∧
      HasDD2GraphDerivative p hD P d ∧
      ∀ s t : ClosedTime b c, s ≤ t →
        (‖P t‖ ^ 2 - ‖P s‖ ^ 2) / 2 = ∫ τ, d τ (S τ) ∂timeSliceMeasure s t := by
  obtain ⟨P,hP,hder,henergy⟩ := exists_mixed_energy_path p hD hDb hbc S d hS hd hH
    (fun v φ hφ _ hs => by
      have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (hs h).1)
      have hc : φ c = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl c) (hs h).2)
      simpa only [hb,hc,mul_zero,sub_zero,zero_sub] using hboundary v φ hφ)
  obtain ⟨hstart,hend⟩ := mixed_energy_path_endpoints_of_smooth p hD hDb hbc P d hd hder g₀ g₁
    (fun v φ hφ => by
      have h := hboundary v φ hφ
      have he : (∫ t, inner ℝ (sourceMixedInclusion p hD (S t)) (sourceMixedInclusion p hD v) *
          deriv φ t.val ∂timeMeasure b c) =
          ∫ t, inner ℝ (P.interior t) (sourceMixedInclusion p hD v) * deriv φ t.val ∂timeMeasure b c := by
        apply integral_congr_ae
        filter_upwards [hP] with t ht
        simp only [ht]
      exact he.symm.trans h)
  exact ⟨P,hstart,hend,hP,hder,henergy⟩

/-- The diagonal energy bound uses the weak limit of the actual terminal knots. A positive jump or
damping contribution can be dropped on the discrete side of the estimate (forthcoming revision of
arXiv:2610.26466, `thm:coefficient-comparison`). -/
private theorem eventually_diagonal_le_of_weak_terminal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (terminal : ℕ → H) (g g₀ : H)
    (hterminal : Tendsto (fun k => inner ℝ (terminal k) g) atTop (𝓝 (inner ℝ g g)))
    (work diagonal : ℕ → ℝ) (W : ℝ) (hwork : Tendsto work atTop (𝓝 W))
    (henergy : ∀ k, diagonal k ≤ work k + (‖g₀‖ ^ 2 - ‖terminal k‖ ^ 2) / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      diagonal k ≤ W + (‖g₀‖ ^ 2 - ‖g‖ ^ 2) / 2 + ε := by
  intro ε hε
  have hnorm := hterminal
  rw [real_inner_self_eq_norm_sq] at hnorm
  filter_upwards [hwork.eventually (gt_mem_nhds (show W < W + ε / 2 by linarith)),
    hnorm.eventually (lt_mem_nhds (show ‖g‖ ^ 2 - ε / 2 < ‖g‖ ^ 2 by linarith))] with k hk hi
  have hsq := norm_sub_sq_real (terminal k) g
  have hpos := sq_nonneg ‖terminal k - g‖
  linarith only [hk, hi, hsq, hpos, henergy k]

private theorem eq_of_projected_minty_on_submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → StrongDual ℝ X) (E : Submodule ℝ X) (hE : Dense (E : Set X))
    (u : X) (hu : u ∈ E) (b : StrongDual ℝ X)
    (hcont : ∀ v ∈ E, ContinuousAt (fun a : ℝ => B (u - a • v)) 0)
    (states : ℕ → X) (flux : ℕ → StrongDual ℝ X)
    (C D : ℝ) (hstates : ∀ k, ‖states k‖ ≤ C) (hflux : ∀ k, ‖flux k‖ ≤ D)
    (hstate : ∀ L : StrongDual ℝ X, Tendsto (fun k => L (states k)) atTop (𝓝 (L u)))
    (hdual : ∀ v : X, Tendsto (fun k => flux k v) atTop (𝓝 (b v)))
    (project : ℕ → X → X) (image : ℕ → X → StrongDual ℝ X)
    (hp : ∀ v ∈ E, Tendsto (fun k => project k v) atTop (𝓝 v))
    (hi : ∀ v ∈ E, Tendsto (fun k => image k v) atTop (𝓝 (B v)))
    (hmono : ∀ k v, v ∈ E → 0 ≤ (flux k - image k v) (states k - project k v))
    (hdiag : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, flux k (states k) ≤ b u + ε) :
    b = B u := by
  have hvar (v : X) (hv : v ∈ E) : 0 ≤ (b - B v) (u - v) := by
    have h₁ : Tendsto (fun k => flux k (project k v)) atTop (𝓝 (b v)) := by
      have hzero : Tendsto (fun k => flux k (project k v - v)) atTop (𝓝 0) := by
        apply squeeze_zero_norm (fun k => ((flux k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hflux k) (norm_nonneg _)))
        simpa only [sub_self, norm_zero, mul_zero] using ((hp v hv).sub_const v).norm.const_mul D
      simpa only [map_sub, sub_add_cancel, zero_add] using hzero.add (hdual v)
    have h₂ : Tendsto (fun k => image k v (states k)) atTop (𝓝 (B v u)) :=
      Existence.Internal.Replacement.Compactness.tendsto_bilinear_of_strong_weak_of_bound
        (ContinuousLinearMap.id ℝ (StrongDual ℝ X)) (fun k => image k v) states
        (B v) u (hi v hv) hstate C hstates
    have h₃ : Tendsto (fun k => image k v (project k v)) atTop (𝓝 (B v v)) := by
      have happ : Continuous (fun q : StrongDual ℝ X × X => q.1 q.2) :=
        isBoundedBilinearMap_apply.continuous
      exact (happ.tendsto (B v, v)).comp ((hi v hv).prodMk_nhds (hp v hv))
    have hcross := (h₁.add h₂).sub h₃
    have hle (ε : ℝ) (hε : 0 < ε) : b v + B v u - B v v ≤ b u + ε := by
      apply le_of_tendsto hcross
      filter_upwards [hdiag ε hε] with k hk
      have hm := hmono k v hv
      simp only [sub_apply, map_sub] at hm
      linarith only [hk, hm]
    have h := le_of_forall_pos_le_add hle
    simp only [sub_apply, map_sub]
    linarith only [h]
  have hsign (x : X) (hx : x ∈ E) : 0 ≤ (b - B u) x := by
    let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hvE (k : ℕ) : u - s k • x ∈ E := E.sub_mem hu (E.smul_mem _ hx)
    have hlim : Tendsto (fun k => B (u - s k • x)) atTop (𝓝 (B u)) := by
      change Tendsto ((fun a : ℝ => B (u - a • x)) ∘ s) atTop (𝓝 (B u))
      simpa only [zero_smul,sub_zero] using (hcont x hx).tendsto.comp hs
    have hh := ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp
      ((tendsto_const_nhds (x := b)).sub hlim)
    apply ge_of_tendsto hh
    filter_upwards with k
    have hm := hvar (u - s k • x) (hvE k)
    rw [sub_sub_cancel, map_smul, smul_eq_mul] at hm
    have hsk : 0 < s k := by dsimp [s]; positivity
    exact (mul_nonneg_iff_of_pos_left hsk).mp hm
  have heq : EqOn b (B u) E := by
    intro v hv
    have h₁ := hsign v hv
    have h₂ := hsign (-v) (E.neg_mem hv)
    simp only [map_neg, sub_apply] at h₁ h₂
    linarith only [h₁, h₂]
  apply ContinuousLinearMap.ext
  intro v
  exact (heq.closure b.continuous (B u).continuous) (hE v)

private theorem integral_dual_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {F : T → StrongDual ℝ V}
    (hF : Integrable F μ) (w : V) : (∫ t, F t ∂μ) w = ∫ t, F t w ∂μ :=
  ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hF).symm

/-- Time-cell averaging in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466)
can be moved from an actual dual profile to its primal test without changing the paired integral. -/
private theorem integral_average_dual_pairing_eq_integral_average_test {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N)
    (f : Time b c → StrongDual ℝ V) (w : Time b c → V)
    (hf : MemLp f p.dual.q (timeMeasure b c)) (hw : MemLp w p.q (timeMeasure b c)) :
    (∫ t, uniformTimeAverageProfile hbc hN f t (w t) ∂timeMeasure b c) =
      ∫ t, f t (uniformTimeAverageProfile hbc hN w t) ∂timeMeasure b c := by
  let fa := uniformTimeAverage hbc hN f
  let wa := uniformTimeAverage hbc hN w
  let F (t : Time b c) := uniformTimeAverageProfile hbc hN f t (w t)
  let W (t : Time b c) := f t (uniformTimeAverageProfile hbc hN w t)
  have hF : Integrable F (timeMeasure b c) :=
    FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (memLp_uniformStepProfile hbc hN fa p.dual.q) hw
  have hW : Integrable W (timeMeasure b c) :=
    FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf (memLp_uniformStepProfile hbc hN wa p.q)
  change (∫ t, F t ∂timeMeasure b c) = ∫ t, W t ∂timeMeasure b c
  rw [FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbc hN F hF,
    FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbc hN W hW]
  apply Finset.sum_congr rfl
  intro k _
  let s := uniformTime hbc hN k.castSucc
  let z := uniformTime hbc hN k.succ
  let μ := timeSliceMeasure s z
  have hm : μ ≤ timeMeasure b c := Measure.restrict_le_self
  have hs := ae_restrict_mem (μ := timeMeasure b c) (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s z)
  have h₁ : (∫ t, F t ∂μ) = ∫ t, fa k (w t) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with t ht
    have he := FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbc hN fa k t ht
    change (uniformStepProfile hbc hN fa t) (w t) = _
    rw [he]
  have h₂ : (∫ t, W t ∂μ) = ∫ t, f t (wa k) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with t ht
    have he := FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbc hN wa k t ht
    change f t (uniformStepProfile hbc hN wa t) = _
    rw [he]
  rw [h₁,h₂, (fa k).integral_comp_comm ((hw.integrable p.q_one_lt.le).mono_measure hm),
    ← integral_dual_apply ((hf.integrable p.dual.q_one_lt.le).mono_measure hm) (wa k)]
  change ((uniformStep b c N)⁻¹ • (∫ t, f t ∂μ)) (∫ t, w t ∂μ) =
    (∫ t, f t ∂μ) ((uniformStep b c N)⁻¹ • (∫ t, w t ∂μ))
  simp only [smul_apply,map_smul]

private theorem uniform_time_average_profile_uniform_step_profile {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N) (v : Fin N → V) :
    uniformTimeAverageProfile hbc hN (uniformStepProfile hbc hN v) = uniformStepProfile hbc hN v := by
  funext t
  let k := FunctionSpaces.Internal.Evolution.uniformCellIndex hbc hN t
  change (uniformStep b c N)⁻¹ • (∫ τ, uniformStepProfile hbc hN v τ
    ∂timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)) = v k
  rw [FunctionSpaces.Internal.Evolution.integral_uniformStepProfile_cell,smul_smul,
    inv_mul_cancel₀ (uniformStep_pos hbc hN).ne',one_smul]

private theorem integral_average_dual_step_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N)
    (F : Time b c → StrongDual ℝ V) (hF : MemLp F p.dual.q (timeMeasure b c))
    (v : Fin N → V) (h : ∀ᵐ t ∂timeMeasure b c, 0 ≤ F t (uniformStepProfile hbc hN v t)) :
    0 ≤ ∫ t, uniformTimeAverageProfile hbc hN F t (uniformStepProfile hbc hN v t)
      ∂timeMeasure b c := by
  rw [integral_average_dual_pairing_eq_integral_average_test p hbc hN F (uniformStepProfile hbc hN v)
    hF (memLp_uniformStepProfile hbc hN v p.q),uniform_time_average_profile_uniform_step_profile]
  exact integral_nonneg_of_ae h

open Existence.Internal.Resolutivity.Dirichlet (sourceUniformCellAverageLp)

/-- The time-cell projection in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) preserves differences of Bochner classes at the same mesh width. -/
private theorem source_uniform_cell_average_lp_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : Exponent) {b c : ℝ} (hbc : b < c) (N : ℕ)
    (f g : Lp E p.q (timeMeasure b c)) :
    sourceUniformCellAverageLp hbc p.q N (f-g) =
      sourceUniformCellAverageLp hbc p.q N f - sourceUniformCellAverageLp hbc p.q N g := by
  let m := timeMeasure b c
  let hN := Nat.succ_pos N
  let A (u : Lp E p.q m) := uniformTimeAverage hbc hN (fun t => u t)
  let a (u : Lp E p.q m) := uniformStepProfile hbc hN (A u)
  have he (u : Lp E p.q m) :
      sourceUniformCellAverageLp hbc p.q N u =ᵐ[m] a u :=
    (memLp_uniformStepProfile hbc hN _ p.q).coeFn_toLp
  have hc (k : Fin (N+1)) : A (f-g) k = A f k - A g k := by
    let mₖ := timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)
    have h₀ : mₖ ≤ m := Measure.restrict_le_self
    have hf := ((Lp.memLp f).integrable p.q_one_lt.le).mono_measure h₀
    have hg := ((Lp.memLp g).integrable p.q_one_lt.le).mono_measure h₀
    have hsub : (∫ t, (f-g) t ∂mₖ) = ∫ t, f t - g t ∂mₖ :=
      integral_congr_ae (ae_mono h₀ (Lp.coeFn_sub f g))
    change (uniformStep b c (N+1))⁻¹ • (∫ t, (f-g) t ∂mₖ) =
      (uniformStep b c (N+1))⁻¹ • (∫ t, f t ∂mₖ) -
      (uniformStep b c (N+1))⁻¹ • (∫ t, g t ∂mₖ)
    rw [hsub,integral_sub hf hg,smul_sub]
  apply Lp.ext
  filter_upwards [he (f-g),he f,he g,Lp.coeFn_sub (sourceUniformCellAverageLp hbc p.q N f)
    (sourceUniformCellAverageLp hbc p.q N g)] with t h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
  exact hc (FunctionSpaces.Internal.Evolution.uniformCellIndex hbc hN t)

/-- Jensen's estimate for the actual Bochner cell projection in
`thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem norm_source_uniform_cell_average_lp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : Exponent) {b c : ℝ} (hbc : b < c)
    (N : ℕ) (f : Lp E p.q (timeMeasure b c)) :
    ‖sourceUniformCellAverageLp hbc p.q N f‖ ≤ ‖f‖ := by
  let g := uniformTimeAverageProfile hbc (Nat.succ_pos N) (fun t => f t)
  let S := sourceUniformCellAverageLp hbc p.q N f
  have hg : S =ᵐ[timeMeasure b c] g := (memLp_uniformStepProfile hbc (Nat.succ_pos N) _ p.q).coeFn_toLp
  have hp := Existence.Internal.Resolutivity.Dirichlet.uniform_average_profile_power_contraction
    p b c hbc (Nat.succ_pos N) (fun t => f t) (Lp.memLp f)
  change (∫ t, ‖g t‖ ^ p.val ∂timeMeasure b c) ≤ _ at hp
  rw [← integral_congr_ae (hg.mono fun t ht => congrArg (fun x : E => ‖x‖ ^ p.val) ht),
    ← Analysis.Internal.lp_norm_rpow_integral, ← Analysis.Internal.lp_norm_rpow_integral] at hp
  exact (Real.rpow_le_rpow_iff (norm_nonneg S) (norm_nonneg f) p.pos).mp hp

/-- On the meshes in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466),
averaging a strongly convergent family in a finite Bochner norm preserves its limit. -/
private theorem tendsto_source_uniform_cell_average_lp_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : Exponent) {b c : ℝ} (hbc : b < c)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (f : ℕ → Lp E p.q (timeMeasure b c)) (g : Lp E p.q (timeMeasure b c))
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => sourceUniformCellAverageLp hbc p.q (σ j) (f j)) atTop (𝓝 g) := by
  let A (j : ℕ) := sourceUniformCellAverageLp hbc p.q (σ j) (Y := E)
  have hg : Tendsto (fun j => A j g) atTop (𝓝 g) :=
    (Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto p hbc g).comp hσ.tendsto_atTop
  have hu (j : ℕ) : ‖A j (f j) - g‖ ≤ ‖f j-g‖ + ‖A j g - g‖ := by
    have hcontr := norm_source_uniform_cell_average_lp_le p hbc (σ j) (f j-g)
    rw [source_uniform_cell_average_lp_sub] at hcontr
    calc
      _ = ‖(A j (f j) - A j g) + (A j g - g)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hcontr le_rfl)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hu
  simpa only [sub_self,norm_zero,add_zero] using ((hf.sub_const g).norm).add ((hg.sub_const g).norm)

private theorem eq_of_projected_time_minty_on_submodule {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Exponent) {b c : ℝ} :
    let m := timeMeasure b c
    let X := Lp V p.q m
    let Y := Lp (StrongDual ℝ V) p.dual.q m
    letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    let P : Y →L[ℝ] StrongDual ℝ X :=
      (NormedSpace.inclusionInDoubleDual ℝ V).flip.lpPairing m p.dual.q p.q
    ∀ (B : X → Y) (E : Submodule ℝ X), Dense (E : Set X) →
      ∀ (u : X), u ∈ E → ∀ (b₀ : Y),
      (∀ v ∈ E, ContinuousAt (fun a : ℝ => B (u - a • v)) 0) →
      ∀ (S : ℕ → X) (F : ℕ → Y) (C D : ℝ),
      (∀ k, ‖S k‖ ≤ C) → (∀ k, ‖F k‖ ≤ D) →
      (∀ L : StrongDual ℝ X, Tendsto (fun k => L (S k)) atTop (𝓝 (L u))) →
      (∀ L : StrongDual ℝ Y, Tendsto (fun k => L (F k)) atTop (𝓝 (L b₀))) →
      ∀ (project : ℕ → X → X) (image : ℕ → X → Y),
      (∀ v ∈ E, Tendsto (fun k => project k v) atTop (𝓝 v)) →
      (∀ v ∈ E, Tendsto (fun k => image k v) atTop (𝓝 (B v))) →
      (∀ k v, v ∈ E → 0 ≤ P (F k - image k v) (S k - project k v)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, P (F k) (S k) ≤ P b₀ u + ε) →
      b₀ = B u := by
  intro m X Y P B E hE u hu b₀ hc S F C D hS hF hs hf project image hp hi hm hd
  apply FunctionSpaces.Internal.BochnerFoundations.dualLpPairing_injective_of_isFiniteMeasure p
  apply eq_of_projected_minty_on_submodule (fun v => P (B v)) E hE u hu (P b₀)
    (fun v hv => P.continuous.continuousAt.comp (hc v hv)) S (fun k => P (F k)) C (‖P‖ * D) hS
    (fun k => (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hF k) (norm_nonneg _))) hs
    (fun v => hf ((ContinuousLinearMap.apply ℝ ℝ v).comp P)) project (fun k v => P (image k v)) hp
    (fun v hv => (P.continuous.tendsto (B v)).comp (hi v hv)) ?_ hd
  intro k v hv
  rw [← P.map_sub]
  exact hm k v hv

/-- Comparison profiles with essentially bounded pivot values form a submodule of the Bochner graph
in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private def boundedPivotSubmodule {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b c : ℝ} (p : Exponent) (J : V →L[ℝ] H) :
    Submodule ℝ (Lp V p.q (timeMeasure b c)) where
  carrier := {u | MemLp (fun t => J (u t)) ⊤ (timeMeasure b c)}
  zero_mem' := by
    refine (memLp_top_const (μ := timeMeasure b c) (0 : H)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero V p.q (timeMeasure b c)] with t ht
    simp only [ht,Pi.zero_apply,map_zero]
  add_mem' := by
    intro u v hu hv
    refine (hu.add hv).ae_eq ?_
    filter_upwards [Lp.coeFn_add u v] with t ht
    simp only [ht,Pi.add_apply,map_add]
  smul_mem' := by
    intro a u hu
    refine (hu.const_smul a).ae_eq ?_
    filter_upwards [Lp.coeFn_smul a u] with t ht
    simp only [ht,Pi.smul_apply,map_smul]

/-- The comparison subspace of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) consists of profiles whose pivot is essentially bounded. -/
private theorem mem_bounded_pivot_submodule_iff {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b c : ℝ} (p : Exponent) (J : V →L[ℝ] H) (u : Lp V p.q (timeMeasure b c)) :
    u ∈ boundedPivotSubmodule p J ↔ MemLp (fun t => J (u t)) ⊤ (timeMeasure b c) := Iff.rfl

/-- The bounded-pivot comparison profiles in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) are dense in the Bochner graph because they contain the simple profiles. -/
private theorem dense_bounded_pivot_submodule {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b c : ℝ} (p : Exponent) (J : V →L[ℝ] H) :
    Dense (boundedPivotSubmodule p (b := b) (c := c) J : Set (Lp V p.q (timeMeasure b c))) := by
  let m := timeMeasure b c
  apply (Lp.simpleFunc.dense (E := V) (μ := m) p.q_lt_top.ne).mono
  intro u hu
  let w : Lp.simpleFunc V p.q m := ⟨u,hu⟩
  let f := Lp.simpleFunc.toSimpleFunc w
  have h : (Set.range (fun t => J (f t))).Finite := by
    change (Set.range (J ∘ f)).Finite
    rw [Set.range_comp]
    exact f.finite_range.image J
  obtain ⟨M,hM⟩ := h.isBounded.exists_norm_le
  have hm : ∀ t, ‖J (f t)‖ ≤ M := fun t => hM _ (mem_range_self t)
  change MemLp (fun t => J (u t)) ⊤ m
  refine (memLp_top_of_bound (J.continuous.comp_aestronglyMeasurable
    (Lp.simpleFunc.aestronglyMeasurable w)) M (Eventually.of_forall hm)).ae_eq ?_
  exact (Lp.simpleFunc.toSimpleFunc_eq_toFun w).mono fun t ht => congrArg J ht

private theorem integral_cell_average_lp_sub_step_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) (N : ℕ)
    (F G : Lp (StrongDual ℝ V) p.dual.q (timeMeasure b c))
    (v w : Fin (N+1) → V)
    (h : ∀ᵐ t ∂timeMeasure b c, 0 ≤ (F t - G t)
      (uniformStepProfile hbc (Nat.succ_pos N) v t - uniformStepProfile hbc (Nat.succ_pos N) w t)) :
    0 ≤ ∫ t, (sourceUniformCellAverageLp hbc p.dual.q N F t -
      sourceUniformCellAverageLp hbc p.dual.q N G t)
      (uniformStepProfile hbc (Nat.succ_pos N) v t - uniformStepProfile hbc (Nat.succ_pos N) w t)
      ∂timeMeasure b c := by
  let m := timeMeasure b c
  let hN := Nat.succ_pos N
  let C := sourceUniformCellAverageLp hbc p.dual.q N (Y := StrongDual ℝ V)
  let A (t : Time b c) := (F-G) t
  let W (k : Fin (N+1)) := v k - w k
  have hA : MemLp A p.dual.q m := Lp.memLp (F-G)
  have he (t : Time b c) : uniformStepProfile hbc hN W t =
      uniformStepProfile hbc hN v t - uniformStepProfile hbc hN w t := rfl
  have ha : ∀ᵐ t ∂m, 0 ≤ A t (uniformStepProfile hbc hN W t) := by
    filter_upwards [h,Lp.coeFn_sub F G] with t ht h₁
    simpa only [A,h₁,Pi.sub_apply,he] using ht
  have hpos := integral_average_dual_step_nonneg p hbc hN A hA W ha
  have hC : ∀ᵐ t ∂m, C (F-G) t = uniformTimeAverageProfile hbc hN A t :=
    (memLp_uniformStepProfile hbc hN (uniformTimeAverage hbc hN A) p.dual.q).coeFn_toLp
  have hk : C (F-G) = C F - C G := source_uniform_cell_average_lp_sub p.dual hbc N F G
  have hc : ∀ᵐ t ∂m, C (F-G) t = C F t - C G t := by
    rw [hk]
    exact Lp.coeFn_sub _ _
  refine hpos.trans_eq ?_
  apply integral_congr_ae
  filter_upwards [hC,hc] with t ht ht'
  rw [← ht,ht',he]

/-- A bounded Hilbert observation in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) stays essentially bounded on the weak limit of the Bochner graph profiles. -/
private theorem memLp_top_map_of_weak_time_lp {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {b c : ℝ} (p : Exponent)
    (J : V →L[ℝ] H) (u : ℕ → Lp V p.q (timeMeasure b c))
    (v : Lp V p.q (timeMeasure b c)) (M : ℝ)
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b c)),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L v))) (hu : ∀ j, ∀ᵐ t ∂timeMeasure b c, ‖J (u j t)‖ ≤ M) :
    MemLp (fun t => J (v t)) ⊤ (timeMeasure b c) := by
  let m := timeMeasure b c
  let I := J.compLpL p.q m
  have hw (L : StrongDual ℝ (Lp H p.q m)) :
      Tendsto (fun k => L (I (u k))) atTop (𝓝 (L (I v))) := hweak (L.comp I)
  have hi (k : ℕ) : ∀ᵐ t ∂m, ‖I (u k) t‖ ≤ M := by
    filter_upwards [J.coeFn_compLpL (u k),hu k] with t ht hu
    rwa [ht]
  have hv := ae_norm_le_of_weak_time_lp p (fun k => I (u k)) (I v) hw M hi
  refine memLp_top_of_bound (J.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)) M ?_
  filter_upwards [J.coeFn_compLpL v,hv] with t ht hV
  rwa [ht] at hV

private theorem eq_sub_of_averaged_time_minty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    let m := timeMeasure b c
    let X := Lp V p.q m
    let Y := Lp (StrongDual ℝ V) p.dual.q m
    let P N := sourceUniformCellAverageLp hbc p.q N (Y := V)
    let C N := sourceUniformCellAverageLp hbc p.dual.q N (Y := StrongDual ℝ V)
    ∀ (u : X) (e F : Y) (B : X → Y) (E : Submodule ℝ X),
      Dense (E : Set X) → u ∈ E →
      (∀ w ∈ E, ContinuousAt (fun z : ℝ => B (u - z • w)) 0) →
      (∀ w ∈ E, Tendsto (fun j => B (P (σ j) w)) atTop (𝓝 (B w))) →
      ∀ (S : ℕ → X) (d : ℕ → Y) (K K' : ℝ),
      (∀ N, ‖S N‖ ≤ K) → (∀ N, ‖d N‖ ≤ K') →
      (∀ L : StrongDual ℝ X, Tendsto (fun j => L (S (σ j))) atTop (𝓝 (L u))) →
      (∀ L : StrongDual ℝ Y, Tendsto (fun j => L (d (σ j))) atTop (𝓝 (L e))) →
      (∀ N, d N + C N (B (S N)) = C N F) →
      (∀ N w, w ∈ E →
        0 ≤ ∫ t, (C N (B (S N)) t - C N (B (P N w)) t) (S N t - P N w t) ∂m) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (∫ t, (C (σ j) (B (S (σ j)))) t (S (σ j) t) ∂m) ≤
          (∫ t, (F-e) t (u t) ∂m) + ε) →
      e = F - B u := by
  intro m X Y P C u e F B E hE hu hcont hB S d K K' hS hd hs he hbal hmono hdiag
  let f (j : ℕ) := C (σ j) F
  let β (j : ℕ) := C (σ j) (B (S (σ j)))
  have hb (j : ℕ) : β j = f j - d (σ j) := by
    have hh := hbal (σ j)
    change d (σ j) + β j = f j at hh
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hh)
  have hf : Tendsto f atTop (𝓝 F) :=
    (Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto p.dual hbc F).comp hσ.tendsto_atTop
  have hw (L : StrongDual ℝ Y) : Tendsto (fun j => L (β j)) atTop (𝓝 (L (F-e))) := by
    have hL : Tendsto (fun j => L (f j)) atTop (𝓝 (L F)) := (L.continuous.tendsto F).comp hf
    simpa only [hb,map_sub] using hL.sub (he L)
  have hn (j : ℕ) : ‖β j‖ ≤ ‖F‖ + K' := by
    rw [hb]
    exact (norm_sub_le _ _).trans (add_le_add (norm_source_uniform_cell_average_lp_le p.dual hbc _ F)
      (hd _))
  have hcross (w : X) (hwE : w ∈ E) :
      Tendsto (fun j => C (σ j) (B (P (σ j) w))) atTop (𝓝 (B w)) :=
    tendsto_source_uniform_cell_average_lp_of_tendsto p.dual hbc σ hσ _ _ (hB w hwE)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let Q : Y →L[ℝ] StrongDual ℝ X := (NormedSpace.inclusionInDoubleDual ℝ V).flip.lpPairing m p.dual.q p.q
  have hQ (y : Y) (x : X) : Q y x = ∫ t, y t (x t) ∂m :=
    (NormedSpace.inclusionInDoubleDual ℝ V).flip.lpPairing_eq_integral y x
  have hident : F-e = B u := by
    apply eq_of_projected_time_minty_on_submodule p B E hE u hu (F-e) hcont
      (fun j => S (σ j)) β K (‖F‖ + K') (fun j => hS (σ j)) hn hs hw
      (fun j => P (σ j)) (fun j w => C (σ j) (B (P (σ j) w)))
      (fun w _ => (Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto p hbc w).comp
        hσ.tendsto_atTop) hcross ?_ ?_
    · intro j w hw
      change 0 ≤ Q _ _
      rw [hQ]
      convert hmono (σ j) w hw using 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (β j) (C (σ j) (B (P (σ j) w))),
        Lp.coeFn_sub (S (σ j)) (P (σ j) w)] with t h₁ h₂
      rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply]
    · intro ε hε
      change ∀ᶠ j in atTop, Q (β j) (S (σ j)) ≤ Q (F-e) u + ε
      simpa only [hQ] using hdiag ε hε
  apply eq_sub_of_add_eq
  rw [← hident]
  abel

/-- For the tested slopes in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466), the discrete energy lower bound and weak terminal convergence give the nonlinear
diagonal bound on the same Bochner classes. -/
private theorem eventually_time_dual_diagonal_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : Exponent) {b c : ℝ} :
    let m := timeMeasure b c
    let X := Lp V p.q m
    let Y := Lp (StrongDual ℝ V) p.dual.q m
    ∀ (u : X) (F e : Y) (S : ℕ → X) (f d : ℕ → Y)
      (g₀ g₁ : H) (terminal : ℕ → H),
      (∀ L : StrongDual ℝ X, Tendsto (fun j => L (S j)) atTop (𝓝 (L u))) →
      Tendsto f atTop (𝓝 F) →
      Tendsto (fun j => inner ℝ (terminal j) g₁) atTop (𝓝 (inner ℝ g₁ g₁)) →
      (∀ j, (‖terminal j‖ ^ 2 - ‖g₀‖ ^ 2) / 2 ≤ ∫ t, d j t (S j t) ∂m) →
      (∫ t, e t (u t) ∂m) = (‖g₁‖ ^ 2 - ‖g₀‖ ^ 2) / 2 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (∫ t, (f j - d j) t (S j t) ∂m) ≤ (∫ t, (F-e) t (u t) ∂m) + ε := by
  intro m X Y u F e S f d g₀ g₁ terminal hs hf ht hd he
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P : Y →L[ℝ] StrongDual ℝ X := (NormedSpace.inclusionInDoubleDual ℝ V).flip.lpPairing m p.dual.q p.q
  have hp (a : Y) (x : X) : P a x = ∫ t, a t (x t) ∂m :=
    (NormedSpace.inclusionInDoubleDual ℝ V).flip.lpPairing_eq_integral a x
  let W (j : ℕ) := P (f j) (S j)
  let W₀ := P F u
  let a (j : ℕ) := P (f j - d j) (S j)
  have hw : Tendsto W atTop (𝓝 W₀) := by
    simpa only [W,W₀,hp] using FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings m p.q p.dual.q
      S u f F (Or.inr ⟨hs,hf⟩)
  have ha (j : ℕ) : a j ≤ W j + (‖g₀‖ ^ 2 - ‖terminal j‖ ^ 2) / 2 := by
    have hh := hd j
    rw [← hp] at hh
    dsimp only [a,W]
    rw [map_sub,sub_apply]
    linarith only [hh]
  have hW : P (F-e) u = W₀ + (‖g₀‖ ^ 2 - ‖g₁‖ ^ 2) / 2 := by
    rw [map_sub,sub_apply,hp e,he]
    change W₀ - _ = _
    ring
  intro ε hε
  simpa only [a,← hW,hp] using
    eventually_diagonal_le_of_weak_terminal terminal g₁ g₀ ht W a W₀ hw ha ε hε

/-- Paired monotonicity of the time-cell means in `thm:coefficient-comparison` (forthcoming revision
of arXiv:2610.26466) holds for Bochner graph classes represented by step states. -/
private theorem integral_cell_average_lp_sub_nonneg_of_step_profiles {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) (N : ℕ)
    (F G : Lp (StrongDual ℝ V) p.dual.q (timeMeasure b c))
    (s w : Lp V p.q (timeMeasure b c)) (v u : Fin (N+1) → V)
    (hs : (s : Time b c → V) =ᵐ[timeMeasure b c] uniformStepProfile hbc (Nat.succ_pos N) v)
    (hw : (w : Time b c → V) =ᵐ[timeMeasure b c] uniformStepProfile hbc (Nat.succ_pos N) u)
    (hm : ∀ᵐ t ∂timeMeasure b c, 0 ≤ (F t - G t) (s t - w t)) :
    0 ≤ ∫ t, (sourceUniformCellAverageLp hbc p.dual.q N F t -
      sourceUniformCellAverageLp hbc p.dual.q N G t) (s t - w t) ∂timeMeasure b c := by
  have hstep : ∀ᵐ t ∂timeMeasure b c, 0 ≤ (F t - G t)
      (uniformStepProfile hbc (Nat.succ_pos N) v t - uniformStepProfile hbc (Nat.succ_pos N) u t) := by
    filter_upwards [hm,hs,hw] with t ht hs' hw'
    exact ht.trans_eq (congrArg (F t - G t) (congrArg₂ (· - ·) hs' hw'))
  refine (integral_cell_average_lp_sub_step_nonneg p hbc N F G v u hstep).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [hs,hw] with t hs' hw'
  exact congrArg (sourceUniformCellAverageLp hbc p.dual.q N F t -
    sourceUniformCellAverageLp hbc p.dual.q N G t) (congrArg₂ (· - ·) hs'.symm hw'.symm)


open FunctionSpaces.Internal.Evolution.AbstractEnergy
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative sourceUniformCellAverageLp)
private theorem exists_continuous_iterated_shifted_nemytskii {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) {b c : ℝ} (a : VectorField n)
    (ha : MemLp a p.q ((volume.restrict D).prod (volume.restrict (Ioo b c)))) :
    let μ : Measure (Space n) := volume.restrict D
    let m : Measure ℝ := volume.restrict (Ioo b c)
    ∃ (B : Lp (Lp (HilbertVec n) p.q μ) p.q m → Lp (Lp (HilbertVec n) p.dual.q μ) p.dual.q m),
      Continuous B ∧
      (∀ v, ‖B v‖ ≤ shiftedGrowthConstant p Λ * ((eLpNorm a p.q (μ.prod m)).toReal ^ (p.val - 1) + ‖v‖ ^ (p.val - 1))) ∧
      ∀ v, ∀ᵐ t ∂m,
        (B v t : Space n → HilbertVec n) =ᵐ[μ] fun x => shiftedField A a (x,t) (v t x) := by
  let μ : Measure (Space n) := volume.restrict D
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : μ.prod m ≤ (volume : Measure (Point n)) :=
    (Measure.prod_restrict D (Ioo b c)).le.trans Measure.restrict_le_self
  obtain ⟨e,_,he⟩ :=
    FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := m) (E := HilbertVec n) p
  obtain ⟨f,hf⟩ := FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp
    (μ := μ) (ν := m) (E := HilbertVec n) p.dual
  obtain ⟨N,hN,hNae⟩ := exists_continuous_shifted_nemytskii p (ν := ν) (Λ := Λ) A hμ a ha
  let B (v : Lp (Lp (HilbertVec n) p.q μ) p.q m) := f (N (e.symm v))
  let C := shiftedGrowthConstant p Λ
  have hC := shifted_growth_constant_pos p (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hgrow {G : VectorField n} := eLpNorm_shifted_field_le p (ν := ν) (Λ := Λ) A hμ a (G := G)
  refine ⟨B,f.continuous.comp (hN.comp e.symm.continuous),fun v => ?_,fun v => ?_⟩
  · have hh := hgrow ha (Lp.memLp (e.symm v))
    rw [← eLpNorm_congr_ae (hNae (e.symm v))] at hh
    have ht (x : ℝ≥0∞) (hx : x ≠ ⊤) : x ^ (p.val - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr p.one_lt.le) hx
    have hfin : ENNReal.ofReal C * (eLpNorm a p.q (μ.prod m) ^ (p.val-1) +
        eLpNorm (e.symm v) p.q (μ.prod m) ^ (p.val-1)) ≠ ⊤ := ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ht _ ha.eLpNorm_lt_top.ne, ht _ (Lp.eLpNorm_ne_top _)⟩)
    have hb := ENNReal.toReal_mono hfin hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ht _ ha.eLpNorm_lt_top.ne) (ht _ (Lp.eLpNorm_ne_top _)),
      ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← Lp.norm_def, ← Lp.norm_def] at hb
    simpa only [B, LinearIsometryEquiv.norm_map] using hb
  · have hsections : ∀ᵐ t ∂m, ∀ᵐ x ∂μ,
        N (e.symm v) (x,t) = shiftedField A a (x,t) (e.symm v (x,t)) :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hNae (e.symm v)))
    filter_upwards [hf (N (e.symm v)),hsections,he v] with t ht ht' hv
    exact ht.trans (by filter_upwards [ht', hv] with x hx hx'; rw [hx, ← hx'])

/-- The bounded scalar reaction in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) acts continuously from the joint square-integrable value class to every finite
output exponent. -/
private theorem exists_continuous_reaction_nemytskii {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (q : Exponent) (R : X → ℝ → ℝ)
    (hm : ∀ s, AEStronglyMeasurable (fun z => R z s) μ)
    (hc : ∀ᵐ z ∂μ, Continuous (R z)) {M : ℝ} (hb : ∀ᵐ z ∂μ, ∀ s, |R z s| ≤ M) :
    ∃ B : Lp ℝ 2 μ → Lp ℝ q.q μ, Continuous B ∧
      ∀ v, (B v : X → ℝ) =ᵐ[μ] fun z => R z (v z) := by
  have hB (v : Lp ℝ 2 μ) : MemLp (fun z => R z (v z)) q.q μ :=
    Analysis.Internal.memLp_superposition hm hc hb (Lp.aestronglyMeasurable v) q.q
  let B (v : Lp ℝ 2 μ) := (hB v).toLp (fun z => R z (v z))
  refine ⟨B, ?_, fun v => (hB v).coeFn_toLp⟩
  refine (continuous_iff_seqContinuous).2 ?_
  intro v u hvu
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j z => R z (v j z)) (fun j => hB (v j))
    (fun z => R z (u z)) (hB u)).2
      (Analysis.Internal.tendsto_eLpNorm_superposition hm hc hb
        (fun j => Lp.aestronglyMeasurable (v j)) (Lp.aestronglyMeasurable u)
        (tendstoInMeasure_of_tendsto_Lp hvu) q.one_lt.le)

/-- The spatial classes of the bounded reaction in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) act continuously on the Bochner pivot space and are uniformly bounded
in time. -/
private theorem exists_continuous_iterated_reaction {n : ℕ} {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) {b c : ℝ} (R : Point n → ℝ → ℝ)
    (hm : ∀ s, AEStronglyMeasurable (fun z => R z s) ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (hc : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), Continuous (R z))
    (M : ℝ) (hb : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo b c)), ∀ s, |R z s| ≤ M) :
    let μ : Measure (Space n) := volume.restrict D
    let m : Measure ℝ := volume.restrict (Ioo b c)
    ∃ (B : Lp (Lp ℝ 2 μ) 2 m → Lp (Lp ℝ 2 μ) 2 m) (C : ℝ),
      0 ≤ C ∧ Continuous B ∧ ∀ v, ∀ᵐ t ∂m,
        ‖B v t‖ ≤ C ∧ (B v t : Space n → ℝ) =ᵐ[μ] fun x => R (x,t) (v t x) := by
  let μ : Measure (Space n) := volume.restrict D
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let two : Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two, Exponent.q]
  let P (q : ℝ≥0∞) (hq : 1 ≤ q) : Prop :=
    letI : Fact (1 ≤ q) := ⟨hq⟩
    ∃ e : Lp ℝ q (μ.prod m) ≃ₗᵢ[ℝ] Lp (Lp ℝ q μ) q m,
      (∀ f, ∀ᵐ t ∂m, (e f t : Space n → ℝ) =ᵐ[μ] fun x => f (x,t)) ∧
      ∃ N : Lp ℝ 2 (μ.prod m) → Lp ℝ q (μ.prod m), Continuous N ∧
        ∀ v, (N v : Point n → ℝ) =ᵐ[μ.prod m] fun z => R z (v z)
  have hP (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r) (he : q = r) : P q hq → P r hr := by
    subst r
    exact id
  have htwo' : P two.q two.q_one_lt.le := by
    obtain ⟨e,he⟩ := FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp (μ := μ) (ν := m) (E := ℝ) two
    exact ⟨e,he,exists_continuous_reaction_nemytskii (μ.prod m) two R hm hc hb⟩
  obtain ⟨e,he,N,hN,hNae⟩ := hP two.q 2 two.q_one_lt.le (by norm_num) htwo htwo'
  let B (v : Lp (Lp ℝ 2 μ) 2 m) := e (N (e.symm v))
  let mC : MemLp (fun _ : Space n => max M 0) 2 μ := memLp_const _
  let C := mC.toLp _
  refine ⟨B,‖C‖,norm_nonneg _,e.continuous.comp (hN.comp e.symm.continuous),fun v => ?_⟩
  have hsec : ∀ᵐ t ∂m, ∀ᵐ x ∂μ, N (e.symm v) (x,t) = R (x,t) (e.symm v (x,t)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hNae (e.symm v)))
  have hbound : ∀ᵐ t ∂m, ∀ᵐ x ∂μ, ∀ s, |R (x,t) s| ≤ M :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hb)
  have hv := he (e.symm v)
  rw [e.apply_symm_apply] at hv
  filter_upwards [he (N (e.symm v)),hsec,hv,hbound] with t ht ht' hv hR
  have h : (B v t : Space n → ℝ) =ᵐ[μ] fun x => R (x,t) (v t x) :=
    ht.trans (by filter_upwards [ht',hv] with x h₁ h₂; rw [h₁, ← h₂])
  refine ⟨Lp.norm_le_norm_of_ae_le ?_,h⟩
  filter_upwards [h,hR,mC.coeFn_toLp] with x hx hRx hc
  change ‖B v t x‖ ≤ ‖C x‖
  rw [hx,hc,Real.norm_of_nonneg (le_max_right M 0), Real.norm_eq_abs]
  exact (hRx _).trans (le_max_left M 0)

open FunctionSpaces.Evolution (Time timeMeasure)

/-- For the bounded pivot profiles of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466), convergence in measure and a shared essential bound imply convergence in every
finite Bochner norm. -/
private theorem tendsto_toLp_of_uniform_bound_of_tendstoInMeasure {T H : Type*}
    [MeasurableSpace T] [NormedAddCommGroup H] {μ : Measure T} [IsFiniteMeasure μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ (⊤ : ℝ≥0∞))
    (f : ℕ → T → H) (g : T → H)
    (hf : ∀ j, MemLp (f j) q μ) (hg : MemLp g q μ)
    (M : ℝ) (hM : ∀ j, ∀ᵐ t ∂μ, ‖f j t‖ ≤ M)
    (h : TendstoInMeasure μ f atTop g) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
  apply tendsto_Lp_finite_of_tendstoInMeasure (show 1 ≤ q from Fact.out) hq
    (fun j => (hf j).aestronglyMeasurable) hg _ h
  have hc : UnifIntegrable (fun _ : ℕ => fun _ : T => M) q μ :=
    unifIntegrable_const (show 1 ≤ q from Fact.out) hq (memLp_const M)
  apply unifIntegrable_iff.2
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := unifIntegrable_iff.1 hc ε hε
  refine ⟨δ, hδ, fun j s hμ => ?_⟩
  apply le_trans (eLpNorm_mono_ae (hf j).aestronglyMeasurable.restrict ?_) (he j s hμ)
  filter_upwards [ae_mono Measure.restrict_le_self (hM j)] with t ht
  simpa only [Real.norm_eq_abs] using ht.trans (le_abs_self M)

/-- For the bounded pivot profiles of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466), the same Hilbert representative can be placed in any finite time exponent. -/
private noncomputable def boundedPivotLift {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b c : ℝ} (p : Exponent) (r : ℝ≥0∞) (J : V →L[ℝ] H) (u : Lp V p.q (timeMeasure b c))
    (h : MemLp (fun t => J (u t)) r (timeMeasure b c)) :
    Lp H r (timeMeasure b c) :=
  h.toLp (fun t => J (u t))

/-- The lifted pivot represents the same spatial Hilbert class at almost every
time in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem ae_bounded_pivot_lift_eq {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b c : ℝ} (p : Exponent) (r : ℝ≥0∞) (J : V →L[ℝ] H) (u : Lp V p.q (timeMeasure b c))
    (h : MemLp (fun t => J (u t)) r (timeMeasure b c)) :
    boundedPivotLift p r J u h =ᵐ[timeMeasure b c] fun t => J (u t) :=
  h.coeFn_toLp

/-- Convergence in the graph and a shared essential pivot bound give strong convergence of the
lifted pivots in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem tendsto_bounded_pivot_lift_of_tendsto {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b c : ℝ} (p : Exponent) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ (⊤ : ℝ≥0∞)) (J : V →L[ℝ] H)
    (u : ℕ → Lp V p.q (timeMeasure b c)) (v : Lp V p.q (timeMeasure b c))
    (M : ℝ) (hu : ∀ j, ∀ᵐ t ∂timeMeasure b c, ‖J (u j t)‖ ≤ M)
    (huLp : ∀ j, MemLp (fun t => J (u j t)) r (timeMeasure b c))
    (hvLp : MemLp (fun t => J (v t)) r (timeMeasure b c))
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => boundedPivotLift p r J (u j) (huLp j)) atTop
      (𝓝 (boundedPivotLift p r J v hvLp)) := by
  let m := timeMeasure b c
  let I := J.compLpL p.q m
  have hc : Tendsto (fun j => I (u j)) atTop (𝓝 (I v)) := (I.continuous.tendsto v).comp h
  have hm := (tendstoInMeasure_of_tendsto_Lp hc).congr
    (fun j => J.coeFn_compLpL (u j)) (J.coeFn_compLpL v)
  exact tendsto_toLp_of_uniform_bound_of_tendstoInMeasure r hr _ _ huLp hvLp M hu hm

/-- For the bounded pivot assumption in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466), the essential supremum gives an explicit real pointwise bound. -/
public theorem ae_norm_le_eLpNorm_top {T H : Type*}
    [MeasurableSpace T] [NormedAddCommGroup H] {μ : Measure T}
    {f : T → H} (h : MemLp f ⊤ μ) :
    ∀ᵐ t ∂μ, ‖f t‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have hb : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top h.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  exact hb.mono fun t ht => by
    simpa only [toReal_enorm] using ENNReal.toReal_mono h.eLpNorm_lt_top.ne ht

/-- For the physical time convention in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466), moving between the real open interval and the actual-time subtype preserves
Bochner norms and agrees with restriction on the same representatives. -/
private theorem exists_time_lp_ioo_equiv {b c : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    let m₀ : Measure ℝ := volume.restrict (Ioo b c)
    let m := timeMeasure b c
    ∃ e : Lp E q m₀ ≃ₗᵢ[ℝ] Lp E q m,
      ∀ f, ∀ᵐ t ∂m, e f t = f t.val := by
  intro m₀ m
  have hm : MeasurePreserving (Subtype.val : Time b c → ℝ) m m₀ :=
    ⟨measurable_subtype_coe,Equation.Internal.LocalEnergy.Weak.map_timeMeasure b c⟩
  let R : Lp E q m₀ →ₗᵢ[ℝ] Lp E q m := Lp.compMeasurePreservingₗᵢ ℝ Subtype.val hm
  have hR : Function.Surjective R := by
    intro u
    let f (t : ℝ) : E := if h : t ∈ Ioo b c then u ⟨t,h⟩ else 0
    have hu : ∀ t : Time b c, f t.val = u t := fun t => dif_pos t.property
    have hf : MemLp f q m₀ := Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
      (by simpa only [hu] using Lp.memLp u)
    refine ⟨hf.toLp f,Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hm,
      hm.quasiMeasurePreserving.ae hf.coeFn_toLp] with t ht ht'
    exact ht.trans (ht'.trans (hu t))
  exact ⟨LinearIsometryEquiv.ofSurjective R hR,fun f => Lp.coeFn_compMeasurePreserving f hm⟩


/-- For the physical time convention in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466), a continuous Bochner operator on real time transports to the actual time subtype,
commutes with fixed spatial maps, and keeps its spatial realization. -/
private theorem exists_transported_time_operator {V X Y W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b c : ℝ} (p r : Exponent) (J : V →L[ℝ] X) (Q : Y →L[ℝ] W)
    (F : Lp X p.q (volume.restrict (Ioo b c)) → Lp Y r.q (volume.restrict (Ioo b c)))
    (hF : Continuous F) :
    ∃ (U : Lp V p.q (timeMeasure b c) → Lp X p.q (volume.restrict (Ioo b c)))
      (B : Lp V p.q (timeMeasure b c) → Lp W r.q (timeMeasure b c)),
      Continuous B ∧ ∀ u, ∀ᵐ t ∂timeMeasure b c,
        U u t.val = J (u t) ∧ B u t = Q (F (U u) t.val) := by
  let m₀ : Measure ℝ := volume.restrict (Ioo b c)
  let m := timeMeasure b c
  have hm : MeasurePreserving (Subtype.val : Time b c → ℝ) m m₀ :=
    ⟨measurable_subtype_coe,Equation.Internal.LocalEnergy.Weak.map_timeMeasure b c⟩
  obtain ⟨e,he⟩ := exists_time_lp_ioo_equiv (b := b) (c := c) p.q V
  obtain ⟨d,hd⟩ := exists_time_lp_ioo_equiv (b := b) (c := c) r.q W
  let U (v : Lp V p.q m) : Lp X p.q m₀ := J.compLp (e.symm v)
  let B (v : Lp V p.q m) : Lp W r.q m := d (Q.compLp (F (U v)))
  have hU : Continuous U := (J.compLpL p.q m₀).continuous.comp e.symm.continuous
  have hQ : Continuous (fun x : Lp Y r.q m₀ => Q.compLp x) := (Q.compLpL r.q m₀).continuous
  refine ⟨U,B,d.continuous.comp (hQ.comp (hF.comp hU)),?_⟩
  intro u
  have he' : ∀ᵐ t ∂m, e.symm u t.val = u t := by
    have hh := he (e.symm u)
    rw [e.apply_symm_apply] at hh
    exact hh.mono fun _ ht => ht.symm
  have hJ := hm.quasiMeasurePreserving.ae (J.coeFn_compLp (e.symm u))
  have hQ := hm.quasiMeasurePreserving.ae (Q.coeFn_compLp (F (U u)))
  filter_upwards [hd (Q.compLp (F (U u))),hJ,hQ,he'] with t ht hj hq he'
  change U u t.val = J (e.symm u t.val) at hj
  exact ⟨hj.trans (congrArg J he'),ht.trans hq⟩

/-- Uniformly bounded real-time operators in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) transport continuously to every finite conjugate Bochner exponent on the interior
times. Their scalar spatial evaluations retain the same inputs. -/
private theorem exists_transported_bounded_time_operator {H W : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b c : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ (⊤ : ℝ≥0∞))
    (J : H →L[ℝ] W)
    (B : Lp H 2 (volume.restrict (Ioo b c)) → Lp H 2 (volume.restrict (Ioo b c)))
    (hB : Continuous B) (C : ℝ)
    (hbound : ∀ u, ∀ᵐ t ∂volume.restrict (Ioo b c), ‖B u t‖ ≤ C) :
    let m := timeMeasure b c
    ∃ (U : Lp H 2 m → Lp H 2 (volume.restrict (Ioo b c))) (Q : Lp H 2 m → Lp W q m),
      Continuous Q ∧ ∀ u, ∀ᵐ t ∂m,
        U u t.val = u t ∧ Q u t = J (B (U u) t.val) ∧ ‖Q u t‖ ≤ ‖J‖ * C := by
  intro m
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let m₀ : Measure ℝ := volume.restrict (Ioo b c)
  obtain ⟨e,he⟩ := exists_time_lp_ioo_equiv (b := b) (c := c) 2 H
  let U := e.symm
  let V (u : Lp H 2 m) := e (B (U u))
  have hV : Continuous V := e.continuous.comp (hB.comp e.symm.continuous)
  let K (u : Lp H 2 m) : Lp W 2 m := J.compLp (V u)
  have hK : Continuous K := (J.compLpL 2 m).continuous.comp hV
  have hb (u : Lp H 2 m) : ∀ᵐ t ∂m, ‖K u t‖ ≤ ‖J‖ * C := by
    have hu := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (hbound (U u))
    filter_upwards [J.coeFn_compLp (V u),he (B (U u)),hu] with t ht he hu
    change ‖J.compLp (V u) t‖ ≤ _
    rw [ht]
    apply (J.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖e (B (U u)) t‖ ≤ C
    rwa [he]
  have hmem (u : Lp H 2 m) : MemLp (K u : Time b c → W) q m :=
    MemLp.of_bound (Lp.aestronglyMeasurable _) _ (hb u)
  let Q (u : Lp H 2 m) := (hmem u).toLp (K u)
  refine ⟨U,Q,?_,?_⟩
  · apply (continuous_iff_seqContinuous).2
    intro w u hw
    exact tendsto_toLp_of_uniform_bound_of_tendstoInMeasure q hq
      (fun i => (K (w i) : Time b c → W)) (K u)
      (fun i => hmem (w i)) (hmem u) (‖J‖*C) (fun i => hb (w i))
      (tendstoInMeasure_of_tendsto_Lp ((hK.tendsto u).comp hw))
  · intro u
    have he' := he (e.symm u)
    rw [e.apply_symm_apply] at he'
    filter_upwards [(hmem u).coeFn_toLp, J.coeFn_compLp (V u),he (B (U u)),he',hb u]
      with t ht hj hz hu hb
    exact ⟨hu.symm,ht.trans (hj.trans (congrArg J hz)),ht.symm ▸ hb⟩

private theorem exists_uniform_step_lp_norm_bound_of_rpow_sum {V : Type*} [NormedAddCommGroup V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) (v : ∀ N : ℕ, Fin (N + 1) → V)
    (P : ℝ) (hP : ∀ N, uniformStep b c (N + 1) * (∑ k, ‖v N k‖ ^ p.val) ≤ P) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖(memLp_uniformStepProfile hbc (Nat.succ_pos N) (v N) p.q).toLp
        (uniformStepProfile hbc (Nat.succ_pos N) (v N))‖ ≤ C := by
  refine ⟨P ^ p.val⁻¹, fun N => ?_⟩
  let U := uniformStepProfile hbc (Nat.succ_pos N) (v N)
  let hm := memLp_uniformStepProfile hbc (Nat.succ_pos N) (v N) p.q
  let S := hm.toLp U
  have hS : ‖S‖ ^ p.val ≤ P := by
    rw [Analysis.Internal.lp_norm_rpow_integral]
    have he : (∫ t, ‖S t‖ ^ p.val ∂timeMeasure b c) = ∫ t, ‖U t‖ ^ p.val ∂timeMeasure b c :=
      integral_congr_ae (hm.coeFn_toLp.mono fun t ht => congrArg (fun w : V => ‖w‖ ^ p.val) ht)
    rw [he]
    exact (integral_norm_rpow_uniformStepProfile hbc (Nat.succ_pos N) (v N) p.val).le.trans (hP N)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg S) _) hS (inv_nonneg.mpr p.pos.le)
  rw [← Real.rpow_mul (norm_nonneg S), mul_inv_cancel₀ p.pos.ne', Real.rpow_one] at hh
  exact hh

/-- The spatial powers and the uniform pivot bound add over the uniform
cells of `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem weighted_sum_le_of_le_mul_add {N : ℕ} (f g : Fin N → ℝ)
    (τ C A H P : ℝ) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hfg : ∀ k, f k ≤ C * (A * g k + H)) (hP : (∑ k, τ * g k) ≤ P) :
    τ * (∑ k, f k) ≤ C * (A * P + (τ * N) * H) := by
  have hsum : (∑ k, C * (A * g k + H)) = C * (A * (∑ k, g k) + N * H) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ τ * (∑ k, C * (A * g k + H)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hfg k) hτ
    _ = C * (A * (τ * ∑ k, g k) + (τ * N) * H) := by rw [hsum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (by rwa [Finset.mul_sum]) hA) le_rfl) hC

set_option maxHeartbeats 1500000 in
/-- The pivot and gradient budgets from `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) bound the actual mixed step profiles in the Bochner graph space. -/
private theorem exists_uniform_mixed_step_norm_bound {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (v : ∀ N : ℕ, Fin (N + 1) → MixedGraph p hD)
    (H P : ℝ) (hH : ∀ N k, ‖(v N k).val.snd‖ ≤ H)
    (hP : ∀ N, (∑ k : Fin (N + 1), uniformStep b c (N + 1) * ‖(v N k).val.fst.val.snd‖ ^ p.val) ≤ P) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖(memLp_uniformStepProfile hbc (Nat.succ_pos N) (v N) p.q).toLp
        (uniformStepProfile hbc (Nat.succ_pos N) (v N))‖ ≤ C := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,hgrad⟩ := FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p hD hDb
  have hH₀ : 0 ≤ H := (norm_nonneg _).trans (hH 0 0)
  let C := (2 : ℝ) ^ p.val * (A ^ p.val * P + (c - b) * H ^ p.val)
  have hpoint (N : ℕ) (k : Fin (N+1)) :
      ‖v N k‖ ^ p.val ≤ (2 : ℝ) ^ p.val * (A ^ p.val * ‖(v N k).val.fst.val.snd‖ ^ p.val + H ^ p.val) := by
    let w := v N k
    have hw : ‖w‖ ≤ A * ‖w.val.fst.val.snd‖ + H := by
      rw [FunctionSpaces.Internal.sourceMixedGraph_norm]
      exact add_le_add (hgrad w.val.fst) (hH N k)
    refine (Real.rpow_le_rpow (norm_nonneg _) hw p.pos.le).trans ?_
    rw [← Real.mul_rpow hA (norm_nonneg w.val.fst.val.snd)]
    exact evolution_rpow_sum_estimate p.val _ _ p.pos
      (mul_nonneg hA (norm_nonneg _)) hH₀
  refine @exists_uniform_step_lp_norm_bound_of_rpow_sum (MixedGraph p hD)
    (mixedGraph_normedAddCommGroup p hD) p b c hbc v C ?_
  intro N
  have hb := weighted_sum_le_of_le_mul_add
    (fun k : Fin (N+1) => ‖v N k‖ ^ p.val) (fun k => ‖(v N k).val.fst.val.snd‖ ^ p.val)
    (uniformStep b c (N+1)) ((2 : ℝ)^p.val) (A^p.val) (H^p.val) P
    (uniformStep_pos hbc (Nat.succ_pos N)).le (by positivity) (Real.rpow_nonneg hA _) (hpoint N) (hP N)
  rw [uniformStep_mul_count (Nat.succ_pos N)] at hb
  exact hb

/-- Jensen bounds the Bochner norm of the actual dual step profile identified
by the Euler equations of `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem integral_mixed_step_slope_pairing {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N)
    (u : Fin (N + 1) → ValueLp D) (v : Fin N → MixedGraph p hD)
    (hv : ∀ k, u k.succ = sourceMixedInclusion p hD (v k)) :
    let μ := timeMeasure b c
    let τ := uniformStep b c N
    let d (k : Fin N) := τ⁻¹ • sourceMixedAdjoint p hD (u k.succ - u k.castSucc)
    (∫ t, uniformStepProfile hbc hN d t (uniformStepProfile hbc hN v t) ∂μ) =
      (‖u (Fin.last N)‖ ^ 2 - ‖u 0‖ ^ 2 + ∑ k : Fin N, ‖u k.succ - u k.castSucc‖ ^ 2) / 2 := by
  intro μ τ d
  have hτ : τ ≠ 0 := (uniformStep_pos hbc hN).ne'
  let a (k : Fin N) := inner ℝ (u k.succ - u k.castSucc) (u k.succ)
  have he (t : Time b c) : uniformStepProfile hbc hN d t (uniformStepProfile hbc hN v t) =
      τ⁻¹ * uniformStepProfile hbc hN a t := by
    simp only [uniformStepProfile_apply]
    change τ⁻¹ * inner ℝ (_ - _) (sourceMixedInclusion p hD (v _)) = _
    rw [← hv]
  simp_rw [he]
  rw [integral_const_mul, FunctionSpaces.Internal.Evolution.integral_uniformStepProfile, smul_eq_mul]
  change τ⁻¹ * (τ * ∑ k, a k) = _
  rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
  have ha (k : Fin N) : a k = (‖u k.succ‖ ^ 2 - ‖u k.castSucc‖ ^ 2 +
      ‖u k.succ - u k.castSucc‖ ^ 2) / 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm (u k.castSucc) (u k.succ)]
    ring
  simp_rw [ha, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h₀ := Fin.sum_univ_succ (fun k : Fin (N+1) => ‖u k‖ ^ 2)
  have h₁ := Fin.sum_univ_castSucc (fun k : Fin (N+1) => ‖u k‖ ^ 2)
  linarith only [h₀,h₁]


open Equation.LocalEnergy.Weak (cylinderMeasure)

/-- The spatial scalar classes of `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) are bounded in the pivot norm when the physical density is essentially bounded. -/
private theorem exists_bounded_slab_value_profile {n : ℕ} {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) {b c : ℝ} (f : Point n → ℝ)
    (hf : MemLp f ⊤ (cylinderMeasure D b c)) :
    ∃ (F : ℝ → ValueLp D) (C : ℝ), 0 ≤ C ∧
      MemLp F ⊤ (volume.restrict (Ioo b c)) ∧ ∀ᵐ t ∂volume.restrict (Ioo b c),
        ‖F t‖ ≤ C ∧ (F t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => f (x,t) := by
  let μ := spatialMeasure D
  let m : Measure ℝ := volume.restrict (Ioo b c)
  let M := (eLpNorm f ⊤ (μ.prod m)).toReal
  have hf' : MemLp f ⊤ (μ.prod m) := hf
  have hM : ∀ᵐ z ∂μ.prod m, ∀ _ : ℝ, |f z| ≤ M :=
    (ae_norm_le_eLpNorm_top hf').mono fun _ hz _ => by
      simpa only [Real.norm_eq_abs] using hz
  obtain ⟨B,C,hC,_,hB⟩ := exists_continuous_iterated_reaction (D := D) (b := b) (c := c) hDb
    (fun z _ => f z) (fun _ => hf.aestronglyMeasurable) (ae_of_all _ fun _ => continuous_const) M hM
  have hsec := hB 0
  exact ⟨B 0,C,hC,memLp_top_of_bound (Lp.aestronglyMeasurable (B 0)) C
    (hsec.mono fun _ h => h.1),hsec⟩

private theorem sum_integral_physical_cells {n : ℕ} {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    {N : ℕ} (hN : 0 < N) (f : Point n → ℝ) (hf : Integrable f (cylinderMeasure D b c)) :
    (∑ k : Fin N, ∫ z in D ×ˢ Ioo (uniformTime hbc hN k.castSucc).val
      (uniformTime hbc hN k.succ).val, f z) = ∫ z, f z ∂cylinderMeasure D b c := by
  let f' (r : ℝ) := ∫ x in D, f (x,r)
  have hf' : Integrable f' (volume.restrict (Ioo b c)) := hf.integral_prod_right
  have hmap : Integrable f' (Measure.map Subtype.val (timeMeasure b c)) := by
    rw [Equation.Internal.LocalEnergy.Weak.map_timeMeasure]
    exact hf'
  have ht : Integrable (fun r : Time b c => f' r.val) (timeMeasure b c) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp hmap
  have hcell (k : Fin N) :=
    let l := uniformTime hbc hN k.castSucc
    let r := uniformTime hbc hN k.succ
    have hμ : cylinderMeasure D l.val r.val ≤ cylinderMeasure D b c :=
      Measure.prod_mono le_rfl (Measure.restrict_mono
        (Ioo_subset_Ioo l.property.1 r.property.2) le_rfl)
    (integral_time_slice_eq_cell_product l r (uniformTime_castSucc_lt_succ hbc hN k).le f
      (hf.mono_measure hμ)).symm
  simp_rw [hcell]
  change ∑ k : Fin N, (∫ τ : Time b c, f' τ.val ∂timeSliceMeasure
    (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)) = _
  rw [← FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbc hN _ ht,
    FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp f']
  exact (integral_prod_symm f hf).symm

/-- The conjugate power of the shifted flux in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) is bounded by the primal powers of the background and gradient. -/
private theorem shifted_field_power_le {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] (a : VectorField n) :
    ∀ᵐ z ∂(volume : Measure (Point n)), ∀ ξ,
      ‖shiftedField A a z ξ‖ ^ p.conjugate ≤
        (shiftedGrowthConstant p Λ ^ p.conjugate * (2 : ℝ) ^ p.conjugate) *
          (‖a z‖ ^ p.val + ‖ξ‖ ^ p.val) := by
  let K := shiftedGrowthConstant p Λ
  have hK := shifted_growth_constant_pos p (show 0 < Λ from IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A))
  have hg := shifted_field_growth p (ν := ν) (Λ := Λ) A le_rfl a
  let r := p.val - 1
  let q := p.conjugate
  let C := K ^ q * (2 : ℝ) ^ q
  have hq : 0 < q := p.real_holder_conjugate.symm.pos
  filter_upwards [hg] with z hz
  intro ξ
  let x := ‖a z‖ ^ r
  let y := ‖ξ‖ ^ r
  have hx : 0 ≤ x := Real.rpow_nonneg (norm_nonneg _) _
  have hy : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
  have h := Real.rpow_le_rpow (norm_nonneg _) (hz ξ) hq.le
  change ‖shiftedField A a z ξ‖ ^ q ≤ (K * (x+y)) ^ q at h
  rw [Real.mul_rpow hK.le (add_nonneg hx hy)] at h
  have hxy := evolution_rpow_sum_estimate q x y hq hx hy
  have hp := mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg hK.le q)
  change ‖shiftedField A a z ξ‖ ^ q ≤ C * _
  refine h.trans (hp.trans_eq ?_)
  have he (v : ℝ) (hv : 0 ≤ v) : (v ^ r) ^ q = v ^ p.val :=
    Existence.Internal.Replacement.flux_rpow_conjugate p hv
  rw [show x ^ q = ‖a z‖ ^ p.val from he _ (norm_nonneg _),
    show y ^ q = ‖ξ‖ ^ p.val from he _ (norm_nonneg _)]
  exact (mul_assoc _ _ _).symm

/-- The conjugate flux power has a uniform budget on the actual physical
cells of `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466). -/
private theorem uniform_shifted_mesh_flux_power_le {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    (A : StructureOperator n) [IsPStructure p ν Λ A] (a : VectorField n)
    (ha : MemLp a p.q (cylinderMeasure D b c))
    (G : ∀ N : ℕ, Fin (N + 1) → Lp (HilbertVec n) p.q (spatialMeasure D))
    (P : ℝ) (hP : ∀ N, (∑ k : Fin (N+1), uniformStep b c (N+1) * ‖G N k‖ ^ p.val) ≤ P) :
    ∀ N : ℕ, (∑ k : Fin (N+1),
      ∫ z in D ×ˢ Ioo (uniformTime hbc (Nat.succ_pos N) k.castSucc).val
        (uniformTime hbc (Nat.succ_pos N) k.succ).val,
        ‖shiftedField A a z (G N k z.1)‖ ^ p.conjugate) ≤
      shiftedGrowthConstant p Λ ^ p.conjugate * (2 : ℝ) ^ p.conjugate *
        ((∫ z, ‖a z‖ ^ p.val ∂cylinderMeasure D b c) + P) := by
  let μ := spatialMeasure D
  let η : Measure ℝ := volume.restrict (Ioo b c)
  let C := shiftedGrowthConstant p Λ ^ p.conjugate * (2 : ℝ) ^ p.conjugate
  have hK := shifted_growth_constant_pos p (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (by norm_num) _)
  have hg := shifted_field_power_le p (ν := ν) (Λ := Λ) A a
  let aPow (z : Point n) := ‖a z‖ ^ p.val
  have haI : Integrable aPow (μ.prod η) := by
    have hi := ha.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    rw [p.q_toReal] at hi
    exact hi
  have hη : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : μ.prod η ≤ (volume : Measure (Point n)) :=
    (Measure.prod_restrict D (Ioo b c)).le.trans Measure.restrict_le_self
  intro N
  let hN := Nat.succ_pos N
  let τ := uniformStep b c (N+1)
  let s (k : Fin (N+1)) := uniformTime hbc hN k.castSucc
  let t (k : Fin (N+1)) := uniformTime hbc hN k.succ
  let I (k : Fin (N+1)) := D ×ˢ Ioo (s k).val (t k).val
  let L (k : Fin (N+1)) := ∫ z in I k, aPow z
  have hsum : (∑ k : Fin (N+1), L k) = ∫ z, aPow z ∂μ.prod η :=
    sum_integral_physical_cells hbc hN aPow haI
  have hcell (k : Fin (N+1)) : (∫ z in I k, ‖shiftedField A a z (G N k z.1)‖ ^ p.conjugate) ≤
      C * (L k + τ * ‖G N k‖ ^ p.val) := by
    let ηk : Measure ℝ := volume.restrict (Ioo (s k).val (t k).val)
    let μk := μ.prod ηk
    have hk : μk = (volume : Measure (Point n)).restrict (I k) := Measure.prod_restrict _ _
    have hsub : μk ≤ μ.prod η := by
      rw [hk, show μ.prod η = (volume : Measure (Point n)).restrict (D ×ˢ Ioo b c) from Measure.prod_restrict _ _]
      exact Measure.restrict_mono (prod_mono_right (Ioo_subset_Ioo (s k).property.1 (t k).property.2)) le_rfl
    let g (z : Point n) := G N k z.1
    let U (z : Point n) := shiftedField A a z (g z)
    have he : MemLp g p.q μk := (Lp.memLp (G N k)).comp_fst ηk
    have hU : Integrable (fun z => ‖U z‖ ^ p.conjugate) μk := by
      have hm := memLp_shiftedField p (ν := ν) (Λ := Λ) A (hsub.trans hμ) a (ha.mono_measure hsub) he
      have hi := hm.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
      rw [p.dual.q_toReal,Exponent.dual_val] at hi
      exact hi
    have hgI : Integrable (fun z => ‖g z‖ ^ p.val) μk := by
      have hi := he.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      rw [p.q_toReal] at hi
      exact hi
    have hgPow : (∫ z, ‖g z‖ ^ p.val ∂μk) = τ * ‖G N k‖ ^ p.val := by
      rw [integral_prod_symm _ hgI]
      change (∫ r, (∫ x, ‖G N k x‖ ^ p.val ∂μ) ∂ηk) = _
      rw [← Analysis.Internal.lp_norm_rpow_integral,integral_const,smul_eq_mul]
      have ht : ηk.real univ = τ := by
        rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (uniformTime_castSucc_lt_succ hbc hN k).le)]
        exact FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbc hN k
      rw [ht]
    have hb : ∀ᵐ z ∂μk, ∀ ξ,
        ‖shiftedField A a z ξ‖ ^ p.conjugate ≤ C * (‖a z‖ ^ p.val + ‖ξ‖ ^ p.val) :=
      ae_mono (hsub.trans hμ) hg
    have hh := integral_mono_ae hU (((haI.mono_measure hsub).add hgI).const_mul C)
      (hb.mono fun z hz => hz (g z))
    change (∫ z, ‖U z‖ ^ p.conjugate ∂μk) ≤ ∫ z, C*(aPow z + ‖g z‖ ^ p.val) ∂μk at hh
    rw [integral_const_mul,integral_add (haI.mono_measure hsub) hgI,hgPow,hk] at hh
    exact hh
  calc
    _ ≤ ∑ k : Fin (N+1), C * (L k + τ * ‖G N k‖ ^ p.val) := Finset.sum_le_sum fun k _ => hcell k
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,hsum]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hP N)) hC

set_option maxHeartbeats 3200000 in
/-- The actual pivot slopes in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) are uniformly bounded in the conjugate Bochner space on the physical energy mesh.
-/
private theorem exists_uniform_shifted_mesh_slope_norm_bound_aux {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (A : StructureOperator n) [IsPStructure p ν Λ A] (background : VectorField n) (hBackground : MemLp background p.q (cylinderMeasure D b c))
    (reaction : Point n → ℝ → ℝ)
    (hReactionMeasurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
      (cylinderMeasure D b c))
    (hReactionContinuous : ∀ᵐ z ∂(cylinderMeasure D b c), Continuous (reaction z))
    (reactionBound : ℝ)
    (hReactionBound : ∀ᵐ z ∂(cylinderMeasure D b c), ∀ s, |reaction z s| ≤ reactionBound)
    (vectorLoad : VectorField n) (hVectorLoad : MemLp vectorLoad p.dual.q (cylinderMeasure D b c)) (α : ℝ)
    (source : Point n → ℝ) (hq : MemLp source ⊤ (cylinderMeasure D b c))
    (v : ∀ N : ℕ, Fin (N+1) → MixedGraph p hD) (g : ∀ N : ℕ, Fin (N+2) → ValueLp D)
    (slope : ∀ N : ℕ, Fin (N+1) → StrongDual ℝ (MixedGraph p hD))
    (H P : ℝ) (hH : ∀ N k, ‖g N k‖ ≤ H)
    (hP : ∀ N, (∑ k : Fin (N+1), uniformStep b c (N+1) * ‖(v N k).val.fst.val.snd‖ ^ p.val) ≤ P)
    (heq : ∀ N k w,
      let I := D ×ˢ Ioo (uniformTime hbc (Nat.succ_pos N) k.castSucc).val
        (uniformTime hbc (Nat.succ_pos N) k.succ).val
      uniformStep b c (N+1) * slope N k (w : MixedGraph p hD) +
        (∫ z in I, inner ℝ (shiftedField A background z ((v N k).val.fst.val.snd z.1))
          (w.val.fst.val.snd z.1)) +
        (∫ z in I, reaction z ((v N k).val.snd z.1) * w.val.snd z.1) +
        (α * uniformStep b c (N+1)) * inner ℝ (g N k.succ) w.val.snd =
        (∫ z in I, inner ℝ (vectorLoad z) (w.val.fst.val.snd z.1)) +
        ∫ z in I, source z * w.val.snd z.1) :
    ∃ C : ℝ, ∀ N, ‖(memLp_uniformStepProfile hbc (Nat.succ_pos N) (slope N) p.dual.q).toLp
        (uniformStepProfile hbc (Nat.succ_pos N) (slope N))‖ ≤ C := by
  let μ := spatialMeasure D
  let m := cylinderMeasure D b c
  let U := D ×ˢ Ioo b c
  have hm : m = (volume : Measure (Point n)).restrict U := Measure.prod_restrict D (Ioo b c)
  let I (N : ℕ) (k : Fin (N+1)) := D ×ˢ Ioo (uniformTime hbc (Nat.succ_pos N) k.castSucc).val
    (uniformTime hbc (Nat.succ_pos N) k.succ).val
  let mₖ (N : ℕ) (k : Fin (N+1)) := (volume : Measure (Point n)).restrict (I N k)
  let J (N : ℕ) (k : Fin (N+1)) (z : Point n) := shiftedField A background z ((v N k).val.fst.val.snd z.1)
  let F (N : ℕ) (k : Fin (N+1)) := vectorLoad - J N k
  let f (N : ℕ) (k : Fin (N+1)) (z : Point n) := source z - reaction z ((v N k).val.snd z.1)
  have hsub (N : ℕ) (k : Fin (N+1)) : mₖ N k ≤ m := by
    rw [hm]
    exact Measure.restrict_mono (prod_mono_right (Ioo_subset_Ioo
      (uniformTime hbc (Nat.succ_pos N) k.castSucc).property.1 (uniformTime hbc (Nat.succ_pos N) k.succ).property.2)) le_rfl
  have hJ (N : ℕ) (k : Fin (N+1)) : MemLp (J N k) p.dual.q (mₖ N k) := by
    let η := volume.restrict (Ioo b c)
    let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hg := (Lp.memLp (v N k).val.fst.val.snd).comp_fst η
    exact (memLp_shiftedField p (ν := ν) (Λ := Λ) A (hm.le.trans Measure.restrict_le_self)
      background hBackground hg).mono_measure (hsub N k)
  have hF (N : ℕ) (k : Fin (N+1)) : MemLp (F N k) p.dual.q (mₖ N k) :=
    (hVectorLoad.mono_measure (hsub N k)).sub (hJ N k)
  let q := p.conjugate
  let L (z : Point n) := ‖vectorLoad z‖ ^ q
  have hL : Integrable L m := by
    have h := hVectorLoad.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
    rw [p.dual.q_toReal,Exponent.dual_val] at h
    exact h
  let C := shiftedGrowthConstant p Λ ^ p.conjugate * (2 : ℝ) ^ p.conjugate *
    ((∫ z, ‖background z‖ ^ p.val ∂m) + P)
  have hC := uniform_shifted_mesh_flux_power_le p (ν := ν) (Λ := Λ) hbc A background
    hBackground (fun N k => (v N k).val.fst.val.snd) P hP
  let W (N : ℕ) (k : Fin (N+1)) := ∫ z, ‖F N k z‖ ^ q ∂mₖ N k
  have hW (N : ℕ) : (∑ k : Fin (N+1), W N k) ≤ (2:ℝ)^q * ((∫ z, L z ∂m) + C) := by
    have hk (k : Fin (N+1)) : W N k ≤ (2 : ℝ)^q * ((∫ z, L z ∂mₖ N k) + ∫ z, ‖J N k z‖ ^ q ∂mₖ N k) := by
      have hi (G : VectorField n) (hG : MemLp G p.dual.q (mₖ N k)) :
          Integrable (fun z => ‖G z‖ ^ q) (mₖ N k) := by
        have hu := hG.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
        rw [p.dual.q_toReal,Exponent.dual_val] at hu
        exact hu
      have h := integral_mono (hi _ (hF N k)) (((hL.mono_measure (hsub N k)).add
        (hi _ (hJ N k))).const_mul ((2:ℝ)^q)) (fun z => by
          change ‖vectorLoad z - J N k z‖ ^ q ≤ (2:ℝ)^q * (L z + ‖J N k z‖ ^ q)
          exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) p.real_holder_conjugate.symm.pos.le).trans
            (evolution_rpow_sum_estimate q _ _ p.real_holder_conjugate.symm.pos (norm_nonneg _) (norm_nonneg _)))
      change W N k ≤ ∫ z, (2:ℝ)^q * (L z + ‖J N k z‖ ^ q) ∂mₖ N k at h
      rw [integral_const_mul,integral_add (hL.mono_measure (hsub N k)) (hi _ (hJ N k))] at h
      exact h
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,show (∑ k : Fin (N+1), ∫ z, L z ∂mₖ N k) = ∫ z, L z ∂m from
      sum_integral_physical_cells hbc (Nat.succ_pos N) L hL]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hC N)) (by positivity)
  let M₀ := (eLpNorm source ⊤ m).toReal
  let M := M₀ + max reactionBound 0
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg (le_max_right _ _)
  have hq₀ : ∀ᵐ z ∂m, ‖source z‖ ≤ M₀ := by
    have hb : ∀ᵐ z ∂m, ‖source z‖ₑ ≤ eLpNorm source ⊤ m := by
      rw [eLpNorm_exponent_top hq.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    filter_upwards [hb] with z hz
    exact (toReal_enorm _).symm.trans_le (ENNReal.toReal_mono hq.eLpNorm_lt_top.ne hz)
  let S := (M^2 * μ.real univ) ^ (2:ℝ)⁻¹ + |α| * H
  have hS : 0 ≤ S := by
    have hH₀ : 0 ≤ H := (norm_nonneg _).trans (hH 0 0)
    positivity
  have hNorm (N : ℕ) (k : Fin (N+1)) : ‖slope N k‖ ≤
      ((uniformStep b c (N+1))⁻¹ * W N k) ^ q⁻¹ + S := by
    let s := uniformTime hbc (Nat.succ_pos N) k.castSucc
    let t := uniformTime hbc (Nat.succ_pos N) k.succ
    let τ := uniformStep b c (N+1)
    let u := v N k
    have ht := uniformTime_castSucc_lt_succ hbc (Nat.succ_pos N) k
    have hτ : t.val-s.val = τ := FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbc (Nat.succ_pos N) k
    have hf : AEStronglyMeasurable (f N k) (mₖ N k) := by
      let η := volume.restrict (Ioo b c)
      let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      have hu := (Lp.memLp u.val.snd).comp_fst η
      have hr := Analysis.Internal.aestronglyMeasurable_superposition hReactionMeasurable
        hReactionContinuous hu.aestronglyMeasurable
      exact (hq.aestronglyMeasurable.sub hr).mono_measure (hsub N k)
    have hb : ∀ᵐ z ∂mₖ N k, ‖f N k z‖ ≤ M := by
      filter_upwards [ae_mono (hsub N k) hq₀, ae_mono (hsub N k) hReactionBound] with z hq hr
      have hr' : ‖reaction z (u.val.snd z.1)‖ ≤ reactionBound := by
        simpa only [Real.norm_eq_abs] using hr (u.val.snd z.1)
      exact (norm_sub_le _ _).trans (add_le_add hq (hr'.trans (le_max_left reactionBound (0:ℝ))))
    have hEq (w : MixedGraph p hD) : slope N k w = (t.val-s.val)⁻¹ *
        ((∫ z, inner ℝ (F N k z) (w.val.fst.val.snd z.1) ∂mₖ N k) +
          ∫ z, f N k z * w.val.snd z.1 ∂mₖ N k) - α * inner ℝ (g N k.succ) w.val.snd := by
      let η := volume.restrict (Ioo b c)
      let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      have hg := (Lp.memLp w.val.fst.val.snd).comp_fst η
      have ha := Analysis.Internal.integrable_dual_inner p (hVectorLoad.mono_measure (hsub N k))
        (hg.mono_measure (hsub N k))
      have hc := Analysis.Internal.integrable_dual_inner p (hJ N k) (hg.mono_measure (hsub N k))
      have hu := (Lp.memLp w.val.snd).comp_fst η
      have hU := (Lp.memLp u.val.snd).comp_fst η
      let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
      let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      let : IsFiniteMeasure (cylinderMeasure D b c) :=
        inferInstanceAs (IsFiniteMeasure (μ.prod η))
      have hr := Analysis.Internal.memLp_superposition hReactionMeasurable hReactionContinuous
        hReactionBound hU.aestronglyMeasurable 2
      have hq₂ : MemLp source 2 (cylinderMeasure D b c) := hq.mono_exponent le_top
      have hqI := (hq₂.integrable_mul hu).mono_measure (hsub N k)
      have hrI := (hr.integrable_mul hu).mono_measure (hsub N k)
      have hex := heq N k w
      have hV := integral_sub ha hc
      have hR := integral_sub hqI hrI
      rw [hτ]
      simp only [F,f,Pi.sub_apply,inner_sub_left,sub_mul]
      rw [show (∫ z, inner ℝ (vectorLoad z) (w.val.fst.val.snd z.1) -
          inner ℝ (J N k z) (w.val.fst.val.snd z.1) ∂mₖ N k) = _ from hV,
        show (∫ z, source z * w.val.snd z.1 - reaction z (u.val.snd z.1) *
          w.val.snd z.1 ∂mₖ N k) = _ from hR]
      let X := slope N k w
      let a := ∫ z, inner ℝ (vectorLoad z) (w.val.fst.val.snd z.1) ∂mₖ N k
      let b' := ∫ z, source z * w.val.snd z.1 ∂mₖ N k
      let c' := ∫ z, inner ℝ (J N k z) (w.val.fst.val.snd z.1) ∂mₖ N k
      let d := ∫ z, reaction z (u.val.snd z.1) * w.val.snd z.1 ∂mₖ N k
      let Y := inner ℝ (g N k.succ) w.val.snd
      change τ * X + c' + d + α*τ*Y = a + b' at hex
      change X = τ⁻¹ * ((a-c')+(b'-d)) - α*Y
      have hp := uniformStep_pos hbc (Nat.succ_pos N)
      field_simp [show τ ≠ 0 from hp.ne']
      linarith only [hex]

    have he := norm_mixed_slope_le_of_normalized_cell_balance p hD hDb ht (F N k) (f N k)
      M α (g N k.succ) (slope N k) (hF N k) hf hb hEq
    rw [hτ] at he
    refine he.trans ?_
    dsimp only [S]
    rw [← add_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hH N k.succ) (abs_nonneg α))
  let C₀ := (2:ℝ)^q
  let C₁ := (2:ℝ)^q * ((∫ z, L z ∂m) + C)
  refine @exists_uniform_step_lp_norm_bound_of_rpow_sum (StrongDual ℝ (MixedGraph p hD)) _
    p.dual b c hbc slope (C₀ * (C₁ + (c-b) * S^q)) fun N => ?_
  rw [Exponent.dual_val]
  let τ := uniformStep b c (N+1)
  have hτ := uniformStep_pos hbc (Nat.succ_pos N)
  have hpoint (k : Fin (N+1)) : ‖slope N k‖ ^ q ≤ C₀ * (τ⁻¹ * W N k + S^q) := by
    let a := τ⁻¹ * W N k
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hτ.le) (integral_nonneg (fun _ => by positivity))
    have hq : 0 < q := p.real_holder_conjugate.symm.pos
    have h := Real.rpow_le_rpow (norm_nonneg _) (hNorm N k) hq.le
    change ‖slope N k‖ ^ q ≤ (a ^ q⁻¹ + S) ^ q at h
    refine h.trans ((evolution_rpow_sum_estimate q _ _ hq (by positivity) hS).trans_eq ?_)
    rw [Real.rpow_inv_rpow ha hq.ne']
  have hW' : (∑ k : Fin (N+1), τ * (τ⁻¹ * W N k)) ≤ C₁ := by
    have hc : τ * τ⁻¹ = 1 := mul_inv_cancel₀ (show τ ≠ 0 from hτ.ne')
    simpa only [← mul_assoc,hc,one_mul,C₁] using hW N
  have hh := weighted_sum_le_of_le_mul_add (fun k : Fin (N+1) => ‖slope N k‖ ^ q)
    (fun k => τ⁻¹ * W N k) τ C₀ 1 (S^q) C₁ hτ.le (by positivity) zero_le_one
    (by simpa only [one_mul] using hpoint) hW'
  have hcount : τ * (N + 1 : ℕ) = c - b := uniformStep_mul_count (Nat.succ_pos N)
  rw [one_mul,hcount] at hh
  exact hh

open Existence.Internal.Resolutivity.Dirichlet (sourceUniformCellAverageLp)

open FunctionSpaces.Internal.Evolution (uniformTime_castSucc_lt_succ)

/-- The actual pivot slopes in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) are uniformly bounded in the conjugate Bochner space on the physical energy mesh.
-/
private theorem exists_uniform_shifted_mesh_slope_norm_bound {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (A : StructureOperator n) [IsPStructure p ν Λ A] (background : VectorField n) (hBackground : MemLp background p.q (cylinderMeasure D b c))
    (reaction : Point n → ℝ → ℝ)
    (hReactionMeasurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
      (cylinderMeasure D b c))
    (hReactionContinuous : ∀ᵐ z ∂(cylinderMeasure D b c), Continuous (reaction z))
    (reactionBound : ℝ)
    (hReactionBound : ∀ᵐ z ∂(cylinderMeasure D b c), ∀ s, |reaction z s| ≤ reactionBound)
    (vectorLoad : VectorField n) (hVectorLoad : MemLp vectorLoad p.dual.q (cylinderMeasure D b c)) (α : ℝ)
    (source : Point n → ℝ) (hq : MemLp source ⊤ (cylinderMeasure D b c))
    (v : ∀ N : ℕ, Fin (N+1) → MixedGraph p hD) (g : ∀ N : ℕ, Fin (N+2) → ValueLp D)
    (H P : ℝ) (hH : ∀ N k, ‖g N k‖ ≤ H)
    (hP : ∀ N, (∑ k : Fin (N+1), uniformStep b c (N+1) * ‖(v N k).val.fst.val.snd‖ ^ p.val) ≤ P)
    (heq : ∀ N k w,
      let I := D ×ˢ Ioo (uniformTime hbc (Nat.succ_pos N) k.castSucc).val
        (uniformTime hbc (Nat.succ_pos N) k.succ).val
      inner ℝ (g N k.succ - g N k.castSucc) (w : MixedGraph p hD).val.snd +
        (∫ z in I, inner ℝ (shiftedField A background z ((v N k).val.fst.val.snd z.1))
          (w.val.fst.val.snd z.1)) +
        (∫ z in I, reaction z ((v N k).val.snd z.1) * w.val.snd z.1) +
        (α * uniformStep b c (N+1)) * inner ℝ (g N k.succ) w.val.snd =
        (∫ z in I, inner ℝ (vectorLoad z) (w.val.fst.val.snd z.1)) +
        ∫ z in I, source z * w.val.snd z.1) :
    let slope (N : ℕ) (k : Fin (N+1)) :=
      (uniformStep b c (N+1))⁻¹ • sourceMixedAdjoint p hD (g N k.succ - g N k.castSucc)
    ∃ C : ℝ, ∀ N, ‖(memLp_uniformStepProfile hbc (Nat.succ_pos N) (slope N) p.dual.q).toLp
        (uniformStepProfile hbc (Nat.succ_pos N) (slope N))‖ ≤ C := by
  intro slope
  apply exists_uniform_shifted_mesh_slope_norm_bound_aux p (ν := ν) (Λ := Λ)
    hD hDb hbc A background hBackground reaction hReactionMeasurable
    hReactionContinuous reactionBound hReactionBound vectorLoad hVectorLoad α source hq v g slope H P hH hP
  intro N k w
  have hstep := (uniformStep_pos hbc (Nat.succ_pos N)).ne'
  have hAdj : sourceMixedAdjoint p hD (g N k.succ - g N k.castSucc) w =
      inner ℝ (g N k.succ - g N k.castSucc) w.val.snd := rfl
  simpa only [slope, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hstep,
    one_mul, hAdj] using heq N k w

private theorem norm_map_uniform_time_average_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {b c : ℝ} (hbc : b < c) {N : ℕ} (hN : 0 < N)
    (J : V →L[ℝ] H) (u : Time b c → V) (k : Fin N)
    (hu : Integrable u (timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ)))
    (M : ℝ) (hM : ∀ᵐ t ∂timeSliceMeasure (uniformTime hbc hN k.castSucc) (uniformTime hbc hN k.succ), ‖J (u t)‖ ≤ M) :
    ‖J (uniformTimeAverage hbc hN u k)‖ ≤ M := by
  let s := uniformTime hbc hN k.castSucc
  let z := uniformTime hbc hN k.succ
  let m := timeSliceMeasure s z
  let τ := uniformStep b c N
  let : IsFiniteMeasure m := by
    dsimp only [m,timeSliceMeasure]
    infer_instance
  have hτ := uniformStep_pos hbc hN
  have he : m.real univ = τ := by
    rw [FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s z
      (uniformTime_castSucc_lt_succ hbc hN k).le]
    exact FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbc hN k
  change ‖J (τ⁻¹ • (∫ t, u t ∂m))‖ ≤ M
  rw [map_smul, ← J.integral_comp_comm hu,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  calc
    _ ≤ τ⁻¹ * (M * m.real univ) := mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le_const hM) (inv_nonneg.mpr hτ.le)
    _ = M := by rw [he,mul_comm M,inv_mul_cancel_left₀ hτ.ne']

/-- The actual projected tests in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) stay within the original essential pivot bound on every mesh. -/
private theorem ae_norm_map_source_uniform_cell_average_lp_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (p : Exponent) {b c : ℝ} (hbc : b < c) (J : V →L[ℝ] H) (N : ℕ)
    (u : Lp V p.q (timeMeasure b c)) (M : ℝ)
    (hM : ∀ᵐ t ∂timeMeasure b c, ‖J (u t)‖ ≤ M) :
    ∀ᵐ t ∂timeMeasure b c, ‖J (sourceUniformCellAverageLp hbc p.q N u t)‖ ≤ M := by
  let a := uniformTimeAverage hbc (Nat.succ_pos N) (fun t => u t)
  have he : sourceUniformCellAverageLp hbc p.q N u =ᵐ[timeMeasure b c]
      uniformStepProfile hbc (Nat.succ_pos N) a :=
    (memLp_uniformStepProfile hbc (Nat.succ_pos N) a p.q).coeFn_toLp
  filter_upwards [he] with t ht
  rw [ht,uniformStepProfile_apply]
  exact norm_map_uniform_time_average_le hbc (Nat.succ_pos N) J _ _
    (((Lp.memLp u).integrable p.q_one_lt.le).mono_measure Measure.restrict_le_self)
    M (ae_mono Measure.restrict_le_self hM)

/-- A nonlinear time operator continuous on uniformly bounded pivot families in
`thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466) takes the projected
comparison states to strongly convergent duals. -/
private theorem tendsto_operator_projected_test {V H Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace Y] (p : Exponent) {b c : ℝ} (hbc : b < c) (J : V →L[ℝ] H)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : Lp V p.q (timeMeasure b c) → Y)
    (hc : ∀ u v M,
      (∀ k : ℕ, ∀ᵐ t ∂timeMeasure b c, ‖J (u k t)‖ ≤ M) →
      (∀ᵐ t ∂timeMeasure b c, ‖J (v t)‖ ≤ M) →
      Tendsto u atTop (𝓝 v) → Tendsto (fun k => B (u k)) atTop (𝓝 (B v)))
    (v : Lp V p.q (timeMeasure b c)) (hv : MemLp (fun t => J (v t)) ⊤ (timeMeasure b c)) :
    Tendsto (fun k => B (sourceUniformCellAverageLp hbc p.q (σ k) v)) atTop (𝓝 (B v)) := by
  let M := (eLpNorm (fun t => J (v t)) ⊤ (timeMeasure b c)).toReal
  have hM : ∀ᵐ t ∂timeMeasure b c, ‖J (v t)‖ ≤ M := ae_norm_le_eLpNorm_top hv
  exact hc _ _ M (fun k => ae_norm_map_source_uniform_cell_average_lp_le p hbc J (σ k) v M hM)
    hM ((Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto p hbc v).comp
      hσ.tendsto_atTop)

/-- Uniformly bounded pivot continuity of the operator in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) gives continuity along each bounded-pivot comparison direction at the
limit state. -/
private theorem continuousAt_operator_sub_smul {V H Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace Y] (p : Exponent) {b c : ℝ} (J : V →L[ℝ] H)
    (B : Lp V p.q (timeMeasure b c) → Y)
    (hc : ∀ u v M,
      (∀ k : ℕ, ∀ᵐ t ∂timeMeasure b c, ‖J (u k t)‖ ≤ M) →
      (∀ᵐ t ∂timeMeasure b c, ‖J (v t)‖ ≤ M) →
      Tendsto u atTop (𝓝 v) → Tendsto (fun k => B (u k)) atTop (𝓝 (B v)))
    (s w : Lp V p.q (timeMeasure b c))
    (hs : MemLp (fun t => J (s t)) ⊤ (timeMeasure b c))
    (hw : MemLp (fun t => J (w t)) ⊤ (timeMeasure b c)) :
    ContinuousAt (fun a : ℝ => B (s - a • w)) 0 := by
  rw [ContinuousAt,tendsto_nhds_iff_seq_tendsto]
  intro a ha
  let a' (k : ℕ) := max (-1) (min 1 (a k))
  let u (k : ℕ) := s - a' k • w
  have hclip : a' =ᶠ[atTop] a := by
    filter_upwards [ha.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))]
      with k hk
    simp only [a',min_eq_right hk.2.le,max_eq_right hk.1.le]
  have ha' : Tendsto a' atTop (𝓝 0) := ha.congr' hclip.symm
  have hu : Tendsto u atTop (𝓝 s) := by
    simpa only [u,zero_smul,sub_zero] using
      (tendsto_const_nhds (x := s)).sub (ha'.smul (tendsto_const_nhds (x := w)))
  let M := (eLpNorm (fun t => J (s t)) ⊤ (timeMeasure b c)).toReal
  let C := (eLpNorm (fun t => J (w t)) ⊤ (timeMeasure b c)).toReal
  have hM : ∀ᵐ t ∂timeMeasure b c, ‖J (s t)‖ ≤ M := ae_norm_le_eLpNorm_top hs
  have hC : ∀ᵐ t ∂timeMeasure b c, ‖J (w t)‖ ≤ C := ae_norm_le_eLpNorm_top hw
  have hC₀ : 0 ≤ C := ENNReal.toReal_nonneg
  have hub (k : ℕ) : ∀ᵐ t ∂timeMeasure b c, ‖J (u k t)‖ ≤ M+C := by
    filter_upwards [Lp.coeFn_sub s (a' k • w),Lp.coeFn_smul (a' k) w,hM,hC] with t ht ht' hs hw
    have hc : |a' k| ≤ 1 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
    change ‖J ((s - a' k • w) t)‖ ≤ _
    rw [ht,Pi.sub_apply,ht',Pi.smul_apply,map_sub,map_smul]
    calc
      _ ≤ ‖J (s t)‖ + ‖a' k • J (w t)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add hs ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hC₀))
  have hb := hc u s (M+C) hub (hM.mono fun t ht => ht.trans (le_add_of_nonneg_right hC₀)) hu
  simp only [zero_smul,sub_zero]
  exact hb.congr' (hclip.mono fun k hk => by simp only [Function.comp_apply,u,hk])

/-- A fixed linear gradient map sends the shifted coefficient field in `thm:coefficient-comparison`
(forthcoming revision of arXiv:2610.26466) to a continuous time-dual operator with the actual
spatial flux evaluations. -/
private theorem exists_continuous_slab_flux_profile {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Space n)} (hDb : Bornology.IsBounded D) {b c : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] (a : VectorField n)
    (ha : MemLp a p.q ((volume.restrict D).prod (volume.restrict (Ioo b c))))
    (J : V →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D)) :
    let m := timeMeasure b c
    ∃ B : Lp V p.q m → Lp (StrongDual ℝ V) p.dual.q m,
      Continuous B ∧ ∀ u, ∀ᵐ t ∂m, ∀ w : V,
        B u t w = ∫ x in D, inner ℝ
          (shiftedField A a (x,t.val) (J (u t) x)) (J w x) := by
  let μ := spatialMeasure D
  let X := Lp (HilbertVec n) p.q μ
  let Y := Lp (HilbertVec n) p.dual.q μ
  let Q : Y →L[ℝ] StrongDual ℝ V :=
    ((ContinuousLinearMap.compL ℝ V X ℝ).flip J).comp (Analysis.Internal.fluxLpPairing p)
  obtain ⟨F,hF,_,hphysical⟩ :=
    exists_continuous_iterated_shifted_nemytskii p (ν := ν) (Λ := Λ) A (D := D) hDb (b := b) (c := c) a ha
  obtain ⟨U,B,hB,hrep⟩ := exists_transported_time_operator (b := b) (c := c)
    (V := V) (X := X) (Y := Y) (W := StrongDual ℝ V) p p.dual J Q F hF
  refine ⟨B,hB,fun u => ?_⟩
  have hp := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (hphysical (U u))
  filter_upwards [hrep u,hp] with t ht ht'
  intro w
  rw [ht.2]
  change Analysis.Internal.fluxLpPairing p (F (U u) t.val) (J w) = _
  rw [Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [ht'] with x hx
  rw [hx,ht.1]

open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply)

/-- The actual shifted diffusion, reaction and damping in `thm:coefficient-comparison` (forthcoming
revision of arXiv:2610.26466) are represented by a time dual on the bounded-pivot graph. The dual is
strongly continuous on sequences with a shared pivot bound. -/
private theorem exists_slab_nonlinear_operator {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (background : VectorField n) (hBackground : MemLp background p.q (cylinderMeasure D b c))
    (reaction : Point n → ℝ → ℝ)
    (hReactionMeasurable : ∀ s, AEStronglyMeasurable (fun z => reaction z s)
      (cylinderMeasure D b c))
    (hReactionContinuous : ∀ᵐ z ∂(cylinderMeasure D b c), Continuous (reaction z))
    (reactionBound : ℝ)
    (hReactionBound : ∀ᵐ z ∂(cylinderMeasure D b c), ∀ s, |reaction z s| ≤ reactionBound) (α : ℝ)
    (G : V →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D))
    (j : V →L[ℝ] ValueLp D) :
    let m := timeMeasure b c
    let X := Lp V p.q m
    let Y := Lp (StrongDual ℝ V) p.dual.q m
    let Xb := {u : X // MemLp (fun t => j (u t)) ⊤ m}
    ∃ B : Xb → Y,
      (∀ u : Xb, ∀ᵐ t ∂m, ∀ w : V,
        B u t w = (∫ x in D, inner ℝ
          (shiftedField A background (x,t.val) (G (u.val t) x))
          (G w x)) + (∫ x in D, reaction (x,t.val) (j (u.val t) x) * j w x)
          + α * inner ℝ (j (u.val t)) (j w)) ∧
      ∀ (u : ℕ → Xb) (v : Xb) (M : ℝ),
        (∀ k, ∀ᵐ t ∂m, ‖j ((u k).val t)‖ ≤ M) →
        Tendsto (fun k => (u k).val) atTop (𝓝 v.val) → Tendsto (fun k => B (u k)) atTop (𝓝 (B v)) := by
  intro m X Y Xb
  let J := hToDual j
  have hJ (u : ValueLp D) (w : V) : J u w = inner ℝ u (j w) :=
    hToDual_apply j u w
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨F,hF,hFrep⟩ := exists_continuous_slab_flux_profile p (ν := ν) (Λ := Λ)
    (D := D) hDb (b := b) (c := c) A background hBackground G
  obtain ⟨T,K,hK,hT,hphysical⟩ := exists_continuous_iterated_reaction (D := D) hDb
    (b := b) (c := c) reaction hReactionMeasurable hReactionContinuous
    reactionBound hReactionBound
  obtain ⟨T₀,R,hR,hRrep⟩ := exists_transported_bounded_time_operator (b := b) (c := c)
    p.dual.q p.dual.q_lt_top.ne J T hT K (fun u => (hphysical u).mono fun _ ht => ht.1)
  have heval (u : Lp (ValueLp D) 2 m) : ∀ᵐ t ∂m, ∀ w : V,
      R u t w = ∫ x in D, reaction (x,t.val) (u t x) * j w x := by
    have hp := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (hphysical (T₀ u))
    filter_upwards [hRrep u,hp] with t ht hp
    intro w
    rw [ht.2.1,hJ]
    simp only [L2.inner_def,Real.inner_apply]
    apply integral_congr_ae
    filter_upwards [hp.2] with x hx
    rw [hx,ht.1]
  let U (u : Xb) := boundedPivotLift p 2 j u.val (u.property.mono_exponent le_top)
  let W (u : Xb) := boundedPivotLift p p.dual.q j u.val (u.property.mono_exponent le_top)
  let B (u : Xb) : Y := (F u.val + R (U u)) + α • J.compLp (W u)
  refine ⟨B, ?_, ?_⟩
  · intro u
    have hU := ae_bounded_pivot_lift_eq p 2 j u.val (u.property.mono_exponent le_top)
    have hW := ae_bounded_pivot_lift_eq p p.dual.q j u.val (u.property.mono_exponent le_top)
    filter_upwards [hFrep u.val, hU, hW, heval (U u), J.coeFn_compLp (W u),
      Lp.coeFn_add (F u.val) (R (U u)), Lp.coeFn_add (F u.val + R (U u)) (α • J.compLp (W u)),
      Lp.coeFn_smul α (J.compLp (W u))] with t hf hU hW hr hj h₁ h₂ h₃
    intro w
    change U u t = j (u.val t) at hU
    change ((F u.val + R (U u)) + α • J.compLp (W u)) t w = _
    rw [h₂, Pi.add_apply, h₁, Pi.add_apply, h₃, Pi.smul_apply, hj, hW]
    simp only [add_apply, smul_apply, smul_eq_mul, hf w, hr w, hU, hJ]
  · intro u v M hu h
    have hU : Tendsto (fun k => U (u k)) atTop (𝓝 (U v)) :=
      tendsto_bounded_pivot_lift_of_tendsto p 2 (by norm_num) j (fun k => (u k).val) v.val M hu
        (fun k => (u k).property.mono_exponent le_top) (v.property.mono_exponent le_top) h
    have hW : Tendsto (fun k => W (u k)) atTop (𝓝 (W v)) :=
      tendsto_bounded_pivot_lift_of_tendsto p p.dual.q p.dual.q_lt_top.ne j (fun k => (u k).val) v.val M hu
        (fun k => (u k).property.mono_exponent le_top) (v.property.mono_exponent le_top) h
    have hr := (hR.tendsto (U v)).comp hU
    have hw := ((J.compLpL p.dual.q m).continuous.tendsto (W v)).comp hW
    exact (((hF.tendsto v.val).comp h).add hr).add (hw.const_smul α)

/-- The ambient Minty map for `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) extends the physical operator. Its slice equation and convergence both use bounded
pivots. -/
private theorem exists_ambient_slab_nonlinear_operator {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {b c : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (data : SlabData p D b c) (α : ℝ)
    (G : V →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D))
    (j : V →L[ℝ] ValueLp D) :
    let m := timeMeasure b c
    let X := Lp V p.q m
    let Y := Lp (StrongDual ℝ V) p.dual.q m
    ∃ B : X → Y,
      (∀ u : X, MemLp (fun t => j (u t)) ⊤ m → ∀ᵐ t ∂m, ∀ w : V,
        B u t w = (∫ x in D, inner ℝ
          (shiftedField A data.background (x,t.val) (G (u t) x))
          (G w x)) + (∫ x in D, data.reaction (x,t.val) (j (u t) x) * j w x)
          + α * inner ℝ (j (u t)) (j w)) ∧
      ∀ (u : ℕ → X) (v : X) (M : ℝ),
        (∀ k, ∀ᵐ t ∂m, ‖j (u k t)‖ ≤ M) → (∀ᵐ t ∂m, ‖j (v t)‖ ≤ M) →
        Tendsto u atTop (𝓝 v) → Tendsto (fun k => B (u k)) atTop (𝓝 (B v)) := by
  intro m X Y
  classical
  obtain ⟨B, hB, hstrong⟩ := exists_slab_nonlinear_operator p (ν := ν) (Λ := Λ) hDb A
    data.background data.background_memLp data.reaction data.reaction_measurable
    data.reaction_continuous data.reactionBound data.reaction_bound α G j
  let E (u : X) : Y := if h : MemLp (fun t => j (u t)) ⊤ m then B ⟨u, h⟩ else 0
  refine ⟨E, ?_, ?_⟩
  · intro u hu
    simpa only [E, dif_pos hu] using hB ⟨u, hu⟩
  · intro u v M hu hv h
    have hb (w : X) (hw : ∀ᵐ t ∂m, ‖j (w t)‖ ≤ M) :
        MemLp (fun t => j (w t)) ⊤ m :=
      memLp_top_of_bound (j.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)) M hw
    have he (k : ℕ) : E (u k) = B ⟨u k, hb (u k) (hu k)⟩ := dif_pos (hb (u k) (hu k))
    have hev : E v = B ⟨v, hb v hv⟩ := dif_pos (hb v hv)
    simpa only [he, hev] using hstrong (fun k => ⟨u k, hb (u k) (hu k)⟩) ⟨v, hb v hv⟩ M hu h

/-- The sum of two spatial linear loads in `thm:coefficient-comparison` (forthcoming revision of
arXiv:2610.26466) has a Bochner class with their literal sum as representative. -/
private theorem exists_sum_time_load_profiles {T X H Y : Type*} [MeasurableSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure T} {q : ℝ≥0∞}
    (P : X →L[ℝ] Y) (J : H →L[ℝ] Y) (v : T → X) (w : T → H)
    (hv : MemLp v q μ) (hw : MemLp w q μ) :
    ∃ F : Lp Y q μ, ∀ᵐ t ∂μ, F t = P (v t) + J (w t) := by
  let f (t : T) := P (v t) + J (w t)
  have hf : MemLp f q μ := (P.comp_memLp' hv).add (J.comp_memLp' hw)
  exact ⟨hf.toLp f,hf.coeFn_toLp⟩

/-- The two fixed loads in `thm:coefficient-comparison` (forthcoming revision of arXiv:2610.26466)
can be represented as one time dual in the conjugate Bochner space. The scalar term uses the
boundedness of the density and the finite spatial measure. -/
private theorem exists_bounded_slab_load_profile {n : ℕ} (p : Exponent)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Space n)} (hDb : Bornology.IsBounded D) {b c : ℝ} (source : Point n → ℝ) (hq : MemLp source ⊤ (cylinderMeasure D b c))
    (vectorLoad : VectorField n) (hVectorLoad : MemLp vectorLoad p.dual.q (cylinderMeasure D b c))
    (G : V →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D))
    (j : V →L[ℝ] ValueLp D) :
    let m := timeMeasure b c
    ∃ F : Lp (StrongDual ℝ V) p.dual.q m,
      ∀ᵐ t ∂m, ∀ w : V, F t w =
        (∫ x in D, inner ℝ (vectorLoad (x,t.val)) (G w x)) +
        ∫ x in D, source (x,t.val) * j w x := by
  let J := hToDual j
  have hJ (u : ValueLp D) (w : V) : J u w = inner ℝ u (j w) :=
    hToDual_apply j u w
  let m := timeMeasure b c
  let μ : Measure (Space n) := volume.restrict D
  let η : Measure ℝ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let P : Lp (HilbertVec n) p.dual.q μ →L[ℝ] StrongDual ℝ V :=
    ((ContinuousLinearMap.compL ℝ V (Lp (HilbertVec n) p.q μ) ℝ).flip G).comp
      (Analysis.Internal.fluxLpPairing p)
  obtain ⟨l,hl,hlRep⟩ := Analysis.Internal.exists_lp_sections
    (μ := μ) (ν := η) (E := HilbertVec n) p.dual vectorLoad hVectorLoad
  obtain ⟨g,C,hC,hg,hgRep⟩ := exists_bounded_slab_value_profile (D := D) hDb (b := b) (c := c) source hq
  have hlRep' := (Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := c)).mpr hlRep
  have hgRep' := (Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := c)).mpr hgRep
  have hg₀ : MemLp (fun t : Time b c => g t.val) ⊤ m :=
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff (b := b) (T := c)).mpr hg
  have hg₁ : MemLp (fun t : Time b c => g t.val) p.dual.q m :=
    MemLp.of_bound hg₀.aestronglyMeasurable C (hgRep'.mono fun _ ht => ht.1)
  have hl₀ : MemLp (fun t : Time b c => l t.val) p.dual.q m :=
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff (b := b) (T := c)).mpr hl
  obtain ⟨H,hH⟩ := exists_sum_time_load_profiles P J (fun t : Time b c => l t.val)
    (fun t : Time b c => g t.val) hl₀ hg₁
  refine ⟨H,?_⟩
  filter_upwards [hH,hlRep',hgRep'] with t ht hl' hg'
  intro w
  rw [ht]
  change Analysis.Internal.fluxLpPairing p (l t.val) (G w) + J (g t.val) w = _
  rw [hJ]
  rw [Analysis.Internal.fluxLpPairing_apply]
  simp only [L2.inner_def,Real.inner_apply]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hl'] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [hg'.2] with x hx
    rw [hx]

open FunctionSpaces.Internal.Evolution (uniformStep uniformTime uniformTimeAverage uniformStepProfile
  uniformStepProfile_apply memLp_uniformStepProfile)
open Existence.Internal.Resolutivity.Dirichlet (dd12GradientProjection sourceUniformCellAverageLp)
private theorem ae_slab_slice_loads_memLp {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) {b c : ℝ} (data : SlabData p D b c) :
    ∀ᵐ t ∂timeMeasure b c,
      MemLp (fun x => data.vectorLoad (x,t.val)) p.dual.q (spatialMeasure D) ∧
      MemLp (fun x => data.source (x,t.val)) 2 (spatialMeasure D) := by
  let μ := spatialMeasure D
  let η : Measure ℝ := volume.restrict (Ioo b c)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hload := Analysis.Internal.ae_memLp_sections (μ := μ) (ν := η) p.dual data.vectorLoad_memLp
  let two : Exponent := ⟨2, by norm_num⟩
  have ht : two.q = 2 := by norm_num [two,Exponent.q]
  have hq₂ : MemLp data.source two.q (μ.prod η) := ht ▸ data.source_memLp
  have hsrc : ∀ᵐ t ∂η, MemLp (fun x => data.source (x,t)) 2 μ := by
    simpa only [ht] using Analysis.Internal.ae_memLp_sections two hq₂
  exact Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (hload.and hsrc)
private theorem step_profile_add_cell_average_lp_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {b c : ℝ} (hbc : b < c) (N : ℕ)
    (a : Fin (N + 1) → StrongDual ℝ V)
    (B F : Lp (StrongDual ℝ V) p.dual.q (timeMeasure b c))
    (hCell : ∀ k, a k + uniformTimeAverage hbc (Nat.succ_pos N) (fun t => B t) k =
      uniformTimeAverage hbc (Nat.succ_pos N) (fun t => F t) k) :
    (memLp_uniformStepProfile hbc (Nat.succ_pos N) a p.dual.q).toLp
      (uniformStepProfile hbc (Nat.succ_pos N) a) +
      sourceUniformCellAverageLp hbc p.dual.q N B =
      sourceUniformCellAverageLp hbc p.dual.q N F := by
  let hN := Nat.succ_pos N
  let d := (memLp_uniformStepProfile hbc hN a p.dual.q).toLp (uniformStepProfile hbc hN a)
  let C := sourceUniformCellAverageLp hbc p.dual.q N (Y := StrongDual ℝ V)
  have hd := (memLp_uniformStepProfile hbc hN a p.dual.q).coeFn_toLp
  have hb := (memLp_uniformStepProfile hbc hN (uniformTimeAverage hbc hN (fun t => B t))
    p.dual.q).coeFn_toLp
  have hf := (memLp_uniformStepProfile hbc hN (uniformTimeAverage hbc hN (fun t => F t))
    p.dual.q).coeFn_toLp
  change d + C B = C F
  apply Lp.ext
  filter_upwards [Lp.coeFn_add d (C B), hd, hb, hf] with t hz hd hb hf
  change d t = _ at hd
  change C B t = _ at hb
  change C F t = _ at hf
  rw [hz, Pi.add_apply, hd, hb, hf]
  exact hCell (FunctionSpaces.Internal.Evolution.uniformCellIndex hbc hN t)

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections map_timeMeasure)

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedAdjoint sourceMixedInclusion sourceMixedGraphToSobolev)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections map_timeMeasure)

private theorem raw_energy_of_mixed_profile {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b c : ℝ} (S : Time b c → MixedGraph p hD)
    (hS : MemLp S p.q (timeMeasure b c))
    (P : HPath D b c)
    (hP : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (S t) = P.interior t) :
    ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      HasEnergyOn p D b c u G ∧
        ∀ᵐ t ∂timeMeasure b c,
          (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ) ∧
          (fun x => G (x, t.val)) =ᵐ[spatialMeasure D] ((S t).val.fst.val.snd : Space n → HilbertVec n) := by
  let Z := sourceMixedGraphToSobolev p hD ∘ S
  have hZ : MemLp Z p.q (timeMeasure b c) := (sourceMixedGraphToSobolev p hD).comp_memLp' hS
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  obtain ⟨U, F, _, _, hsec, hnorm⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p hD b c Z hZ.aestronglyMeasurable
  obtain ⟨hu, hf, _, _⟩ := (hnorm p.q p.q_lt_top.ne hZ).2.2 rfl
  let e : Space n × Time b c → Space n × ℝ := Prod.map id Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioo)
  have heμ : Measure.map e (spaceTimeMeasure D b c) = cylinderMeasure D b c := by
    change Measure.map (Prod.map id Subtype.val) ((volume.restrict D).prod (timeMeasure b c)) =
      (volume.restrict D).prod (volume.restrict (Ioo b c))
    rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id, map_timeMeasure]
  let u := Function.extend e U 0
  let G := Function.extend e F 0
  have hev (x : Space n) (t : Time b c) : u (x, t.val) = U (x,t) :=
    he.injective.extend_apply U 0 (x,t)
  have heg (x : Space n) (t : Time b c) : G (x, t.val) = F (x,t) :=
    he.injective.extend_apply F 0 (x,t)
  have hmem {X : Type} [NormedAddCommGroup X] (g : Space n × Time b c → X)
      (hg : MemLp g p.q (spaceTimeMeasure D b c)) :
      MemLp (Function.extend e g 0) p.q (cylinderMeasure D b c) := by
    rw [← heμ, he.memLp_map_measure_iff]
    exact hg.ae_eq (ae_of_all _ fun z => (he.injective.extend_apply g 0 z).symm)
  refine ⟨u, G, ⟨hmem U hu, hmem F hf, ?_⟩, ?_⟩
  · apply (ae_timeMeasure_iff (P := fun t => FunctionSpaces.HasWeakGradientOn D
      (fun x => u (x,t)) (fun x i => G (x,t) i))).mp
    filter_upwards [hsec] with t ht
    simpa only [hev, heg] using ht.2.2
  · filter_upwards [hsec, hP] with t ht hPₜ
    have hv := (S t).property
    change ((Z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      (sourceMixedInclusion p hD (S t) : Space n → ℝ) at hv
    rw [hPₜ] at hv
    refine ⟨by simpa only [hev] using ht.1.symm.trans hv, ?_⟩
    change (fun x => G (x, t.val)) =ᵐ[spatialMeasure D] ((Z t).val.snd : Space n → HilbertVec n)
    simpa only [heg] using ht.2.1.symm

/-- Recover the physical balance by transporting the slice representatives of the mixed limit. -/
private theorem slab_of_bounded_reaction_profile {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b c : ℝ} (hbc : b < c) (A : StructureOperator n)
    (a J : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (r : Space n × ℝ → ℝ → ℝ) (α : ℝ) (g₀ : ValueLp D)
    (U : HPath D b c) (s : Time b c → MixedGraph p hD)
    (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hs : MemLp s p.q (timeMeasure b c)) (he : MemLp e p.dual.q (timeMeasure b c))
    (hstart : U (initialTime hbc) = g₀)
    (hU : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (s t) = U.interior t)
    (hder : HasDD2GraphDerivative p hD U e)
    (hbal : ∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
      let grad := fun x => ψ.val.fst.val.snd x
      let F := fun x => shiftedField A a (x,t.val) ((s t).val.fst.val.snd x) + J (x,t.val)
      let Q := fun x => q (x,t.val) - r (x,t.val) ((s t).val.snd x)
      Integrable (fun x => inner ℝ (F x) (grad x)) (spatialMeasure D) ∧
      Integrable (fun x => Q x * ψ.val.snd x) (spatialMeasure D) ∧
      e t ψ + (∫ x in D, inner ℝ (F x) (grad x)) + α * inner ℝ (s t).val.snd ψ.val.snd =
        ∫ x in D, Q x * ψ.val.snd x) :
    ∃ W : CorrectionSlab p hD b c,
      MixedSlabBalance W A a (fun z => A z (a z) - J z) (fun z => q z - r z (W.value z)) α ∧
        W.path (initialTime hbc) = g₀ := by
  obtain ⟨u, G, henergy, hsec⟩ := raw_energy_of_mixed_profile p hD s hs U hU
  let W : CorrectionSlab p hD b c :=
    { value := u
      gradient := G
      path := U
      profile := s
      derivative := e
      profile_memLp := hs
      derivative_memLp := he
      energy := henergy
      derivative_eq := hder
      profile_eq := hU
      value_eq := hsec.mono fun _ ht => ht.1
      gradient_eq := hsec.mono fun _ ht => ht.2 }
  refine ⟨W, ?_, hstart⟩
  unfold MixedSlabBalance
  filter_upwards [hbal, hU, hsec] with t ht hUt hsect
  intro ψ
  let grad := fun x => ψ.val.fst.val.snd x
  let F := fun x => shiftedField A a (x,t.val) ((s t).val.fst.val.snd x) + J (x,t.val)
  let flux := fun x =>
    A (x,t.val) (a (x,t.val) + G (x,t.val)) - (A (x,t.val) (a (x,t.val)) - J (x,t.val))
  let Q := fun x => q (x,t.val) - r (x,t.val) ((s t).val.snd x)
  let source := fun x => q (x,t.val) - r (x,t.val) (u (x,t.val))
  have hflux : (fun x => inner ℝ (flux x) (grad x)) =ᵐ[spatialMeasure D]
      (fun x => inner ℝ (F x) (grad x)) := by
    filter_upwards [hsect.2] with x hx
    apply congrArg (fun y => inner ℝ y (grad x))
    simp only [flux, F, hx, shiftedField]
    abel
  have hpivot : (s t).val.snd = U.interior t := hUt
  have hv : (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] ((s t).val.snd : Space n → ℝ) := by
    rw [hpivot]
    exact hsect.1
  have hQ : (fun x => source x * ψ.val.snd x) =ᵐ[spatialMeasure D]
      (fun x => Q x * ψ.val.snd x) := by
    filter_upwards [hv] with x hx
    simp only [source, Q, hx]
  have hb := ht ψ
  change Integrable (fun x => inner ℝ (flux x) (grad x)) (spatialMeasure D) ∧
    Integrable (fun x => source x * ψ.val.snd x) (spatialMeasure D) ∧
    e t ψ + (∫ x in D, inner ℝ (flux x) (grad x)) + α * inner ℝ (U.interior t) ψ.val.snd =
      ∫ x in D, source x * ψ.val.snd x
  refine ⟨hb.1.congr hflux.symm, hb.2.1.congr hQ.symm, ?_⟩
  rw [← hpivot, integral_congr_ae hflux, integral_congr_ae hQ]
  exact hb.2.2



private theorem net_slice_balance_eq {slope load op diff force react source damping : ℝ}
    (hs : slope = load - op) (hf : load = force + source)
    (hb : op = diff + react + damping) :
    slope + (diff - force) + damping = source - react := by
  linarith only [hs,hf,hb]

set_option maxHeartbeats 600000 in
private theorem slab_from_pointwise_dual_balance {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (data : SlabData p D b c) (α : ℝ) (g₀ : ValueLp D)
    (U : HPath D b c) (s : Time b c → MixedGraph p hD)
    (e F B : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hs : MemLp s p.q (timeMeasure b c)) (he : MemLp e p.dual.q (timeMeasure b c))
    (hstart : U (initialTime hbc) = g₀)
    (hU : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (s t) = U.interior t)
    (hder : HasDD2GraphDerivative p hD U e)
    (heval : ∀ᵐ t ∂timeMeasure b c, e t = F t - B t)
    (hF0 : ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      F t w = (∫ x in D, inner ℝ (data.vectorLoad (x,t.val)) (w.val.fst.val.snd x)) +
        ∫ x in D, data.source (x,t.val) * w.val.snd x)
    (hB0 : ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      B t w = (∫ x in D, inner ℝ
        (shiftedField A data.background (x,t.val) ((s t).val.fst.val.snd x))
        (w.val.fst.val.snd x)) +
        (∫ x in D, data.reaction (x,t.val) ((s t).val.snd x) * w.val.snd x) +
        α * inner ℝ (s t).val.snd w.val.snd) :
    ∃ W : CorrectionSlab p hD b c,
      MixedSlabBalance W A data.background (fun z => A z (data.background z) + data.vectorLoad z)
        (fun z => data.source z - data.reaction z (W.value z)) α ∧
      W.path (initialTime hbc) = g₀ := by
  let m := timeMeasure b c
  let V := MixedGraph p hD
  have hstate := Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (ae_slab_state_flux_memLp p (ν := ν) (Λ := Λ) hD hDb A
      data.background data.background_memLp data.reaction data.reaction_measurable
      data.reaction_continuous data.reactionBound data.reaction_bound)
  have hbal' : ∀ᵐ t ∂m, ∀ w : V,
      let grad := fun x => w.val.fst.val.snd x
      let flux := fun x => shiftedField A data.background (x,t.val) ((s t).val.fst.val.snd x) -
        data.vectorLoad (x,t.val)
      let source := fun x => data.source (x,t.val) - data.reaction (x,t.val) ((s t).val.snd x)
      Integrable (fun x => inner ℝ (flux x) (grad x)) (spatialMeasure D) ∧
      Integrable (fun x => source x * w.val.snd x) (spatialMeasure D) ∧
      e t w + (∫ x in D, inner ℝ (flux x) (grad x)) + α * inner ℝ (s t).val.snd w.val.snd =
        ∫ x in D, source x * w.val.snd x := by
    filter_upwards [heval,hF0,hB0,hstate,ae_slab_slice_loads_memLp p hDb data]
      with t ht hf hb hs' hl
    intro w
    have hgrad := Lp.memLp w.val.fst.val.snd
    have hval := Lp.memLp w.val.snd
    have hdiff := (Analysis.Internal.integrable_dual_inner p (hs' (s t)).1 hgrad)
    have hvector := Analysis.Internal.integrable_dual_inner p hl.1 hgrad
    have hReac := (hs' (s t)).2.integrable_mul hval
    have hSrc := hl.2.integrable_mul hval
    let grad := fun x => w.val.fst.val.snd x
    let val := fun x => w.val.snd x
    let df := fun x => inner ℝ
      (shiftedField A data.background (x,t.val) ((s t).val.fst.val.snd x)) (grad x)
    let vf := fun x => inner ℝ (data.vectorLoad (x,t.val)) (grad x)
    let rf := fun x => data.reaction (x,t.val) ((s t).val.snd x) * val x
    let sf := fun x => data.source (x,t.val) * val x
    let flux := fun x => shiftedField A data.background (x,t.val) ((s t).val.fst.val.snd x) -
      data.vectorLoad (x,t.val)
    let src := fun x => data.source (x,t.val) - data.reaction (x,t.val) ((s t).val.snd x)
    have hflux : (fun x => inner ℝ (flux x) (grad x)) = df - vf := by
      funext x
      exact inner_sub_left _ _ _
    have hsrc : (fun x => src x * val x) = sf - rf := by
      funext x
      exact sub_mul _ _ _
    change Integrable (fun x => inner ℝ (flux x) (grad x)) (spatialMeasure D) ∧
      Integrable (fun x => src x * val x) (spatialMeasure D) ∧
      e t w + (∫ x, inner ℝ (flux x) (grad x) ∂spatialMeasure D) +
        α * inner ℝ (s t).val.snd w.val.snd = ∫ x, src x * val x ∂spatialMeasure D
    rw [hflux,hsrc]
    have hi : Integrable df (spatialMeasure D) := hdiff
    have hj : Integrable vf (spatialMeasure D) := hvector
    have hr : Integrable rf (spatialMeasure D) := hReac
    have hq : Integrable sf (spatialMeasure D) := hSrc
    refine ⟨hi.sub hj, hq.sub hr, ?_⟩
    have hdf : (∫ x, (df - vf) x ∂spatialMeasure D) =
        (∫ x, df x ∂spatialMeasure D) - ∫ x, vf x ∂spatialMeasure D := integral_sub hi hj
    have hsf : (∫ x, (sf - rf) x ∂spatialMeasure D) =
        (∫ x, sf x ∂spatialMeasure D) - ∫ x, rf x ∂spatialMeasure D := integral_sub hq hr
    have heq : e t w = F t w - B t w :=
      congrArg (fun l : StrongDual ℝ V => l w) ht
    have hfe : F t w = (∫ x, vf x ∂spatialMeasure D) +
        ∫ x, sf x ∂spatialMeasure D := hf w
    have hbe : B t w = (∫ x, df x ∂spatialMeasure D) +
        (∫ x, rf x ∂spatialMeasure D) + α * inner ℝ (s t).val.snd w.val.snd := hb w
    let damping := α * inner ℝ (s t).val.snd w.val.snd
    exact (congrArg (fun d : ℝ => e t w + d + damping) hdf).trans
      ((net_slice_balance_eq heq hfe hbe).trans hsf.symm)
  obtain ⟨W, hW, hW₀⟩ := slab_of_bounded_reaction_profile p hD hbc A data.background
    (-data.vectorLoad) data.source data.reaction α g₀ U s e hs he
    hstart hU hder (by simpa only [Pi.neg_apply, sub_eq_add_neg] using hbal')
  exact ⟨W, by simpa only [Pi.neg_apply, sub_neg_eq_add] using hW, hW₀⟩

set_option maxHeartbeats 4500000 in
private theorem shifted_slab_of_bounded_load {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (data : SlabData p D b c) (hq : MemLp data.source ⊤ (cylinderMeasure D b c))
    (α : ℝ) (hα : 0 ≤ α) (g₀ : ValueLp D) :
    ∃ W : CorrectionSlab p hD b c,
      MixedSlabBalance W A data.background (fun z => A z (data.background z) + data.vectorLoad z)
        (fun z => data.source z - data.reaction z (W.value z)) α ∧
      W.path (initialTime hbc) = g₀ := by
  let m := timeMeasure b c
  let V := MixedGraph p hD
  let j := sourceMixedInclusion p hD
  let instV := slabGraphNormedAddCommGroup p hD
  let spaceV := slabGraphNormedSpace p hD
  let completeV := sourceMixedGraph_complete p hD
  let instDual := slabGraphDualNormedAddCommGroup p hD
  let spaceDual := mixedGraphDualNormedSpace p hD
  let : NormedAddCommGroup V := instV
  let : NormedSpace ℝ V := spaceV
  let : CompleteSpace V := completeV
  let X := Lp V p.q m
  let Y := Lp (StrongDual ℝ V) p.dual.q m
  obtain ⟨v,g,M,J,G,hEq,hM,hJ,hG⟩ :=
    exists_uniform_shifted_mesh_energy hn p (ν := ν) (Λ := Λ) hD hDb hbc A data α hα g₀
  let S N := (memLp_uniformStepProfile hbc (Nat.succ_pos N) (v N) p.q).toLp
    (uniformStepProfile hbc (Nat.succ_pos N) (v N))
  let a N (k : Fin (N+1)) := (uniformStep b c (N+1))⁻¹ •
    sourceMixedAdjoint p hD (g N k.succ - g N k.castSucc)
  let d N := (memLp_uniformStepProfile hbc (Nat.succ_pos N) (a N) p.dual.q).toLp
    (uniformStepProfile hbc (Nat.succ_pos N) (a N))
  let P N := sourceUniformCellAverageLp hbc p.q N (Y := V)
  let C N := @sourceUniformCellAverageLp b c hbc (StrongDual ℝ V) instDual spaceDual
    (by infer_instance) p.dual.q N
  let meanDual (N : ℕ) := @uniformTimeAverage (StrongDual ℝ V) instDual spaceDual
    b c hbc (N+1) (Nat.succ_pos N)
  let E := boundedPivotSubmodule p (b := b) (c := c) j
  have hE (w : X) : w ∈ E ↔ MemLp (fun t => j (w t)) ⊤ m := mem_bounded_pivot_submodule_iff p j w
  have hj (N k) : g N k.succ = j (v N k) := ((hEq N).2 k).1
  have hnorm (N k) : ‖j (v N k)‖ ≤ √M := by rw [← hj]; exact Real.le_sqrt_of_sq_le (hM N k.succ)
  have hval (N k) : ‖(v N k).val.snd‖ ≤ √M := hnorm N k
  have hS : ∃ K : ℝ, ∀ N, ‖S N‖ ≤ K :=
    exists_uniform_mixed_step_norm_bound hn p hD hDb hbc v (√M) G hval hG
  have hd : ∃ K : ℝ, ∀ N, ‖d N‖ ≤ K :=
    exists_uniform_shifted_mesh_slope_norm_bound p (ν := ν) (Λ := Λ) hD hDb hbc A
      data.background data.background_memLp data.reaction data.reaction_measurable
      data.reaction_continuous data.reactionBound data.reaction_bound
      data.vectorLoad data.vectorLoad_memLp α data.source hq v g (√M) G
      (fun N k => Real.le_sqrt_of_sq_le (hM N k)) hG
      (fun N k w => ((hEq N).2 k).2 w)
  obtain ⟨s,e,g₁,σ,hσ,hs,he,hfinal⟩ := exists_mixed_mesh_weak_limits (V := V) (H := ValueLp D)
    (sourceMixedGraph_reflexive p hD) hbc p S d
    (fun N => g N (Fin.last (N+1))) hS hd ⟨√M,fun N => Real.le_sqrt_of_sq_le (hM N _)⟩
  have hSv (N : ℕ) : (S N : Time b c → V) =ᵐ[m] uniformStepProfile hbc (Nat.succ_pos N) (v N) :=
    (memLp_uniformStepProfile hbc (Nat.succ_pos N) (v N) p.q).coeFn_toLp
  have hdv (N : ℕ) : (d N : Time b c → StrongDual ℝ V) =ᵐ[m]
      uniformStepProfile hbc (Nat.succ_pos N) (a N) :=
    (memLp_uniformStepProfile hbc (Nat.succ_pos N) (a N) p.dual.q).coeFn_toLp
  have hSbound (N : ℕ) : ∀ᵐ t ∂m, ‖j (S N t)‖ ≤ √M := by
    filter_upwards [hSv N] with t ht
    rw [ht,uniformStepProfile_apply]
    exact hnorm N _
  have hsv : MemLp (fun t => j (s t)) ⊤ m :=
    memLp_top_map_of_weak_time_lp p j (fun k => S (σ k)) s (√M) hs
      (fun k => hSbound (σ k))
  have hboundary := mixed_boundary_of_mesh_limits p hD hbc g g₀ g₁ v
    (fun N => (hEq N).1) (fun N k => (hj N k).symm) S d hSv hdv s e σ hσ hs he hfinal M J hM hJ
  obtain ⟨U,hstart,hfinish,hU,hder,henergy⟩ :=
    exists_mixed_energy_path_of_boundary p hD hDb hbc s e (Lp.memLp s) (Lp.memLp e)
      hsv g₀ g₁ hboundary
  have henergyfull : (∫ t, e t (s t) ∂m) = (‖g₁‖ ^ 2 - ‖g₀‖ ^ 2) / 2 := by
    simpa only [hstart,hfinish,timeSliceMeasure_initialTime_terminalTime] using
      (henergy (initialTime hbc) (terminalTime hbc) hbc.le).symm
  let I := dd12GradientProjection p hD
  have hI (w : V) : I w = w.val.fst.val.snd := rfl
  have hjv (w : V) : j w = w.val.snd := rfl
  obtain ⟨F,hF0⟩ := @exists_bounded_slab_load_profile n p V instV spaceV D hDb b c
    data.source hq data.vectorLoad data.vectorLoad_memLp I j
  obtain ⟨B,hB0,hBstrong⟩ := @exists_ambient_slab_nonlinear_operator n p ν Λ V instV spaceV D hDb b c A
    inferInstance data α I j
  have hBphys (u : X) (hu : MemLp (fun t => j (u t)) ⊤ m) : ∀ᵐ t ∂m, ∀ w : V,
      B u t w = (∫ x in D, inner ℝ
          (shiftedField A data.background (x,t.val) ((u t).val.fst.val.snd x))
          (w.val.fst.val.snd x)) + (∫ x in D, data.reaction (x,t.val) ((u t).val.snd x) * w.val.snd x)
          + α * inner ℝ (u t).val.snd w.val.snd := by
    filter_upwards [hB0 u hu] with t ht
    intro w
    simpa only [hI,hjv] using ht w
  have hSmem (N : ℕ) : MemLp (fun t => j (S N t)) ⊤ m :=
    memLp_top_of_bound (j.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (S N))) (√M) (hSbound N)
  have hmono (N : ℕ) (w : X) (hw : w ∈ E) :
      0 ≤ ∫ t, (C N (B (S N)) t - C N (B (P N w)) t) (S N t - P N w t) ∂m := by
    let M' := (eLpNorm (fun t => j (w t)) ⊤ m).toReal
    have hM' := ae_norm_le_eLpNorm_top ((hE w).1 hw)
    have hp := ae_norm_map_source_uniform_cell_average_lp_le p hbc j N w M' hM'
    have hPmem := memLp_top_of_bound
      (j.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (P N w))) M' hp
    have hm := ae_shifted_slab_dual_mono p (ν := ν) (Λ := Λ) hD hDb A
      data.background data.background_memLp data.reaction data.reaction_measurable
      data.reaction_continuous data.reaction_monotone data.reactionBound data.reaction_bound α hα
      (S N) (P N w) (B (S N)) (B (P N w)) (hBphys (S N) (hSmem N)) (hBphys (P N w) hPmem)
    let wK := uniformTimeAverage hbc (Nat.succ_pos N) (fun t => w t)
    have hPw : (P N w : Time b c → V) =ᵐ[m] uniformStepProfile hbc (Nat.succ_pos N) wK :=
      (memLp_uniformStepProfile hbc (Nat.succ_pos N) wK p.q).coeFn_toLp
    exact @integral_cell_average_lp_sub_nonneg_of_step_profiles V instV spaceV completeV
      p b c hbc N (B (S N)) (B (P N w)) (S N) (P N w) (v N) wK (hSv N) hPw hm
  have hbal (N : ℕ) : d N + C N (B (S N)) = C N F := by
    let hN := Nat.succ_pos N
    have hCell (k : Fin (N+1)) :
        a N k + meanDual N (fun t => B (S N) t) k =
          meanDual N (fun t => F t) k := by
      let l := uniformTime hbc hN k.castSucc
      let rightEnd := uniformTime hbc hN k.succ
      let mₖ := timeSliceMeasure l rightEnd
      have hm : mₖ ≤ m := Measure.restrict_le_self
      have hBEval : ∀ᵐ t ∂mₖ, ∀ w : V,
          B (S N) t w = (∫ x in D, inner ℝ
            (shiftedField A data.background (x,t.val) (I (v N k) x)) (I w x)) +
            (∫ x in D, data.reaction (x,t.val) (j (v N k) x) * j w x) +
            α * inner ℝ (j (v N k)) (j w) := by
        filter_upwards [ae_mono hm (hB0 (S N) (hSmem N)),ae_mono hm (hSv N),
          ae_restrict_mem (μ := m) (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice l rightEnd)]
          with t hb hs' ht
        have hsK : S N t = v N k := hs'.trans
          (FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbc hN (v N) k t ht)
        intro w
        rw [hb w, hsK]
      have hBint : Integrable (fun t => B (S N) t) m :=
        (Lp.memLp (B (S N))).integrable p.dual.q_one_lt.le
      have hμ : cylinderMeasure D l.val rightEnd.val ≤ cylinderMeasure D b c :=
        Measure.prod_mono le_rfl (Measure.restrict_mono
          (Ioo_subset_Ioo l.property.1 rightEnd.property.2) le_rfl)
      exact
        @uniform_cell_slope_add_physical_dual_average n p ν Λ V instV spaceV D hDb
          b c hbc A inferInstance (N+1) hN k
          data.background (data.background_memLp.mono_measure hμ)
          data.reaction (fun s => (data.reaction_measurable s).mono_measure hμ)
          (ae_mono hμ data.reaction_continuous) data.reactionBound (ae_mono hμ data.reaction_bound)
          data.source (data.source_memLp.mono_measure hμ)
          data.vectorLoad (data.vectorLoad_memLp.mono_measure hμ) α I j
          (g N k.succ) (g N k.castSucc) (v N k) (hj N k) (B (S N)) F
          (hBint.mono_measure hm) (((Lp.memLp F).integrable p.dual.q_one_lt.le).mono_measure hm)
          ((hBEval.and (ae_mono hm hF0)).mono fun _ ht w => ⟨ht.1 w, ht.2 w⟩)
          (fun w => by simpa only [hI,hjv] using ((hEq N).2 k).2 w)
    exact @step_profile_add_cell_average_lp_eq V instV spaceV p b c hbc N (a N) (B (S N)) F hCell
  let f (i : ℕ) : Y := C (σ i) F
  let β (i : ℕ) : Y := C (σ i) (B (S (σ i)))
  have hb (i : ℕ) : β i = f i - d (σ i) := by
    have hh := hbal (σ i)
    change d (σ i) + β i = f i at hh
    exact @eq_sub_of_add_eq' Y
      (@Lp.instAddCommGroup (Time b c) (StrongDual ℝ V) _ p.dual.q m instDual)
      (β i) (f i) (d (σ i)) hh
  have hf : Tendsto f atTop (𝓝 F) :=
    (@Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto
      (StrongDual ℝ V) instDual spaceDual (by infer_instance) p.dual b c hbc F).comp hσ.tendsto_atTop
  have hstep (i : ℕ) :
      (‖g (σ i) (Fin.last (σ i+1))‖ ^ 2 - ‖g₀‖ ^ 2) / 2 ≤
        ∫ t, d (σ i) t (S (σ i) t) ∂m := by
    have hh := integral_mixed_step_slope_pairing p hD hbc (Nat.succ_pos (σ i))
      (g (σ i)) (v (σ i)) (hj (σ i))
    have hjump : 0 ≤ ∑ k : Fin (σ i+1), ‖g (σ i) k.succ - g (σ i) k.castSucc‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrep : (∫ t, d (σ i) t (S (σ i) t) ∂m) =
        ∫ t, uniformStepProfile hbc (Nat.succ_pos (σ i)) (a (σ i)) t
          (uniformStepProfile hbc (Nat.succ_pos (σ i)) (v (σ i)) t) ∂m := by
      apply integral_congr_ae
      filter_upwards [hdv (σ i), hSv (σ i)] with t ht ht'
      rw [ht,ht']
    have htest := hrep.trans hh
    rw [(hEq (σ i)).1] at htest
    linarith only [htest, hjump]
  have hdiag : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ t, β i t (S (σ i) t) ∂m) ≤ (∫ t, (F-e) t (s t) ∂m) + ε := by
    simpa only [hb] using
      (@eventually_time_dual_diagonal_le V (ValueLp D) instV spaceV completeV
        inferInstance inferInstance p b c s F e (fun i => S (σ i)) f (fun i => d (σ i))
        g₀ g₁ (fun i => g (σ i) (Fin.last (σ i+1))) hs hf
        (hfinal ((innerSL ℝ).flip g₁)) hstep henergyfull)
  have hident : e = F - B s := @eq_sub_of_averaged_time_minty V instV spaceV completeV p b c hbc σ hσ
    s e F B E (dense_bounded_pivot_submodule p (b := b) (c := c) j) ((hE s).2 hsv)
    (fun w hw => continuousAt_operator_sub_smul p j B hBstrong s w hsv ((hE w).1 hw))
    (fun w hw => tendsto_operator_projected_test p hbc j σ hσ B hBstrong w ((hE w).1 hw))
    S d hS.choose hd.choose hS.choose_spec hd.choose_spec hs he hbal hmono hdiag
  have heval : (e : Time b c → StrongDual ℝ V) =ᵐ[m] (fun t => F t - B s t) :=
    hident.symm ▸ Lp.coeFn_sub F (B s)
  exact slab_from_pointwise_dual_balance p (ν := ν) (Λ := Λ)
    hD hDb hbc A data α g₀ U s e F (B s)
    (Lp.memLp s) (Lp.memLp e) hstart hU hder heval
    (hF0.mono fun t ht w => by simpa only [hI,hjv] using ht w) (hBphys s hsv)


public theorem bounded_reaction_mixed_energy_evolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) (a J : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c))) (hJ : MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c))) (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c))) (r : Space n × ℝ → ℝ → ℝ) (hrMeas : ∀ v, Measurable (fun z => r z v)) (hrCont : ∀ z, Continuous (r z)) (hrMono : ∀ z, Monotone (r z)) (F : ℝ) (hrBound : ∀ z v, |r z v| ≤ F) (α : ℝ) (hα : 0 ≤ α) (g₀ : ValueLp D) : ∃ W : CorrectionSlab p hD b c, MixedSlabBalance W A a (fun z => A z (a z) - J z) (fun z => q z - r z (W.value z)) α ∧ W.path (initialTime hbc) = g₀ := by
  have hm : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b c))))
  have hq' : MemLp q ⊤ (cylinderMeasure D b c) := hm.symm ▸ hq
  have ha' : MemLp a p.q (cylinderMeasure D b c) := hm.symm ▸ ha
  have hJ' : MemLp (-J) p.dual.q (cylinderMeasure D b c) := hm.symm ▸ hJ.neg
  let data : SlabData p D b c :=
    { background := a
      background_memLp := ha'
      reaction := r
      reaction_measurable := fun v => (hrMeas v).aestronglyMeasurable
      reaction_continuous := Eventually.of_forall hrCont
      reaction_monotone := Eventually.of_forall hrMono
      reactionBound := F
      reaction_bound := Eventually.of_forall hrBound
      source := q
      source_memLp := hq'.mono_exponent le_top
      vectorLoad := -J
      vectorLoad_memLp := hJ' }
  obtain ⟨W, hW, hstart⟩ :=
    shifted_slab_of_bounded_load hn p (ν := ν) (Λ := Λ) hD hDb hbc A data hq' α hα g₀
  exact ⟨W, by simpa only [data, Pi.neg_apply, ← sub_eq_add_neg] using hW, hstart⟩

/-- Bounded-load mixed evolution with the prescribed initial value, obtained by
setting the bounded nonlinear reaction to zero. -/
public theorem monotone_mixed_energy_evolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (a J : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hJ : MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : (Space n × ℝ → ℝ)) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (α : ℝ) (hα : 0 ≤ α) (g₀ : ValueLp D) :
    ∃ W : CorrectionSlab p hD b c, MixedSlabBalance W A a (fun z => A z (a z) - J z) q α ∧
      W.path (initialTime hbc) = g₀ := by
  simpa only [sub_zero] using
    bounded_reaction_mixed_energy_evolution hn p ν Λ A D hD hDb b c hbc a J ha hJ q hq
      (fun _ _ => 0) (fun _ => measurable_const) (fun _ => continuous_const)
      (fun _ _ _ _ => le_rfl) 0 (by intro _ _; simp only [abs_zero, le_refl]) α hα g₀

end

end BoundedReactionEvolution

end PParabolic.Coefficient.Internal

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (ValueLp spatialMeasure ZeroTraceClass)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedGraph_norm sourceMixedInclusion)
open FunctionSpaces.Internal.Evolution (norm_closedPath_le_of_ae)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections)

theorem mixed_coercivity_below_two {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (hp : p.val < 2)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ K : ℝ, 0 < K ∧ ∀ φ : MixedGraph p hD,
      ‖φ‖ ^ p.val ≤ K *
        ((eLpNorm (fun x => φ.val.fst.val.snd x) p.q (spatialMeasure D)).toReal ^ p.val +
          1 + ‖sourceMixedInclusion p hD φ‖ ^ (2 : ℕ)) := by
  obtain ⟨R, hR, _, _, _, hP⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb
  have hp0 : 0 < p.val := lt_trans zero_lt_one p.one_lt
  let C := R ^ p.val + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (Real.rpow_nonneg hR.le _)
  let B := (2 : ℝ) ^ p.val
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B * C, mul_pos hB (zero_lt_one.trans_le hC), ?_⟩
  intro φ
  let g := ‖φ.val.fst.val.snd‖
  let h := ‖sourceMixedInclusion p hD φ‖
  have hval : ‖φ.val.fst.val.fst‖ ≤ R * g := by
    simpa only [g, Lp.norm_def] using hP φ
  have hz : ‖φ.val.fst‖ ^ p.val ≤ C * g ^ p.val := by
    rw [ZeroTraceClass.norm_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
    calc
      _ ≤ (R * g) ^ p.val + g ^ p.val :=
        add_le_add (Real.rpow_le_rpow (norm_nonneg _) hval hp0.le) le_rfl
      _ = C * g ^ p.val := by rw [Real.mul_rpow hR.le (norm_nonneg _)]; ring
  have hh : h ^ p.val ≤ 1 + h ^ (2 : ℕ) := by
    by_cases h₁ : h ≤ 1
    · have H := Real.rpow_le_rpow (norm_nonneg _) h₁ hp0.le
      rw [Real.one_rpow] at H
      exact H.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have H := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h₁)) hp.le
      rw [Real.rpow_two] at H
      exact H.trans (le_add_of_nonneg_left zero_le_one)
  have hsum : ‖φ‖ ^ p.val ≤ B * (‖φ.val.fst‖ ^ p.val + h ^ p.val) := by
    rw [sourceMixedGraph_norm]
    change (‖φ.val.fst‖ + h) ^ p.val ≤ _
    let M := max ‖φ.val.fst‖ h
    have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
    have hmax : M ^ p.val ≤ ‖φ.val.fst‖ ^ p.val + h ^ p.val := by
      rcases le_total ‖φ.val.fst‖ h with hle | hle
      · rw [show M = h from max_eq_right hle]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [show M = ‖φ.val.fst‖ from max_eq_left hle]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    have hle : ‖φ.val.fst‖ + h ≤ 2 * M := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      _ ≤ (2 * M) ^ p.val := Real.rpow_le_rpow (by positivity) hle hp0.le
      _ = B * M ^ p.val := Real.mul_rpow (by norm_num) hM
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax hB.le
  change ‖φ‖ ^ p.val ≤ B * C * (g ^ p.val + 1 + h ^ (2 : ℕ))
  calc
    _ ≤ B * (‖φ.val.fst‖ ^ p.val + h ^ p.val) := hsum
    _ ≤ B * (C * g ^ p.val + C * (1 + h ^ (2 : ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      exact add_le_add hz (hh.trans (le_mul_of_one_le_left (by positivity) hC))
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- Almost-everywhere order of the raw values gives order at every closed-slab time. -/
theorem ae_time_order_on_closed_slab {n : ℕ} (D : Set (Space n)) (hD : IsOpen D)
    (b c : ℝ) (hbc : b < c) (U V : HPath D b c) (u v : (Space n × ℝ → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D b c)))
    (hv : AEStronglyMeasurable v (volume.restrict (spaceTimeCylinder D b c)))
    (hU : ∀ᵐ t ∂timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hV : ∀ᵐ t ∂timeMeasure b c,
      (fun x => v (x,t.val)) =ᵐ[spatialMeasure D] (V.interior t : Space n → ℝ))
    (hle : u ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] v) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, U t x ≤ V t x := by
  have hprod : ∀ᵐ z ∂(spatialMeasure D).prod (volume.restrict (Ioo b c)), u z ≤ v z := by
    rw [spatialMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hle
  have hsections : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      u (x,t.val) ≤ v (x,t.val) :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections hprod)
  let W : C(ClosedTime b c, ValueLp D) :=
    ⟨fun t => Lp.posPart (U t - V t), Lp.continuous_posPart.comp (U.continuous.sub V.continuous)⟩
  have hW : ∀ᵐ t ∂timeMeasure b c, ‖W (Time.toClosed t)‖ ≤ 0 := by
    filter_upwards [hsections, hU, hV] with t ht huₜ hvₜ
    have hzero : W (Time.toClosed t) = 0 := by
      apply Lp.ext
      change (Lp.posPart (U.interior t - V.interior t) : Space n → ℝ) =ᵐ[spatialMeasure D] _
      filter_upwards [Lp.coeFn_posPart (U.interior t - V.interior t),
        Lp.coeFn_sub (U.interior t) (V.interior t), Lp.coeFn_zero ℝ 2 (spatialMeasure D),
        ht, huₜ, hvₜ] with x hpos hsub h0 hx hux hvx
      rw [hpos, hsub, Pi.sub_apply, ← hux, ← hvx, h0, max_eq_right (sub_nonpos.mpr hx)]
      rfl
    rw [hzero, norm_zero]
  intro t
  have hzero : W t = 0 := norm_le_zero_iff.mp (norm_closedPath_le_of_ae hbc W 0 hW t)
  have hWeq := Lp.ext_iff.mp hzero
  change (Lp.posPart (U t - V t) : Space n → ℝ) =ᵐ[spatialMeasure D] _ at hWeq
  filter_upwards [hWeq, Lp.coeFn_posPart (U t - V t), Lp.coeFn_sub (U t) (V t),
    Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x heq hpos hsub h0
  rw [hpos, hsub, Pi.sub_apply, h0] at heq
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq heq)

/-- Changing the product norm leaves the two components of a mixed graph vector intact. -/
private noncomputable def mixedGraphProductEquiv {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) :
    MixedGraph p hD ≃L[ℝ] PParabolic.Comparison.Internal.zeroTraceL2Graph p hD := by
  let E := WithLp.prodContinuousLinearEquiv 1 ℝ (ZeroTraceClass p hD) (ValueLp D)
  refine ContinuousLinearEquiv.ofSubmodules E (MixedGraph p hD)
    (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) ?_
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨E.symm z, hz, E.apply_symm_apply z⟩

set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
/-- A nonpositive residual on nonnegative smooth tests extends in the mixed time norm. -/
theorem mixed_nonnegative_test_density {n : ℕ} (p : Exponent) (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (J : (Space n × ℝ → HilbertVec n))
    (hJ : MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)))
    (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : MemLp e p.dual.q (timeMeasure b c))
    (htest : ∀ (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c))
      (ψ : Time b c → MixedGraph p hD),
        (∀ z, 0 ≤ φ.val z) → MemLp ψ p.q (timeMeasure b c) →
        (∀ᵐ t ∂timeMeasure b c,
          (fun x => (ψ t).val.snd x) =ᵐ[spatialMeasure D] fun x => φ.val (x,t.val)) →
        (∫ t, (e t (ψ t) + (∫ x in D, inner ℝ (J (x,t.val)) ((ψ t).val.fst.val.snd x)))
          ∂timeMeasure b c) ≤ 0)
    (ψ : Time b c → MixedGraph p hD) (hψ : MemLp ψ p.q (timeMeasure b c))
    (hpos : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (ψ t).val.snd x)
    (s r : ℝ) (hbs : b < s) (hrc : r < c)
    (hsupp : ∀ᵐ t ∂timeMeasure b c, t.val ∉ Icc s r → ψ t = 0) :
    (∫ t, (e t (ψ t) + (∫ x in D, inner ℝ (J (x,t.val)) ((ψ t).val.fst.val.snd x)))
      ∂timeMeasure b c) ≤ 0 := by
  classical
  let μ := spatialMeasure D
  let τ := timeMeasure b c
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hJprod : MemLp J p.dual.q (μ.prod (volume.restrict (Ioo b c))) := by
    change MemLp J p.dual.q ((volume.restrict D).prod (volume.restrict (Ioo b c)))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hJ
  obtain ⟨F, hF, hFsections⟩ :=
    PParabolic.Analysis.Internal.exists_lp_sections (μ := μ) (ν := volume.restrict (Ioo b c))
      p.dual J hJprod
  have hFa : ∀ᵐ t ∂τ, (F t.val : Space n → HilbertVec n) =ᵐ[μ] fun x => J (x,t.val) :=
    ae_timeMeasure_iff.mpr hFsections
  have hFt : MemLp (fun t : Time b c => F t.val) p.dual.q τ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hF
  obtain ⟨d, hd, hd_apply⟩ :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual p hD
      (fun t => F t.val) hFt
  obtain ⟨L, hL⟩ :=
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.exists_sourceTimeDualPairing p
      (fun t => e t - d t) (he.sub hd)
  have hLraw (w : Time b c → MixedGraph p hD) (hw : MemLp w p.q τ) :
      L (hw.toLp w) = ∫ t, (e t (w t) + ∫ x in D,
        inner ℝ (J (x,t.val)) ((w t).val.fst.val.snd x)) ∂τ := by
    refine (hL w hw).trans (integral_congr_ae ?_)
    filter_upwards [hFa] with t ht
    have hflux : (∫ x, inner ℝ (F t.val x) ((w t).val.fst.val.snd x) ∂μ) =
        ∫ x, inner ℝ (J (x,t.val)) ((w t).val.fst.val.snd x) ∂μ :=
      integral_congr_ae (ht.mono fun x hx =>
        congrArg (fun j => inner ℝ j ((w t).val.fst.val.snd x)) hx)
    change e t (w t) - d t (w t) = _
    calc
      _ = e t (w t) - -(∫ x, inner ℝ (F t.val x) ((w t).val.fst.val.snd x) ∂μ) :=
        congrArg (fun y : ℝ => e t (w t) - y) (hd_apply t (w t))
      _ = _ := (sub_neg_eq_add _ _).trans (congrArg (fun y : ℝ => e t (w t) + y) hflux)
  let : NormedAddCommGroup (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
    PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup p hD
  let : NormedSpace ℝ (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
    PParabolic.Comparison.Internal.timeDensityGraphNormedSpace p hD
  let E := mixedGraphProductEquiv p hD
  let Z (t : Time b c) := E (ψ t)
  have hZ : MemLp Z p.q τ := E.toContinuousLinearMap.comp_memLp' hψ
  have hZpos : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, 0 ≤ (Z t).val.2 x := hpos
  obtain ⟨U, hU, hlim⟩ :=
    PParabolic.Comparison.Internal.exists_positive_joint_graph_density p D hD b c hbc Z hZ hZpos
  let P := E.symm.toContinuousLinearMap.compLpL p.q τ
  let R := L.comp P
  have hR (k : ℕ) : R (U k) ≤ 0 := by
    have hk := hU k
    unfold PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative at hk
    obtain ⟨φ, hφ, hcφ, hsφ, hφpos, hsections⟩ := hk
    let w : Time b c → MixedGraph p hD := fun t => E.symm (U k t)
    have hw : MemLp w p.q τ := E.symm.toContinuousLinearMap.comp_memLp' (Lp.memLp (U k))
    have hPw : P (U k) = hw.toLp w := Lp.ext
      ((E.symm.toContinuousLinearMap.coeFn_compLpL (U k)).trans hw.coeFn_toLp.symm)
    have hwval : ∀ᵐ t ∂τ, (fun x => (w t).val.snd x) =ᵐ[μ] fun x => φ (x,t.val) := by
      filter_upwards [hsections] with t ht
      exact ht.1
    change L (P (U k)) ≤ 0
    exact ((congrArg L hPw).trans (hLraw w hw)).le.trans
      (htest ⟨φ, hφ, hcφ, hsφ⟩ w hφpos hw hwval)
  have hPZ : P (hZ.toLp Z) = hψ.toLp ψ := by
    apply Lp.ext
    filter_upwards [E.symm.toContinuousLinearMap.coeFn_compLpL (hZ.toLp Z),
      hZ.coeFn_toLp, hψ.coeFn_toLp] with t h₁ h₂ h₃
    exact h₁.trans ((congrArg E.symm h₂).trans ((E.symm_apply_apply (ψ t)).trans h₃.symm))
  have hs : R (hZ.toLp Z) ≤ 0 :=
    le_of_tendsto ((R.continuous.tendsto _).comp hlim) (Eventually.of_forall hR)
  change L (P (hZ.toLp Z)) ≤ 0 at hs
  exact ((congrArg L hPZ).trans (hLraw ψ hψ)).ge.trans hs

section PositivePartTimeChain

open scoped InnerProductSpace
open Coefficient.Internal (HasPivotDerivative HasBochnerDerivative bochnerTimeDifferenceQuotients
  positivePartEnergyDifferentiability)
open FunctionSpaces.Internal.Evolution
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_apply)
open Equation.Internal.LocalEnergy.Weak (memLp_timeMeasure_iff)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)
open Analysis.Internal.Analysis (positivePartEnergy positivePartEnergy_eq_integral_max)

private theorem continuous_memLp_on_Icc {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} (hf : Continuous f) (s t : ℝ) (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Icc s t)) := by
  let : IsFiniteMeasure (volume.restrict (Icc s t)) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc s t))
  exact (memLp_const C).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

theorem _root_.PParabolic.Coefficient.Internal.evolution_continuous_memLp_on_Icc {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} (hf : Continuous f) (s t : ℝ) (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Icc s t)) :=
  continuous_memLp_on_Icc hf s t q

private theorem integral_scalar_quotient_limit {F : ℝ → ℝ} (hF : Continuous F)
    {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun h : ℝ => ∫ x in Icc s t, h⁻¹ * (F (x+h) - F x))
      (𝓝[>] 0) (𝓝 (F t - F s)) := by
  have havg (x : ℝ) : Tendsto (fun h : ℝ => h⁻¹ * ∫ r in x..x+h, F r)
      (𝓝[>] 0) (𝓝 (F x)) := by
    have H := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable x x)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
    have H' := H.tendsto_slope_zero_right
    simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using H'
  apply ((havg t).sub (havg s)).congr
  intro h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (show IntervalIntegrable (fun x => F (x+h)) volume s t from
      (hF.comp (continuous_add_const h)).intervalIntegrable s t)
      (hF.intervalIntegrable s t), intervalIntegral.integral_comp_add_right]
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) s (s+h)) (hF.intervalIntegrable (s+h) (t+h))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) s t) (hF.intervalIntegrable t (t+h))
  rw [← mul_sub]
  apply congrArg (h⁻¹ * ·)
  linarith only [ha, hb]

theorem _root_.PParabolic.Coefficient.Internal.evolution_integral_scalar_quotient_limit {F : ℝ → ℝ} (hF : Continuous F)
    {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun h : ℝ => ∫ x in Icc s t, h⁻¹ * (F (x+h) - F x))
      (𝓝[>] 0) (𝓝 (F t - F s)) :=
  integral_scalar_quotient_limit hF hst

private theorem time_zero_extend_coe {X : Type*} [Zero X] {b T : ℝ}
    (f : Time b T → X) (t : Time b T) : IntervalPartition.zeroExtend f t.val = f t := by
  rw [IntervalPartition.zeroExtend, dif_pos t.property]

theorem _root_.PParabolic.Coefficient.Internal.evolution_timeZeroExtend_coe {X : Type*} [Zero X] {b T : ℝ}
    (f : Time b T → X) (t : Time b T) : IntervalPartition.zeroExtend f t.val = f t :=
  time_zero_extend_coe f t

private theorem time_zero_extend_memLp {X : Type*} [NormedAddCommGroup X]
    {b T : ℝ} {q : ℝ≥0∞} {f : Time b T → X} (hf : MemLp f q (timeMeasure b T)) :
    MemLp (IntervalPartition.zeroExtend f) q volume := by
  have hres : MemLp (IntervalPartition.zeroExtend f) q (volume.restrict (Ioo b T)) :=
    memLp_timeMeasure_iff.mp (by simpa only [time_zero_extend_coe] using hf)
  rw [← memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet] at hres
  exact hres.ae_eq (Eventually.of_forall fun x => by
    by_cases hx : x ∈ Ioo b T <;> simp [hx, IntervalPartition.zeroExtend])

theorem _root_.PParabolic.Coefficient.Internal.evolution_timeZeroExtend_memLp {X : Type*} [NormedAddCommGroup X]
    {b T : ℝ} {q : ℝ≥0∞} {f : Time b T → X} (hf : MemLp f q (timeMeasure b T)) :
    MemLp (IntervalPartition.zeroExtend f) q volume :=
  time_zero_extend_memLp hf

private theorem continuous_pivot_difference {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    {s t : ℝ} (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
    Tendsto (fun h : ℝ => eLpNorm (fun x =>
      h⁻¹ • hToDual j (Z (projIcc b T hbt.le (x+h)) - Z (projIcc b T hbt.le x)) -
        IntervalPartition.zeroExtend d x) p.dual.q (volume.restrict (Icc s t)))
      (𝓝[>] 0) (𝓝 0) := by
  let U : ℝ → StrongDual ℝ V := fun x => hToDual j (Z (projIcc b T hbt.le x))
  have hU : Continuous U := (hToDual j).continuous.comp (Z.continuous.comp continuous_projIcc)
  have he (τ : Time b T) : U τ.val = hToDual j (Z (Time.toClosed τ)) := by
    dsimp only [U]
    rw [show projIcc b T hbt.le τ.val = Time.toClosed τ from projIcc_of_mem _ (Time.toClosed τ).property]
  have hUlp : MemLp U p.dual.q (volume.restrict (Ioo b T)) :=
    (continuous_memLp_on_Icc hU b T p.dual.q).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hdLp : MemLp (IntervalPartition.zeroExtend d) p.dual.q (volume.restrict (Ioo b T)) :=
    (time_zero_extend_memLp hd).restrict _
  have hweak : HasBochnerDerivative (b := b) (T := T) U (IntervalPartition.zeroExtend d) := by
    intro φ hφ hc hs
    have hφ' := hφ.continuous_deriv (by simp)
    obtain ⟨C₁, hC₁⟩ := hc.deriv.exists_bound_of_continuous hφ'
    obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuous hφ.continuous
    have hi₁ : Integrable (fun τ : Time b T => deriv φ τ.val • U τ.val)
        (timeMeasure b T) := ((memLp_timeMeasure_iff.mpr hUlp).integrable p.dual.q_one_lt.le).bdd_smul C₁
      (hφ'.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ : Time b T => hC₁ τ.val)
    have hi₂ : Integrable (fun τ : Time b T => φ τ.val • d τ)
        (timeMeasure b T) := (hd.integrable p.dual.q_one_lt.le).bdd_smul C₂
      (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ : Time b T => hC₂ τ.val)
    have hvec : (∫ τ : Time b T, deriv φ τ.val • U τ.val ∂timeMeasure b T) =
        -(∫ τ, φ τ.val • d τ ∂timeMeasure b T) := by
      ext v
      let ev : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      change ev (∫ τ : Time b T, deriv φ τ.val • U τ.val ∂timeMeasure b T) =
        ev (-(∫ τ, φ τ.val • d τ ∂timeMeasure b T))
      rw [map_neg, ← ev.integral_comp_comm hi₁, ← ev.integral_comp_comm hi₂]
      simpa only [map_smul, smul_eq_mul, ev, ContinuousLinearMap.apply_apply, he,
        hToDual_apply, mul_comm] using hder v φ hφ hc hs
    change (∫ x in Ioo b T, deriv φ x • U x) =
      -(∫ x in Ioo b T, φ x • IntervalPartition.zeroExtend d x)
    rw [← integral_subtype_comap measurableSet_Ioo, ← integral_subtype_comap measurableSet_Ioo]
    simpa only [FunctionSpaces.Evolution.timeMeasure, time_zero_extend_coe] using hvec
  have hl := (bochnerTimeDifferenceQuotients b T hbt p.dual.q
    p.dual.q_one_lt.le p.dual.q_lt_top.ne).1 U (IntervalPartition.zeroExtend d)
      hUlp hdLp hweak s t hbs hst htT
  simpa only [U, map_sub] using hl

theorem _root_.PParabolic.Coefficient.Internal.evolution_continuousPivot_difference {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    {s t : ℝ} (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
    Tendsto (fun h : ℝ => eLpNorm (fun x =>
      h⁻¹ • hToDual j (Z (projIcc b T hbt.le (x+h)) - Z (projIcc b T hbt.le x)) -
        IntervalPartition.zeroExtend d x) p.dual.q (volume.restrict (Icc s t)))
      (𝓝[>] 0) (𝓝 0) :=
  continuous_pivot_difference hbt p j Z hd hder hbs hst htT

private theorem dual_pairing_integrable {ι V : Type*} [MeasurableSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ι} {a : ι → V} {d : ι → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ) :
    Integrable (fun x => d x (a x)) μ := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hd ha)

theorem _root_.PParabolic.Coefficient.Internal.evolution_dual_pairing_integrable {ι V : Type*} [MeasurableSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ι} {a : ι → V} {d : ι → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ) :
    Integrable (fun x => d x (a x)) μ :=
  dual_pairing_integrable p ha hd

private theorem dual_pairing_integral_tendsto {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ℝ} {a : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ)
    {ι : Type*} {l : Filter ι} {A : ι → ℝ → V} {D : ι → ℝ → StrongDual ℝ V}
    (hA : ∀ i, MemLp (A i) p.q μ) (hD : ∀ i, MemLp (D i) p.dual.q μ)
    (hAl : Tendsto (fun i => eLpNorm (A i - a) p.q μ) l (𝓝 0))
    (hDl : Tendsto (fun i => eLpNorm (D i - d) p.dual.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, D i x (A i x) ∂μ) l (𝓝 (∫ x, d x (a x) ∂μ)) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let B := (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing μ p.q p.dual.q
  have hA' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' A hA a ha).mpr hAl
  have hD' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD d hd).mpr hDl
  have hcontinuous : Continuous (fun z : Lp V p.q μ × Lp (StrongDual ℝ V) p.dual.q μ =>
      B z.1 z.2) := (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have he (f : ℝ → V) (g : ℝ → StrongDual ℝ V) (hf : MemLp f p.q μ)
      (hg : MemLp g p.dual.q μ) : B (hf.toLp f) (hg.toLp g) = ∫ x, g x (f x) ∂μ := by
    rw [show B (hf.toLp f) (hg.toLp g) = ∫ x, hg.toLp g x (hf.toLp f x) ∂μ from
      (NormedSpace.inclusionInDoubleDual ℝ V).lpPairing_eq_integral _ _]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hlim := (hcontinuous.tendsto _).comp (hA'.prodMk_nhds hD')
  change Tendsto (fun i => B ((hA i).toLp (A i)) ((hD i).toLp (D i))) l
    (𝓝 (B (ha.toLp a) (hd.toLp d))) at hlim
  simpa only [he] using hlim

theorem _root_.PParabolic.Coefficient.Internal.evolution_dual_pairing_integral_tendsto {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Exponent) {μ : Measure ℝ} {a : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ)
    {ι : Type*} {l : Filter ι} {A : ι → ℝ → V} {D : ι → ℝ → StrongDual ℝ V}
    (hA : ∀ i, MemLp (A i) p.q μ) (hD : ∀ i, MemLp (D i) p.dual.q μ)
    (hAl : Tendsto (fun i => eLpNorm (A i - a) p.q μ) l (𝓝 0))
    (hDl : Tendsto (fun i => eLpNorm (D i - d) p.dual.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, D i x (A i x) ∂μ) l (𝓝 (∫ x, d x (a x) ∂μ)) :=
  dual_pairing_integral_tendsto p ha hd hA hD hAl hDl

/-- Integrate the forward convexity bounds over any compact interior interval. -/
private theorem convex_pivot_chain {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (p : Exponent) (j : V →L[ℝ] H)
    (Z : C(ClosedTime b T, H)) {d : Time b T → StrongDual ℝ V}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hder : HasPivotDerivative j Z d)
    {w : Time b T → V} (hw : MemLp w p.q (timeMeasure b T))
    (Φ : H → ℝ) (hΦ : Continuous Φ) (G : H → H)
    (hsupport : ∀ a c : H, inner ℝ (c-a) (G a) ≤ Φ c - Φ a ∧
      Φ c - Φ a ≤ inner ℝ (c-a) (G c))
    (hvalue : ∀ᵐ τ ∂timeMeasure b T, j (w τ) = G (Z (Time.toClosed τ))) :
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E b T ∧
      (∀ t : ClosedTime b T, E t.val = Φ (Z t)) ∧
      (∀ᵐ τ ∂timeMeasure b T, HasDerivAt E (d τ (w τ)) τ.val) ∧
      ∀ s t : ClosedTime b T, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ (w τ) ∂timeSliceMeasure s t := by
  let z : ℝ → H := fun x => Z (projIcc b T hbt.le x)
  let f : ℝ → ℝ := Φ ∘ z
  have hz : Continuous z := Z.continuous.comp continuous_projIcc
  have hf : Continuous f := hΦ.comp hz
  have hzclosed (t : ClosedTime b T) : z t.val = Z t := by
    dsimp only [z]
    rw [projIcc_of_mem _ t.property]
  let W := IntervalPartition.zeroExtend w
  let D := IntervalPartition.zeroExtend d
  let g : ℝ → ℝ := fun x => D x (W x)
  have hW : MemLp W p.q volume := time_zero_extend_memLp hw
  have hD : MemLp D p.dual.q volume := time_zero_extend_memLp hd
  have hg : Integrable g volume := dual_pairing_integrable p hW hD
  have hgtime (τ : Time b T) : g τ.val = d τ (w τ) := by
    dsimp only [g, D, W]
    rw [time_zero_extend_coe, time_zero_extend_coe]
  have hval : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → j (W x) = G (z x) := by
    apply ae_mem_Ioo_imp_of_ae_timeMeasure
    filter_upwards [hvalue] with τ hτ
    change j (IntervalPartition.zeroExtend w τ.val) = G (z (Time.toClosed τ).val)
    rw [time_zero_extend_coe, hzclosed (Time.toClosed τ)]
    exact hτ
  have hinc (s t : ℝ) (hbs : b < s) (hst : s ≤ t) (htT : t < T) :
      f t - f s = ∫ x in s..t, g x := by
    let μ := volume.restrict (Icc s t)
    let Q := fun (h x : ℝ) => h⁻¹ • hToDual j (z (x+h) - z x)
    let R := fun (h x : ℝ) => W (x+h)
    let M := fun (h x : ℝ) => h⁻¹ * (f (x+h) - f x)
    have hWμ : MemLp W p.q μ := hW.restrict _
    have hDμ : MemLp D p.dual.q μ := hD.restrict _
    have hR (h : ℝ) : MemLp (R h) p.q μ :=
      (hW.comp_measurePreserving (measurePreserving_add_right volume h)).restrict _
    have hQ (h : ℝ) : MemLp (Q h) p.dual.q μ :=
      continuous_memLp_on_Icc (by dsimp only [Q]; fun_prop) s t p.dual.q
    have hM (h : ℝ) : Integrable (M h) μ :=
      (continuous_memLp_on_Icc (by dsimp only [M]; fun_prop) s t 1).integrable le_rfl
    have hQl : Tendsto (fun h => eLpNorm (Q h - D) p.dual.q μ) (𝓝[>] 0) (𝓝 0) :=
      continuous_pivot_difference hbt p j Z hd hder hbs hst htT
    have hRl : Tendsto (fun h => eLpNorm (R h - W) p.q μ) (𝓝[>] 0) (𝓝 0) := by
      have hl := (bochnerTimeDifferenceQuotients b T hbt p.q p.q_one_lt.le p.q_lt_top.ne).2
        W (hW.restrict _) s t hbs hst htT
      exact hl.mono_left nhdsWithin_le_nhds
    have hlow := dual_pairing_integral_tendsto p hWμ hDμ (fun _ => hWμ) hQ
      (by simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds) hQl
    have hupp := dual_pairing_integral_tendsto p hWμ hDμ hR hQ hRl hQl
    have hbnd : ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ᵐ x ∂μ, Q h x (W x) ≤ M h x) ∧ (∀ᵐ x ∂μ, M h x ≤ Q h x (R h x)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htT))] with h hh hsmall
      have hh' : 0 < h := hh
      have hsmall' : h < T-t := hsmall
      have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hval
      have hpt : ∀ᵐ x ∂μ, Q h x (W x) ≤ M h x ∧ M h x ≤ Q h x (R h x) := by
        filter_upwards [ae_restrict_of_ae hval, ae_restrict_of_ae hshift,
          ae_restrict_mem measurableSet_Icc] with x hx hx' hxt
        have h₀ : x ∈ Ioo b T := ⟨hbs.trans_le hxt.1, hxt.2.trans_lt htT⟩
        have h₁ : x+h ∈ Ioo b T := ⟨by linarith [h₀.1], by linarith [hxt.2]⟩
        have he₀ := hx h₀
        have he₁ := hx' h₁
        dsimp only [Q, M, R, f, Function.comp_apply]
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hToDual_apply, hToDual_apply, he₀, he₁]
        exact ⟨mul_le_mul_of_nonneg_left (hsupport (z x) (z (x+h))).1 (inv_nonneg.mpr hh'.le),
          mul_le_mul_of_nonneg_left (hsupport (z x) (z (x+h))).2 (inv_nonneg.mpr hh'.le)⟩
      exact ⟨hpt.mono fun _ hx => hx.1, hpt.mono fun _ hx => hx.2⟩
    have hmid : Tendsto (fun h => ∫ x, M h x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, g x ∂μ)) := by
      apply hlow.squeeze' hupp
      · filter_upwards [hbnd] with h hh
        exact integral_mono_ae (dual_pairing_integrable p hWμ (hQ h)) (hM h) hh.1
      · filter_upwards [hbnd] with h hh
        exact integral_mono_ae (hM h) (dual_pairing_integrable p (hR h) (hQ h)) hh.2
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
    exact tendsto_nhds_unique (integral_scalar_quotient_limit hf hst) hmid
  let m := (b+T)/2
  let E : ℝ → ℝ := fun x => f m + ∫ r in m..x, g r
  have hm : m ∈ Ioo b T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hE : Continuous E :=
    continuous_const.add (hg.continuous_primitive m)
  have hEeq : EqOn E f (Icc b T) := by
    rw [← closure_Ioo hbt.ne]
    apply closure_minimal ?_ (isClosed_eq hE hf)
    intro x hx
    change E x = f x
    rcases le_total m x with hx' | hx'
    · have h := hinc m x hm.1 hx' hx.2
      dsimp only [E]
      linarith only [h]
    · have h := hinc x m hx.1 hx' hm.2
      dsimp only [E]
      rw [intervalIntegral.integral_symm]
      linarith only [h]
  have hEac : AbsolutelyContinuousOnInterval E b T := by
    apply (contDiff_const (c := f m) (n := (1 : ℕ∞))).contDiffOn.absolutelyContinuousOnInterval.add
    apply hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    simpa only [uIcc_of_le hbt.le] using Ioo_subset_Icc_self hm
  have hderE : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt E (g x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x hx
    exact (hx m).const_add _
  have hderTime : ∀ᵐ τ ∂timeMeasure b T, HasDerivAt E (d τ (w τ)) τ.val := by
    filter_upwards [ae_timeMeasure_of_ae_volume hderE] with τ hτ
    simpa only [hgtime] using hτ
  refine ⟨E, hEac, fun t => (hEeq t.property).trans (congrArg Φ (hzclosed t)), hderTime, ?_⟩
  intro s t hst
  have hinc' : E t.val - E s.val = ∫ r in s.val..t.val, g r := by
    simpa only [E, add_sub_add_left_eq_sub] using
      intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable (a := m) (b := t.val))
        (hg.intervalIntegrable (a := m) (b := s.val))
  rw [hinc', ← integral_timeSliceMeasure_comp s t hst]
  exact integral_congr_ae (Eventually.of_forall hgtime)

set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
/-- The positive-part energy has an absolutely continuous representative on the closed slab. -/
theorem mixed_positive_part_closed_energy_identity {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (d : HPath D b c)
    (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : MemLp e p.dual.q (timeMeasure b c))
    (hd : HasDD2GraphDerivative p hD d e)
    (s : Time b c → MixedGraph p hD) (hs : MemLp s p.q (timeMeasure b c))
    (hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => positivePart (d.interior t x)) :
    Integrable (fun t => e t (s t)) (timeMeasure b c) ∧
    ∃ Φ : ℝ → ℝ, AbsolutelyContinuousOnInterval Φ b c ∧
      (∀ t : ClosedTime b c, Φ t.val = (∫ x in D, positivePart (d t x) ^ (2 : ℕ)) / 2) ∧
      (∀ᵐ t ∂timeMeasure b c, HasDerivAt Φ (e t (s t)) t.val) ∧
      ∀ t₀ t₁ : ClosedTime b c, t₀ ≤ t₁ →
        Φ t₁.val - Φ t₀.val = ∫ t, e t (s t) ∂timeSliceMeasure t₀ t₁ := by
  let energy : ValueLp D → ℝ := fun x => (1 / 2 : ℝ) * ‖Lp.posPart x‖ ^ 2
  obtain ⟨_, _, hEnergy, hR⟩ := positivePartEnergyDifferentiability D hD.measurableSet
  have hsupport (u v : ValueLp D) :
      inner ℝ (v - u) (Lp.posPart u) ≤ energy v - energy u ∧
        energy v - energy u ≤ inner ℝ (v - u) (Lp.posPart v) := by
    have hl := (hR u (v - u)).2.1
    have hu := (hR v (u - v)).2.1
    rw [add_sub_cancel, real_inner_comm (v - u) (Lp.posPart u)] at hl
    have hre : inner ℝ (Lp.posPart v) (u - v) = -inner ℝ (v - u) (Lp.posPart v) := by
      rw [← neg_sub v u, inner_neg_right, real_inner_comm (v - u) (Lp.posPart v)]
    rw [add_sub_cancel, hre] at hu
    change 0 ≤ energy u - energy v - (-inner ℝ (v - u) (Lp.posPart v)) at hu
    exact ⟨sub_nonneg.mp hl, by linarith only [hu]⟩
  have hpos : ∀ᵐ t ∂timeMeasure b c,
      sourceMixedInclusion p hD (s t) = Lp.posPart (d (Time.toClosed t)) := by
    filter_upwards [hspos] with t ht
    exact Lp.ext (ht.trans (Lp.coeFn_posPart (d.interior t)).symm)
  obtain ⟨Φ, hac, heq, hderiv, hinc⟩ :=
    convex_pivot_chain hbc p (sourceMixedInclusion p hD) d he hd.test hs
      energy hEnergy.continuous Lp.posPart hsupport hpos
  refine ⟨dual_pairing_integrable p hs he, Φ, hac, ?_, hderiv, hinc⟩
  intro t
  rw [heq t]
  have hE := positivePartEnergy_eq_integral_max (d t) 0
  change energy (d t) = _
  rw [show energy (d t) = positivePartEnergy (d t) 0 by
    simp only [energy, positivePartEnergy, sub_zero], hE, integral_const_mul]
  simp only [div_eq_mul_inv, one_mul]
  rw [mul_comm]
  apply congrArg (· * (2 : ℝ)⁻¹)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx
  have hx₀ : (0 : ValueLp D) x = 0 := hx
  rw [hx₀, sub_zero]

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open FunctionSpaces.Internal.Replacement.Order (positivePartClass positivePartClass_value_ae
  positivePartClass_gradient_ae)

private theorem mixed_flux_pairing_integrable {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (J : Space n × ℝ → HilbertVec n)
    (hJ : MemLp J p.dual.q (cylinderMeasure D b c))
    (s : Time b c → MixedGraph p hD) (hs : MemLp s p.q (timeMeasure b c)) :
    Integrable (fun t => ∫ x in D, inner ℝ (J (x,t.val)) ((s t).val.fst.val.snd x))
      (timeMeasure b c) := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨F, hF, hFsections⟩ :=
    PParabolic.Analysis.Internal.exists_lp_sections (μ := spatialMeasure D)
      (ν := volume.restrict (Ioo b c)) p.dual J hJ
  obtain ⟨δ, hδ, hδ_apply⟩ :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual p hD
      (fun t : Time b c => F t.val) (memLp_timeMeasure_iff.mpr hF)
  exact (dual_pairing_integrable p hs hδ).neg.congr (by
    filter_upwards [ae_timeMeasure_iff.mpr hFsections] with t ht
    change -(δ t (s t)) = _
    rw [hδ_apply, neg_neg]
    exact integral_congr_ae (ht.mono fun x hx =>
      congrArg (fun j => inner ℝ j ((s t).val.fst.val.snd x)) hx))

private theorem positive_difference_gradient {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (U V : Sobolev p hD) (w : MixedGraph p hD)
    (hw : (w.val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => positivePart ((U - V).val.fst x)) :
    (w.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      FunctionSpaces.SobolevTruncation.levelGradient 0 ((U - V).val.fst : Space n → ℝ)
        ((U - V).val.snd : Space n → HilbertVec n) := by
  have heq : ZeroTraceClass.toSobolev p hD w.val.fst = positivePartClass (U - V) := by
    apply Sobolev.value_injective p hD
    have hwval : (w.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] w.val.snd :=
      w.property
    exact Lp.ext (hwval.trans (hw.trans (positivePartClass_value_ae (U - V)).symm))
  have hg := congrArg (fun z : Sobolev p hD => z.val.snd) heq
  change w.val.fst.val.snd = (positivePartClass (U - V)).val.snd at hg
  rw [hg]
  exact positivePartClass_gradient_ae (U - V)

private theorem positive_difference_flux_nonneg {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A] {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (a : Space n × ℝ → HilbertVec n) {u v : Space n × ℝ → ℝ}
    {Ju Jv : Space n × ℝ → HilbertVec n} (hu : HasEnergyOn p D b c u Ju)
    (hv : HasEnergyOn p D b c v Jv) (s : Time b c → MixedGraph p hD)
    (hs : ∀ᵐ t ∂timeMeasure b c, (s t).val.snd =ᵐ[spatialMeasure D]
      fun x => positivePart (u (x,t.val) - v (x,t.val))) :
    ∀ᵐ t ∂timeMeasure b c, 0 ≤ ∫ x in D, inner ℝ
      (A (x,t.val) (a (x,t.val) + Ju (x,t.val)) - A (x,t.val) (a (x,t.val) + Jv (x,t.val)))
      ((s t).val.fst.val.snd x) := by
  obtain ⟨U, _, hU⟩ := HasEnergyOn.Internal.exists_profile (h := hu) hD hDb
  obtain ⟨V, _, hV⟩ := HasEnergyOn.Internal.exists_profile (h := hv) hD hDb
  have hmono : ∀ᵐ z ∂cylinderMeasure D b c, ∀ ξ η, ξ ≠ η →
      0 < inner ℝ (A z ξ - A z η) (ξ - η) := by
    rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_mono Measure.restrict_le_self hA.strictMono
  filter_upwards [ae_timeMeasure_iff.mpr hU, ae_timeMeasure_iff.mpr hV,
    ae_timeMeasure_iff.mpr (ae_spatial_sections hmono), hs] with t htU htV htm hts
  have hval : ((U t.val - V t.val).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => u (x,t.val) - v (x,t.val) :=
    (Lp.coeFn_sub (U t.val).val.fst (V t.val).val.fst).trans (htU.1.sub htV.1)
  have hgrad : ((U t.val - V t.val).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => Ju (x,t.val) - Jv (x,t.val) :=
    (Lp.coeFn_sub (U t.val).val.snd (V t.val).val.snd).trans (htU.2.sub htV.2)
  have hw := positive_difference_gradient p hD (U t.val) (V t.val) (s t)
    (hts.trans (hval.mono fun x hx => congrArg positivePart hx.symm))
  apply integral_nonneg_of_ae
  filter_upwards [hw, hval, hgrad, htm] with x hx hvalx hgradx hmx
  have hx' : (s t).val.fst.val.snd x = if 0 < u (x,t.val) - v (x,t.val)
      then Ju (x,t.val) - Jv (x,t.val) else 0 := by
    rw [hx]
    simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq,
      hvalx, hgradx]
  rw [hx']
  split_ifs
  · set ξ := a (x,t.val) + Ju (x,t.val)
    set η := a (x,t.val) + Jv (x,t.val)
    have hdiff : ξ - η = Ju (x,t.val) - Jv (x,t.val) := add_sub_add_left_eq_sub _ _ _
    rw [← hdiff]
    by_cases h : ξ = η
    · simp [h]
    · exact (hmx ξ η h).le
  · rw [inner_zero_right]
    exact le_rfl

private theorem mixed_residual_slice_nonpos {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (J : Space n × ℝ → HilbertVec n)
    (hJ : MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)))
    (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : MemLp e p.dual.q (timeMeasure b c))
    (htest : ∀ (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c))
      (ψ : Time b c → MixedGraph p hD),
        (∀ z, 0 ≤ φ.val z) → MemLp ψ p.q (timeMeasure b c) →
        (∀ᵐ t ∂timeMeasure b c,
          (fun x => (ψ t).val.snd x) =ᵐ[spatialMeasure D] fun x => φ.val (x,t.val)) →
        (∫ t, (e t (ψ t) + ∫ x in D, inner ℝ (J (x,t.val)) ((ψ t).val.fst.val.snd x))
          ∂timeMeasure b c) ≤ 0)
    (s : Time b c → MixedGraph p hD) (hs : MemLp s p.q (timeMeasure b c))
    (hpos : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (s t).val.snd x)
    (l r : Time b c) :
    (∫ t, (e t (s t) + ∫ x in D, inner ℝ (J (x,t.val)) ((s t).val.fst.val.snd x))
      ∂timeSliceMeasure (Time.toClosed l) (Time.toClosed r)) ≤ 0 := by
  classical
  let K := timeSlice (Time.toClosed l) (Time.toClosed r)
  have hK : MeasurableSet K := measurableSet_timeSlice _ _
  let w := K.indicator s
  have hw : MemLp w p.q (timeMeasure b c) := hs.indicator hK.nullMeasurableSet
  have hwpos : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (w t).val.snd x := by
    filter_upwards [hpos] with t ht
    by_cases htK : t ∈ K
    · simpa only [w, indicator_of_mem htK] using ht
    · rw [show w t = 0 from indicator_of_notMem htK _]
      exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).mono fun x hx =>
        le_of_eq (show (0 : ValueLp D) x = 0 from hx).symm
  have hwsupp : ∀ᵐ t ∂timeMeasure b c, t.val ∉ Icc l.val r.val → w t = 0 := by
    filter_upwards with t ht
    exact indicator_of_notMem (fun htK : t ∈ K => ht ⟨htK.1.le, htK.2⟩) s
  have hsign := mixed_nonnegative_test_density p D hD hDb b c hbc J hJ e he htest
    w hw hwpos l.val r.val l.property.1 r.property.2 hwsupp
  rw [timeSliceMeasure, ← integral_indicator hK]
  refine Eq.trans_le (integral_congr_ae ?_) hsign
  filter_upwards with t
  by_cases ht : t ∈ K
  · simp only [K, w, indicator_of_mem ht]
  · have hw₀ : w t = 0 := indicator_of_notMem ht _
    rw [indicator_of_notMem ht, hw₀, map_zero, zero_add]
    symm
    calc
      _ = ∫ _x in D, (0 : ℝ) := integral_congr_ae (by
        filter_upwards [Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)] with x hx
        change inner ℝ (J (x,t.val)) ((0 : Lp (HilbertVec n) p.q (spatialMeasure D)) x) = 0
        rw [show (0 : Lp (HilbertVec n) p.q (spatialMeasure D)) x = 0 from hx, inner_zero_right])
      _ = 0 := integral_zero _ _

private theorem positive_part_order_of_energy_nonpos {n : ℕ} {D : Set (Space n)}
    (f : ValueLp D) (h : (∫ x in D, positivePart (f x) ^ (2 : ℕ)) / 2 ≤ 0) :
    ∀ᵐ x ∂spatialMeasure D, f x ≤ 0 := by
  have hpos : (∫ x in D, positivePart (f x) ^ (2 : ℕ)) =
      ∫ x in D, (Lp.posPart f x) ^ (2 : ℕ) :=
    integral_congr_ae ((Lp.coeFn_posPart f).symm.mono fun x hx =>
      congrArg (fun y : ℝ => y ^ (2 : ℕ)) hx)
  have hinner : inner ℝ (Lp.posPart f) (Lp.posPart f) =
      ∫ x in D, (Lp.posPart f x) ^ (2 : ℕ) := by
    rw [L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hpos, ← hinner] at h
  have hn := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
  rw [zero_mul] at hn
  have hz : Lp.posPart f = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm hn real_inner_self_nonneg)
  filter_upwards [Lp.ext_iff.mp hz, Lp.coeFn_posPart f,
    Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hpx hzero
  have hx' : positivePart (f x) = 0 := hpx.symm.trans (hx.trans hzero)
  exact (le_max_left _ _).trans_eq hx'

theorem memLp_interior_of_continuous_closed {X : Type*} [NormedAddCommGroup X]
    {b c : ℝ} {F : ClosedTime b c → X} (hF : Continuous F) (q : ℝ≥0∞) :
    MemLp (fun t : Time b c => F (Time.toClosed t)) q (timeMeasure b c) := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact MemLp.of_bound (hF.comp (continuous_timeToClosed b c)).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC _ ⟨Time.toClosed t, rfl⟩)

private theorem closed_order_of_positive_part_energy {n : ℕ} {D : Set (Space n)}
    {b c : ℝ} (hbc : b < c) (d : HPath D b c)
    (hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0)
    {Φ : ℝ → ℝ} (hΦ : AbsolutelyContinuousOnInterval Φ b c)
    (hΦval : ∀ t : ClosedTime b c, Φ t.val = (∫ x in D, positivePart (d t x) ^ (2 : ℕ)) / 2)
    (hmono : AntitoneOn Φ (Ioo b c)) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, d t x ≤ 0 := by
  have hΦb : Φ b = 0 := by
    have heq := hΦval (initialTime hbc)
    change Φ b = _ at heq
    rw [heq, show (∫ x in D, positivePart (d (initialTime hbc) x) ^ (2 : ℕ)) = 0 from
      (integral_congr_ae (hini.mono fun x hx => by
        rw [positivePart, max_eq_right hx, zero_pow (by decide : (2 : ℕ) ≠ 0)])).trans
        (integral_zero _ _), zero_div]
  have hbound : ∀ t ∈ Icc b c, Φ t ≤ 0 := by
    have hcont := hΦ.continuousOn
    rw [uIcc_of_le hbc.le] at hcont
    have hinner (r : ℝ) (hr : r ∈ Ioo b c) : Φ r ≤ 0 := by
      have hclosure : closure (Ioo b r) = Icc b r := closure_Ioo hr.1.ne
      have hcont' : ContinuousOn Φ (closure (Ioo b r)) := by
        rw [hclosure]
        exact hcont.mono (Icc_subset_Icc_right hr.2.le)
      have hb : b ∈ closure (Ioo b r) := hclosure.symm ▸ ⟨le_rfl, hr.1.le⟩
      have hle : Φ r ≤ Φ b := le_on_closure (s := Ioo b r)
        (fun l hl => hmono ⟨hl.1, hl.2.trans hr.2⟩ hr hl.2.le) continuousOn_const hcont' hb
      exact hle.trans_eq hΦb
    have hclosure : closure (Ioo b c) = Icc b c := closure_Ioo hbc.ne
    exact fun t ht => le_on_closure hinner (hclosure.symm ▸ hcont) continuousOn_const
      (hclosure.symm ▸ ht)
  intro t
  exact positive_part_order_of_energy_nonpos (d t) ((hΦval t).ge.trans (hbound t.val t.property))

theorem raw_order_of_spatial_sections {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    {u v : Space n × ℝ → ℝ}
    (hum : AEStronglyMeasurable u (cylinderMeasure D b c))
    (hvm : AEStronglyMeasurable v (cylinderMeasure D b c))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂spatialMeasure D,
      u (x,t) ≤ v (x,t)) : u ≤ᵐ[cylinderMeasure D b c] v := by
  let μ := cylinderMeasure D b c
  have hmksec : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂spatialMeasure D,
      hum.mk u (x,t) ≤ hvm.mk v (x,t) := by
    filter_upwards [hsections, ae_spatial_sections hum.ae_eq_mk, ae_spatial_sections hvm.ae_eq_mk]
      with t ht hUt hVt
    filter_upwards [ht, hUt, hVt] with x hle hx hy
    exact hx.symm.trans_le (hle.trans_eq hy)
  have hm : MeasurableSet {z | hum.mk u z ≤ hvm.mk v z} :=
    measurableSet_le hum.stronglyMeasurable_mk.measurable hvm.stronglyMeasurable_mk.measurable
  have hmk : ∀ᵐ z ∂μ, hum.mk u z ≤ hvm.mk v z :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmksec)
  filter_upwards [hum.ae_eq_mk, hvm.ae_eq_mk, hmk] with z hz hz' hzle
  exact hz.trans_le (hzle.trans_eq hz'.symm)

set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
/-- The nonnegative part of the actual difference vanishes on the cylinder and at each closed time. -/
theorem mixed_weak_cylinder_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (α : ℝ) (hα : 0 ≤ α) (a : (Space n × ℝ → HilbertVec n))
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (u v : (Space n × ℝ → ℝ)) (Ju Jv : (Space n × ℝ → HilbertVec n))
    (hu : HasEnergyOn p D b c u Ju) (hv : HasEnergyOn p D b c v Jv)
    (d : HPath D b c) (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : MemLp e p.dual.q (timeMeasure b c)) (hd : HasDD2GraphDerivative p hD d e)
    (s : Time b c → MixedGraph p hD) (hs : MemLp s p.q (timeMeasure b c))
    (hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => positivePart (d.interior t x))
    (hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0)
    (hvals : ∀ᵐ t ∂timeMeasure b c,
      (fun x => u (x,t.val) - v (x,t.val)) =ᵐ[spatialMeasure D] (d.interior t : Space n → ℝ))
    (htest : ∀ (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c))
      (ψ : Time b c → MixedGraph p hD), (∀ z, 0 ≤ φ.val z) → MemLp ψ p.q (timeMeasure b c) →
      (∀ᵐ t ∂timeMeasure b c, (fun x => (ψ t).val.snd x) =ᵐ[spatialMeasure D]
        fun x => φ.val (x,t.val)) →
      (∫ t, (e t (ψ t) + (∫ x in D, inner ℝ
        (A (x,t.val) (a (x,t.val) + Ju (x,t.val)) - A (x,t.val) (a (x,t.val) + Jv (x,t.val)))
        ((ψ t).val.fst.val.snd x)) + α * inner ℝ (d.interior t) (sourceMixedInclusion p hD (ψ t)))
        ∂timeMeasure b c) ≤ 0) :
    u ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] v ∧
      ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, d t x ≤ 0 := by
  let J := fun z => A z (a z + Ju z) - A z (a z + Jv z)
  have hmeasure : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
    rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hJ : MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)) := by
    have huG : MemLp Ju p.q (volume.restrict (spaceTimeCylinder D b c)) :=
      hmeasure ▸ hu.gradient_memLp
    have hvG : MemLp Jv p.q (volume.restrict (spaceTimeCylinder D b c)) :=
      hmeasure ▸ hv.gradient_memLp
    exact (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (ha.add huG)).sub
      (memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (ha.add hvG))
  let F (t : ClosedTime b c) : StrongDual ℝ (MixedGraph p hD) :=
    α • hToDual (sourceMixedInclusion p hD) (d t)
  let R (t : Time b c) := F (Time.toClosed t)
  let E (t : Time b c) := e t + R t
  have hR : MemLp R p.dual.q (timeMeasure b c) := by
    have hF : Continuous F := ((hToDual (sourceMixedInclusion p hD)).continuous.comp
      d.continuous).const_smul α
    exact memLp_interior_of_continuous_closed hF p.dual.q
  have hE : MemLp E p.dual.q (timeMeasure b c) := by
    change MemLp (e + R) p.dual.q (timeMeasure b c)
    simpa only [sub_neg_eq_add] using he.sub hR.neg
  have hresidual (t : Time b c) (ψ : MixedGraph p hD) :
      E t ψ = e t ψ + α * inner ℝ (d.interior t) (sourceMixedInclusion p hD ψ) := by
    simp only [E, R, F, add_apply, smul_apply,
      hToDual_apply, smul_eq_mul, HPath.interior]
  have hsnonneg : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (s t).val.snd x :=
    hspos.mono fun t ht => ht.mono fun x hx => hx.symm ▸ le_max_right (d.interior t x) 0
  have hflux : ∀ᵐ t ∂timeMeasure b c,
      0 ≤ ∫ x in D, inner ℝ (J (x,t.val)) ((s t).val.fst.val.snd x) :=
    positive_difference_flux_nonneg p (ν := ν) (Λ := Λ) A hD hDb a hu hv s
      (by
        filter_upwards [hspos, hvals] with t ht hv'
        exact ht.trans (hv'.mono fun x hx => congrArg positivePart hx.symm))
  have hreac : ∀ᵐ t ∂timeMeasure b c,
      0 ≤ α * inner ℝ (d.interior t) (sourceMixedInclusion p hD (s t)) := by
    filter_upwards [hspos] with t ht
    apply mul_nonneg hα
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [ht] with x hx
    change 0 ≤ (sourceMixedInclusion p hD (s t)) x * d.interior t x
    rw [hx]
    by_cases h : 0 ≤ d.interior t x
    · simp only [positivePart, max_eq_left h]
      exact mul_self_nonneg _
    · simp only [positivePart, max_eq_right (le_of_not_ge h), zero_mul, le_refl]
  obtain ⟨heS, Φ, hΦ, hΦval, _, hΦinc⟩ :=
    mixed_positive_part_closed_energy_identity p D hD hDb b c hbc d e he hd s hs hspos
  let f (t : Time b c) := e t (s t)
  let g (t : Time b c) := E t (s t) + ∫ x in D, inner ℝ (J (x,t.val)) ((s t).val.fst.val.snd x)
  have hg : Integrable g (timeMeasure b c) :=
    (dual_pairing_integrable p hs hE).add
      (mixed_flux_pairing_integrable p hD hDb J (hmeasure.symm ▸ hJ) s hs)
  have hfg : f ≤ᵐ[timeMeasure b c] g := by
    filter_upwards [hflux, hreac] with t hft hrt
    change e t (s t) ≤ E t (s t) + _
    rw [hresidual, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hrt hft)
  have hmono : AntitoneOn Φ (Ioo b c) := by
    intro l hl r hr hlr
    let l' : Time b c := ⟨l, hl⟩
    let r' : Time b c := ⟨r, hr⟩
    let μ := timeSliceMeasure (Time.toClosed l') (Time.toClosed r')
    have hsle : (∫ t, g t ∂μ) ≤ 0 := mixed_residual_slice_nonpos p hD hDb hbc J hJ E hE
      (fun φ ψ hφ hψ hrep => by
        have H : (∫ t, ((e t (ψ t) + ∫ x in D, inner ℝ (J (x,t.val)) ((ψ t).val.fst.val.snd x)) +
            α * inner ℝ (d.interior t) (sourceMixedInclusion p hD (ψ t))) ∂timeMeasure b c) ≤ 0 :=
          htest φ ψ hφ hψ hrep
        refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).le.trans H
        rw [hresidual]
        exact add_right_comm _ _ _)
      s hs hsnonneg l' r'
    have hdiff : Φ r - Φ l = ∫ t, f t ∂μ := hΦinc (Time.toClosed l') (Time.toClosed r') hlr
    have hfμ : Integrable f μ := heS.integrableOn
    have hgμ : Integrable g μ := hg.integrableOn
    have hfgμ : f ≤ᵐ[μ] g := ae_mono Measure.restrict_le_self hfg
    exact sub_nonpos.mp (hdiff.le.trans ((integral_mono_ae hfμ hgμ hfgμ).trans hsle))
  have horder := closed_order_of_positive_part_energy hbc d hini hΦ hΦval hmono
  refine ⟨?_, horder⟩
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂spatialMeasure D, u (x,t) ≤ v (x,t) :=
    ae_timeMeasure_iff.mp (by
      filter_upwards [hvals] with t ht
      filter_upwards [ht, horder (Time.toClosed t)] with x hx hle
      exact sub_nonpos.mp (hx.trans_le hle))
  rw [← hmeasure]
  exact raw_order_of_spatial_sections hu.value_memLp.aestronglyMeasurable
    hv.value_memLp.aestronglyMeasurable hsections

end PositivePartTimeChain

end PParabolic.Coefficient.Internal

public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (ValueLp)
open FunctionSpaces.Evolution
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)

/-- A continuous field is essentially bounded on a bounded physical cylinder. -/
private theorem memLp_top_cylinder_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    {f : Space n × ℝ → E} (hf : Continuous f) :
    MemLp f ∞ (volume.restrict (spaceTimeCylinder D b c)) := by
  have hK : IsCompact (closure D ×ˢ Icc b c) := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hsub : spaceTimeCylinder D b c ⊆ closure D ×ˢ Icc b c :=
    prod_mono subset_closure Ioo_subset_Icc_self
  refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' (hD.measurableSet.prod measurableSet_Ioo)).mpr
    (Eventually.of_forall fun z hz => hC z (hsub hz))

/-- The restricted cylinder volume is finite on a bounded base. -/
private theorem isFiniteMeasure_cylinder {n : ℕ} {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) (b c : ℝ) :
    IsFiniteMeasure (volume.restrict (spaceTimeCylinder D b c)) := by
  have hK : IsCompact (closure D ×ˢ Icc b c) := hDb.isCompact_closure.prod isCompact_Icc
  have hsub : spaceTimeCylinder D b c ⊆ closure D ×ˢ Icc b c :=
    prod_mono subset_closure Ioo_subset_Icc_self
  exact isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt hK.measure_lt_top).ne

/-- The shifted slab equation with zero vector load, as the zero-load mixed evolution. -/
theorem solves_of_monotone_mixed_evolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (g₀ : ValueLp D) :
    ∃ W : CorrectionSlab p hD b c, W.Solves A a q ∧ W.path (initialTime hbc) = g₀ := by
  obtain ⟨W, hW, h0⟩ := monotone_mixed_energy_evolution hn p ν Λ A D hD hDb b c hbc a 0 ha
    MemLp.zero q hq 0 le_rfl g₀
  refine ⟨W, ?_, h0⟩
  filter_upwards [hW] with t ht ψ
  obtain ⟨h1, h2, h3⟩ := ht ψ
  simp only [Pi.zero_apply, sub_zero, zero_mul, add_zero] at h1 h3
  exact ⟨h1, h2, h3⟩

/-- Gradient energy on the cylinder gives the conjugate-integrable background. -/
private theorem memLp_background_of_energy {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {b c : ℝ} {F : Space n × ℝ → ℝ} {a : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D b c F a) :
    MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)) := by
  have hm : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  exact hm ▸ hE.gradient_memLp

set_option linter.unusedVariables false in
/-- On a slab over a bounded open base in dimension at least one, the structural resolutivity class
gives mixed evolution for a smooth lift, an L^p shift with bounded nonpositive load, a bounded
reaction correction, and smooth compactly supported reaction data. For degenerate Wiener fields
in dimension at least two, a ball cylinder also admits the zero-initial correction for a bounded
nonnegative source. -/
theorem exists_specialized_mixed_slab_evolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) : ((IsResolutivityStructure p ν Λ A) → (∀ (g : (Space n × ℝ → ℝ)), ContDiff ℝ (⊤ : ℕ∞) g → let J := fun z => A z (testSpatialGradient g z); MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)) ∧ ∃ W : CorrectionSlab p hD b c, MixedSlabBalance W A (testSpatialGradient g) (fun z => A z (testSpatialGradient g z) - J z) (-testTimeDerivative g) 0 ∧ W.path (initialTime hbc) = 0) ∧ (∀ (a : (Space n × ℝ → HilbertVec n)) (q : (Space n × ℝ → ℝ)), MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)) → MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)) → (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), q z ≤ 0) → ∀ g₀ : ValueLp D, ∃ W : CorrectionSlab p hD b c, W.Solves A a q ∧ W.path (initialTime hbc) = g₀) ∧ (∀ (G F : (Space n × ℝ → ℝ)) (parameter₀ : ℝ) (a : (Space n × ℝ → HilbertVec n)), 0 < parameter₀ → HasEnergyOn p D b c F a → MemLp (reactionSource G F parameter₀) ∞ (volume.restrict (spaceTimeCylinder D b c)) → ∃ W : CorrectionSlab p hD b c, W.Solves A a (-reactionSource G F parameter₀) ∧ W.path (initialTime hbc) = 0) ∧ (∀ (G : (Space n × ℝ → ℝ)) (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ (spaceTimeCylinder D b c)) (parameter₀ : ℝ) (hparameter : 0 < parameter₀), ∃ W : CorrectionSlab p hD b c, SolvesDataReaction hbc A G parameter₀ W)) ∧ (∀ (ν₁ : ℝ) (hA : IsWienerStructure p ν Λ ν₁ A), 2 ≤ n → 2 < p.val → (∃ R : ℝ, 0 < R ∧ D = euclideanBall (4 * R)) → ∀ (v f : (Space n × ℝ → ℝ)) (a : (Space n × ℝ → HilbertVec n)), HasEnergyOn p D b c v a → MemLp f ∞ (volume.restrict (spaceTimeCylinder D b c)) → (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D b c)), 0 ≤ f z) → ∃ W : CorrectionSlab p hD b c, W.Solves A a (-f) ∧ W.path (initialTime hbc) = 0) := by
  have hfin := isFiniteMeasure_cylinder hDb b c
  refine ⟨fun hRes => ?_, fun ν₁ hA _ _ _ _ f a hE hf _ => ?_⟩
  · have hP : IsPStructure p ν Λ A := hRes.toIsPStructure
    refine ⟨fun g hg => ?_, fun a q ha hq _ g₀ => ?_, fun G F parameter₀ a _ hE hsrc => ?_,
      fun G hG parameter₀ hparameter => ?_⟩
    · intro J
      have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
      have hgradc : Continuous (testSpatialGradient g) :=
        (HilbertVec.ofVecL n).continuous.comp
          (continuous_pi fun _ => hfd.clm_apply continuous_const)
      have htime : Continuous (testTimeDerivative g) := hfd.clm_apply continuous_const
      have hgrad : MemLp (testSpatialGradient g) p.q
          (volume.restrict (spaceTimeCylinder D b c)) :=
        (memLp_top_cylinder_of_continuous hD hDb b c hgradc).mono_exponent le_top
      have hJ : MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)) :=
        memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hgrad
      exact ⟨hJ, monotone_mixed_energy_evolution hn p ν Λ A D hD hDb b c hbc _ J hgrad hJ _
        (memLp_top_cylinder_of_continuous hD hDb b c htime.neg) 0 le_rfl 0⟩
    · exact solves_of_monotone_mixed_evolution hn p ν Λ A D hD hDb b c hbc a ha q hq g₀
    · exact solves_of_monotone_mixed_evolution hn p ν Λ A D hD hDb b c hbc a
        (memLp_background_of_energy hE) _ hsrc.neg 0
    · have hJ : MemLp (fun z => A z ((0 : Space n × ℝ → HilbertVec n) z)) p.dual.q
          (volume.restrict (spaceTimeCylinder D b c)) :=
        (MemLp.zero).ae_eq (by
          filter_upwards [ae_restrict_of_ae (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
          simp only [Pi.zero_apply, hz])
      have hq : MemLp (fun z => G z / parameter₀) ∞
          (volume.restrict (spaceTimeCylinder D b c)) :=
        memLp_top_cylinder_of_continuous hD hDb b c (hG.1.continuous.div_const parameter₀)
      obtain ⟨W, hW, h0⟩ := monotone_mixed_energy_evolution hn p ν Λ A D hD hDb b c hbc 0 _
        MemLp.zero hJ _ hq parameter₀⁻¹ (inv_nonneg.mpr hparameter.le) 0
      have hzero : (fun z => A z ((0 : Space n × ℝ → HilbertVec n) z) -
          A z ((0 : Space n × ℝ → HilbertVec n) z)) = 0 := funext fun _ => sub_self _
      rw [hzero] at hW
      exact ⟨W, h0, hW⟩
  · have hP : IsPStructure p ν Λ A := hA.toIsPStructure
    exact solves_of_monotone_mixed_evolution hn p ν Λ A D hD hDb b c hbc a
      (memLp_background_of_energy hE) _ hf.neg 0


section SmoothDataWeakEvolution

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Internal (sourceMixedInclusion)

set_option maxHeartbeats 1500000 in
/-- A compact joint test has a mixed-graph profile whose slab-derivative pairing is the
time-derivative pairing of the slab value. -/
theorem smooth_data_mixed_joint_test {n : ℕ} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (W : CorrectionSlab p hD b c) (φ : Analysis.smoothTestSubmodule (D ×ˢ Ioo b c)) :
    ∃ ψ : Time b c → MixedGraph p hD, MemLp ψ p.q (timeMeasure b c) ∧
      (∀ t, (sourceMixedInclusion p hD (ψ t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => φ.val (x, t.val)) ∧
      (∀ t, ((ψ t).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => testSpatialGradient φ.val (x, t.val)) ∧
      (∫ t, W.derivative t (ψ t) ∂timeMeasure b c) =
        -(∫ t : Time b c, ∫ x, W.value (x, t.val) * testTimeDerivative φ.val (x, t.val)
          ∂spatialMeasure D ∂timeMeasure b c) := by
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c - b, by ring⟩
  have hH : 0 < H := by linarith
  obtain ⟨ψ, hψ, hψv, hψg⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p hD hDb φ
  obtain ⟨Q, hQc, hQ, hQd⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hDb φ
  obtain ⟨B, hB, hBv, hBder⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual p hD
      (a := b) (H := H) Q hQc
  let V : HPath D b (b + H) := ⟨fun t => Q t.val, hQc.continuous.comp continuous_subtype_val⟩
  have hrep : ∀ᵐ t ∂timeMeasure b (b + H), sourceMixedInclusion p hD (ψ t) = V.interior t :=
    ae_of_all _ fun t => Lp.ext ((hψv t).trans (hQ t.val).symm)
  have hz (t : ℝ) (ht : t ∉ Ioo b (b + H)) : Q t = 0 := by
    apply Lp.ext
    filter_upwards [hQ t, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hzero
    rw [hx, hzero]
    exact image_eq_zero_of_notMem_tsupport (fun hm => ht (φ.property.2.2 hm).2)
  have hlow : V (initialTime hbc) = 0 := hz b (fun ht => lt_irrefl b ht.1)
  have hhigh : V (terminalTime hbc) = 0 := hz (b + H) (fun ht => lt_irrefl (b + H) ht.2)
  have hprod := Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product p hD hH
    W.profile ψ W.path V W.derivative B
    W.profile_memLp hψ W.derivative_memLp hB W.profile_eq hrep W.derivative_eq ⟨hBder⟩
    (initialTime hbc) (terminalTime hbc) hbc.le
  simp only [hlow, hhigh, inner_zero_right, sub_self,
    timeSliceMeasure_initialTime_terminalTime] at hprod
  have hpair : (∫ t, B t (W.profile t) ∂timeMeasure b (b + H)) =
      ∫ t : Time b (b + H), ∫ x, W.value (x, t.val) * testTimeDerivative φ.val (x, t.val)
        ∂spatialMeasure D ∂timeMeasure b (b + H) := by
    apply integral_congr_ae
    filter_upwards [W.profile_eq, W.value_eq] with t hp hv
    rw [hBv, hp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQd t.val, hv] with x hx hvalue
    simp only [hx, hvalue, Real.inner_apply, mul_comm]
  refine ⟨ψ, hψ, hψv, hψg, ?_⟩
  rw [← hpair]
  linarith only [hprod]

set_option maxHeartbeats 1000000 in
/-- The smooth lift plus the mixed-slab increment of the specialized
evolution is a weak solution of the homogeneous equation on the cylinder. -/
theorem exists_smooth_data_weak_evolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c) (g : (Space n × ℝ → ℝ)) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ∃ W : CorrectionSlab p hD b c, W.path (initialTime hbc) = 0 ∧ MixedSlabBalance W A (testSpatialGradient g) 0 (-testTimeDerivative g) 0 ∧ PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) (g + W.value) (testSpatialGradient g + W.gradient) := by
  have hP : IsPStructure p ν Λ A := IsResolutivityStructure.toIsPStructure
  have hspec := ((exists_specialized_mixed_slab_evolution hn p ν Λ A D hD hDb b c hbc).1
    inferInstance).1 g hg
  obtain ⟨_, W, hW, h0⟩ := hspec
  have hzero : (fun z => A z (testSpatialGradient g z) - A z (testSpatialGradient g z)) =
      (0 : Space n × ℝ → HilbertVec n) := funext fun _ => sub_self _
  have hbal : MixedSlabBalance W A (testSpatialGradient g) 0 (-testTimeDerivative g) 0 := by
    rw [← hzero]
    exact hW
  refine ⟨W, h0, hbal, ?_⟩
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  have hm : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hc : IsCompact (closure (spaceTimeCylinder D b c)) :=
    (hDb.prod (Metric.isBounded_Ioo b c)).isCompact_closure
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hEg : HasEnergyOn p D b c g (testSpatialGradient g) :=
    Equation.Internal.Comparison.contDiff_hasEnergyOn p hg1 D b c hc
  have hE : HasEnergyOn p D b c (g + W.value) (testSpatialGradient g + W.gradient) :=
    HasEnergyOn.Internal.add_raw hD hDb hEg W.energy
  have hraw := Equation.Internal.Comparison.coherentGradient_hasRawEnergy
    (hm ▸ hE.value_memLp.aestronglyMeasurable)
    (HasEnergyOn.Internal.toLocalEnergy hE).open_carriers.2
  refine ⟨PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ)
    (hD.prod isOpen_Ioo) hraw MemLp.zero, fun φ => ?_⟩
  obtain ⟨ψ, hψ, hψv, hψg, htime⟩ := smooth_data_mixed_joint_test hDb hbc W φ
  have hψInt : Integrable (fun t => W.derivative t (ψ t)) (timeMeasure b c) :=
    FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p W.derivative_memLp hψ
  let M := cylinderMeasure D b c
  let S (z : Space n × ℝ) := g z * testTimeDerivative φ.val z
  let T (z : Space n × ℝ) := W.value z * testTimeDerivative φ.val z
  let B (z : Space n × ℝ) :=
    inner ℝ (A z (testSpatialGradient g z + W.gradient z)) (testSpatialGradient φ.val z)
  let L (z : Space n × ℝ) := (-testTimeDerivative g) z * φ.val z
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hS : Integrable S M :=
    hEg.value_memLp.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1
        φ.property.2.1 p.dual.q _)
  have hT : Integrable T M :=
    W.energy.value_memLp.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1
        φ.property.2.1 p.dual.q _)
  have hF : MemLp (fun z => A z (testSpatialGradient g z + W.gradient z)) p.dual.q M := by
    change MemLp _ p.dual.q (cylinderMeasure D b c)
    rw [hm]
    exact memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self
      (hm ▸ hE.gradient_memLp)
  have hB : Integrable B M :=
    Analysis.Internal.integrable_dual_inner p hF
      (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1
        φ.property.2.1 p.q _)
  have htd : Continuous (testTimeDerivative g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hL : Integrable L M := by
    change Integrable L (cylinderMeasure D b c)
    rw [hm]
    exact PParabolic.Coefficient.integrable_source_mul_test
      (memLp_top_cylinder_of_continuous hD hDb b c htd.neg) φ
  have hfub (f : Space n × ℝ → ℝ) (hf : Integrable f M) :
      (∫ z, f z ∂M) =
        ∫ t : Time b c, ∫ x, f (x, t.val) ∂spatialMeasure D ∂timeMeasure b c := by
    rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
      (fun t => ∫ x, f (x, t) ∂spatialMeasure D)]
    exact integral_prod_symm f hf
  have hBInt : Integrable (fun t : Time b c => ∫ x, B (x, t.val) ∂spatialMeasure D)
      (timeMeasure b c) := memLp_one_iff_integrable.mp
    (Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hB.integral_prod_right))
  have hslice : ∀ᵐ t ∂timeMeasure b c, W.derivative t (ψ t) +
      (∫ x, B (x, t.val) ∂spatialMeasure D) = ∫ x, L (x, t.val) ∂spatialMeasure D := by
    filter_upwards [hbal] with t ht
    have hb' : (∫ x, inner ℝ (A (x, t.val) (testSpatialGradient g (x, t.val) +
        W.gradient (x, t.val))) ((ψ t).val.fst.val.snd x) ∂spatialMeasure D) =
        ∫ x, B (x, t.val) ∂spatialMeasure D :=
      integral_congr_ae ((hψg t).mono fun x hx => congrArg
        (inner ℝ (A (x, t.val) (testSpatialGradient g (x, t.val) + W.gradient (x, t.val)))) hx)
    have hq' : (∫ x, (-testTimeDerivative g) (x, t.val) * (ψ t).val.snd x ∂spatialMeasure D) =
        ∫ x, L (x, t.val) ∂spatialMeasure D :=
      integral_congr_ae ((hψv t).mono fun x hx =>
        congrArg ((-testTimeDerivative g) (x, t.val) * ·) hx)
    simpa only [Pi.zero_apply, sub_zero, zero_mul, add_zero, hb', hq'] using (ht (ψ t)).2.2
  have hEq := integral_congr_ae hslice
  rw [integral_add hψInt hBInt, htime, ← hfub T hT, ← hfub B hB, ← hfub L hL] at hEq
  have hcompl (f : Space n × ℝ → ℝ)
      (hf : ∀ z, z ∉ tsupport φ.val → f z = 0) :
      (∫ z, f z ∂M) = ∫ z, f z := by
    change (∫ z, f z ∂cylinderMeasure D b c) = _
    rw [hm]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      hf z fun hzs => hz (φ.property.2.2 hzs)
  have hφ0 (z : Space n × ℝ) (hz : z ∉ tsupport φ.val) : φ.val z = 0 :=
    image_eq_zero_of_notMem_tsupport hz
  have hdφ0 (z : Space n × ℝ) (hz : z ∉ tsupport φ.val) : fderiv ℝ φ.val z = 0 :=
    Function.notMem_support.mp fun hs => hz (support_fderiv_subset ℝ hs)
  have hIBP : (∫ z, S z ∂M) = ∫ z, L z ∂M := by
    rw [hcompl S fun z hz => by
          simp only [S, testTimeDerivative, hdφ0 z hz]
          simp,
      hcompl L fun z hz => by simp only [L, hφ0 z hz, mul_zero]]
    have hparts := Equation.Internal.Comparison.compact_test_integration_by_parts g φ.val hg1
      φ.property.1 φ.property.2.1 (0, 1)
    change (∫ z, g z * testTimeDerivative φ.val z) =
      -(∫ z, testTimeDerivative g z * φ.val z) at hparts
    simp only [S, L, hparts, Pi.neg_apply, neg_mul, integral_neg]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [← hm]
  calc (∫ z, PParabolic.Coefficient.weakIntegrand A (g + W.value)
          (testSpatialGradient g + W.gradient) φ z ∂M) =
        ∫ z, ((-S z) + (-T z)) + B z ∂M :=
        integral_congr_ae (ae_of_all _ fun z => by
          simp only [PParabolic.Coefficient.weakIntegrand, S, T, B, Pi.add_apply]
          ring)
    _ = 0 := by
      have h1 : Integrable (fun z => -S z + -T z) M := hS.neg.add hT.neg
      have h2 : Integrable (fun z => -S z) M := hS.neg
      have h3 : Integrable (fun z => -T z) M := hT.neg
      rw [integral_add h1 hB, integral_add h2 h3, integral_neg, integral_neg, hIBP]
      linarith only [hEq]

end SmoothDataWeakEvolution

end PParabolic.Coefficient.Internal

end
