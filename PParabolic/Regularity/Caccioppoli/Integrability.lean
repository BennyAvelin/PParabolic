/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Young
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Hölder and bounded-weight integrability used before localized energy absorption. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Caccioppoli

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Full Lp membership gives the physical norm-power density with any bounded
measurable scalar weight. This uses neither a gradient bound nor finite measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integrable_norm_rpow_weighted {E : Type*} [NormedAddCommGroup E]
    (p : PParabolic.Exponent) {a : α → E} (ha : MemLp a p.q μ)
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, ‖w y‖ ≤ K) :
    Integrable (fun y => ‖a y‖ ^ p.val * w y) μ := by
  have hi : Integrable (fun y => ‖a y‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using
      ha.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  exact hi.mul_bdd hw hK

/-- The exact cross term is integrable by conjugate Hölder, with a bounded
cutoff gradient. This is valid for p<2 as well as p≥2. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integrable_flux_cutoff_error
    {n : ℕ} (p : PParabolic.Exponent) {a d : α → PParabolic.HilbertVec n} {v c θ : α → ℝ}
    (ha : MemLp a p.q μ) (hv : MemLp v p.q μ) (hd : MemLp d ∞ μ)
    (hc : AEStronglyMeasurable c μ) (hθ : AEStronglyMeasurable θ μ)
    (hc0 : ∀ y, 0 ≤ c y) (hc1 : ∀ y, c y ≤ 1)
    (hθ0 : ∀ y, 0 ≤ θ y) (hθ1 : ∀ y, θ y ≤ 1) :
    Integrable (fun y => θ y ^ p.val * (p.val * c y ^ (p.val - 1) * v y) *
      inner ℝ (PParabolic.Equation.pFlux p (a y)) (d y)) μ := by
  have hprod : MemLp (fun y => v y • d y) p.q μ := hd.smul hv
  have hi := PParabolic.Equation.Internal.integrable_pFlux_inner p ha hprod
  have hmθ := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hθ
  have hmc := (Real.continuous_rpow_const (sub_pos.mpr p.one_lt).le).comp_aestronglyMeasurable hc
  have hcoeff : AEStronglyMeasurable (fun y => θ y ^ p.val *
      (p.val * c y ^ (p.val - 1))) μ := hmθ.mul (hmc.const_mul p.val)
  have hbound : ∀ᵐ y ∂μ,
      ‖θ y ^ p.val * (p.val * c y ^ (p.val - 1))‖ ≤ p.val := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hθ0 y) _)
      (mul_nonneg p.pos.le (Real.rpow_nonneg (hc0 y) _)))]
    calc
      _ ≤ 1 * (p.val * 1) := mul_le_mul
        (Real.rpow_le_one (hθ0 y) (hθ1 y) p.pos.le)
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (hc0 y) (hc1 y) (sub_pos.mpr p.one_lt).le) p.pos.le)
        (mul_nonneg p.pos.le (Real.rpow_nonneg (hc0 y) _)) zero_le_one
      _ = _ := by ring
  have h := hi.bdd_mul hcoeff hbound
  apply h.congr
  filter_upwards with y
  simp only [inner_smul_right]
  ring

end Wiener.LocalEnergy.Caccioppoli
