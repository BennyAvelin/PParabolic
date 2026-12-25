/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The norm-power Hölder argument uses the flux pairing and gradient-variation estimates. -/
module

public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PParabolic.Analysis.LpDuality.InnerPairing
import PParabolic.Analysis.LpSections
import PParabolic.Equation.Evolution.FluxProductBounds


/-! Literal flux classes, Holder pairings, and paired directional continuity.
No strong Lp continuity assertion is needed or made here. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

/-- The actual pointwise physical flux, passed to its conjugate Lp class. -/
noncomputable def _root_.PParabolic.Equation.Internal.pFluxLp (p : PParabolic.Exponent) (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    Lp (PParabolic.HilbertVec n) p.dual.q μ :=
  (PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp u)).toLp (fun x => PParabolic.Equation.pFlux p (u x))

theorem _root_.PParabolic.Equation.Internal.coeFn_pFluxLp (p : PParabolic.Exponent) (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Equation.Internal.pFluxLp p u =ᵐ[μ] fun x => PParabolic.Equation.pFlux p (u x) :=
  MemLp.coeFn_toLp _

/-- Directional continuity of the paired integral, proved by domination for every
finite p > 1. The perturbation coefficients are real and may have either sign. -/
theorem _root_.PParabolic.Equation.Internal.tendsto_integral_pFlux_add_smul (p : PParabolic.Exponent)
    {g v z : α → PParabolic.HilbertVec n} (hg : MemLp g p.q μ)
    (hv : MemLp v p.q μ) (hz : MemLp z p.q μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hbound : ∀ k, ‖t k‖ ≤ 1) :
    Tendsto (fun k => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x + t k • v x)) (z x) ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x)) (z x) ∂μ)) := by
  let B : α → ℝ := fun x => (‖g x‖ + ‖v x‖) ^ (p.val - 1) * ‖z x‖
  have hr := sub_pos.mpr p.one_lt
  have hpower := (hg.norm.add hv.norm).norm_rpow_div (q := ENNReal.ofReal (p.val - 1))
    (Or.inr (ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hpower
  have he : p.q / ENNReal.ofReal (p.val - 1) = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [he] at hpower
  have := p.holder_conjugate
  have hB : Integrable B μ := by
    simpa only [B, Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      using! hpower.integrable_mul hz.norm
  apply tendsto_integral_filter_of_dominated_convergence (bound := B)
  · exact Eventually.of_forall fun k =>
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (hg.add (hv.const_smul (t k))) hz).1
  · exact Eventually.of_forall fun k => ae_of_all μ fun x => by
      have hn : ‖g x + t k • v x‖ ≤ ‖g x‖ + ‖v x‖ := by
        calc
          _ ≤ ‖g x‖ + ‖t k • v x‖ := norm_add_le _ _
          _ ≤ _ := by
            rw [norm_smul]
            exact add_le_add le_rfl
              ((mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)).trans_eq
                (one_mul _))
      exact (norm_inner_le_norm _ _).trans (by
        rw [PParabolic.Equation.Internal.norm_pFlux]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hn hr.le) (norm_nonneg _))
  · exact hB
  · exact ae_of_all μ fun x => by
      have harg : Tendsto (fun k => g x + t k • v x) atTop (𝓝 (g x)) := by
        simpa only [zero_smul, add_zero] using
          (tendsto_const_nhds.add (ht.smul_const (v x)))
      exact (((PParabolic.Equation.Internal.continuous_pFlux p).tendsto _).comp harg).inner tendsto_const_nhds

/-- The actual radial duality test has precisely the conjugate norm power. -/
theorem _root_.PParabolic.Equation.Internal.inner_self_pFlux (p : PParabolic.Exponent) (z : PParabolic.HilbertVec n) :
    inner ℝ z (PParabolic.Equation.pFlux p z) = ‖z‖ ^ p.val := by
  by_cases hz : z = 0
  · simp only [hz, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left, norm_zero,
      Real.zero_rpow p.pos.ne']
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [PParabolic.Equation.pFlux, inner_smul_right, real_inner_self_eq_norm_sq,
    ← Real.rpow_natCast, ← Real.rpow_add hn]
  congr 1
  ring

/-- The conjugate power of the flux norm is the integral of the gradient
power, for every `L^q` vector field. -/
theorem _root_.PParabolic.Equation.Internal.norm_pFluxLp_rpow_conjugate_eq_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (G : α → PParabolic.HilbertVec n)
    (hG : MemLp G p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p (hG.toLp G)‖ ^ p.conjugate =
      ∫ x, ‖G x‖ ^ p.val ∂μ := by
  let F := PParabolic.Equation.Internal.pFluxLp p (hG.toLp G)
  have hF : F =ᵐ[μ] fun x => PParabolic.Equation.pFlux p (G x) := by
    have hLpFlux := PParabolic.Equation.Internal.coeFn_pFluxLp p (hG.toLp G)
    filter_upwards [hLpFlux, hG.coeFn_toLp] with x h₁ h₂
    dsimp [F] at h₁
    rw [h₁, h₂]
  calc
    ‖F‖ ^ p.conjugate = ‖F‖ ^ p.dual.val := by rw [p.dual_val]
    _ = ∫ x, ‖F x‖ ^ p.dual.val ∂μ :=
      PParabolic.Analysis.Internal.lp_norm_rpow_integral p.dual F
    _ = ∫ x, ‖PParabolic.Equation.pFlux p (G x)‖ ^ p.dual.val ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      rw [hx]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [p.dual_val, PParabolic.Equation.Internal.norm_pFlux_rpow_conjugate]

end Wiener
