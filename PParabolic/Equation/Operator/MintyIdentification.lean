/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener


/-! Identification from a diagonal energy bound. The eventual epsilon condition
expresses the finite upper bound without using the default real limsup of an
unbounded sequence. It is a premise of this generic lemma, and remains an
independent obligation in the evolution construction. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

private theorem flux_pairing_actual (p : PParabolic.Exponent)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p u) v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u x)) (v x) ∂μ := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u] with x hx
  rw [hx]

/-- Weak convergence against every original continuous dual test, together with
the finite diagonal upper bound, gives the inequality for every original Lp test. -/
theorem _root_.PParabolic.Equation.Internal.minty_variational_inequality (p : PParabolic.Exponent)
    (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (xi : Lp (PParabolic.HilbertVec n) p.q μ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hu : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L xi)))
    (hA : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Equation.Internal.pFluxLp p (u j))) atTop (𝓝 (L F)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u j x)) (u j x) ∂μ) ≤
        (∫ x, inner ℝ (F x) (xi x) ∂μ) + eps)
    (w : Lp (PParabolic.HilbertVec n) p.q μ) :
    0 ≤ ∫ x, inner ℝ (F x - PParabolic.Equation.pFlux p (w x)) (xi x - w x) ∂μ := by
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have hmono (j : ℕ) :
      0 ≤ P (PParabolic.Equation.Internal.pFluxLp p (u j)) (u j) - P (PParabolic.Equation.Internal.pFluxLp p (u j)) w -
        P (PParabolic.Equation.Internal.pFluxLp p w) (u j) + P (PParabolic.Equation.Internal.pFluxLp p w) w := by
    have h : 0 ≤ P (PParabolic.Equation.Internal.pFluxLp p (u j) - PParabolic.Equation.Internal.pFluxLp p w) (u j - w) := by
      rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
      apply integral_nonneg_of_ae
      filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (u j)) (PParabolic.Equation.Internal.pFluxLp p w),
        Lp.coeFn_sub (u j) w, PParabolic.Equation.Internal.coeFn_pFluxLp p (u j), PParabolic.Equation.Internal.coeFn_pFluxLp p w]
        with x h1 h2 h3 h4
      simp only [Pi.sub_apply, h1, h2, h3, h4]
      exact PParabolic.Equation.Internal.pFlux_monotone p _ _
    simp only [map_sub, sub_apply] at h
    linarith only [h]
  have hcross := ((hA (P.flip w)).add (hu (P (PParabolic.Equation.Internal.pFluxLp p w)))).sub
    (tendsto_const_nhds (x := P (PParabolic.Equation.Internal.pFluxLp p w) w))
  have hle (eps : ℝ) (heps : 0 < eps) :
      P F w + P (PParabolic.Equation.Internal.pFluxLp p w) xi - P (PParabolic.Equation.Internal.pFluxLp p w) w ≤ P F xi + eps := by
    apply le_of_tendsto hcross
    filter_upwards [hdiag eps heps] with j hj
    have hj' : P (PParabolic.Equation.Internal.pFluxLp p (u j)) (u j) ≤ P F xi + eps := by
      change PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Equation.Internal.pFluxLp p (u j)) (u j) ≤ PParabolic.Analysis.Internal.fluxLpPairing p F xi + eps
      rw [Wiener.flux_pairing_actual, PParabolic.Analysis.Internal.fluxLpPairing_apply]
      exact hj
    have hm := hmono j
    change _ ≤ P F xi + eps
    change P (PParabolic.Equation.Internal.pFluxLp p (u j)) w + P (PParabolic.Equation.Internal.pFluxLp p w) (u j) - _ ≤ _
    linarith only [hm, hj']
  have hfinal : 0 ≤ P (F - PParabolic.Equation.Internal.pFluxLp p w) (xi - w) := by
    have h := le_of_forall_pos_le_add hle
    simp only [map_sub, sub_apply]
    linarith only [h]
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply] at hfinal
  convert hfinal using 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F (PParabolic.Equation.Internal.pFluxLp p w), Lp.coeFn_sub xi w,
    PParabolic.Equation.Internal.coeFn_pFluxLp p w] with x h1 h2 h3
  simp only [h1, h2, Pi.sub_apply, h3]

private theorem minty_direction_nonneg (p : PParabolic.Exponent)
    (xi : Lp (PParabolic.HilbertVec n) p.q μ) (F : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hvi : ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (F x - PParabolic.Equation.pFlux p (w x)) (xi x - w x) ∂μ)
    (Z : Lp (PParabolic.HilbertVec n) p.q μ) :
    0 ≤ ∫ x, inner ℝ (F x - PParabolic.Equation.pFlux p (xi x)) (Z x) ∂μ := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htbound (k : ℕ) : ‖t k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (htpos k)]
    exact (div_le_one₀ (by positivity)).2 (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := PParabolic.Equation.Internal.tendsto_integral_pFlux_add_smul p (Lp.memLp xi)
    (Lp.memLp Z).neg (Lp.memLp Z) ht htbound
  have hnonneg (k : ℕ) : 0 ≤ (∫ x, inner ℝ (F x) (Z x) ∂μ) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (xi x + t k • (-Z x))) (Z x) ∂μ := by
    let w : Lp (PParabolic.HilbertVec n) p.q μ := xi - t k • Z
    have hw : w =ᵐ[μ] fun x => xi x + t k • (-Z x) := by
      filter_upwards [Lp.coeFn_sub xi (t k • Z), Lp.coeFn_smul (t k) Z] with x h1 h2
      change (xi - t k • Z) x = _
      rw [h1]
      simp only [Pi.sub_apply, h2, Pi.smul_apply, sub_eq_add_neg, smul_neg]
    have h := hvi w
    have hEq : (∫ x, inner ℝ (F x - PParabolic.Equation.pFlux p (w x)) (xi x - w x) ∂μ) =
        t k * ((∫ x, inner ℝ (F x) (Z x) ∂μ) -
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (xi x + t k • (-Z x))) (Z x) ∂μ) := by
      have hi : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (xi x + t k • (-Z x))) (Z x)) μ :=
        PParabolic.Equation.Internal.integrable_pFlux_inner p ((Lp.memLp xi).add
          ((Lp.memLp Z).neg.const_smul (t k))) (Lp.memLp Z)
      rw [← integral_sub (PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F) (Lp.memLp Z)) hi,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rw [hx]
      have he : xi x - (xi x + t k • (-Z x)) = t k • Z x := by module
      rw [he, inner_smul_right, inner_sub_left]
    rw [hEq] at h
    exact (mul_nonneg_iff_of_pos_left (htpos k)).mp h
  have hzero : 0 ≤ (∫ x, inner ℝ (F x) (Z x) ∂μ) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (xi x)) (Z x) ∂μ :=
    ge_of_tendsto (tendsto_const_nhds.sub hlim) (Eventually.of_forall hnonneg)
  rw [← integral_sub (PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F) (Lp.memLp Z))
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp xi) (Lp.memLp Z))] at hzero
  simpa only [inner_sub_left] using hzero

/-- The actual radial conjugate-flux test identifies the AE flux from the Minty
inequality. All test membership and continuity are proved from the original Lp data. -/
theorem _root_.PParabolic.Equation.Internal.eq_pFlux_ae_of_minty (p : PParabolic.Exponent)
    (xi : Lp (PParabolic.HilbertVec n) p.q μ) (F : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hvi : ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (F x - PParabolic.Equation.pFlux p (w x)) (xi x - w x) ∂μ) :
    F =ᵐ[μ] fun x => PParabolic.Equation.pFlux p (xi x) := by
  let D : α → PParabolic.HilbertVec n := fun x => F x - PParabolic.Equation.pFlux p (xi x)
  have hD : MemLp D p.dual.q μ := (Lp.memLp F).sub (PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp xi))
  have htest : MemLp (fun x => PParabolic.Equation.pFlux p.dual (D x)) p.q μ := by
    simpa only [← PParabolic.Exponent.dual_q, PParabolic.Exponent.dual_dual] using PParabolic.Equation.Internal.memLp_pFlux p.dual hD
  let Z := htest.toLp (fun x => PParabolic.Equation.pFlux p.dual (D x))
  have hpos := Wiener.minty_direction_nonneg p xi F hvi Z
  have hneg := Wiener.minty_direction_nonneg p xi F hvi (-Z)
  have hpairzero : (∫ x, inner ℝ (D x) (Z x) ∂μ) = 0 := by
    have heq : (∫ x, inner ℝ (D x) ((-Z) x) ∂μ) =
        -(∫ x, inner ℝ (D x) (Z x) ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg Z] with x hx
      simp only [hx, Pi.neg_apply, inner_neg_right]
    change 0 ≤ ∫ x, inner ℝ (D x) (Z x) ∂μ at hpos
    change 0 ≤ ∫ x, inner ℝ (D x) ((-Z) x) ∂μ at hneg
    rw [heq] at hneg
    linarith only [hpos, hneg]
  have henergy : (fun x => inner ℝ (D x) (Z x)) =ᵐ[μ] fun x => ‖D x‖ ^ p.dual.val := by
    filter_upwards [MemLp.coeFn_toLp htest] with x hx
    rw [hx, PParabolic.Equation.Internal.inner_self_pFlux]
  have hi : Integrable (fun x => ‖D x‖ ^ p.dual.val) μ :=
    (PParabolic.Analysis.Internal.integrable_dual_inner p hD (Lp.memLp Z)).congr henergy
  have hz : (fun x => ‖D x‖ ^ p.dual.val) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg _) _) hi).mp
        ((integral_congr_ae henergy).symm.trans hpairzero)
  filter_upwards [hz] with x hx
  have hn : ‖D x‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) p.dual.pos.ne').mp hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Source Minty lemma with one shared sequence and exactly its three substantive
hypotheses. The finite-measure source setting includes zero measure and n = 0. -/
theorem _root_.PParabolic.Equation.Internal.minty_identification [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (u : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (xi : Lp (PParabolic.HilbertVec n) p.q μ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hu : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L xi)))
    (hA : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Equation.Internal.pFluxLp p (u j))) atTop (𝓝 (L F)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (u j x)) (u j x) ∂μ) ≤
        (∫ x, inner ℝ (F x) (xi x) ∂μ) + eps) :
    (∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (F x - PParabolic.Equation.pFlux p (w x)) (xi x - w x) ∂μ) ∧
      F =ᵐ[μ] fun x => PParabolic.Equation.pFlux p (xi x) := by
  have hvi := PParabolic.Equation.Internal.minty_variational_inequality p u xi F hu hA hdiag
  exact ⟨hvi, PParabolic.Equation.Internal.eq_pFlux_ae_of_minty p xi F hvi⟩

end Wiener
