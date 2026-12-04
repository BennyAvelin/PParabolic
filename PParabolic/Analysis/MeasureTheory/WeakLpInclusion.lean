/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Analysis.LpDuality.Representation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Weak convergence in `L²` passes to the lower conjugate exponent on a
finite measure space. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Analysis

local instance : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 2)
⟩

/-- The canonical inclusion of finite-measure `L²` into the lower conjugate
space associated with an exponent greater than two. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.l2ToDual
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (hp₂ : 2 < p.val)
    (u : Lp ℝ (ENNReal.ofReal 2) μ) : Lp ℝ p.dual.q μ := by
  have hle : p.dual.q ≤ ENNReal.ofReal 2 := by
    rw [PParabolic.Exponent.dual_q]
    apply ENNReal.ofReal_le_ofReal
    have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
    have hpq : p.val / (p.val - 1) ≤ 2 := by
      rw [div_le_iff₀ hpden]
      nlinarith
    simpa only [PParabolic.Exponent.conjugate] using hpq
  exact ((Lp.memLp u).mono_exponent hle).toLp u

/-- Weak convergence in `L²` implies weak convergence in the lower conjugate
`Lp` space on a finite measure space. The inclusion is the canonical
`MemLp.mono_exponent` map. -/
theorem tendsto_dualPairing_toLp_of_weakL2
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (hp₂ : 2 < p.val)
    (Fseq : ℕ → Lp ℝ (ENNReal.ofReal 2) μ)
    (fstar : Lp ℝ (ENNReal.ofReal 2) μ) (σ : ℕ → ℕ)
    (hweak : ∀ L : Lp ℝ (ENNReal.ofReal 2) μ →L[ℝ] ℝ,
      Tendsto (fun k => L (Fseq (σ k))) atTop (𝓝 (L fstar))) :
    ∀ L : Lp ℝ p.dual.q μ →L[ℝ] ℝ,
      Tendsto (fun k => L (PParabolic.Analysis.Internal.l2ToDual
        (μ := μ) p hp₂ (Fseq (σ k)))) atTop
        (𝓝 (L (PParabolic.Analysis.Internal.l2ToDual (μ := μ) p hp₂ fstar))) := by
  classical
  intro L
  have hdual : p.dual.q ≤ ENNReal.ofReal 2 := by
    rw [PParabolic.Exponent.dual_q]
    apply ENNReal.ofReal_le_ofReal
    have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
    have hpq : p.val / (p.val - 1) ≤ 2 := by
      rw [div_le_iff₀ hpden]
      nlinarith
    simpa only [PParabolic.Exponent.conjugate] using hpq
  obtain ⟨test, htest, _⟩ :=
    PParabolic.Analysis.Internal.LpDuality.exists_integral_representation p.dual L
  have htest₂ : MemLp (test : α → ℝ) (ENNReal.ofReal 2) μ := by
    have hq : ENNReal.ofReal 2 ≤ p.dual.dual.q := by
      rw [p.dual_dual, PParabolic.Exponent.q]
      exact ENNReal.ofReal_le_ofReal hp₂.le
    exact (Lp.memLp test).mono_exponent hq
  let test₂ := htest₂.toLp test
  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal 2) (ENNReal.ofReal 2) := by
    have htemp := p₂.holder_conjugate
    norm_num [p₂, PParabolic.Exponent.q, PParabolic.Exponent.dual_q,
      PParabolic.Exponent.conjugate] at htemp ⊢
    exact htemp
  let pairing : Lp ℝ (ENNReal.ofReal 2) μ →L[ℝ]
      Lp ℝ (ENNReal.ofReal 2) μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal 2) (ENNReal.ofReal 2)
  have hseq (k : ℕ) :
      L (PParabolic.Analysis.Internal.l2ToDual
        (μ := μ) p hp₂ (Fseq (σ k))) =
        pairing (Fseq (σ k)) test₂ := by
    have hRmem := (Lp.memLp (Fseq (σ k))).mono_exponent
      hdual
    change L (hRmem.toLp (Fseq (σ k))) = pairing (Fseq (σ k)) test₂
    rw [htest]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [htest₂.coeFn_toLp,
      (Lp.memLp (Fseq (σ k))).coeFn_toLp, hRmem.coeFn_toLp] with y hy₁ hy₂ hy₃
    simp only [ContinuousLinearMap.mul_apply']
    rw [hy₃, hy₁]
    ring
  have hlimit :
      L (PParabolic.Analysis.Internal.l2ToDual (μ := μ) p hp₂ fstar) =
        pairing fstar test₂ := by
    have hRmem := (Lp.memLp fstar).mono_exponent
      hdual
    change L (hRmem.toLp fstar) = pairing fstar test₂
    rw [htest]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [htest₂.coeFn_toLp, (Lp.memLp fstar).coeFn_toLp,
      hRmem.coeFn_toLp] with y hy₁ hy₂ hy₃
    simp only [ContinuousLinearMap.mul_apply']
    rw [hy₃, hy₁]
    ring
  have h := hweak (pairing.flip test₂)
  have h' : Tendsto (fun k => pairing (Fseq (σ k)) test₂) atTop
      (𝓝 (pairing fstar test₂)) := by
    simpa only [ContinuousLinearMap.flip_apply] using h
  convert h' using 1
  · funext k
    exact hseq k
  · exact congrArg (fun x : ℝ => 𝓝 x) hlimit

end PParabolic.Analysis

end
