/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Extend indicator pairing to simple and bounded measurable functions. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace Wiener.LpDuality

theorem _root_.PParabolic.Analysis.Internal.LpDuality.pairing_simple {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) (g : α → ℝ) (hg : Integrable g μ)
    (hset : ∀ (s : Set α) (hs : MeasurableSet s),
      T (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)) = ∫ x in s, g x ∂μ) :
    ∀ u : Lp.simpleFunc ℝ p μ,
      T (u : Lp ℝ p μ) = ∫ x, g x * Lp.simpleFunc.toSimpleFunc u x ∂μ := by
  let P : Lp.simpleFunc ℝ p μ → Prop := fun u =>
    Integrable (fun x => g x * Lp.simpleFunc.toSimpleFunc u x) μ ∧
      T (u : Lp ℝ p μ) = ∫ x, g x * Lp.simpleFunc.toSimpleFunc u x ∂μ
  have hP : ∀ u : Lp.simpleFunc ℝ p μ, P u := by
    refine Lp.simpleFunc.induction hp0 hpTop ?_ ?_
    · intro c s hs hμs
      let u := Lp.simpleFunc.indicatorConst p hs hμs.ne c
      have happrox := Lp.simpleFunc.toSimpleFunc_indicatorConst (p := p)
        (μ := μ) hs hμs.ne c
      have hprod : (fun x => g x * Lp.simpleFunc.toSimpleFunc u x) =ᵐ[μ]
          s.indicator (fun x => c * g x) := by
        filter_upwards [happrox] with x hx
        rw [hx]
        by_cases hxs : x ∈ s <;>
          simp [SimpleFunc.piecewise, hxs, Set.indicator, mul_comm]
      have hgc : Integrable (fun x => c * g x) μ := hg.const_mul c
      have hInt : Integrable (fun x => g x * Lp.simpleFunc.toSimpleFunc u x) μ :=
        (hgc.indicator hs).congr hprod.symm
      have hscale : indicatorConstLp p hs hμs.ne c =
          c • indicatorConstLp p hs hμs.ne (1 : ℝ) := by
        apply Lp.ext
        filter_upwards [
          indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs)
            (hμs := hμs.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp p hs hμs.ne (1 : ℝ)),
          indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs)
            (hμs := hμs.ne) (c := (1 : ℝ))] with x hc hsmul h1
        calc
          (indicatorConstLp p hs hμs.ne c : α → ℝ) x =
              s.indicator (fun _ => c) x := hc
          _ = c * (indicatorConstLp p hs hμs.ne (1 : ℝ) : α → ℝ) x := by
            rw [h1]
            by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs]
          _ = (c • indicatorConstLp p hs hμs.ne (1 : ℝ) : Lp ℝ p μ) x := by
            calc
              _ = (c • (indicatorConstLp p hs hμs.ne (1 : ℝ) : α → ℝ)) x := by
                simp [Pi.smul_apply, smul_eq_mul]
              _ = (c • indicatorConstLp p hs hμs.ne (1 : ℝ) : Lp ℝ p μ) x := hsmul.symm
      have hT : T (u : Lp ℝ p μ) = c * T (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)) := by
        change T (indicatorConstLp p hs hμs.ne c) = _
        rw [hscale, map_smul]
        simp only [smul_eq_mul]
      refine ⟨hInt, ?_⟩
      rw [hT, hset s hs]
      calc
        c * (∫ x in s, g x ∂μ) =
            ∫ x, s.indicator (fun x => c * g x) x ∂μ := by
          rw [integral_indicator hs]
          rw [integral_const_mul]
        _ = ∫ x, g x * Lp.simpleFunc.toSimpleFunc u x ∂μ := integral_congr_ae hprod.symm
    · intro f₁ f₂ hf₁ hf₂ hdisj hP₁ hP₂
      rcases hP₁ with ⟨hInt₁, hEq₁⟩
      rcases hP₂ with ⟨hInt₂, hEq₂⟩
      let u₁ : Lp.simpleFunc ℝ p μ := SimpleFunc.toLp f₁ hf₁
      let u₂ : Lp.simpleFunc ℝ p μ := SimpleFunc.toLp f₂ hf₂
      have hsum := Lp.simpleFunc.add_toSimpleFunc u₁ u₂
      have hprod : (fun x => g x * Lp.simpleFunc.toSimpleFunc (u₁ + u₂) x) =ᵐ[μ]
          fun x => g x * Lp.simpleFunc.toSimpleFunc u₁ x +
            g x * Lp.simpleFunc.toSimpleFunc u₂ x := by
        filter_upwards [hsum] with x hx
        rw [hx]
        simp only [Pi.add_apply]
        ring
      have hInt : Integrable
          (fun x => g x * Lp.simpleFunc.toSimpleFunc (u₁ + u₂) x) μ :=
        (hInt₁.add hInt₂).congr hprod.symm
      refine ⟨hInt, ?_⟩
      calc
        T (u₁ + u₂) = T u₁ + T u₂ :=
          map_add T (u₁ : Lp ℝ p μ) (u₂ : Lp ℝ p μ)
        _ = (∫ x, g x * Lp.simpleFunc.toSimpleFunc u₁ x ∂μ) +
            (∫ x, g x * Lp.simpleFunc.toSimpleFunc u₂ x ∂μ) := by
          rw [hEq₁, hEq₂]
        _ = ∫ x, g x * Lp.simpleFunc.toSimpleFunc u₁ x +
            g x * Lp.simpleFunc.toSimpleFunc u₂ x ∂μ := (integral_add hInt₁ hInt₂).symm
        _ = ∫ x, g x * Lp.simpleFunc.toSimpleFunc (u₁ + u₂) x ∂μ :=
          integral_congr_ae hprod.symm
  intro u
  exact (hP u).2

theorem _root_.PParabolic.Analysis.Internal.LpDuality.pairing_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpTop : p ≠ ∞) (T : Lp ℝ p μ →L[ℝ] ℝ) (g h : α → ℝ)
    (hgMeas : Measurable g) (hg : Integrable g μ) (hMeas : Measurable h)
    (hh : MemLp h p μ) (C : ℝ)
    (hbound : ∀ x, ‖h x‖ ≤ C)
    (hset : ∀ (s : Set α) (hs : MeasurableSet s),
      T (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)) = ∫ x in s, g x ∂μ) :
    T (hh.toLp h) = ∫ x, g x * h x ∂μ := by
  let approx (n : ℕ) : SimpleFunc α ℝ :=
    SimpleFunc.approxOn h hMeas (Set.range h ∪ {0}) 0 (by simp) n
  let u (n : ℕ) : Lp.simpleFunc ℝ p μ :=
    SimpleFunc.toLp (approx n) (SimpleFunc.memLp_approxOn_range hMeas hh n)
  have happroxLp : Tendsto (fun n => (u n : Lp ℝ p μ)) atTop (nhds (hh.toLp h)) := by
    simpa only [u, approx] using
      SimpleFunc.tendsto_approxOn_range_Lp (p := p) hpTop hMeas hh
  have hTseq : Tendsto (fun n => T (u n : Lp ℝ p μ)) atTop
      (nhds (T (hh.toLp h))) :=
    (T.continuous.tendsto (hh.toLp h)).comp happroxLp
  have hApproxBound (n : ℕ) (x : α) : ‖approx n x‖ ≤ 2 * C := by
    calc
      ‖approx n x‖ ≤ ‖h x‖ + ‖h x‖ := by
        simpa [approx] using SimpleFunc.norm_approxOn_zero_le hMeas (by simp) x n
      _ ≤ C + C := add_le_add (hbound x) (hbound x)
      _ = 2 * C := by ring
  have hdom : Integrable (fun x => (2 * C) * ‖g x‖) μ :=
    hg.norm.const_mul (2 * C)
  have hFMeas (n : ℕ) : AEStronglyMeasurable (fun x => g x * approx n x) μ :=
    ((hgMeas.mul (approx n).measurable).aestronglyMeasurable)
  have hFbound (n : ℕ) : ∀ᵐ x ∂μ,
      ‖g x * approx n x‖ ≤ (2 * C) * ‖g x‖ := by
    filter_upwards [] with x
    rw [norm_mul]
    calc
      ‖g x‖ * ‖approx n x‖ ≤ ‖g x‖ * (2 * C) :=
        mul_le_mul_of_nonneg_left (hApproxBound n x) (norm_nonneg _)
      _ = (2 * C) * ‖g x‖ := by ring
  have hpoint (x : α) : Tendsto (fun n => approx n x) atTop (nhds (h x)) := by
    exact SimpleFunc.tendsto_approxOn hMeas (by simp)
      (subset_closure (Set.mem_union_left _ (Set.mem_range_self x)))
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => g x * approx n x) atTop
      (nhds (g x * h x)) := by
    filter_upwards [] with x
    exact tendsto_const_nhds.mul (hpoint x)
  have hIntSeq : Tendsto (fun n => ∫ x, g x * approx n x ∂μ) atTop
      (nhds (∫ x, g x * h x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => (2 * C) * ‖g x‖)
      hFMeas hdom hFbound hFlim
  have hPairSeq (n : ℕ) : T (u n : Lp ℝ p μ) = ∫ x, g x * approx n x ∂μ := by
    have hsimp := PParabolic.Analysis.Internal.LpDuality.pairing_simple (p := p) (μ := μ)
      (T := T) (g := g) (hg := hg) (hset := hset)
      (by exact (lt_of_lt_of_le zero_lt_one Fact.out).ne') hpTop (u n)
    calc
      T (u n : Lp ℝ p μ) = ∫ x, g x * Lp.simpleFunc.toSimpleFunc (u n) x ∂μ := hsimp
      _ = ∫ x, g x * approx n x ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.simpleFunc.toSimpleFunc_toLp (approx n)
          (SimpleFunc.memLp_approxOn_range hMeas hh n)] with x hx
        rw [hx]
  have hTseq' := hTseq.congr (fun n => hPairSeq n)
  exact tendsto_nhds_unique hTseq' hIntSeq


end Wiener.LpDuality
