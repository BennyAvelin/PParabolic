/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.EuclideanMidpointIntegral
import PParabolic.Analysis.Iteration.LevelExtinction
public import PParabolic.Elliptic.Comparison.AffineTruncation
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Equation.Operator.SharpCoercivity
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.BackgroundCritical

/-! Energy and distribution bounds for affine Dirichlet loads. -/

@[expose] public section
noncomputable section

namespace PParabolic.Elliptic.Internal.Comparison

section
open MeasureTheory
open scoped ContDiff


set_option linter.style.haveILetI false in
/-- The single ordered-truncation
witness satisfies the supported load energy estimate. -/
theorem exists_affine_excess_energy_le {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g₁ g₂ : PParabolic.Space n → ℝ)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (f₁ f₂ : ℝ) (b₁ b₂ : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb₁ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₁ f₁ b₁)
    (hb₂ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₂ f₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ wₖ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) ∧
      wₖ.toW1pFunction.grad =ᵐ[volume.restrict D]
        PParabolic.Elliptic.Internal.Comparison.affineExcessGradient p b₁ b₂ k ∧
      (2 : ℝ) ^ (2 - p.val) *
          (∫ x in D,
          PParabolic.spatialLength (wₖ.toW1pFunction.grad x) ^ p.val) ≤
        max (f₁ - f₂) 0 *
          ∫ x in D, wₖ.toW1pFunction.toFun x := by
  obtain ⟨wₖ, hwₖval, hwₖgrad⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_zero_trace_with_gradient p hD hDb g₁ g₂ hg₁ hg₂ b₁ b₂ hb₁.1 hb₂.1
      horder k hk
  let G₁ : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (b₁.grad x)
  let G₂ : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (b₂.grad x)
  let Gₖ : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (wₖ.toW1pFunction.grad x)
  have hG₁ : MemLp G₁ p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b₁.gradMemLp
  have hG₂ : MemLp G₂ p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b₂.gradMemLp
  have hGₖ : MemLp Gₖ p.q (volume.restrict D) :=
    MemLp.of_eval_piLp wₖ.toW1pFunction.gradMemLp
  have hEₖ : Integrable (fun x => ‖Gₖ x‖ ^ p.val) (volume.restrict D) :=
    PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hGₖ
  have hpair₁ := PParabolic.Equation.Internal.integrable_pFlux_inner p hG₁ hGₖ
  have hpair₂ := PParabolic.Equation.Internal.integrable_pFlux_inner p hG₂ hGₖ
  have hpair : Integrable
      (fun x => inner ℝ
        (PParabolic.Equation.pFlux p (G₁ x) - PParabolic.Equation.pFlux p (G₂ x))
        (Gₖ x)) (volume.restrict D) := by
    have hsub := hpair₁.sub hpair₂
    apply hsub.congr
    filter_upwards with x
    simp only [Pi.sub_apply, inner_sub_left]
  have hload₁ := hb₁.2 wₖ
  have hload₂ := hb₂.2 wₖ
  change (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (G₁ x)) (Gₖ x)) =
        f₁ * ∫ x in D, wₖ.toW1pFunction.toFun x at hload₁
  change (∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p (G₂ x)) (Gₖ x)) =
        f₂ * ∫ x in D, wₖ.toW1pFunction.toFun x at hload₂
  have hpair_eq :
      (∫ x in D,
        inner ℝ
          (PParabolic.Equation.pFlux p (G₁ x) - PParabolic.Equation.pFlux p (G₂ x))
          (Gₖ x)) =
        (f₁ - f₂) * ∫ x in D, wₖ.toW1pFunction.toFun x := by
    calc
      _ = (∫ x in D,
            inner ℝ (PParabolic.Equation.pFlux p (G₁ x)) (Gₖ x)) -
          ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G₂ x)) (Gₖ x) := by
            rw [← integral_sub hpair₁ hpair₂]
            congr 1
            ext x
            simp only [inner_sub_left]
      _ = (f₁ - f₂) * ∫ x in D, wₖ.toW1pFunction.toFun x := by
            rw [hload₁, hload₂]
            ring
  have hEₖsp :
      Integrable
        (fun x => PParabolic.spatialLength
          (wₖ.toW1pFunction.grad x) ^ p.val) (volume.restrict D) := by
    apply hEₖ.congr
    filter_upwards with x
    rw [PParabolic.Analysis.spatialLength_eq_norm]
  have hpoint : ∀ᵐ x ∂volume.restrict D,
      (2 : ℝ) ^ (2 - p.val) *
          PParabolic.spatialLength (wₖ.toW1pFunction.grad x) ^ p.val ≤
        inner ℝ
          (PParabolic.Equation.pFlux p (G₁ x) - PParabolic.Equation.pFlux p (G₂ x))
          (Gₖ x) := by
    filter_upwards [hwₖgrad] with x hxgrad
    by_cases hx : x ∈ PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ k
    · have hG : Gₖ x = G₁ x - G₂ x := by
        apply PiLp.ext
        intro i
        change wₖ.toW1pFunction.grad x i = b₁.grad x i - b₂.grad x i
        rw [hxgrad]
        simp [PParabolic.Elliptic.Internal.Comparison.affineExcessGradient, hx]
      have hnorm :
          PParabolic.spatialLength (wₖ.toW1pFunction.grad x) =
            ‖G₁ x - G₂ x‖ := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        simpa [Gₖ] using congrArg norm hG
      rw [hnorm, hG]
      exact PParabolic.pLaplace_strongly_monotone p hp.le n (G₁ x) (G₂ x)
    · have hG : Gₖ x = 0 := by
        apply PiLp.ext
        intro i
        change wₖ.toW1pFunction.grad x i = 0
        rw [hxgrad]
        simp [PParabolic.Elliptic.Internal.Comparison.affineExcessGradient, hx]
      have hsp :
        PParabolic.spatialLength (wₖ.toW1pFunction.grad x) = 0 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        simpa [Gₖ] using congrArg norm hG
      rw [hsp, hG]
      simp [PParabolic.Equation.pFlux, p.pos.ne']
  have henergy :
      (2 : ℝ) ^ (2 - p.val) *
          (∫ x in D,
            PParabolic.spatialLength (wₖ.toW1pFunction.grad x) ^ p.val) ≤
        (f₁ - f₂) * ∫ x in D, wₖ.toW1pFunction.toFun x := by
    have hmono := integral_mono_ae
      (hEₖsp.const_mul ((2 : ℝ) ^ (2 - p.val))) hpair hpoint
    calc
      _ ≤ ∫ x in D,
          inner ℝ
            (PParabolic.Equation.pFlux p (G₁ x) - PParabolic.Equation.pFlux p (G₂ x))
            (Gₖ x) := by
          simpa only [integral_const_mul] using hmono
      _ = _ := hpair_eq
  have hvalue_nonneg : ∀ᵐ x ∂volume.restrict D,
      0 ≤ wₖ.toW1pFunction.toFun x := by
    filter_upwards [hwₖval] with x hx
    rw [hx]
    exact le_max_right _ _
  have hvalue_integral_nonneg :
      0 ≤ ∫ x in D, wₖ.toW1pFunction.toFun x :=
    integral_nonneg_of_ae hvalue_nonneg
  have hload_le :
      (f₁ - f₂) * ∫ x in D, wₖ.toW1pFunction.toFun x ≤
        max (f₁ - f₂) 0 * ∫ x in D, wₖ.toW1pFunction.toFun x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hvalue_integral_nonneg
  exact ⟨wₖ, hwₖval, hwₖgrad, henergy.trans hload_le⟩

end

section
open MeasureTheory
open PParabolic
open scoped ContDiff ENNReal


/-- One Sobolev constant controls the
physical-volume distribution of every ordered affine excess. -/
theorem exists_affine_excess_volume_recurrence {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁) (_hg₂ : ContDiff ℝ ∞ g₂)
        (f₁ f₂ : ℝ) (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
        (_hb₁ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₁ f₁ b₁)
        (_hb₂ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₂ f₂ b₂)
        (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
        (ℓ k : ℝ) (_hk : 0 ≤ k) (_hkℓ : k < ℓ),
        let pstar : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
        (volume (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ ℓ)).toReal ≤
          (C * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) / (ℓ - k)) ^ pstar *
            (volume (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ k)).toReal ^
              ((pstar - 1) / (p.val - 1)) := by
  obtain ⟨S, hSpos, hSob⟩ :=
    FunctionSpaces.Internal.exists_euclidean_zeroTrace_critical_constant hn p hpn
  let c : ℝ := (2 : ℝ) ^ (2 - p.val)
  let C : ℝ := (S : ℝ) * ((S : ℝ) / c) ^ (1 / (p.val - 1))
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    have hSr : 0 < (S : ℝ) := by exact_mod_cast hSpos
    have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
    exact mul_pos hSr (Real.rpow_pos_of_pos (div_pos hSr hc) _)
  refine ⟨C, hC, ?_⟩
  intro D hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder ℓ k hk hkℓ
  classical
  let A : ℝ → Set (Space n) :=
    fun s => PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ s
  let μ : Measure (Space n) := volume.restrict D
  let F : ℝ := max (f₁ - f₂) 0
  let pstar : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
  have hnR : 0 < (n : ℝ) := by positivity
  have hgap : 0 < (n : ℝ) - p.val := by linarith
  have hpval : 0 < p.val := p.pos
  have hpden : 0 < p.val - 1 := by linarith [p.one_lt]
  have hpstarpos : 0 < pstar := by
    dsimp [pstar]
    exact div_pos (mul_pos hnR hpval) hgap
  have hpstar_ne : pstar ≠ 0 := hpstarpos.ne'
  have hpstar_gt_one : 1 < pstar := by
    dsimp [pstar]
    rw [one_lt_div hgap]
    have hnpm : 0 < (n : ℝ) * (p.val - 1) :=
      mul_pos hnR (by linarith [p.one_lt])
    nlinarith
  have hr : 0 < pstar / (pstar - 1) :=
    div_pos hpstarpos (by linarith)
  have hr_le : 1 < pstar / (pstar - 1) := by
    rw [one_lt_div (by linarith)]
    nlinarith
  have hpstar_eq : (n : ℝ) * p.val / ((n : ℝ) - p.val) = pstar := rfl
  let r : ℝ := pstar / (pstar - 1)
  have hrconj : r.HolderConjugate pstar := by
    change r.HolderTriple pstar 1
    refine ⟨?_, hr, hpstarpos⟩
    dsimp [r]
    field_simp [ne_of_gt hpstar_gt_one, hpstar_ne]
    ring
  obtain ⟨w, hwval, hwgrad, henergy⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_energy_le hn p hp hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder k hk
  let G : Space n → HilbertVec n := fun x => HilbertVec.ofVec (w.toW1pFunction.grad x)
  have hG : MemLp G p.q μ := MemLp.of_eval_piLp w.toW1pFunction.gradMemLp
  have hWstar : MemLp w.toW1pFunction.toFun (ENNReal.ofReal pstar) μ := by
    simpa [pstar, μ] using (hSob D hD w).1
  have hSobNorm := (hSob D hD w).2
  let X : ℝ := (∫ x, ‖G x‖ ^ p.val ∂μ) ^ (1 / p.val)
  let Y : ℝ := (∫ x, ‖w.toW1pFunction.toFun x‖ ^ pstar ∂μ) ^ (1 / pstar)
  have hXnonneg : 0 ≤ X := by
    dsimp [X]
    positivity
  have hYnonneg : 0 ≤ Y := by
    dsimp [Y]
    positivity
  have hXnorm : eLpNorm G p.q μ = ENNReal.ofReal X := by
    have hpq0 : p.q ≠ 0 := by
      change ENNReal.ofReal p.val ≠ 0
      exact (ENNReal.ofReal_pos.mpr hpval).ne'
    have hpqtop : p.q ≠ ⊤ := by
      change ENNReal.ofReal p.val ≠ ⊤
      exact ENNReal.ofReal_ne_top
    have h := hG.eLpNorm_eq_integral_rpow_norm hpq0 hpqtop
    simpa only [X, Exponent.q, ENNReal.toReal_ofReal hpval.le, one_div] using h
  have hYnorm : eLpNorm w.toW1pFunction.toFun (ENNReal.ofReal pstar) μ =
      ENNReal.ofReal Y := by
    have hstarq0 : ENNReal.ofReal pstar ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr hpstarpos).ne'
    have h := hWstar.eLpNorm_eq_integral_rpow_norm hstarq0 ENNReal.ofReal_ne_top
    simpa [Y, ENNReal.toReal_ofReal hpstarpos.le, one_div] using h
  have hSobReal : Y ≤ (S : ℝ) * X := by
    have hSobNorm' : eLpNorm w.toW1pFunction.toFun (ENNReal.ofReal pstar) μ ≤
        (S : ℝ≥0∞) * eLpNorm G p.q μ := by
      change eLpNorm w.toW1pFunction.toFun (ENNReal.ofReal pstar) (volume.restrict D) ≤
        (S : ℝ≥0∞) *
          eLpNorm (fun x => HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
            (volume.restrict D)
      exact hSobNorm
    rw [hYnorm, hXnorm] at hSobNorm'
    have hcast : (S : ℝ≥0∞) = ENNReal.ofReal (S : ℝ) := by simp
    have hSr0 : 0 ≤ (S : ℝ) := by exact_mod_cast hSpos.le
    have hSobOfReal : ENNReal.ofReal Y ≤ ENNReal.ofReal ((S : ℝ) * X) := by
      calc
        ENNReal.ofReal Y ≤ (S : ℝ≥0∞) * ENNReal.ofReal X := hSobNorm'
        _ = ENNReal.ofReal ((S : ℝ) * X) := by
          rw [hcast, ← ENNReal.ofReal_mul hSr0]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hSpos.le hXnonneg)).mp hSobOfReal
  have hA_sub (s : ℝ) : A s ⊆ D := by
    intro x hx
    exact hx.1
  have hdiff_meas : AEStronglyMeasurable (fun x => b₁.toFun x - b₂.toFun x) μ :=
    b₁.memLp.aestronglyMeasurable.sub b₂.memLp.aestronglyMeasurable
  have hAnull (s : ℝ) : NullMeasurableSet (A s) μ := by
    change NullMeasurableSet (D ∩ {x | b₁.toFun x - b₂.toFun x > s}) μ
    exact hD.measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_lt (aemeasurable_const : AEMeasurable (fun _ : Space n => s) μ)
        hdiff_meas.aemeasurable)
  have hμA (s : ℝ) : μ (A s) = volume (A s) := by
    change (volume.restrict D) (A s) = volume (A s)
    rw [Measure.restrict_apply₀ (hAnull s)]
    rw [Set.inter_eq_left.mpr (hA_sub s)]
  have hμAfinite (s : ℝ) : μ (A s) < ⊤ := by
    calc
      μ (A s) ≤ μ D := measure_mono (hA_sub s)
      _ = volume D := by
        change (volume.restrict D) D = volume D
        rw [Measure.restrict_apply hD.measurableSet]
        simp
      _ < ⊤ := hDb.measure_lt_top
  let Abar : ℝ → Set (Space n) := fun s => toMeasurable μ (A s)
  have hAbar_meas (s : ℝ) : MeasurableSet (Abar s) := measurableSet_toMeasurable μ (A s)
  have hAbar_ae (s : ℝ) : Abar s =ᵐ[μ] A s := (hAnull s).toMeasurable_ae_eq
  have hAbar_measure (s : ℝ) : μ (Abar s) = μ (A s) := measure_congr (hAbar_ae s)
  let f : Space n → ℝ := (Abar k).indicator fun _ => (1 : ℝ)
  have hAbar_k_finite : μ (Abar k) < ⊤ := by rw [hAbar_measure k]; exact hμAfinite k
  have hf : MemLp f (ENNReal.ofReal r) μ :=
    memLp_indicator_const (ENNReal.ofReal r) (hAbar_meas k).nullMeasurableSet 1
      (Or.inr (ne_of_lt hAbar_k_finite))
  have hfnonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards with x
    by_cases hx : x ∈ Abar k <;> simp [f, hx]
  have hw_nonneg : 0 ≤ᵐ[μ] w.toW1pFunction.toFun := by
    filter_upwards [hwval] with x hx
    rw [hx]
    exact le_max_right _ _
  have hHolder : (∫ x, f x * w.toW1pFunction.toFun x ∂μ) ≤
      (∫ x, f x ^ r ∂μ) ^ (1 / r) *
        (∫ x, w.toW1pFunction.toFun x ^ pstar ∂μ) ^ (1 / pstar) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hrconj hfnonneg hw_nonneg hf hWstar
  have hleft : (∫ x, f x * w.toW1pFunction.toFun x ∂μ) =
      ∫ x, w.toW1pFunction.toFun x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hwval, ae_restrict_mem (μ := volume) hD.measurableSet,
      hAbar_ae k] with x hxval hxD hxAeq
    by_cases hxA : x ∈ A k
    · have hxbar : x ∈ Abar k := hxAeq.mpr hxA
      simp [f, hxbar]
    · have hxDiff : b₁.toFun x - b₂.toFun x ≤ k := by
        by_contra hnot
        exact hxA ⟨hxD, lt_of_not_ge hnot⟩
      have hxbar : x ∉ Abar k := by
        intro hxbar
        exact hxA (hxAeq.mp hxbar)
      simp [f, hxbar, hxval, max_eq_right (sub_nonpos.mpr hxDiff)]
  have hfind : (∫ x, f x ^ r ∂μ) = (volume (A k)).toReal := by
    calc
      (∫ x, f x ^ r ∂μ) = ∫ x, f x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ Abar k
        · simp [f, hx]
        · simp [f, hx]
          exact Real.zero_rpow (ne_of_gt hr)
      _ = μ.real (Abar k) := by
        exact integral_indicator_one (hAbar_meas k)
      _ = μ.real (A k) := by
        change (μ (Abar k)).toReal = (μ (A k)).toReal
        rw [hAbar_measure k]
      _ = (volume (A k)).toReal := by
        change (μ (A k)).toReal = (volume (A k)).toReal
        rw [hμA k]
  have hwind : (∫ x, w.toW1pFunction.toFun x ^ pstar ∂μ) = Y ^ pstar := by
    have hnormval : (∫ x, ‖w.toW1pFunction.toFun x‖ ^ pstar ∂μ) =
        ∫ x, w.toW1pFunction.toFun x ^ pstar ∂μ := by
      apply integral_congr_ae
      filter_upwards [hw_nonneg] with x hx
      rw [Real.norm_of_nonneg hx]
    rw [← hnormval]
    dsimp [Y]
    rw [← Real.rpow_mul (integral_nonneg fun x => by positivity)]
    simp [one_div, hpstar_ne]
  have hHolderReal : (∫ x, w.toW1pFunction.toFun x ∂μ) ≤
      (volume (A k)).toReal ^ (1 / r) * Y := by
    rw [hleft, hfind, hwind] at hHolder
    have hYq : (Y ^ pstar) ^ (1 / pstar) = Y := by
      rw [← Real.rpow_mul hYnonneg]
      simp [one_div, hpstar_ne]
    simpa only [hYq] using hHolder
  have henergyReal : c * X ^ p.val ≤ F *
      ∫ x, w.toW1pFunction.toFun x ∂μ := by
    have hspatial : (∫ x in D,
        spatialLength (w.toW1pFunction.grad x) ^ p.val) = X ^ p.val := by
      rw [show (∫ x in D,
          spatialLength (w.toW1pFunction.grad x) ^ p.val) =
          ∫ x, ‖G x‖ ^ p.val ∂μ from ?_]
      · dsimp [X]
        rw [← Real.rpow_mul (integral_nonneg fun x => by positivity)]
        simp [one_div, hpval.ne']
      · apply integral_congr_ae
        filter_upwards with x
        rw [PParabolic.Analysis.spatialLength_eq_norm]
    simpa [c, μ, hspatial] using henergy
  let M : ℝ := (volume (A k)).toReal
  have hMnonneg : 0 ≤ M := by dsimp [M]; exact ENNReal.toReal_nonneg
  have hFnonneg : 0 ≤ F := by dsimp [F]; positivity
  have henergyBound : c * X ^ p.val ≤ F * (M ^ (1 / r) * Y) := by
    dsimp [M, F] at *
    exact henergyReal.trans (mul_le_mul_of_nonneg_left hHolderReal (by positivity))
  have hXbound : X ≤ (F * (S : ℝ) / c * M ^ (1 / r)) ^ (1 / (p.val - 1)) := by
    by_cases hX : X = 0
    · rw [hX]
      have hBase : 0 ≤ F * (S : ℝ) / c * M ^ (1 / r) := by positivity
      exact Real.rpow_nonneg hBase _
    have hXpos : 0 < X := lt_of_le_of_ne hXnonneg (Ne.symm hX)
    have hXpower : X ^ (p.val - 1) ≤ F * (S : ℝ) / c * M ^ (1 / r) := by
      have hpow : X ^ p.val = X ^ (p.val - 1) * X := by
        have hExp : p.val = (p.val - 1) + 1 := by ring
        calc
          X ^ p.val = X ^ ((p.val - 1) + 1) := congrArg (fun z : ℝ => X ^ z) hExp
          _ = X ^ (p.val - 1) * X ^ (1 : ℝ) :=
            Real.rpow_add hXpos (p.val - 1) 1
          _ = X ^ (p.val - 1) * X := by simp
      have hcancel : c * X ^ (p.val - 1) ≤ F * M ^ (1 / r) * (S : ℝ) := by
        apply le_of_mul_le_mul_right ?_ hXpos
        calc
          (c * X ^ (p.val - 1)) * X = c * X ^ p.val := by rw [hpow]; ring
          _ ≤ F * (M ^ (1 / r) * Y) := henergyBound
          _ ≤ F * (M ^ (1 / r) * ((S : ℝ) * X)) := by gcongr
          _ = (F * M ^ (1 / r) * (S : ℝ)) * X := by ring
      have hTdiv : X ^ (p.val - 1) ≤ (F * M ^ (1 / r) * (S : ℝ)) / c :=
        (le_div_iff₀ hc).2 (by simpa [mul_comm] using hcancel)
      calc
        X ^ (p.val - 1) ≤ (F * M ^ (1 / r) * (S : ℝ)) / c := hTdiv
        _ = F * (S : ℝ) / c * M ^ (1 / r) := by ring
    have hpowmono := Real.rpow_le_rpow (by positivity : 0 ≤ X ^ (p.val - 1)) hXpower
      (by positivity : 0 ≤ 1 / (p.val - 1))
    have hpowX : (X ^ (p.val - 1)) ^ (1 / (p.val - 1)) = X := by
      rw [← Real.rpow_mul hXpos.le]
      simp [one_div, hpden.ne']
    simpa only [hpowX] using hpowmono
  have hYbound : Y ≤ (S : ℝ) *
      (F * (S : ℝ) / c * M ^ (1 / r)) ^ (1 / (p.val - 1)) :=
    hSobReal.trans (mul_le_mul_of_nonneg_left hXbound hSpos.le)
  have hYbound' : Y ≤ C * F ^ (1 / (p.val - 1)) *
      M ^ ((1 / r) / (p.val - 1)) := by
    have hSr : 0 ≤ (S : ℝ) := hSpos.le
    have hSc : 0 ≤ (S : ℝ) / c := div_nonneg hSr hc.le
    have hMa : 0 ≤ M ^ (1 / r) := Real.rpow_nonneg hMnonneg _
    have hfactor : (S : ℝ) *
        (F * (S : ℝ) / c * M ^ (1 / r)) ^ (1 / (p.val - 1)) =
        C * F ^ (1 / (p.val - 1)) * M ^ ((1 / r) / (p.val - 1)) := by
      have hbase : F * (S : ℝ) / c * M ^ (1 / r) =
          F * (((S : ℝ) / c) * M ^ (1 / r)) := by ring
      rw [hbase, Real.mul_rpow hFnonneg (mul_nonneg hSc hMa),
        Real.mul_rpow hSc hMa, ← Real.rpow_mul hMnonneg]
      dsimp [C]
      ring
    rw [hfactor] at hYbound
    exact hYbound
  have hAell_ae : A ℓ ≤ᵐ[μ] {x | ENNReal.ofReal (ℓ - k) ≤ ‖w.toW1pFunction.toFun x‖ₑ} := by
    filter_upwards [hwval, ae_restrict_mem (μ := volume) hD.measurableSet] with x hxval hxD
    intro hxA
    have hlevel : ℓ < b₁.toFun x - b₂.toFun x := hxA.2
    have hval : ℓ - k < max (b₁.toFun x - b₂.toFun x - k) 0 := by
      have : 0 < b₁.toFun x - b₂.toFun x - k := by linarith
      rw [max_eq_left (le_of_lt this)]
      linarith
    change ENNReal.ofReal (ℓ - k) ≤ ‖w.toW1pFunction.toFun x‖ₑ
    rw [hxval, Real.enorm_eq_ofReal_abs]
    rw [abs_of_nonneg (le_max_right _ _), max_eq_left (le_of_lt (by linarith :
      0 < b₁.toFun x - b₂.toFun x - k))]
    apply (ENNReal.ofReal_le_ofReal_iff (le_of_lt (by linarith [hlevel]))).2
    exact le_of_lt (by linarith [hlevel])
  have hcheb := MeasureTheory.meas_ge_le_mul_pow_eLpNorm_eNorm μ (f := w.toFun)
    (by exact (ENNReal.ofReal_pos.mpr hpstarpos).ne') ENNReal.ofReal_ne_top
    (by exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hkℓ)).ne')
    (by intro h; simp at h)
  have hAell_measure : μ (A ℓ) ≤
      ENNReal.ofReal ((Y / (ℓ - k)) ^ pstar) := by
    have := measure_mono_ae hAell_ae
    have hδ : 0 < ℓ - k := sub_pos.mpr hkℓ
    have hcheb' : μ {x | ENNReal.ofReal (ℓ - k) ≤ ‖w.toW1pFunction.toFun x‖ₑ} ≤
        ENNReal.ofReal ((Y / (ℓ - k)) ^ pstar) := by
      rw [hYnorm] at hcheb
      have hInvPow : (ENNReal.ofReal (ℓ - k))⁻¹ ^ pstar =
          ENNReal.ofReal ((ℓ - k)⁻¹ ^ pstar) := by
        rw [← ENNReal.ofReal_inv_of_pos hδ,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hδ.le) hpstarpos.le]
      have hYpow : ENNReal.ofReal Y ^ pstar = ENNReal.ofReal (Y ^ pstar) :=
        ENNReal.ofReal_rpow_of_nonneg hYnonneg hpstarpos.le
      have hdivpow : (Y / (ℓ - k)) ^ pstar =
          (ℓ - k)⁻¹ ^ pstar * Y ^ pstar := by
        rw [Real.div_rpow hYnonneg hδ.le, Real.inv_rpow hδ.le]
        ring
      calc
        μ {x | ENNReal.ofReal (ℓ - k) ≤ ‖w.toW1pFunction.toFun x‖ₑ} ≤
            (ENNReal.ofReal (ℓ - k))⁻¹ ^ pstar * ENNReal.ofReal Y ^ pstar := by
          simpa [ENNReal.toReal_ofReal hpstarpos.le] using hcheb
        _ = ENNReal.ofReal ((Y / (ℓ - k)) ^ pstar) := by
          rw [hInvPow, hYpow,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hδ.le) _)]
          rw [← hdivpow]
    calc
      μ (A ℓ) ≤ μ {x | ENNReal.ofReal (ℓ - k) ≤ ‖w.toW1pFunction.toFun x‖ₑ} := this
      _ ≤ _ := hcheb'
  have hAell_real : (volume (A ℓ)).toReal ≤ (Y / (ℓ - k)) ^ pstar := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAell_measure
    rw [hμA ℓ, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (div_nonneg hYnonneg (sub_pos.mpr hkℓ).le) _)] at h
    exact h
  have hβ : ((1 / r) / (p.val - 1)) * pstar = (pstar - 1) / (p.val - 1) := by
    dsimp [r]
    field_simp [ne_of_gt hpden, ne_of_gt (sub_pos.mpr hpstar_gt_one)]
  have hfinal_scalar : (Y / (ℓ - k)) ^ pstar ≤
      (C * F ^ (1 / (p.val - 1)) / (ℓ - k)) ^ pstar *
        M ^ ((pstar - 1) / (p.val - 1)) := by
    have hδ : 0 < ℓ - k := sub_pos.mpr hkℓ
    have hα : 0 ≤ 1 / (p.val - 1) := by positivity
    have hβ0 : 0 ≤ (1 / r) / (p.val - 1) := by positivity
    have hB : 0 ≤ C * F ^ (1 / (p.val - 1)) := by positivity
    have hMaβ : 0 ≤ M ^ ((1 / r) / (p.val - 1)) := Real.rpow_nonneg hMnonneg _
    have hquot : (C * F ^ (1 / (p.val - 1)) *
        M ^ ((1 / r) / (p.val - 1))) / (ℓ - k) =
        (C * F ^ (1 / (p.val - 1)) / (ℓ - k)) *
          M ^ ((1 / r) / (p.val - 1)) := by ring
    have hfactor : ((C * F ^ (1 / (p.val - 1)) / (ℓ - k)) *
        M ^ ((1 / r) / (p.val - 1))) ^ pstar =
        (C * F ^ (1 / (p.val - 1)) / (ℓ - k)) ^ pstar *
          M ^ ((pstar - 1) / (p.val - 1)) := by
      rw [Real.mul_rpow (div_nonneg hB (le_of_lt hδ)) hMaβ,
        ← Real.rpow_mul hMnonneg, hβ]
    calc
      (Y / (ℓ - k)) ^ pstar ≤
          ((C * F ^ (1 / (p.val - 1)) *
            M ^ ((1 / r) / (p.val - 1))) / (ℓ - k)) ^ pstar := by
        apply Real.rpow_le_rpow (div_nonneg hYnonneg (le_of_lt hδ)) _ hpstarpos.le
        exact div_le_div_of_nonneg_right hYbound' hδ.le
      _ = _ := by rw [hquot, hfactor]
  exact hAell_real.trans hfinal_scalar

end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open PParabolic
open scoped ContDiff


private theorem supported_load_rpow_recurrence
    (p C F d q : ℝ) (_hp : 0 < p) (hC : 0 ≤ C) (hF : 0 ≤ F) (hd : 0 < d) :
    (C * F ^ (1 / p) / d) ^ q = C ^ q * F ^ (q / p) * d ^ (-q) := by
  rw [Real.div_rpow (mul_nonneg hC (Real.rpow_nonneg hF _)) hd.le]
  rw [Real.mul_rpow hC (Real.rpow_nonneg hF _)]
  rw [← Real.rpow_mul hF]
  rw [Real.rpow_neg hd.le]
  congr 1
  field_simp [ne_of_gt _hp]

end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open PParabolic
open scoped ContDiff


private theorem supported_load_ordered
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (hpn : p.val < (n : ℝ)) (Clevel : ℝ) (hClevel : 0 < Clevel)
    (hlevel : ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
      (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁) (_hg₂ : ContDiff ℝ ∞ g₂)
      (f₁ f₂ : ℝ) (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
      (_hb₁ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₁ f₁ b₁)
      (_hb₂ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₂ f₂ b₂)
      (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
      (ℓ k : ℝ) (_hk : 0 ≤ k) (_hkℓ : k < ℓ),
      let pstar : ℝ := (n : ℝ) * p.val / ((n : ℝ) - p.val)
      (volume (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ ℓ)).toReal ≤
        (Clevel * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) / (ℓ - k)) ^ pstar *
          (volume (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ k)).toReal ^
            ((pstar - 1) / (p.val - 1))) :
    ∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
      (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁) (_hg₂ : ContDiff ℝ ∞ g₂)
      (f₁ f₂ : ℝ) (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
      (_hb₁ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₁ f₁ b₁)
      (_hb₂ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₂ f₂ b₂)
      (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
      (V : ℝ) (_hV : 0 ≤ V)
      (_hA : (volume (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ 0)).toReal ≤ V),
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
    fun k => PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ k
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
        rw [supported_load_rpow_recurrence (p.val - 1) Clevel F₀
          (l - k) pStar hpden hClevel.le hF₀ (sub_pos.mpr hkl)]
  have hext := PParabolic.Analysis.Internal.level_mass_eq_zero_of_volume_recurrence hn hp hpn hC₀ hF₀ μ hμnonneg hμmono hrec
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
        simp [A, PParabolic.Elliptic.Internal.Comparison.affineExcessSet, and_comm]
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

end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open PParabolic
open scoped ContDiff


/-- A constant depending only on `n` and `p` controls the positive affine-load
excess from its support volume. For equal traces it controls both signs using
the full volume of the domain. -/
theorem exists_affine_load_difference_le {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (g₁ g₂ : Space n → ℝ) (_hg₁ : ContDiff ℝ ∞ g₁)
        (_hg₂ : ContDiff ℝ ∞ g₂) (f₁ f₂ : ℝ)
        (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
        (_hb₁ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₁ f₁ b₁)
        (_hb₂ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g₂ f₂ b₂)
        (_horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
        (V : ℝ) (_hV : 0 ≤ V)
        (_hA : (volume
          (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ 0)).toReal ≤ V),
        ∀ᵐ x ∂volume.restrict D,
          b₁.toFun x - b₂.toFun x ≤
            C * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) *
              V ^ (p.val / ((n : ℝ) * (p.val - 1)))) ∧
      (∀ {D : Set (Space n)} (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
        (g : Space n → ℝ) (_hg : ContDiff ℝ ∞ g) (f₁ f₂ : ℝ)
        (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
        (_hb₁ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g f₁ b₁)
        (_hb₂ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g f₂ b₂),
        (∀ᵐ x ∂volume.restrict D,
          b₁.toFun x - b₂.toFun x ≤
            C * |f₁ - f₂| ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1)))) ∧
        (∀ᵐ x ∂volume.restrict D,
          b₂.toFun x - b₁.toFun x ≤
            C * |f₁ - f₂| ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))))) := by
  obtain ⟨Clevel, hClevel, hlevel⟩ := PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_volume_recurrence hn p hp hpn
  let C : ℝ := (2 : ℝ) ^ (1 + 1 /
      (((n : ℝ) * p.val / ((n : ℝ) - p.val) - 1) / (p.val - 1) - 1)) * Clevel
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_, ?_⟩
  · intro D hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder V hV hA
    simpa [C] using supported_load_ordered hn p hp hpn Clevel
      hClevel hlevel hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder V hV hA
  · intro D hD hDb g hg f₁ f₂ b₁ b₂ hb₁ hb₂
    have horder : ∀ᵐ x ∂volume.restrict D, g x ≤ g x :=
      Filter.Eventually.of_forall fun _ => le_rfl
    have hV : 0 ≤ (volume D).toReal := ENNReal.toReal_nonneg
    have hA₁ : (volume
        (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₁ b₂ 0)).toReal ≤
        (volume D).toReal := by
      apply ENNReal.toReal_mono (ne_of_lt hDb.measure_lt_top)
      exact measure_mono (by intro x hx; exact hx.1)
    have hA₂ : (volume
        (PParabolic.Elliptic.Internal.Comparison.affineExcessSet p b₂ b₁ 0)).toReal ≤
        (volume D).toReal := by
      apply ENNReal.toReal_mono (ne_of_lt hDb.measure_lt_top)
      exact measure_mono (by intro x hx; exact hx.1)
    have hplus := supported_load_ordered hn p hp hpn Clevel
      hClevel hlevel hD hDb g g hg hg f₁ f₂ b₁ b₂ hb₁ hb₂ horder
      (volume D).toReal hV hA₁
    have hminus := supported_load_ordered hn p hp hpn Clevel
      hClevel hlevel hD hDb g g hg hg f₂ f₁ b₂ b₁ hb₂ hb₁ horder
      (volume D).toReal hV hA₂
    have hF₁ : max (f₁ - f₂) 0 ≤ |f₁ - f₂| :=
      max_le (le_abs_self _) (abs_nonneg _)
    have hF₂ : max (f₂ - f₁) 0 ≤ |f₁ - f₂| := by
      calc
        max (f₂ - f₁) 0 ≤ |f₂ - f₁| := max_le (le_abs_self _) (abs_nonneg _)
        _ = |f₁ - f₂| := by
          rw [show f₂ - f₁ = -(f₁ - f₂) by ring_nf, abs_neg]
    have hRootExp : 0 < 1 / (p.val - 1) :=
      div_pos zero_lt_one (by linarith [p.one_lt])
    have hF₁pow : (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) ≤
        |f₁ - f₂| ^ (1 / (p.val - 1)) :=
      Real.rpow_le_rpow (le_max_right _ _) hF₁ hRootExp.le
    have hF₂pow : (max (f₂ - f₁) 0) ^ (1 / (p.val - 1)) ≤
        |f₁ - f₂| ^ (1 / (p.val - 1)) :=
      Real.rpow_le_rpow (le_max_right _ _) hF₂ hRootExp.le
    have hCnonneg : 0 ≤ C := hC.le
    have hVpow : 0 ≤ (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) :=
      Real.rpow_nonneg hV _
    constructor
    · filter_upwards [hplus] with x hx
      calc
        b₁.toFun x - b₂.toFun x ≤
            C * (max (f₁ - f₂) 0) ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) := hx
        _ ≤ C * |f₁ - f₂| ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hF₁pow hCnonneg) hVpow
    · filter_upwards [hminus] with x hx
      calc
        b₂.toFun x - b₁.toFun x ≤
            C * (max (f₂ - f₁) 0) ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) := hx
        _ ≤ C * |f₁ - f₂| ^ (1 / (p.val - 1)) *
              (volume D).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hF₂pow hCnonneg) hVpow

end
end PParabolic.Elliptic.Internal.Comparison

end
