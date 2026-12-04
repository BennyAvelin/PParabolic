/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Smooth time cutoffs with controlled derivatives and support. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open Set MeasureTheory
open scoped Topology
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Function Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology Convolution
/--
The prescribed
smooth transition, rescaled to the interval `[s + ε, s + 2ε]`. -/
def shiftedSmoothTimeStep (s ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - s) / ε - 1)

/--
The derivative of the prescribed rescaled smooth transition. -/
def shiftedSmoothTimeStepDerivative (s ε t : ℝ) : ℝ :=
  deriv (PParabolic.Analysis.shiftedSmoothTimeStep s ε) t

private theorem cutoff_factor_smooth (s ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.shiftedSmoothTimeStep s ε) := by
  unfold PParabolic.Analysis.shiftedSmoothTimeStep
  apply Real.smoothTransition.contDiff.comp
  fun_prop

private theorem cutoff_affine_mono {s ε : ℝ} (hε : 0 < ε) :
    Monotone (fun t : ℝ => (t - s) / ε - 1) := by
  intro x y hxy
  apply sub_le_sub_right _ 1
  exact (div_le_div_iff_of_pos_right hε).2 (sub_le_sub_right hxy s)

private theorem cutoff_factor_plateaus {s ε t : ℝ} (hε : 0 < ε) :
    (t ≤ s + ε → PParabolic.Analysis.shiftedSmoothTimeStep s ε t = 0) ∧
    (s + 2 * ε ≤ t → PParabolic.Analysis.shiftedSmoothTimeStep s ε t = 1) := by
  constructor
  · intro ht
    apply Real.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr
    apply (div_le_one hε).2
    linarith
  · intro ht
    apply (Real.smoothTransition.eq_one_iff_one_le).2
    have harg : 2 ≤ (t - s) / ε := (le_div_iff₀ hε).2 (by linarith)
    linarith

private theorem cutoff_factor_deriv_zero_left {s ε t : ℝ}
    (hε : 0 < ε) (ht : t < s + ε) :
    PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε t = 0 := by
  let g : ℝ → ℝ := fun u => (u - s) / ε - 1
  have harg : g t < 0 := by
    dsimp [g]
    apply sub_neg.mpr
    apply (div_lt_one hε).2
    linarith
  have hloc : (PParabolic.Analysis.shiftedSmoothTimeStep s ε) =ᶠ[𝓝 t] fun _ => 0 := by
    have hgcont : ContinuousAt g t := by
      dsimp [g]
      fun_prop
    filter_upwards [hgcont.preimage_mem_nhds (Iio_mem_nhds harg)] with u hu
    exact Real.smoothTransition.zero_of_nonpos hu.le
  change deriv (PParabolic.Analysis.shiftedSmoothTimeStep s ε) t = 0
  simpa using hloc.deriv_eq

private theorem cutoff_factor_deriv_zero_right {s ε t : ℝ}
    (hε : 0 < ε) (ht : s + 2 * ε < t) :
    PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε t = 0 := by
  let g : ℝ → ℝ := fun u => (u - s) / ε - 1
  have harg : 1 < g t := by
    dsimp [g]
    have harg' : 2 < (t - s) / ε := (lt_div_iff₀ hε).2 (by linarith)
    linarith
  have hloc : (PParabolic.Analysis.shiftedSmoothTimeStep s ε) =ᶠ[𝓝 t] fun _ => 1 := by
    have hgcont : ContinuousAt g t := by
      dsimp [g]
      fun_prop
    filter_upwards [hgcont.preimage_mem_nhds (Ioi_mem_nhds harg)] with u hu
    exact Real.smoothTransition.one_of_one_le hu.le
  change deriv (PParabolic.Analysis.shiftedSmoothTimeStep s ε) t = 0
  simpa using hloc.deriv_eq

private theorem cutoff_test_derivatives {n : ℕ} {s ε : ℝ}
    {D : Set (PParabolic.Space n)} {b c : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder (n := n) D b c))
    (z : PParabolic.Space n × ℝ) :
    let χ := PParabolic.Analysis.shiftedSmoothTimeStep s ε
    let q : PParabolic.Space n × ℝ → ℝ := fun z => χ z.2
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (q * φ.val) z =
        χ z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          φ.val z * PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε z.2 ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (q * φ.val) z =
        χ z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
  intro χ q
  have hχ := cutoff_factor_smooth s ε
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    dsimp [q]
    exact hχ.comp contDiff_snd
  have hqD : DifferentiableAt ℝ q z := (hq.differentiable (by simp)).differentiableAt
  have hφD : DifferentiableAt ℝ φ.val z :=
    (φ.property.1.differentiable (by simp)).differentiableAt
  have hqF : fderiv ℝ q z = (fderiv ℝ χ z.2).comp
      (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hχ.differentiable (by simp)).differentiableAt differentiableAt_snd)
  have hfd := fderiv_mul hqD hφD
  constructor
  · change fderiv ℝ (q * φ.val) z (0, 1) = _
    rw [hfd, hqF]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    have hsnd : (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (0, 1) = 1 := rfl
    rw [hsnd, fderiv_apply_one_eq_deriv]
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    change χ z.2 * fderiv ℝ φ.val z (0, 1) +
      φ.val z * deriv χ z.2 = χ z.2 * fderiv ℝ φ.val z (0, 1) +
        φ.val z * PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε z.2
    rw [show deriv χ z.2 = PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε z.2 by rfl]
  · apply PiLp.ext
    intro i
    change fderiv ℝ (q * φ.val) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hfd, hqF]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    have hsnd : (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0 := rfl
    rw [hsnd]
    simp only [map_zero, mul_zero, add_zero,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
      PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
    rfl

/--
For the fixed future cutoff, construct a future smooth test and record its exact support,
plateau, derivative, integral, and signed weak-integrand product identities. -/
theorem shiftedSmoothTimeStep_mul_test {n : ℕ}
    (D : Set (PParabolic.Space n)) (b s c ε : ℝ)
    (hbs : b < s) (hsc : s < c) (hε : 0 < ε) (hcut : s + 2 * ε < c)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder (n := n) D b c)) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder (n := n) D s c),
      (∀ z, ψ.val z = PParabolic.Analysis.shiftedSmoothTimeStep s ε z.2 * φ.val z) ∧
      (∀ t, 0 ≤ PParabolic.Analysis.shiftedSmoothTimeStep s ε t ∧
        PParabolic.Analysis.shiftedSmoothTimeStep s ε t ≤ 1) ∧
      (∀ t, t ≤ s + ε → PParabolic.Analysis.shiftedSmoothTimeStep s ε t = 0) ∧
      (∀ t, s + 2 * ε ≤ t → PParabolic.Analysis.shiftedSmoothTimeStep s ε t = 1) ∧
      (∀ t, 0 ≤ PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε t) ∧
      (∀ t, t ∉ Set.Icc (s + ε) (s + 2 * ε) →
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε t = 0) ∧
      (∫ t in Set.Ioo s c, PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε t) = 1 ∧
      (∀ p V G z,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ.val z =
          PParabolic.Analysis.shiftedSmoothTimeStep s ε z.2 *
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val z -
            V z * φ.val z * PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε z.2) := by
  classical
  have hbc : b < c := hbs.trans hsc
  let χ := PParabolic.Analysis.shiftedSmoothTimeStep s ε
  let q : PParabolic.Space n × ℝ → ℝ := fun z => χ z.2
  let ψf : PParabolic.Space n × ℝ → ℝ := q * φ.val
  have hχ := cutoff_factor_smooth s ε
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    dsimp [q]
    exact hχ.comp contDiff_snd
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψf := by
    dsimp [ψf]
    exact hq.mul φ.property.1
  have hψcompact : HasCompactSupport ψf := by
    dsimp [ψf, q]
    exact φ.property.2.1.mul_left
  have hψtsupport_old : tsupport ψf ⊆ PParabolic.spaceTimeCylinder D b c :=
    (tsupport_mul_subset_right (f := q) (g := φ.val)).trans φ.property.2.2
  have hψtsupport_later : tsupport ψf ⊆ {z : PParabolic.Space n × ℝ | s + ε ≤ z.2} := by
    apply closure_minimal ?_ (isClosed_Ici.preimage continuous_snd)
    intro z hz
    change ψf z ≠ 0 at hz
    have hqne : q z ≠ 0 := left_ne_zero_of_mul hz
    have harg : 0 < (z.2 - s) / ε - 1 := by
      by_contra hnot
      apply hqne
      dsimp [q, χ, PParabolic.Analysis.shiftedSmoothTimeStep]
      exact Real.smoothTransition.zero_of_nonpos (le_of_not_gt hnot)
    have : s + ε < z.2 := by
      have hratio : 1 < (z.2 - s) / ε := by linarith
      have hgap : ε < z.2 - s := by
        simpa only [one_mul] using (lt_div_iff₀ hε).1 hratio
      linarith
    exact this.le
  have hψtsupport : tsupport ψf ⊆ PParabolic.spaceTimeCylinder D s c := by
    intro z hz
    have hold := hψtsupport_old hz
    have hlater := hψtsupport_later hz
    change s + ε ≤ z.2 at hlater
    exact ⟨hold.1, ⟨by linarith [hlater, hε], hold.2.2⟩⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D s c) := ⟨ψf, hψsmooth, hψcompact, hψtsupport⟩
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rfl
  · intro t
    constructor
    · exact Real.smoothTransition.nonneg _
    · exact Real.smoothTransition.le_one _
  · exact fun t => (cutoff_factor_plateaus hε).1
  · exact fun t => (cutoff_factor_plateaus hε).2
  · intro t
    have hmono : Monotone χ := by
      apply Real.smoothTransition.monotone.comp
      exact cutoff_affine_mono hε
    dsimp [PParabolic.Analysis.shiftedSmoothTimeStepDerivative]
    exact hmono.deriv_nonneg
  · intro t ht
    have ht' : ¬ (s + ε ≤ t ∧ t ≤ s + 2 * ε) := by
      simpa only [Set.mem_Icc] using ht
    rcases not_and_or.mp ht' with hleft | hright
    · exact cutoff_factor_deriv_zero_left hε (not_le.mp hleft)
    · exact cutoff_factor_deriv_zero_right hε (not_le.mp hright)
  · have hleft : PParabolic.Analysis.shiftedSmoothTimeStep s ε s = 0 := by
      apply (cutoff_factor_plateaus hε).1
      linarith
    have hright : PParabolic.Analysis.shiftedSmoothTimeStep s ε c = 1 := by
      apply (cutoff_factor_plateaus hε).2
      linarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsc.le]
    rw [show PParabolic.Analysis.shiftedSmoothTimeStepDerivative s ε =
      deriv (PParabolic.Analysis.shiftedSmoothTimeStep s ε) by rfl]
    rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hχ.contDiffOn.of_le (by norm_num)) hsc.le, hright, hleft]
    norm_num
  · intro p V G z
    have hderiv := cutoff_test_derivatives (s := s) (ε := ε)
      (D := D) (b := b) (c := c) φ z
    have hspatial := hderiv.2
    have htime := hderiv.1
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψf z = _
    unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
    rw [htime, hspatial]
    rw [inner_smul_right]
    ring

/-- The supremum of the absolute derivative of the standard smooth transition. -/
def smoothTransitionDerivativeBound : ℝ :=
  sSup (range fun t : ℝ => |deriv Real.smoothTransition t|)

/-- The derivative bound for the smooth transition is nonnegative. -/
theorem smoothTransitionDerivativeBound_nonneg :
    0 ≤ PParabolic.Analysis.smoothTransitionDerivativeBound := by
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    have hderivzero (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) :
        deriv Real.smoothTransition t = 0 := by
      have ht' : t < 0 ∨ 1 < t := by
        simpa only [mem_Icc, not_and_or, not_le] using ht
      rcases ht' with ht' | ht'
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht'] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        exact he.deriv_eq.trans (deriv_const t 0)
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht'] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        exact he.deriv_eq.trans (deriv_const t 1)
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro t ht
    by_contra hnot
    exact ht (hderivzero t hnot)
  have hcont := (show ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition from
    Real.smoothTransition.contDiff).continuous_deriv (by norm_num)
  have hbdd : BddAbove (range fun t : ℝ => |deriv Real.smoothTransition t|) := by
    simpa only [Real.norm_eq_abs] using
      hcont.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)

/-- The absolute derivative of the smooth transition is bounded by its
uniform derivative bound. -/
theorem abs_deriv_smoothTransition_le_bound (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ PParabolic.Analysis.smoothTransitionDerivativeBound := by
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    have hderivzero (s : ℝ) (hs : s ∉ Icc (0 : ℝ) 1) :
        deriv Real.smoothTransition s = 0 := by
      have hs' : s < 0 ∨ 1 < s := by
        simpa only [mem_Icc, not_and_or, not_le] using hs
      rcases hs' with hs' | hs'
      · have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hs'] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        exact he.deriv_eq.trans (deriv_const s 0)
      · have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hs'] with t ht
          exact Real.smoothTransition.one_of_one_le ht.le
        exact he.deriv_eq.trans (deriv_const s 1)
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro s hs
    by_contra hnot
    exact hs (hderivzero s hnot)
  have hcont := (show ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition from
    Real.smoothTransition.contDiff).continuous_deriv (by norm_num)
  have hbdd : BddAbove (range fun s : ℝ => |deriv Real.smoothTransition s|) := by
    simpa only [Real.norm_eq_abs] using
      hcont.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
  exact le_csSup hbdd ⟨t, rfl⟩

/-- The derivative of the smooth transition is supported on the unit interval. -/
theorem support_deriv_smoothTransition_subset :
    support (deriv Real.smoothTransition) ⊆ Icc (0 : ℝ) 1 := by
  have hz (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) :
      deriv Real.smoothTransition x = 0 := by
    have hh : x < 0 ∨ 1 < x := by
      simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hh with hx | hx
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      exact he.deriv_eq.trans (deriv_const x 0)
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      exact he.deriv_eq.trans (deriv_const x 1)
  intro x hx
  by_contra hnot
  exact hx (hz x hnot)
end PParabolic.Analysis

end
