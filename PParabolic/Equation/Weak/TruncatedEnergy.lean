/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Analysis.EpsilonYoung
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.DifferenceTruncation
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.Equation.Weak.Renormalized.MixedResidual
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
public import PParabolic.Equation.Weak.Renormalized.RawAverages
public import PParabolic.Equation.Weak.Renormalized.GradientLimits
public import PParabolic.Equation.Weak.Testing.EnergyAverages
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import PParabolic.Equation.Evolution.TruncationDissipativity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! Results on truncated energy estimates and capped time kernels. -/

namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Density
end Wiener.LocalEnergy.Weak.Density
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Weak

/-- Bounded positive-part test; the cap is removed after testing. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (M s : ℝ) : ℝ := min M (max s 0)

/-- Nonnegative energy primitive, with linear growth for each positive cap. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (M s : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz (M : ℝ) :
    LipschitzWith 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M) :=
  (LipschitzWith.id.max_const 0).const_min M

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt (M s : ℝ) :
    HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M s) s := by
  have hc := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff (M : ℝ) :
    ContDiff ℝ 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt M s).differentiableAt, ?_⟩
  have hd : deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M :=
    funext fun s => (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt M s).deriv
  rw [hd]
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos {M s : ℝ} (hM : 0 ≤ M) (hs : s ≤ 0) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s = 0 := by
  change (∫ r in (0:ℝ)..s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r) = 0
  calc
    _ = ∫ _r in (0:ℝ)..s, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_ge hs] at hr
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_right hr.2, min_eq_right hM]
    _ = 0 := intervalIntegral.integral_zero

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s := by
  by_cases hs : 0 ≤ s
  · apply intervalIntegral.integral_nonneg hs
    intro r _
    exact le_min hM (le_max_right _ _)
  · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hM (le_of_not_ge hs)]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s ≤ M * max s 0 := by
  by_cases hs : 0 ≤ s
  · rw [max_eq_left hs]
    have hc := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous
    calc
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s ≤ ∫ _r in (0:ℝ)..s, M :=
        intervalIntegral.integral_mono_on hs (hc.intervalIntegrable _ _)
          (intervalIntegrable_const) (fun r _ => min_le_left _ _)
      _ = M*s := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hM (le_of_not_ge hs),
      max_eq_right (le_of_not_ge hs), mul_zero]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic {M s : ℝ} (hM : 0 ≤ M) (hsM : s ≤ M) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s = (max s 0)^2/2 := by
  by_cases hs : 0 ≤ s
  · rw [max_eq_left hs]
    change (∫ r in (0:ℝ)..s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r) = _
    calc
      _ = ∫ r in (0:ℝ)..s, r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs] at hr
        exact (min_eq_right ((max_le_iff.mpr ⟨hr.2.trans hsM, hM⟩))).trans
          (max_eq_left hr.1)
      _ = s^2/2 := by rw [_root_.integral_id]; ring
  · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hM (le_of_not_ge hs),
      max_eq_right (le_of_not_ge hs)]
    norm_num

private theorem cappedPositiveEnergy_mono {M N : ℝ} (hM : 0 ≤ M) (hMN : M ≤ N) (s : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy N s := by
  by_cases hs : 0 ≤ s
  · exact intervalIntegral.integral_mono_on hs
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.intervalIntegrable _ _)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz N).continuous.intervalIntegrable _ _)
      (fun _ _ => min_le_min_right _ hMN)
  · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hM (le_of_not_ge hs),
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos (hM.trans hMN) (le_of_not_ge hs)]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedPositiveEnergy (s : ℝ) :
    Tendsto (fun M : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s) atTop (𝓝 ((max s 0)^2/2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (max s 0)] with M hM
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic ((le_max_right s 0).trans hM)
    ((le_max_left s 0).trans hM)).symm

/-- Every capped lower test has an exact weighted time identity without an L2 premise. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_steklov_capped_lower_time
    (f q : ℝ → ℝ) (k M a b h : ℝ)
    (hf : LocallyIntegrable f volume) (hh : 0 < h)
    (hq : AbsolutelyContinuousOnInterval q a b) :
    IntervalIntegrable (fun t => h⁻¹*(f (t+h)-f t)*
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*q t) volume a b ∧
    (∫ t in a..b, h⁻¹*(f (t+h)-f t)*
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*q t) =
      -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f b)*q b +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f a)*q a +
      ∫ t in a..b, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*deriv q t := by
  let J : ℝ → ℝ := fun r => -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-r)
  have hJ : ContDiff ℝ 1 J :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff M).comp (contDiff_const.sub contDiff_id)).neg
  have hd (r : ℝ) : HasDerivAt J (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)) r := by
    have hc := ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt M (k-r)).comp r
      ((hasDerivAt_const r k).sub (hasDerivAt_id r))).neg
    change HasDerivAt J (-(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)*(0-1))) r at hc
    simpa only [sub_zero, zero_sub, mul_neg, mul_one, neg_neg] using hc
  have hder : deriv J = fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) := funext fun r => (hd r).deriv
  refine ⟨?_, ?_⟩
  · simpa only [hder] using PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.intervalIntegrable_steklov_nonlinear_time hf hJ hh hq
  · have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hf hJ hh hq
    simp only [hder, J] at hi
    rw [show (fun t => -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*deriv q t) =
      (fun t => -(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*deriv q t)) by
        funext t; ring, intervalIntegral.integral_neg] at hi
    linarith only [hi]

/-- Spatial chain rule for the actual bounded lower test, for every p>1. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.capped_lower_weakGradient {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) (k M : ℝ) (hM : 0 < M) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-w x))
      (fun x i => if k-M < w x ∧ w x < k then -w.grad x i else 0) := by
  let F : ℝ → ℝ := fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)
  have hs : LipschitzWith 1 (fun r : ℝ => k-r) := by
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show (k-r)-(k-s) = -(r-s) by ring, abs_neg]
  have hF : LipschitzWith 1 F := by
    simpa only [one_mul, Function.comp_def] using (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).comp hs
  have hder (r : ℝ) (hr0 : r ≠ k-M) (hr1 : r ≠ k) :
      deriv F r = if k-M < r ∧ r < k then -1 else 0 := by
    rcases lt_or_gt_of_ne hr0 with hr | hr
    · have he : F =ᶠ[𝓝 r] (fun _ => M) := by
        filter_upwards [Iio_mem_nhds hr] with s hs
        exact min_eq_left ((show M ≤ k-s by linarith only [show s < k-M from hs]).trans
          (le_max_left _ _))
      rw [(hasDerivAt_const r M).congr_of_eventuallyEq he |>.deriv]
      rw [if_neg (fun h => (not_lt_of_ge hr.le) h.1)]
    · rcases lt_or_gt_of_ne hr1 with hr1 | hr1
      · have he : F =ᶠ[𝓝 r] (fun s => k-s) := by
          filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hr1] with s hs0 hs1
          dsimp only [F, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart]
          rw [max_eq_left (sub_nonneg.mpr (show s < k from hs1).le),
            min_eq_right (by linarith only [show k-M < s from hs0])]
        have ha : HasDerivAt F (-1) r := by
          simpa only [zero_sub] using
            ((hasDerivAt_const r k).sub (hasDerivAt_id r)).congr_of_eventuallyEq he
        rw [ha.deriv, if_pos ⟨hr, hr1⟩]
      · have he : F =ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
          filter_upwards [Ioi_mem_nhds hr1] with s hs
          dsimp only [F, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart]
          rw [max_eq_right (sub_nonpos.mpr (show k < s from hs).le), min_eq_right hM.le]
        rw [(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he |>.deriv]
        rw [if_neg (fun h => (not_lt_of_ge hr1.le) h.2)]
  have hw := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w F 1 hF
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  have hz0 := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {k-M} (measure_singleton _)
  have hz1 := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {k} (measure_singleton _)
  filter_upwards [hz0, hz1] with x hx0 hx1
  by_cases h0 : w x = k-M
  · have hz := hx0 (by simpa only [mem_singleton_iff] using h0)
    simp only [hz, Pi.zero_apply, mul_zero, neg_zero, ite_self]
  by_cases h1 : w x = k
  · have hz := hx1 (by simpa only [mem_singleton_iff] using h1)
    simp only [hz, Pi.zero_apply, mul_zero, neg_zero, ite_self]
  rw [hder (w x) h0 h1]
  split_ifs <;> simp only [neg_one_mul, zero_mul]

/-- Each cap has integrable energy from Lp data alone, even when the square is not integrable. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) {f : α → ℝ}
    (hf : MemLp f p.q μ) (k M : ℝ) (hM : 0 ≤ M) :
    Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-f x)) μ := by
  have hs : Integrable (fun x => k-f x) μ :=
    (integrable_const k).sub (hf.integrable p.q_one_lt.le)
  apply (hs.norm.const_mul M).mono'
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff M).continuous.comp_aestronglyMeasurable hs.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM _)]
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear hM _).trans
    (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hM)

/-- Cap removal retains infinite nonnegative weighted square energies. No finite-energy premise. -/
private theorem tendsto_lintegral_cappedPositiveEnergy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s w : α → ℝ) (hs : AEMeasurable s μ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) :
    Tendsto (fun j : ℕ => ∫⁻ x, ENNReal.ofReal (w x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (j:ℝ) (s x)) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (w x*((max (s x) 0)^2/2)) ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro j
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hw.mul ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff (j:ℝ)).continuous.measurable.comp_aemeasurable hs))
  · filter_upwards [hw0] with x hx
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (cappedPositiveEnergy_mono (Nat.cast_nonneg i) (by exact_mod_cast hij) (s x)) hx
  · filter_upwards with x
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedPositiveEnergy (s x)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)).const_mul (w x)

/-- Raw original energy produces bounded lower tests in every exponent and dimension. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.capped_lower {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k M : ℝ) (hM : 0 < M) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y))
      (fun y => if k-M < u y ∧ u y < k then -G y else 0) := by
  have hscalar : Continuous (fun r : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.comp (continuous_const.sub continuous_id)
  have hmask : NullMeasurableSet {y | k-M < u y ∧ u y < k} (volume.restrict U) :=
    (nullMeasurableSet_lt aemeasurable_const hu.1.aemeasurable).inter
      (nullMeasurableSet_lt hu.1.aemeasurable aemeasurable_const)
  have hgm : AEStronglyMeasurable
      (fun y => if k-M < u y ∧ u y < k then -G y else 0) (volume.restrict U) := by
    apply (hu.2.1.neg.indicator₀ hmask).congr
    filter_upwards with y
    by_cases hy : k-M < u y ∧ u y < k
    · rw [Set.indicator_of_mem (s := {z | k-M < u z ∧ u z < k}) (a := y) hy (-G), if_pos hy]; rfl
    · rw [Set.indicator_of_notMem (s := {z | k-M < u z ∧ u z < k}) (a := y) hy (-G), if_neg hy]
  refine ⟨hscalar.comp_aestronglyMeasurable hu.1, hgm, ?_⟩
  intro D hD hc a b hab hDU
  have hE := hu.2.2 D hD hc a b hab hDU
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hmaskD : NullMeasurableSet {y | k-M < u y ∧ u y < k} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (nullMeasurableSet_lt aemeasurable_const hE.value_memLp.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hv : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply MemLp.of_bound (hscalar.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable) M
    filter_upwards with y
    rw [Real.norm_eq_abs, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, abs_of_nonneg (le_min hM.le (le_max_right _ _))]
    exact min_le_left _ _
  have hgmD : AEStronglyMeasurable
      (fun y => if k-M < u y ∧ u y < k then -G y else 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply (hE.gradient_memLp.aestronglyMeasurable.neg.indicator₀ hmaskD).congr
    filter_upwards with y
    by_cases hy : k-M < u y ∧ u y < k
    · rw [Set.indicator_of_mem (s := {z | k-M < u z ∧ u z < k}) (a := y) hy (-G), if_pos hy]; rfl
    · rw [Set.indicator_of_notMem (s := {z | k-M < u z ∧ u z < k}) (a := y) hy (-G), if_neg hy]
  have hg : MemLp (fun y => if k-M < u y ∧ u y < k then -G y else 0)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply hE.gradient_memLp.norm.mono' hgmD
    filter_upwards with y
    split_ifs
    · exact (norm_neg _).le
    · simpa only [norm_zero] using norm_nonneg (G y)
  refine ⟨hv, hg, ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hvt hgt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => G (x,t) i
      memLp := hvt
      gradMemLp := fun i => hgt.eval_piLp i
      hasWeakGradient := hwt }
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.capped_lower_weakGradient p D hD hb w k M hM
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  filter_upwards with x
  split_ifs <;> rfl

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak.Density
open SpatialLpMollification
open scoped Convolution Pointwise

/-- A bounded compact test has every finite exponent; this says nothing about the source u. -/
private theorem memLp_of_bounded_compact_test {n : ℕ} (r : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) : MemLp f r.q volume := by
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hfr : MemLp f r.q (volume.restrict K) :=
    MemLp.of_bound hf.restrict M (Eventually.of_forall hM)
  have hi := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hfr
  apply hi.ae_eq
  filter_upwards with y
  by_cases hy : y ∈ K
  · exact Set.indicator_of_mem hy f
  · rw [Set.indicator_of_notMem hy f]
    exact (Function.notMem_support.mp (fun h => hy (hsupp h))).symm

/-- Positive joint smoothing gives the conjugate value norm and spatial gradient norm
simultaneously for an actual bounded compact Sobolev test, at every p>1. -/
private theorem bounded_nonnegative_spatial_density {n : ℕ} (p : PParabolic.Exponent)
    (Ω K : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ ∀ y, 0 ≤ ψ j y) ∧
      (∀ᶠ j in atTop, tsupport (ψ j) ⊆ Ω) ∧
      Tendsto (fun j => eLpNorm (fun y => ψ j y-f y) p.dual.q volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-g y) p.q volume)
        atTop (𝓝 0) := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hf2 : MemLp f 2 volume := by
    simpa only [two, PParabolic.Exponent.q, ENNReal.ofReal_ofNat] using
      memLp_of_bounded_compact_test two hK hsupp hf M hM
  have hfd := memLp_of_bounded_compact_test p.dual hK hsupp hf M hM
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n+1) → ℝ := fun x => f (e.symm x)
  let gc : PParabolic.Space (n+1) → PParabolic.HilbertVec n := fun x => g (e.symm x)
  let Kc := e '' K
  let Ωc := e '' Ω
  have hfc : MemLp fc p.dual.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hfd
  have hgc : MemLp gc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hg
  have hKc : IsCompact Kc := hK.image e.continuous
  have hΩc : IsOpen Ωc := e.toHomeomorph.isOpenMap Ω hΩ
  have hKcΩ : Kc ⊆ Ωc := Set.image_mono hKΩ
  have hfs : Function.support fc ⊆ Kc := by
    intro x hx
    exact ⟨e.symm x, hsupp hx, e.apply_symm_apply x⟩
  let φ : ℕ → PParabolic.Space (n+1) → ℝ := fun j => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) fc
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f
  have hφ (j : ℕ) : ContDiff ℝ ∞ (φ j) := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p.dual hfc _
  have hcφ (j : ℕ) : HasCompactSupport (φ j) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)).convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (HasCompactSupport.of_support_subset_isCompact hKc hfs)
  have hψ (j : ℕ) : ContDiff ℝ ∞ (ψ j) := (hφ j).comp e.contDiff
  have hcψ (j : ℕ) : HasCompactSupport (ψ j) := (hcφ j).comp_homeomorph e.toHomeomorph
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩc hKcΩ
  have hsmall : ∀ᶠ j in atTop, (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).val < δ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.eventually (gt_mem_nhds hδ)
  have hsupport : ∀ᶠ j in atTop, tsupport (ψ j) ⊆ Ω := by
    filter_upwards [hsmall] with j hj
    have hφs : Function.support (φ j) ⊆ Metric.cthickening δ Kc := by
      intro x hx
      obtain ⟨y, hy, z, hz, hsum⟩ := support_convolution_subset
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
      have hzK := hfs hz
      have hylen := PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) hy
      rw [Metric.mem_cthickening_iff]
      calc
        Metric.infEDist x Kc ≤ edist x z := Metric.infEDist_le_edist_of_mem hzK
        _ = ENNReal.ofReal ‖y‖ := by rw [← hsum]; simp only [edist_dist, dist_eq_norm, add_sub_cancel_right]
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hylen.trans hj.le)
    have hφts : tsupport (φ j) ⊆ Ωc :=
      (closure_minimal hφs Metric.isClosed_cthickening).trans hδΩ
    have hpre : tsupport (ψ j) = e ⁻¹' tsupport (φ j) :=
      tsupport_comp_eq_preimage (φ j) e.toHomeomorph
    intro y hy
    rw [hpre] at hy
    obtain ⟨z, hz, hez⟩ := hφts hy
    exact (e.injective hez) ▸ hz
  have hval := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p.dual hfc
  have hgrad := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hgc
  refine ⟨ψ, fun j => ⟨hψ j, hcψ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_nonneg _ hf0⟩, hsupport, ?_, ?_⟩
  · have heq (j : ℕ) : eLpNorm (fun y => ψ j y-f y) p.dual.q volume =
        eLpNorm (fun x => φ j x-fc x) p.dual.q volume := by
      have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.dual.q)
        (f := fun x => φ j x-fc x)
        ((hφ j).continuous.aestronglyMeasurable.sub hfc.aestronglyMeasurable)
      simpa only [φ, ψ, fc, e, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he
    exact hval.congr (fun j => (heq j).symm)
  · have heq (j : ℕ) : eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-g y) p.q volume =
        eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc x-gc x) p.q volume := by
      have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
        (f := fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc x-gc x)
        ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgc _).aestronglyMeasurable.sub hgc.aestronglyMeasurable)
      have hformula (y : PParabolic.Space n × ℝ) :
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y = PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc (e y) :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf2 hg hweak _ y
      change eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) gc (e y)-gc (e y)) p.q volume = _ at he
      simp_rw [← hformula] at he
      simpa only [gc, e, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he
    exact hgrad.congr (fun j => (heq j).symm)

end Wiener.LocalEnergy.Weak.Density

namespace Wiener.LocalEnergy.Weak.Testing
/-- Extend a genuine smooth residual to bounded compact spatial Sobolev tests.
The source coefficient is only Lp; no source L2 or embedding is required. -/
private theorem bounded_test_residual_nonpos {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ)
    (A : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (hA : MemLp A p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b), (∀ y, 0 ≤ φ.val y) →
      (∫ y, A y*φ.val y + ∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
        ∂(volume.restrict D).prod volume) ≤ 0)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ PParabolic.spaceTimeCylinder D a b)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    Integrable (fun y => A y*f y) ((volume.restrict D).prod volume) ∧
    (∀ i, Integrable (fun y => F i y*g y i) ((volume.restrict D).prod volume)) ∧
    (∫ y, A y*f y + ∑ i, F i y*g y i ∂(volume.restrict D).prod volume) ≤ 0 := by
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
  have hμ : μ ≤ (volume : Measure (PParabolic.Space n × ℝ)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hfv := Density.memLp_of_bounded_compact_test p.dual hK hsupp hf M hM
  have hfr : MemLp f p.dual.q μ := hfv.mono_measure hμ
  have hgr : MemLp g p.q μ := hg.mono_measure hμ
  have hAi : Integrable (fun y => A y*f y) μ := hA.integrable_mul hfr
  have hFi (i : Fin n) : Integrable (fun y => F i y*g y i) μ :=
    (hF i).integrable_mul (hgr.eval_piLp i)
  obtain ⟨ψ, hψ, hsψ, hval, hgrad⟩ := Density.bounded_nonnegative_spatial_density p
    (PParabolic.spaceTimeCylinder D a b) K (hD.prod isOpen_Ioo) hK hKQ f g hsupp hf M hM hf0 hg hweak
  have hψm (j : ℕ) : MemLp (ψ j) p.dual.q μ :=
    ((hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2.1).mono_measure hμ
  have hdψm (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j)) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hψ j).1 (hψ j).2.1 p.q volume).mono_measure hμ
  have hvalt : Tendsto (fun j => eLpNorm (fun y => ψ j y-f y) p.dual.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hgradt (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i-g y i) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => zero_le)
    intro j
    exact (eLpNorm_mono_ae (((hdψm j).eval_piLp i).aestronglyMeasurable.sub
      (hgr.eval_piLp i).aestronglyMeasurable) (Eventually.of_forall fun y =>
      PiLp.norm_apply_le (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-g y) i)).trans
        (eLpNorm_mono_measure _ hμ)
  have hAt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hA hfr hψm hvalt
  have hFt (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    (hF i) (hgr.eval_piLp i) (fun j => (hdψm j).eval_piLp i) (hgradt i)
  have hsum := hAt.add (tendsto_finsetSum Finset.univ (fun i _ => hFt i))
  have heq (j : ℕ) :
      (∫ y, A y*ψ j y + ∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ) =
      (∫ y, A y*ψ j y ∂μ) + ∑ i, ∫ y, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ := by
    have hAj : Integrable (fun y => A y*ψ j y) μ := hA.integrable_mul (hψm j)
    have hFj (i : Fin n) : Integrable (fun y => F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i) μ :=
      (hF i).integrable_mul ((hdψm j).eval_piLp i)
    rw [integral_add hAj (integrable_finsetSum Finset.univ (fun i _ => hFj i)),
      integral_finsetSum Finset.univ (fun i _ => hFj i)]
  refine ⟨hAi, hFi, ?_⟩
  rw [integral_add hAi (integrable_finsetSum Finset.univ (fun i _ => hFi i)),
    integral_finsetSum Finset.univ (fun i _ => hFi i)]
  apply le_of_tendsto hsum
  filter_upwards [hsψ] with j hj
  rw [← heq]
  exact hres ⟨ψ j, (hψ j).1, (hψ j).2.1, hj⟩ (hψ j).2.2
end Wiener.LocalEnergy.Weak.Testing

namespace Wiener.LocalEnergy.Weak.Testing
/-- The original unbounded local source supplies its forward coefficients and sign.
Only the compact test is bounded; the original source has no L2 hypothesis. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.source_forward_bounded_test_nonpos {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b h : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hh : 0 < h)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ PParabolic.spaceTimeCylinder D a (b-h))
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y) μ ∧
    (∀ i, Integrable (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y + ∑ i,
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i ∂μ) ≤ 0 := by
  have hA := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u hE.value_memLp) h
  have hF (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
    (volume.restrict D) p.dual
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp (fun y => PParabolic.Equation.pFlux p (G y) i)
      ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)) hh
  exact Wiener.LocalEnergy.Weak.Testing.bounded_test_residual_nonpos p D hD a (b-h) _ _ hA hF
    (fun φ hφ => (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardDifferenceQuotient_inequality
      H hb hE hh φ hφ).2.2) K hK hKQ f g hsupp hf M hM hf0 hg hweak
end Wiener.LocalEnergy.Weak.Testing

namespace Wiener.LocalEnergy.Weak
/-- Negation of literal raw energy preserves the original gradient relation. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => -u y) (fun y => -G y) := by
  refine ⟨h.value_memLp.neg, h.gradient_memLp.neg, ?_⟩
  filter_upwards [h.weakGradient] with t ht
  simpa only [smul_eq_mul, neg_one_mul, PiLp.neg_apply] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) ht

/-- Restriction and sign change turn a Raw supersolution with its designated
gradient into a local weak subsolution, without additional boundedness or
time-path assumptions. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.neg_local_subsolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b (fun y => -u y) (fun y => -G y) := by
  have hE := hu.1.2.2 D hD hc a b hab hQ
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE)))), ?_⟩
  intro φ hφ
  have hcyl : PParabolic.spaceTimeCylinder D a b ⊆ U := fun y hy => hQ ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩
  let φU : PParabolic.Analysis.smoothTestSubmodule U := ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hcyl⟩
  have hpos := hu.2 φU hφ
  have heqU : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val y ∂volume.restrict U) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hs => hy (φU.property.2.2 hs))
  have heqD := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2
  rw [← Measure.volume_eq_prod] at heqD
  rw [heqU, ← heqD] at hpos
  have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) φ.val =
      fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    funext y
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
    ring
  rw [hneg, integral_neg]
  exact neg_nonpos.mpr hpos
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The original designated-gradient Raw supersolution is tested against every actual
bounded compact spatial Sobolev test after forward averaging, for every p>1. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.forward_bounded_test {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (h : ℝ) (hh : 0 < h)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ PParabolic.spaceTimeCylinder D a (b-h))
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y) μ ∧
    (∀ i, Integrable (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
    0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y + ∑ i,
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i ∂μ) := by
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hneg := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.source_forward_bounded_test_nonpos
    (hu.neg_local_subsolution D hD hc a b hab hQ) hD (hc.isBounded.subset subset_closure)
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE)) hh K hK hKQ f g hsupp hf M hM hf0 hg hweak
  let A : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let B : Fin n → PParabolic.Space n × ℝ → ℝ := fun i y => PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  have hAn : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun y => -u y)) = -A := by
    funext y
    change h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => -u z) (y.1,y.2+h)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => -u z) y) =
      -(h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u (y.1,y.2+h)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u y))
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, Set.indicator_neg]
    ring
  have hBn (i : Fin n) : (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (-G z) i) (y.1,t)) y.2) = -B i := by
    have he : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (-G z) i) =
        -PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) := by
      funext z
      simp only [PParabolic.Equation.Internal.Evolution.pFlux_neg, PiLp.neg_apply,
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, Set.indicator_neg, Pi.neg_apply]
    funext y
    rw [he]
    change PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => -PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2 =
      -PParabolic.Analysis.Internal.movingTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    unfold PParabolic.Analysis.Internal.movingTimeAverage
    rw [integral_neg, smul_neg]
  dsimp only at hneg
  rw [hAn] at hneg
  have hBnpoint (i : Fin n) (y : PParabolic.Space n × ℝ) : PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (-G z) i) (y.1,t)) y.2 = -(B i y) := congrFun (hBn i) y
  simp_rw [hBnpoint] at hneg
  change Integrable (fun y => A y*f y) _ ∧
    (∀ i, Integrable (fun y => B i y*g y i) _) ∧
    0 ≤ ∫ y, A y*f y + ∑ i, B i y*g y i ∂(volume.restrict D).prod volume
  refine ⟨?_, ?_, ?_⟩
  · apply hneg.1.neg.congr
    filter_upwards with y
    change -((-A) y*f y) = A y*f y
    simp only [Pi.neg_apply, neg_mul, neg_neg]
  · intro i
    apply (hneg.2.1 i).neg.congr
    filter_upwards with y
    change -(-(B i y)*g y i) = B i y*g y i
    simp only [neg_mul, neg_neg]
  · have he : (fun y => (-A) y*f y + ∑ i, (-B i) y*g y i) =
        (fun y => -(A y*f y + ∑ i, B i y*g y i)) := by
      funext y
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_add]
    have hn := hneg.2.2
    change (∫ y, (-A) y*f y + ∑ i, (-B i) y*g y i
      ∂(volume.restrict D).prod volume) ≤ 0 at hn
    rw [he, integral_neg] at hn
    exact neg_nonpos.mp hn
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Bounded lower tests of a literal averaged energy profile, without an H-space. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (k M : ℝ) (hM : 0 < M) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y))
      (fun y => if k-M < u y ∧ u y < k then -G y else 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hscalar : Continuous (fun r : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.comp (continuous_const.sub continuous_id)
  have hmask : NullMeasurableSet {y | k-M < u y ∧ u y < k} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (nullMeasurableSet_lt aemeasurable_const h.value_memLp.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt h.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hgm : AEStronglyMeasurable
      (fun y => if k-M < u y ∧ u y < k then -G y else 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply (h.gradient_memLp.aestronglyMeasurable.neg.indicator₀ hmask).congr
    filter_upwards with y
    by_cases hy : k-M < u y ∧ u y < k
    · rw [Set.indicator_of_mem (s := {z | k-M < u z ∧ u z < k}) (a := y) hy (-G), if_pos hy]; rfl
    · rw [Set.indicator_of_notMem (s := {z | k-M < u z ∧ u z < k}) (a := y) hy (-G), if_neg hy]
  have hv : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply MemLp.of_bound (hscalar.comp_aestronglyMeasurable h.value_memLp.aestronglyMeasurable) M
    filter_upwards with y
    rw [Real.norm_eq_abs, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, abs_of_nonneg (le_min hM.le (le_max_right _ _))]
    exact min_le_left _ _
  have hg : MemLp (fun y => if k-M < u y ∧ u y < k then -G y else 0) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply h.gradient_memLp.norm.mono' hgm
    filter_upwards with y
    split_ifs
    · exact (norm_neg _).le
    · simpa only [norm_zero] using norm_nonneg (G y)
  refine ⟨hv, hg, ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p h.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p h.gradient_memLp, h.weakGradient] with t hvt hgt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => G (x,t) i
      memLp := hvt
      gradMemLp := fun i => hgt.eval_piLp i
      hasWeakGradient := hwt }
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.Equation.Internal.LocalEnergy.Weak.capped_lower_weakGradient p D hD hb w k M hM)) EventuallyEq.rfl)
  intro i
  filter_upwards with x
  split_ifs <;> rfl

/-- Assuming `hu` is a raw weak supersolution and the stated cylinder and cutoff
hypotheses, the averaged capped test has the integrability and nonnegative
forward-residual conclusions below. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_test {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (h : ℝ) (hh : 0 < h) (k M : ℝ) (hM : 0 < M)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h)) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun y => PParabolic.Equation.pFlux p (G y) i)
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
    let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)
    let H := fun y => if k-M < vh y ∧ vh y < k then -Gh y else 0
    let f := fun y => η y*W y
    let g := fun y => (η y) • H y + (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y) μ ∧
    (∀ i, Integrable (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
    0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y + ∑ i,
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i ∂μ) := by
  let hb := hc.isBounded.subset subset_closure
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)
  let H := fun y => if k-M < vh y ∧ vh y < k then -Gh y else 0
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hEc : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b-h) W H :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh a (b-h))) hD hb k M hM)
  have hW (y : PParabolic.Space n × ℝ) : 0 ≤ W y ∧ W y ≤ M :=
    ⟨le_min hM.le (le_max_right _ _), min_le_left _ _⟩
  have hWB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), ‖W y‖ ≤ M := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hW y).1]
    exact (hW y).2
  have hderiv : ∀ s : ℝ, |deriv (id : ℝ → ℝ) s| ≤ (1:ℝ) := by intro s; simp only [deriv_id, abs_one, le_refl]
  obtain ⟨hf, hg⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hEc M hWB
    η hη hcη hsη id contDiff_id hderiv
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hEc M hWB
    η hη hcη hsη id contDiff_id hderiv
  have hf0 (y : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id W y :=
    mul_nonneg (hη01 y).1 (hW y).1
  have hbound (y : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id W y‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    exact (mul_le_of_le_one_left (hW y).1 (hη01 y).2).trans (hW y).2
  have ht := (PParabolic.IsWeakSupersolutionWith.Internal.forward_bounded_test (hu := hu) D hD hc a b hab hQ h hh (tsupport η) hcη hsη
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id W) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η id W H)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support η id W) hf.aestronglyMeasurable M hbound hf0 hg hw)
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,
    id_eq, deriv_id, mul_one] using ht
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The inactive cap tail is controlled by the ORIGINAL value/flux pairing and
vanishes by dominated convergence. No tail spatial flux is silently discarded. -/
private theorem inactive_cap_flux_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (w : α → ℝ) (G : α → PParabolic.HilbertVec n)
    (B : α → ℝ) (hw : MemLp w p.q μ) (hG : MemLp G p.q μ) (hB : MemLp B ∞ μ) :
    let T := fun j : ℕ => {y | (j:ℝ) ≤ w y}.indicator
      (fun y => (j:ℝ)*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖)
    (∀ j, Integrable (T j) μ) ∧ Tendsto (fun j => ∫ y, T j y ∂μ) atTop (𝓝 0) := by
  let T := fun j : ℕ => {y | (j:ℝ) ≤ w y}.indicator
    (fun y => (j:ℝ)*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖)
  let bound := fun y => ‖w y‖*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hflux : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hG
  have hi : Integrable bound μ := by
    have ht := (hw.norm.integrable_mul hflux.norm).smul_of_top_right hB.norm
    apply ht.congr
    filter_upwards with y
    change ‖B y‖*(‖w y‖*‖PParabolic.Equation.pFlux p (G y)‖) = bound y
    dsimp only [bound]
    ring
  have hm (j : ℕ) : AEStronglyMeasurable (T j) μ :=
    ((hflux.aestronglyMeasurable.norm.const_mul (j:ℝ)).mul hB.aestronglyMeasurable.norm).indicator₀
      (nullMeasurableSet_le aemeasurable_const hw.aestronglyMeasurable.aemeasurable)
  have hb (j : ℕ) : ∀ᵐ y ∂μ, ‖T j y‖ ≤ bound y := by
    filter_upwards with y
    by_cases hy : (j:ℝ) ≤ w y
    · rw [show T j y = (j:ℝ)*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖ from
        Set.indicator_of_mem (s := {z | (j:ℝ) ≤ w z}) (a := y) hy _]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hy.trans (le_abs_self (w y))) (norm_nonneg _)) (norm_nonneg _)
    · rw [show T j y = 0 from Set.indicator_of_notMem (s := {z | (j:ℝ) ≤ w z}) (a := y) hy _, norm_zero]
      dsimp only [bound]
      positivity
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun j => T j y) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with y
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ j : ℕ in atTop, w y < (j:ℝ) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually
        (eventually_gt_atTop (w y))
    filter_upwards [he] with j hj
    exact (Set.indicator_of_notMem (s := {z | (j:ℝ) ≤ w z}) (a := y) (not_le.mpr hj) _).symm
  refine ⟨fun j => hi.mono' (hm j) (hb j), ?_⟩
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence bound hm hi hb hlim
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Assuming `hf`, the joint time averages converge strongly in `L^q` on the
product space. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (p : PParabolic.Exponent) {f : α × ℝ → ℝ} (hf : MemLp f p.q (μ.prod volume))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (y.1,t)) y.2 - f y)
        p.q (μ.prod volume)) atTop (𝓝 0) := by
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hpt : p.q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have heq (g : ℝ → ℝ) (hg : AEStronglyMeasurable g volume) : (∫⁻ t, ‖g t‖ₑ ^ p.val) = (eLpNorm g p.q volume)^p.val := by
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hg, p.q_toReal,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
  have hpower : Integrable (fun y => ‖f y‖^p.val) (μ.prod volume) := by
    have hp := hf.norm_rpow hp0 hpt
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hp)
  have hsec : ∀ᵐ x ∂μ, MemLp (fun t => f (x,t)) p.q volume := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, hpower.prod_right_ae] with x hm hi
    have hpow : MemLp (fun t => ‖f (x,t)‖^p.q.toReal) (p.q/p.q) volume := by
      simpa only [p.q_toReal, ENNReal.div_self hp0 hpt] using memLp_one_iff_integrable.mpr hi
    exact (memLp_norm_rpow_iff hm hp0 hpt).mp hpow
  let A := fun j (y : α × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (y.1,t)) y.2
  have hA (j : ℕ) : MemLp (A j) p.q (μ.prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μ p hf (hs j)
  let P := fun j x => ∫⁻ t, ‖A j (x,t) - f (x,t)‖ₑ ^ p.val
  let B := fun x => (2:ℝ≥0∞)^p.val * ∫⁻ t, ‖f (x,t)‖ₑ ^ p.val
  have hPm (j : ℕ) : AEMeasurable (P j) μ :=
    (((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const p.val).lintegral_prod_right'
  have hBfin : ∫⁻ x, B x ∂μ ≠ (∞ : ℝ≥0∞) := by
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num)),
      ← lintegral_prod _ (hf.aestronglyMeasurable.enorm.pow_const p.val)]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num))
      (by simpa only [p.q_toReal] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.eLpNorm_lt_top).ne)
  have hbound (j : ℕ) : P j ≤ᵐ[μ] B := by
    filter_upwards [hsec] with x hx
    have hm (j : ℕ) := (PParabolic.Analysis.Internal.memLp_movingTimeAverage p hx (hs j)).aestronglyMeasurable.sub
      hx.aestronglyMeasurable
    rw [show P j x = (eLpNorm (fun t => A j (x,t)-f (x,t)) p.q volume)^p.val from heq _ (hm j)]
    have hb := eLpNorm_sub_le (μ := (volume : Measure ℝ))
      (f := PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (x,t)))
      (g := fun t => f (x,t)) (show 1 ≤ p.q from Fact.out)
    have hc := PParabolic.Analysis.Internal.eLpNorm_movingTimeAverage_le p hx (hs j)
    calc
      _ ≤ (eLpNorm (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (x,t))) p.q volume +
          eLpNorm (fun t => f (x,t)) p.q volume)^p.val := ENNReal.rpow_le_rpow hb p.pos.le
      _ ≤ (2 * eLpNorm (fun t => f (x,t)) p.q volume)^p.val := by
        apply ENNReal.rpow_le_rpow _ p.pos.le
        simpa only [two_mul] using add_le_add hc le_rfl
      _ = B x := by rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ← heq _ hx.aestronglyMeasurable]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => P j x) atTop (𝓝 0) := by
    filter_upwards [hsec] with x hx
    have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p hx hs hst
    have hr := (ENNReal.continuous_rpow_const (y := p.val)).tendsto 0 |>.comp ht
    have hm (j : ℕ) := (PParabolic.Analysis.Internal.memLp_movingTimeAverage p hx (hs j)).aestronglyMeasurable.sub
      hx.aestronglyMeasurable
    have he (j : ℕ) : P j x = (eLpNorm (fun t => A j (x,t)-f (x,t)) p.q volume)^p.val :=
      heq _ (hm j)
    simpa only [he, Function.comp_def, ENNReal.zero_rpow_of_pos p.pos] using hr
  have hlin : Tendsto (fun j => ∫⁻ x, P j x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' B hPm hbound hBfin hlim
  have hroot := (ENNReal.continuous_rpow_const (y := 1/p.val)).tendsto 0 |>.comp hlin
  have hprod (j : ℕ) : eLpNorm (fun y => A j y-f y) p.q (μ.prod volume) =
      (∫⁻ x, P j x ∂μ)^(1/p.val) := by
    change eLpNorm (A j - f) p.q (μ.prod volume) = _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      ((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable), p.q_toReal]
    exact congrArg (fun z : ℝ≥0∞ => z^(1/p.val))
      (lintegral_prod _ (((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm.pow_const p.val))
  simpa only [Function.comp_def, ← hprod, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] using hroot
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Continuity of the two-sided clipping gradient on a general measure carrier.
The only corner requirement is vanishing of the limiting physical gradient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_band_gradient
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] {μ : Measure α}
    (p : PParabolic.Exponent) {u : α → ℝ} {G : α → X}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G p.q μ) (l k : ℝ)
    (hz : ∀ᵐ y ∂μ, (u y = l ∨ u y = k) → G y = 0)
    {us : ℕ → α → ℝ} {Gs : ℕ → α → X}
    (hus : ∀ j, AEStronglyMeasurable (us j) μ)
    (hGs : ∀ j, AEStronglyMeasurable (Gs j) μ)
    (hval : Tendsto (fun j => eLpNorm (fun y => us j y-u y) p.q μ) atTop (𝓝 0))
    (hgrad : Tendsto (fun j => eLpNorm (fun y => Gs j y-G y) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y =>
      (if l < us j y ∧ us j y < k then Gs j y else 0) -
      (if l < u y ∧ u y < k then G y else 0)) p.q μ) atTop (𝓝 0) := by
  have hset (v : α → ℝ) (hv : AEStronglyMeasurable v μ) :
      NullMeasurableSet {y | l < v y ∧ v y < k} μ :=
    (nullMeasurableSet_lt aemeasurable_const hv.aemeasurable).inter
      (nullMeasurableSet_lt hv.aemeasurable aemeasurable_const)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero
    (hval.comp hns)).exists_seq_tendsto_ae
  let J := fun j => ns (ms j)
  have hJ : Tendsto J atTop atTop := hns.comp hms.tendsto_atTop
  let B := fun j => {y | l < us (J j) y ∧ us (J j) y < k}.indicator G
  let T := {y | l < u y ∧ u y < k}.indicator G
  have hBm (j : ℕ) : MemLp (B j) p.q μ := hG.indicator (hset _ (hus _))
  have hTm : MemLp T p.q μ := hG.indicator (hset _ hu)
  have hpoint : ∀ᵐ y ∂μ, Tendsto (fun j => B j y) atTop (𝓝 (T y)) := by
    filter_upwards [hae, hz] with y hy hzy
    by_cases he : u y = l ∨ u y = k
    · simp only [B, T, Set.indicator_apply, hzy he, ite_self]
      exact tendsto_const_nhds
    · have hneL : u y ≠ l := fun h => he (Or.inl h)
      have hneK : u y ≠ k := fun h => he (Or.inr h)
      rcases lt_or_gt_of_ne hneL with hlow | hhigh
      · have hev := hy.eventually (gt_mem_nhds hlow)
        have ht : ¬(l < u y ∧ u y < k) := fun h => (not_lt_of_ge hlow.le) h.1
        simp only [T, Set.indicator_apply, Set.mem_ofPred_eq, ht, ite_false]
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with j hj
        have hn : ¬(l < us (J j) y ∧ us (J j) y < k) :=
          fun h => (not_lt_of_ge hj.le) h.1
        simp only [B, Set.indicator_apply, Set.mem_ofPred_eq, hn, ite_false]
      · rcases lt_or_gt_of_ne hneK with hbelow | habove
        · have hev := (hy.eventually (lt_mem_nhds hhigh)).and
            (hy.eventually (gt_mem_nhds hbelow))
          simp only [T, Set.indicator_apply, Set.mem_ofPred_eq,
            hhigh, hbelow, and_self, ite_true]
          apply tendsto_const_nhds.congr'
          filter_upwards [hev] with j hj
          simp only [B, J, Set.indicator_apply, Set.mem_ofPred_eq, hj, and_self, ite_true]
        · have hev := hy.eventually (lt_mem_nhds habove)
          have ht : ¬(l < u y ∧ u y < k) := fun h => (not_lt_of_ge habove.le) h.2
          simp only [T, Set.indicator_apply, Set.mem_ofPred_eq, ht, ite_false]
          apply tendsto_const_nhds.congr'
          filter_upwards [hev] with j hj
          have hn : ¬(l < us (J j) y ∧ us (J j) y < k) :=
            fun h => (not_lt_of_ge hj.le) h.2
          simp only [B, Set.indicator_apply, Set.mem_ofPred_eq, hn, ite_false]
  have hBl := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    p.q_ne_zero ENNReal.ofReal_ne_top (fun j => (hBm j).aestronglyMeasurable) hTm hG
    (fun j => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _) hpoint
  let A := fun j => {y | l < us (J j) y ∧ us (J j) y < k}.indicator
    (fun y => Gs (J j) y-G y)
  have hAl : Tendsto (fun j => eLpNorm (A j) p.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgrad.comp hJ)
      (fun _ => zero_le) (fun j => eLpNorm_indicator_le (fun y => Gs (J j) y-G y) (hset _ (hus (J j))))
  have hAm (j : ℕ) : AEStronglyMeasurable (A j) μ :=
    ((hGs _).sub hG.aestronglyMeasurable).indicator₀ (hset _ (hus _))
  refine ⟨ms, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => eLpNorm (A j) p.q μ +
      eLpNorm (fun y => B j y-T y) p.q μ) atTop (𝓝 0) by
      simpa only [zero_add] using hAl.add hBl) (fun _ => zero_le)
  intro j
  have heq : (fun y =>
      (if l < us (J j) y ∧ us (J j) y < k then Gs (J j) y else 0) -
      (if l < u y ∧ u y < k then G y else 0)) = fun y => A j y+(B j y-T y) := by
    funext y
    simp only [A, B, T, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> abel
  change eLpNorm (fun y =>
    (if l < us (J j) y ∧ us (J j) y < k then Gs (J j) y else 0) -
    (if l < u y ∧ u y < k then G y else 0)) p.q μ ≤ _
  rw [heq]
  exact eLpNorm_add_le (show 1 ≤ p.q from Fact.out)
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Original spatial weak gradients vanish on every scalar level on the
joint cylinder. Both Fubini measurability and section locality are derived. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D) (c : ℝ) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, u y = c → G y = 0 := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let Z := {y | u y = c}.indicator G
  have hZm : AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    hE.gradient_memLp.aestronglyMeasurable.indicator₀
      (nullMeasurableSet_eq_fun hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hzero : ∫⁻ y, ‖Z y‖ₑ ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = 0 := by
    change (∫⁻ y, ‖Z y‖ₑ ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = 0
    rw [lintegral_prod_symm _ hZm.enorm]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hut hGt hwt
    let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := fun x => u (x,t)
        grad := fun x i => G (x,t) i
        memLp := hut
        gradMemLp := fun i => hGt.eval_piLp i
        hasWeakGradient := hwt }
    have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {c} (measure_singleton c)
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hz] with x hx
    by_cases he : u (x,t) = c
    · have hg : G (x,t) = 0 := by
        apply PiLp.ext
        intro i
        exact congrFun (hx (by exact he)) i
      simp only [Z, Set.indicator_apply, Set.mem_ofPred_eq, he, ite_true, hg, enorm_zero, Pi.zero_apply]
    · simp only [Z, Set.indicator_apply, Set.mem_ofPred_eq, he, ite_false, enorm_zero, Pi.zero_apply]
  have hz := (lintegral_eq_zero_iff' hZm.enorm).mp hzero
  filter_upwards [hz] with y hy he
  have hZ : Z y = 0 := enorm_eq_zero.mp hy
  simpa only [Z, Set.indicator_apply, Set.mem_ofPred_eq, he, ite_true] using hZ
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Literal averages of a time extension converge to the original coefficient
on its source cylinder, with no space-time representative choice. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_source_average_sub {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f (y.1,t)) y.2-f y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub (volume.restrict D) p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f hf) hs hst
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hext : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] f := by
    have ht : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, y.2 ∈ Ioo a b := by
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo)
    filter_upwards [ht] with y hy
    exact Set.indicator_of_mem (s := univ ×ˢ Ioo a b) ⟨mem_univ _, hy⟩ f
  have heq (j : ℕ) : eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => v (y.1,t)) y.2-f y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => v (y.1,t)) y.2-v y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply eLpNorm_congr_ae
    filter_upwards [hext] with y hy
    rw [hy]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro j
  change eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => v (y.1,t)) y.2-f y)
    p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ _
  rw [heq j]
  exact eLpNorm_mono_measure _ hμ

/-- Actual value, physical gradient and original nonlinear flux averages all
converge in their correct joint norms on the original energy cylinder. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y-u y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y-G y)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) ∧
    ∀ i : Fin n, Tendsto (fun j => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2-
        PParabolic.Equation.pFlux p (G y) i) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ (volume.restrict D).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hgm (j : ℕ) : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) (hs j)).mono_measure hμ
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_source_average_sub p hE.value_memLp hs hst, ?_, ?_⟩
  · apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun j => ((hgm j).sub hE.gradient_memLp).aestronglyMeasurable)
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_source_average_sub p (hE.gradient_memLp.eval_piLp i) hs hst
  · intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_source_average_sub p.dual
      ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i) hs hst
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The actual averaged lower cap and its physical spatial gradient converge
strongly for every p>1. Both corner-level zero facts come from original energy. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_actual_averages_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (k M : ℝ) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y) -
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      (if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
          then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0) -
      (if k-M < u y ∧ u y < k then -G y else 0))
        p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
  have ht := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hE) hs hst)
  have hzL := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) hD hb (k-M))
  have hzK := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) hD hb k)
  have hAvg (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE (hs j) a b
  have hcont : Continuous (fun r : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.comp
      (continuous_const.sub continuous_id)
  refine ⟨?_, ?_⟩
  · apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul ht.1 (C := 1)
      (hf := fun j =>
        (hcont.comp_aestronglyMeasurable ((hAvg j).value_memLp.aestronglyMeasurable)).sub
          (hcont.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable))
    intro j
    filter_upwards with y
    have hl := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).dist_le_mul
      (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y) (k-u y)
    simpa only [Pi.sub_apply, NNReal.coe_one, one_mul, Real.dist_eq, Real.norm_eq_abs,
      sub_sub_sub_cancel_left, abs_sub_comm] using hl
  · refine PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_band_gradient p hE.value_memLp.aestronglyMeasurable hE.gradient_memLp.neg
      (k-M) k ?_ (fun j => (hAvg j).value_memLp.aestronglyMeasurable)
      (fun j => (hAvg j).gradient_memLp.aestronglyMeasurable.neg) ht.1 ?_
    · filter_upwards [hzL, hzK] with y hyL hyK hy
      rcases hy with hy | hy
      · simp only [Pi.neg_apply, hyL hy, neg_zero]
      · simp only [Pi.neg_apply, hyK hy, neg_zero]
    · simpa only [Pi.neg_apply, neg_sub_neg, ← Pi.sub_apply, eLpNorm_sub_comm] using ht.2.1
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Both varying coefficients in their genuine Holder classes give convergence
of the actual scalar pairing. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : PParabolic.Exponent)
    {F v : α → ℝ} {Fs vs : ℕ → α → ℝ}
    (hF : MemLp F p.dual.q μ) (hv : MemLp v p.q μ)
    (hFs : ∀ j, MemLp (Fs j) p.dual.q μ) (hvs : ∀ j, MemLp (vs j) p.q μ)
    (hFt : Tendsto (fun j => eLpNorm (fun y => Fs j y-F y) p.dual.q μ) atTop (𝓝 0))
    (hvt : Tendsto (fun j => eLpNorm (fun y => vs j y-v y) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, Fs j y*vs j y ∂μ) atTop (𝓝 (∫ y, F y*v y ∂μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  have hFl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Fs hFs F hF).2 hFt
  have hvl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vs hvs v hv).2 hvt
  have heq (A B : α → ℝ) (hA : MemLp A p.dual.q μ) (hB : MemLp B p.q μ) :
      P (hA.toLp A) (hB.toLp B) = ∫ y, A y*B y ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with y hyA hyB
    change hA.toLp A y*hB.toLp B y = _
    rw [hyA,hyB]
  have ht := (P.continuous₂.tendsto (hF.toLp F,hv.toLp v)).comp (hFl.prodMk_nhds hvl)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, heq] using ht

/-- Strong convergence of the actual spatial gradient of the cutoff/capped
forward test, with all memberships produced from the original energy. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_test_gradient_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (k M : ℝ) (hM : 0 < M) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)
    let H := fun y => if k-M < u y ∧ u y < k then -G y else 0
    let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
    let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
        then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
    let g := fun y => η y • H y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    let gs := fun j y => η y • Hs j y + Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∀ j, MemLp (gs j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    Tendsto (fun j => eLpNorm (fun y => gs j y-g y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)
  let H := fun y => if k-M < u y ∧ u y < k then -G y else 0
  let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
  let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
      then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
  have hc := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hE) hD hb k M hM)
  have hcs (j : ℕ) := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE (hs j) a b)) hD hb k M hM)
  have hηm : MemLp η ∞ μ := hη.continuous.memLp_of_hasCompactSupport hcη
  have hdm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) ∞ μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hη hcη ∞ μ
  have ht := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_actual_averages_tendsto (hE := hE) hD hb k M hs hst)
  obtain ⟨C,hC⟩ := hcη.exists_bound_of_continuous hη.continuous
  obtain ⟨B,hB⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcη).exists_bound_of_continuous
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hη)
  have h₁ : Tendsto (fun j => eLpNorm (fun y => η y • (Hs j y-H y)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul ht.2 (C := C)
      (hf := fun j => hηm.aestronglyMeasurable.smul
        ((hcs j).gradient_memLp.aestronglyMeasurable.sub hc.gradient_memLp.aestronglyMeasurable))
    intro j
    filter_upwards with y
    change ‖η y • (Hs j y-H y)‖ ≤ C*‖Hs j y-H y‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  have h₂ : Tendsto (fun j => eLpNorm (fun y => (Ws j y-W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
      p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul ht.1 (C := B)
      (hf := fun j => ((hcs j).value_memLp.aestronglyMeasurable.sub
        hc.value_memLp.aestronglyMeasurable).smul hdm.aestronglyMeasurable)
    intro j
    filter_upwards with y
    change ‖(Ws j y-W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y‖ ≤ B*‖Ws j y-W y‖
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
  have hgm : MemLp (fun y => η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ :=
    (hηm.smul hc.gradient_memLp).add (hc.value_memLp.smul hdm)
  have hgsm (j : ℕ) : MemLp (fun y => η y • Hs j y+Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ :=
    (hηm.smul (hcs j).gradient_memLp).add ((hcs j).value_memLp.smul hdm)
  refine ⟨hgm,hgsm,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => eLpNorm (fun y => η y • (Hs j y-H y)) p.q μ+
      eLpNorm (fun y => (Ws j y-W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ) atTop (𝓝 0) by
      simpa only [zero_add] using h₁.add h₂) (fun _ => zero_le)
  intro j
  have heq : (fun y => (η y • Hs j y+Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)-
      (η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =
      (fun y => η y • (Hs j y-H y)+(Ws j y-W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) := by
    funext y
    simp only [smul_sub, sub_smul]
    abel
  change eLpNorm (fun y => (η y • Hs j y+Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)-
    (η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) p.q μ ≤ _
  rw [heq]
  have hAm : MemLp (fun y => η y • (Hs j y-H y)) p.q μ :=
    hηm.smul ((hcs j).gradient_memLp.sub hc.gradient_memLp)
  have hBm : MemLp (fun y => (Ws j y-W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ :=
    ((hcs j).value_memLp.sub hc.value_memLp).smul hdm
  exact eLpNorm_add_le (show 1 ≤ p.q from Fact.out)
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Identification of the capped spatial pairing, retaining the entire cutoff
flux including the inactive-cap tail. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.capped_spatial_pairing_eq {n : ℕ} (p : PParabolic.Exponent) (k M r η : ℝ)
    (G B : PParabolic.HilbertVec n) :
    (∑ i, PParabolic.Equation.pFlux p G i * (η • (if k-M < r ∧ r < k then -G else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) • B) i) =
      -η*(if k-M < r ∧ r < k then ‖G‖^p.val else 0) +
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) * inner ℝ (PParabolic.Equation.pFlux p G) B := by
  have hi (A C : PParabolic.HilbertVec n) : (∑ i, A i*C i) = inner ℝ A C := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hi, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases hr : k-M < r ∧ r < k
  · have hself : inner ℝ (PParabolic.Equation.pFlux p G) G = ‖G‖^p.val :=
      (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p G)
    simp only [if_pos hr, inner_neg_right, hself]
    ring
  · simp only [if_neg hr, inner_zero_right, mul_zero, zero_add]

/-- The actual fixed-cap h-limit of the spatial term in forward_capped_test,
for the ORIGINAL Raw source and its averaged ORIGINAL nonlinear flux. No
convergence, clipping-level locality or pairing integrability is assumed. -/
private theorem Raw.IsWeakSupersolutionOn.forward_capped_spatial_limit {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
    let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
        then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
    let gs := fun j y => η y • Hs j y + Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    let P := fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    (∀ j i, Integrable (fun y => Fs j i y*gs j y i) μ) ∧
    Integrable P μ ∧
    Tendsto (fun j => ∫ y, ∑ i, Fs j i y*gs j y i ∂μ) atTop (𝓝 (∫ y, P y ∂μ)) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)
  let H := fun y => if k-M < u y ∧ u y < k then -G y else 0
  let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
  let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
      then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
  let g := fun y => η y • H y + W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  let gs := fun j y => η y • Hs j y + Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  let hb := hc.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hc a b hab hQ
  obtain ⟨hgm,hgsm,hgt⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_test_gradient_tendsto (hE := hE) hD hb k M hM η hη hcη hs hst)
  have hFt := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hE) hs hst)).2.2
  have hF : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp
  have hFs (j : ℕ) (i : Fin n) : MemLp (Fs j i) p.dual.q μ := by
    have hle : μ ≤ (volume.restrict D).prod volume :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) (hs j)).mono_measure hle
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hsi (j : ℕ) (i : Fin n) : Integrable (fun y => Fs j i y*gs j y i) μ :=
    (hFs j i).integrable_mul ((hgsm j).eval_piLp i)
  have hi (i : Fin n) : Integrable (fun y => PParabolic.Equation.pFlux p (G y) i*g y i) μ :=
    (hF.eval_piLp i).integrable_mul (hgm.eval_piLp i)
  have ht (i : Fin n) : Tendsto (fun j => ∫ y, Fs j i y*gs j y i ∂μ) atTop
      (𝓝 (∫ y, PParabolic.Equation.pFlux p (G y) i*g y i ∂μ)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hgm.eval_piLp i)
      (fun j => hFs j i) (fun j => (hgsm j).eval_piLp i) (hFt i)
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hgt (C := 1)
      (hf := fun j => ((hgsm j).eval_piLp i).aestronglyMeasurable.sub
        (hgm.eval_piLp i).aestronglyMeasurable)
    intro j
    filter_upwards with y
    change ‖(gs j y-g y) i‖ ≤ 1*‖gs j y-g y‖
    simpa only [one_mul] using PiLp.norm_apply_le (gs j y-g y) i
  have hid (y : PParabolic.Space n × ℝ) : (∑ i, PParabolic.Equation.pFlux p (G y) i*g y i) =
      -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.capped_spatial_pairing_eq p k M (u y) (η y) (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  refine ⟨hsi, ?_, ?_⟩
  · exact (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr
      (Eventually.of_forall hid)
  · have htSum := tendsto_finsetSum Finset.univ (fun i _ => ht i)
    have heq (j : ℕ) : (∑ i, ∫ y, Fs j i y*gs j y i ∂μ) =
        ∫ y, ∑ i, Fs j i y*gs j y i ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => hsi j i)).symm
    have heq0 : (∑ i, ∫ y, PParabolic.Equation.pFlux p (G y) i*g y i ∂μ) =
        ∫ y, -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ := by
      rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
      exact integral_congr_ae (Eventually.of_forall hid)
    simpa only [heq,heq0] using htSum
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- A cutoff-supported spatial pairing has identical genuine integrability
and value on the cylinder and on the source test's full time line. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_spatial_pairing_transport {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b : ℝ) (η W : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b) :
    let f := fun y => ∑ i, F i y*(η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i
    (Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ↔
      Integrable f ((volume.restrict D).prod volume)) ∧
    (∫ y, f y ∂(volume.restrict D).prod volume) = ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let f := fun y => ∑ i, F i y*(η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo a b
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = μ.restrict S := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,μ,S,Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume.restrict D) (ν := (volume : Measure ℝ)) univ (Ioo a b))
  have hz (y : PParabolic.Space n × ℝ) (hy : y ∉ S) : f y = 0 := by
    have hyt : y ∉ tsupport η := fun h => hy ⟨mem_univ _,(hsη h).2⟩
    have hg : η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 := by
      simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, id_eq, deriv_id, mul_one] using
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero η id W H hyt
    simp only [f,hg,PiLp.zero_apply,mul_zero,Finset.sum_const_zero]
  change (Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ↔ Integrable f μ) ∧
    (∫ y, f y ∂μ) = ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  rw [hm]
  refine ⟨⟨fun hi => IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz, fun hi => hi.integrableOn⟩, ?_⟩
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

/-- The h-limit on the very same full-time spatial term used by the actual
forward capped test. This is a spatial limit, not the full time/energy inequality. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_spatial_limit_full_time {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
    let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
        then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
    let gs := fun j y => η y • Hs j y + Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    let P := fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    (∀ j, Integrable (fun y => ∑ i, Fs j i y*gs j y i) ((volume.restrict D).prod volume)) ∧
    Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Tendsto (fun j => ∫ y, ∑ i, Fs j i y*gs j y i ∂(volume.restrict D).prod volume)
      atTop (𝓝 (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
  let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
      then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
  let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  obtain ⟨hsi,hPi,ht⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.forward_capped_spatial_limit (hu := hu) D hD hc a b hab hQ k M hM η hη hcη hs hst)
  have htransport (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_spatial_pairing_transport D a b η (Ws j) (Hs j) (Fs j) hsη
  refine ⟨fun j => (htransport j).1.mp
    (integrable_finsetSum Finset.univ (fun i _ => hsi j i)),hPi,?_⟩
  apply ht.congr'
  exact Eventually.of_forall fun j => (htransport j).2.symm
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Linear growth of the finite-cap primitive needs only genuine L1 data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (k M : ℝ) (hM : 0 ≤ M) :
    Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-f x)) μ := by
  have hs : Integrable (fun x => k-f x) μ := (integrable_const k).sub hf
  apply (hs.norm.const_mul M).mono'
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff M).continuous.comp_aestronglyMeasurable hs.1)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM _)]
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear hM _).trans
    (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hM)

/-- Every literal averaged spatial slice is integrable, at EVERY real time.
Its integrability follows from the original local product data and Fubini. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_averagedValue_section {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hb : Bornology.IsBounded D) (h t : ℝ) :
    Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u (x,t)) (volume.restrict D) := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
  have hvi : Integrable v (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hs : Integrable (fun y : PParabolic.Space n × ℝ => v (y.1,t+y.2)) (μ.prod volume) := by
    have ht := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ t).integrable_comp_of_integrable hvi
    simpa only [Function.comp_def,add_comm t] using ht
  have hi : Integrable (fun y : PParabolic.Space n × ℝ => v (y.1,t+y.2))
      (μ.prod (volume.restrict (Ioc 0 h))) :=
    hs.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Analysis.Internal.movingTimeAverage,smul_eq_mul] using
    hi.integral_prod_left.const_mul h⁻¹

/-- Assuming `hE` and boundedness of `D` (`hb`), the capped averaged value
satisfies the stated joint time integration-by-parts identity and integrability
conclusions. -/
private theorem HasEnergyOn.integral_capped_steklov_time {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hb : Bornology.IsBounded D)
    (h : ℝ) (hh : 0 < h) (k M : ℝ) (hM : 0 ≤ M)
    (c d : ℝ) (hcd : c ≤ d) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) :
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)
    let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*η y
    Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
    Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
    (∀ t, Integrable (fun x => E (x,t)*η (x,t)) (volume.restrict D)) ∧
    (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
      -(∫ x in D, E (x,d)*η (x,d)) + (∫ x in D, E (x,c)*η (x,c)) +
        ∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo c d)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
  let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)
  let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*η y
  have hvi : Integrable v (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hAi : Integrable A (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (memLp_one_iff_integrable.mpr hvi) h)
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh c d
  have hEc : Integrable E (μ.prod ν) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hAvg.value_memLp k M hM
  have hηtop : MemLp η ∞ (μ.prod ν) := hη.continuous.memLp_of_hasCompactSupport hcη
  have hdη : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) :=
    (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdηtop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ∞ (μ.prod ν) :=
    hdη.memLp_of_hasCompactSupport (hcη.fderiv_apply ℝ (0,1))
  have hEi : Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (μ.prod ν) := by
    apply (hEc.smul_of_top_right hdηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hWtop : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)) ∞ (μ.prod ν) := by
    apply MemLp.of_bound
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.comp (continuous_const.sub continuous_id)).comp_aestronglyMeasurable hAvg.value_memLp.aestronglyMeasurable) M
    filter_upwards with y
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)‖ ≤ M
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hM (le_max_right _ _))]
    exact min_le_left _ _
  have hTi : Integrable T (μ.prod ν) := by
    have hAc : Integrable A (μ.prod ν) := hAi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hAW : Integrable (fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)) (μ.prod ν) := by
      apply (hAc.smul_of_top_right hWtop).congr
      filter_upwards with y
      exact mul_comm _ _
    apply (hAW.smul_of_top_right hηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hend (t : ℝ) : Integrable (fun x => E (x,t)*η (x,t)) μ := by
    have hEt : Integrable (fun x => E (x,t)) μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_averagedValue_section (hE := hE) hb h t)) k M hM
    have hηt : MemLp (fun x => η (x,t)) ∞ μ :=
      (hη.continuous.comp (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcη t)
    apply (hEt.smul_of_top_right hηt).congr
    filter_upwards with x
    exact mul_comm _ _
  refine ⟨hTi,hEi,hend,?_⟩
  have hscalar : ∀ᵐ x ∂μ,
      (∫ t in Ioo c d, T (x,t)) = -E (x,d)*η (x,d)+E (x,c)*η (x,c)+
        ∫ t in Ioo c d, E (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
    filter_upwards [hvi.prod_right_ae] with x hx
    have hqx : ContDiff ℝ 1 (fun t => η (x,t)) :=
      hη.comp (contDiff_const.prodMk contDiff_id)
    have hder (t : ℝ) : deriv (fun r => η (x,r)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
      have ht := ((hη.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
      exact ht.deriv
    have heq := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_steklov_capped_lower_time (fun t => v (x,t)) (fun t => η (x,t))
      k M c d h hx.locallyIntegrable hh hqx.contDiffOn.absolutelyContinuousOnInterval).2
    simpa only [intervalIntegral.integral_of_le hcd,← restrict_Ioo_eq_restrict_Ioc,
      T,A,E,vh,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient,hder] using heq
  change (∫ y, T y ∂μ.prod ν) = -(∫ x, E (x,d)*η (x,d) ∂μ)+
    (∫ x, E (x,c)*η (x,c) ∂μ)+(∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ.prod ν)
  rw [integral_prod _ hTi,integral_prod _ hEi]
  calc
    _ = ∫ x, -E (x,d)*η (x,d)+E (x,c)*η (x,c)+
        ∫ t, E (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) ∂ν ∂μ := integral_congr_ae hscalar
    _ = _ := by
      have hc := integral_add ((hend d).neg.add (hend c)) hEi.integral_prod_left
      simp only [Pi.add_apply,Pi.neg_apply] at hc
      have hsum := integral_add (hend d).neg (hend c)
      simp only [Pi.neg_apply] at hsum
      rw [hsum,integral_neg] at hc
      simpa only [neg_mul] using hc
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The finite-cap energy primitive is globally M-Lipschitz. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_lipschitz {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith ⟨M,hM⟩ (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun r => (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt M r).differentiableAt)
  intro r
  rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt M r).deriv]
  change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r‖₊ ≤ ⟨M,hM⟩
  have hb : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r‖ ≤ M := by
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hM (le_max_right _ _))]
    exact min_le_left _ _
  exact_mod_cast hb

/-- Finite-cap energy stays in the ORIGINAL source exponent on finite measure. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {r : ℝ≥0∞} {f : α → ℝ}
    (hf : MemLp f r μ) (k M : ℝ) (hM : 0 ≤ M) :
    MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-f x)) r μ := by
  apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp ((memLp_const k).sub hf)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff M) (A := M)
  intro t
  rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt M t).deriv,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
    abs_of_nonneg (le_min hM (le_max_right _ _))]
  exact min_le_left _ _

/-- The actual capped primitive/time-cutoff pairing passes h->0 in the source
exponent. Finite cap and genuine Holder classes supply every integrability fact. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_primitive_time_pairing_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hb : Bornology.IsBounded D)
    (k M : ℝ) (hM : 0 ≤ M) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)
    let Es := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
    Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∀ j, Integrable (fun y => Es j y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    Tendsto (fun j => ∫ y, Es j y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) atTop
      (𝓝 (∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hEm := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy hE.value_memLp k M hM
  have hEsm (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE (hs j) a b).value_memLp k M hM
  have hdη : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) p.dual.q μ :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ht : Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hE) hs hst)).1 (C := M)
      (hf := fun j => (hEsm j).aestronglyMeasurable.sub hEm.aestronglyMeasurable)
    intro j
    filter_upwards with y
    have hl := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_lipschitz hM).dist_le_mul
      (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y) (k-u y)
    change dist (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)) ≤ M*dist (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y) (k-u y) at hl
    simpa only [Pi.sub_apply,Real.dist_eq,Real.norm_eq_abs,sub_sub_sub_cancel_left,abs_sub_comm] using hl
  refine ⟨hEm.integrable_mul hdη,fun j => (hEsm j).integrable_mul hdη,?_⟩
  have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed (r := p.dual.q) (s := p.q)
    hdη hEm hEsm ht
  simpa only [mul_comm] using hp
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Scalar cutoff support transports its actual pairing between the source
cylinder and the full time line, preserving genuine integrability. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_scalar_pairing_transport {n : ℕ}
    (D : Set (PParabolic.Space n)) (a b : ℝ) (η f : PParabolic.Space n × ℝ → ℝ)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b) :
    (Integrable (fun y => f y*η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ↔
      Integrable (fun y => f y*η y) ((volume.restrict D).prod volume)) ∧
    (∫ y, f y*η y ∂(volume.restrict D).prod volume) =
      ∫ y, f y*η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo a b
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = μ.restrict S := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,μ,S,Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume.restrict D) (ν := (volume : Measure ℝ)) univ (Ioo a b))
  have hz (y : PParabolic.Space n × ℝ) (hy : y ∉ S) : f y*η y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy ⟨mem_univ _,(hsη h).2⟩),mul_zero]
  rw [hm]
  refine ⟨⟨fun hi => IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz,
    fun hi => hi.integrableOn⟩,?_⟩
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

/-- The joint identity for compactly supported interior C¹ cutoffs on the full
time line of the forward residual. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_capped_steklov_time_compact {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hb : Bornology.IsBounded D) (hab : a < b)
    (h : ℝ) (hh : 0 < h) (k M : ℝ) (hM : 0 ≤ M)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b) :
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*η y
    Integrable T ((volume.restrict D).prod volume) ∧
    (∫ y, T y ∂(volume.restrict D).prod volume) =
      ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  have ht := (Wiener.LocalEnergy.Weak.HasEnergyOn.integral_capped_steklov_time (hE := hE) hb h hh k M hM a b hab.le η hη hcη)
  have hea (x : PParabolic.Space n) : η (x,a) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => (lt_irrefl a) (hsη hy).2.1)
  have heb (x : PParabolic.Space n) : η (x,b) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => (lt_irrefl b) (hsη hy).2.2)
  have htransport := PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_scalar_pairing_transport D a b η
    (fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)) hsη
  refine ⟨htransport.1.mp ht.1,?_⟩
  rw [htransport.2]
  simpa only [hea,heb,mul_zero,integral_zero,neg_zero,zero_add] using ht.2.2.2

/-- Actual original-data temporal h-limit at a fixed cap. The full-line
nonlinear temporal pairing and all integrability are constructed, not assumed. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_time_limit {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 ≤ M) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let T := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u) y *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)*η y
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∀ j, Integrable (T j) ((volume.restrict D).prod volume)) ∧
    Tendsto (fun j => ∫ y, T j y ∂(volume.restrict D).prod volume) atTop
      (𝓝 (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  have hE := hu.1.2.2 D hD hc a b hab hQ
  let hb := hc.isBounded.subset subset_closure
  have hi (j : ℕ) := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_capped_steklov_time_compact (hE := hE) hb hab (s j) (hs j) k M hM η hη hcη hsη)
  have ht := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_primitive_time_pairing_tendsto (hE := hE) hb k M hM η hη hcη hs hst)
  refine ⟨ht.1,fun j => (hi j).1,?_⟩
  apply ht.2.2.congr'
  exact Eventually.of_forall fun j => (hi j).2.symm
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Assuming `hu : Raw.IsWeakSupersolutionOn p U u G`, the capped energy
distribution inequality holds on each compact cylinder contained in `U` for
cutoffs with the stated support and range bounds. It retains the full
inactive-cap flux. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.capped_interior_distribution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let P := fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
      ∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let s : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hs (j : ℕ) : 0 < s j := inv_pos.mpr (by positivity)
  have hst : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,hyc.trans hcb⟩
  have ht := (PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_time_limit (hu := hu) D hD hc a b hab hQ k M hM.le η hη hcη hsηb hs hst)
  have hsp := (PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_spatial_limit_full_time (hu := hu) D hD hc a b hab hQ k M hM η hη hcη hsηb hs hst)
  refine ⟨ht.1,hsp.2.1,?_⟩
  have htotal := ht.2.2.add hsp.2.2
  apply ge_of_tendsto htotal
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj
  have hsηj : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-s j) := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,by linarith only [hyc,hj]⟩
  have hi := ((PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_test (hu := hu) D hD hc a b hab hQ (s j) (hs j) k M hM η hη hcη hsηj hη01)).2.2
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
  let H := fun y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
      then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
  let F := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  let S := fun y => ∑ i, F i y*(η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i
  have heq : (fun y => A y*(η y*W y)+S y) = (fun y => A y*W y*η y+S y) := by
    funext y
    ring
  change 0 ≤ ∫ y, A y*(η y*W y)+S y ∂(volume.restrict D).prod volume at hi
  rw [heq,integral_add (ht.2.1 j) (hsp.1 j)] at hi
  exact hi
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- A compact original cylinder has a genuine larger compact spatial/time
buffer inside its original open source. Its lateral boundary is included. -/
private theorem exists_ambient_cylinder_buffer {n : ℕ} {D : Set (PParabolic.Space n)}
    {U : Set (PParabolic.Space n × ℝ)} (hc : IsCompact (closure D)) (hU : IsOpen U)
    {a b : ℝ} (hab : a ≤ b) (hQ : closure D ×ˢ Icc a b ⊆ U) :
    ∃ (V : Set (PParabolic.Space n)) (A B : ℝ), IsOpen V ∧ IsCompact (closure V) ∧
      closure D ⊆ V ∧ A < a ∧ b < B ∧ closure V ×ˢ Icc A B ⊆ U := by
  obtain ⟨Vs,Ts,hVs,hTs,hDVs,hITs,hprod⟩ := generalized_tube_lemma hc isCompact_Icc hU hQ
  obtain ⟨δ,hδ,hδV⟩ := hc.exists_cthickening_subset_open hVs hDVs
  let V := Metric.thickening (δ/2) (closure D)
  have hcl : closure V ⊆ Metric.cthickening (δ/2) (closure D) :=
    Metric.closure_thickening_subset_cthickening _ _
  have hcV : IsCompact (closure V) := hc.cthickening.of_isClosed_subset isClosed_closure hcl
  have hVVs : closure V ⊆ Vs := hcl.trans
    ((Metric.cthickening_mono (half_le_self hδ.le) _).trans hδV)
  obtain ⟨εa,hεa,hballa⟩ := Metric.isOpen_iff.mp hTs a (hITs ⟨le_rfl,hab⟩)
  obtain ⟨εb,hεb,hballb⟩ := Metric.isOpen_iff.mp hTs b (hITs ⟨hab,le_rfl⟩)
  refine ⟨V,a-εa/2,b+εb/2,Metric.isOpen_thickening,hcV,
    Metric.self_subset_thickening (half_pos hδ) _,by linarith only [hεa],
    by linarith only [hεb],?_⟩
  intro y hy
  apply hprod
  refine ⟨hVVs hy.1,?_⟩
  by_cases hya : y.2 < a
  · apply hballa
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hya)]
    linarith only [hy.2.1,hεa]
  by_cases hyb : b < y.2
  · apply hballb
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hyb)]
    linarith only [hy.2.2,hεb]
  exact hITs ⟨le_of_not_gt hya,le_of_not_gt hyb⟩

/-- The original bounded nonnegative cutoff raised to q>=1 is globally
Lipschitz, with its actual constant q*L. No smoothness is added. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) :
    LipschitzWith (Real.toNNReal q*L) (fun y => zeta y^q) := by
  have hp : LipschitzOnWith (Real.toNNReal q) (fun r : ℝ => r^q) (Icc 0 1) := by
    apply (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun r _ => (Real.hasDerivAt_rpow_const (x := r) (Or.inr hq)).hasDerivWithinAt)
    intro r hr
    have hb : ‖q*r^(q-1)‖ ≤ q := by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (zero_le_one.trans hq) (Real.rpow_nonneg hr.1 _))]
      exact mul_le_of_le_one_right (zero_le_one.trans hq)
        (Real.rpow_le_one hr.1 hr.2 (sub_nonneg.mpr hq))
    exact (NNReal.coe_le_coe).mp (by simpa only [coe_nnnorm,Real.coe_toNNReal q (zero_le_one.trans hq)] using hb)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (zeta x^q) (zeta y^q) ≤ q*dist (zeta x) (zeta y) := by
      simpa only [Real.coe_toNNReal q (zero_le_one.trans hq)] using hp.dist_le_mul (zeta x) (hζ01 x) (zeta y) (hζ01 y)
    _ ≤ q*((L:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hζ.dist_le_mul x y) (zero_le_one.trans hq)
    _ = _ := by simp only [NNReal.coe_mul,Real.coe_toNNReal q (zero_le_one.trans hq)]; ring

/-- Actual first physical derivatives of the original Lipschitz cutoff
product; Rademacher supplies differentiability rather than a source premise. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_derivatives {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) (q : ℝ) (hq : 1 ≤ q)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => zeta z^q*θ z.2) y =
        (θ y.2*q*zeta y^(q-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => zeta z^q*θ z.2) y =
        zeta y^q*deriv θ y.2 + (θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  filter_upwards [hζ.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ)))] with y hy
  have hsnd : HasFDerivAt (fun z : PParabolic.Space n × ℝ => z.2) (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) y := hasFDerivAt_snd
  have hθy := ((hθ.differentiable one_ne_zero y.2).hasDerivAt).comp_hasFDerivAt y hsnd
  have hd := (hy.hasFDerivAt.rpow_const (Or.inr hq)).mul hθy
  change HasFDerivAt (fun z => zeta z^q*θ z.2) _ y at hd
  constructor
  · apply PiLp.ext
    intro i
    change fderiv ℝ (fun z => zeta z^q*θ z.2) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [hd.fderiv]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.coe_snd',Function.comp_apply,smul_eq_mul,mul_zero,zero_add,PiLp.smul_apply]
    change _ = (θ y.2*q*zeta y^(q-1))*fderiv ℝ zeta y (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    ring
  · change fderiv ℝ (fun z => zeta z^q*θ z.2) y (0,1) = _
    rw [hd.fderiv]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.coe_snd',Function.comp_apply,smul_eq_mul,mul_one]
    change _ = zeta y^q*deriv θ y.2+(θ y.2*q*zeta y^(q-1))*fderiv ℝ zeta y (0,1)
    ring

/-- The exact source lateral support condition yields compact support of the
actual cutoff product in closure D, allowing contact with the lateral boundary. -/
private theorem source_cutoff_product_support {n : ℕ} {D : Set (PParabolic.Space n)}
    (hc : IsCompact (closure D)) {a b : ℝ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζsupport : ∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆ closure D)
    (q : ℝ) (hq : 0 < q) (θ : ℝ → ℝ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a b) :
    tsupport (fun y => zeta y^q*θ y.2) ⊆ closure D ×ˢ tsupport θ ∧
    HasCompactSupport (fun y => zeta y^q*θ y.2) := by
  have hs : Function.support (fun y => zeta y^q*θ y.2) ⊆ closure D ×ˢ tsupport θ := by
    intro y hy
    change zeta y^q*θ y.2 ≠ 0 at hy
    have hθy : y.2 ∈ tsupport θ := subset_tsupport θ (right_ne_zero_of_mul hy)
    have hζy : zeta y ≠ 0 := by
      intro he
      exact hy (by rw [he,Real.zero_rpow hq.ne',zero_mul])
    exact ⟨hζsupport y.2 (Ioo_subset_Icc_self (hsθ hθy)) (subset_tsupport _ hζy),hθy⟩
  have hts := closure_minimal hs (isClosed_closure.prod isClosed_closure)
  exact ⟨hts,HasCompactSupport.of_support_subset_isCompact (hc.prod hcθ) hs⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The product of two unit-interval cutoffs has the sum Lipschitz bound. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    LipschitzWith (C+D) (fun y => f y*g y) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  calc
    |f x*g x-f y*g y| = |f x*(g x-g y)+(f x-f y)*g y| := by congr 1; ring
    _ ≤ |f x*(g x-g y)| + |(f x-f y)*g y| := abs_add_le _ _
    _ = f x*|g x-g y| + |f x-f y| * g y := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hf01 x).1,abs_of_nonneg (hg01 y).1]
    _ ≤ |g x-g y| + |f x-f y| := add_le_add
      (mul_le_of_le_one_left (abs_nonneg _) (hf01 x).2)
      (mul_le_of_le_one_right (abs_nonneg _) (hg01 y).2)
    _ ≤ (D:ℝ)*dist x y+(C:ℝ)*dist x y := by
      exact add_le_add (hg.dist_le_mul x y) (hf.dist_le_mul x y)
    _ = _ := by rw [NNReal.coe_add]; ring

/-- Actual bounded Lipschitz character of zeta^q times the interior time
multiplier, with no regularity assumption on the original source cutoff. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_lipschitz {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hcθ : HasCompactSupport θ) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
    (∃ C : ℝ≥0, LipschitzWith C (fun y => zeta y^q*θ y.2)) ∧
    (∀ y, 0 ≤ zeta y^q*θ y.2 ∧ zeta y^q*θ y.2 ≤ 1) := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcθ hθ one_ne_zero
  have ht : LipschitzWith C (fun y : PParabolic.Space n × ℝ => θ y.2) := by
    simpa only [mul_one,Function.comp_def] using hC.comp (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : PParabolic.Space n × ℝ → ℝ))
  have hp01 (y : PParabolic.Space n × ℝ) : 0 ≤ zeta y^q ∧ zeta y^q ≤ 1 :=
    ⟨Real.rpow_nonneg (hζ01 y).1 _,Real.rpow_le_one (hζ01 y).1 (hζ01 y).2 (zero_le_one.trans hq)⟩
  refine ⟨⟨Real.toNNReal q*L+C,PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs (PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hζ hζ01 hq)
    ht hp01 (fun y => hθ01 y.2)⟩,?_⟩
  intro y
  exact ⟨mul_nonneg (hp01 y).1 (hθ01 y.2).1,
    (mul_le_of_le_one_right (hp01 y).1 (hθ01 y.2).2).trans (hp01 y).2⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- A Lipschitz joint cutoff has genuinely bounded actual physical first
partials, including time. No weak derivative or bound is assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (μ : Measure (PParabolic.Space n × ℝ)) :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f) ∞ μ ∧ MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) ∞ μ := by
  have hm (v : PParabolic.Space n × ℝ) : MemLp (fun y => fderiv ℝ f y v) ∞ μ := by
    apply memLp_top_of_bound (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable ((C:ℝ)*‖v‖)
    filter_upwards with y
    exact ((fderiv ℝ f y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
  refine ⟨hm (0,1),?_⟩
  apply MemLp.of_eval_piLp
  intro i
  exact hm (PParabolic.FunctionSpaces.Internal.basisVec i,0)

/-- The literal capped distribution coefficients are truly integrable for
any actual bounded Lipschitz compact cutoff. This assertion supplies no sign. -/
private theorem HasEnergyOn.capped_lipschitz_cutoff_integrable {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (k M : ℝ) (hM : 0 < M) {η : PParabolic.Space n × ℝ → ℝ} {C : ℝ≥0}
    (hη : LipschitzWith C η) (hcη : HasCompactSupport η) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hfirst := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hη μ
  have hEi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hE.value_memLp k M hM.le
  have hηtop : MemLp η ∞ μ := hη.continuous.memLp_of_hasCompactSupport hcη
  have hEc := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hE) hD hb k M hM)
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)
  let H := fun y => if k-M < u y ∧ u y < k then -G y else 0
  have hgm : MemLp (fun y => η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ :=
    (hηtop.smul hEc.gradient_memLp).add (hEc.value_memLp.smul hfirst.2)
  refine ⟨?_,?_⟩
  · apply (hEi.smul_of_top_right hfirst.1).congr
    filter_upwards with y
    exact mul_comm _ _
  · apply (PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp hgm).congr
    filter_upwards with y
    have heq (A B : PParabolic.HilbertVec n) : inner ℝ A B = ∑ i, A i*B i := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply,conj_trivial]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    rw [heq]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.capped_spatial_pairing_eq p k M (u y) (η y) (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)

/-- The source cube is open with compact closure, in every dimension. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact {n : ℕ} {R : ℝ} (hR : 0 < R) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    IsOpen D ∧ IsCompact (closure D) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  have hD : IsOpen D := by
    simp only [D,Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i : Fin n =>
      isOpen_lt (continuous_apply i).abs continuous_const)
  have hb : Bornology.IsBounded D := (isBounded_iff_forall_norm_le).2 ⟨R,fun x hx => by
    apply (pi_norm_le_iff_of_nonneg hR.le).2
    intro i
    exact (hx i).le⟩
  exact ⟨hD,hb.isCompact_closure⟩

/-- Assuming `hU` and `hu`, the stated cutoff data give a larger cylinder on
which the cutoff product has the listed support, derivative, bound, and capped
coefficient integrability properties. -/
private theorem Raw.IsWeakSupersolutionOn.source_cutoff_product_data {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i| < R})
    (q : ℝ) (hq : p.val ≤ q) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b)
    (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) (k M : ℝ) (hM : 0 < M) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    let η := fun y => zeta y^q*θ y.2
    ∃ (V : Set (PParabolic.Space n)) (A B : ℝ) (C : ℝ≥0), IsOpen V ∧ IsCompact (closure V) ∧
      closure D ⊆ V ∧ A < a ∧ b < B ∧ closure V ×ˢ Icc A B ⊆ U ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V A B u G ∧ HasCompactSupport η ∧ tsupport η ⊆ PParabolic.spaceTimeCylinder V A b ∧
      LipschitzWith C η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = (θ y.2*q*zeta y^(q-1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y ∧
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = zeta y^q*deriv θ y.2+
          (θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V A B) ∧
      Integrable (fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)+
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V A B) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  have hcD := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR).2
  obtain ⟨V,A,B,hV,hcV,hDV,hAa,hbB,hVU⟩ := exists_ambient_cylinder_buffer hcD hU hab.le hQ
  have hAB : A < B := hAa.trans (hab.trans hbB)
  have hEV := hu.1.2.2 V hV hcV A B hAB hVU
  have hq1 : 1 ≤ q := p.one_lt.le.trans hq
  obtain ⟨⟨C,hC⟩,hη01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_lipschitz hζ hζ01 hq1 θ hθ hcθ hθ01
  have hsupport := source_cutoff_product_support hcD hζsupport q (lt_of_lt_of_le p.pos hq) θ hcθ hsθ
  have hsη : tsupport (fun y => zeta y^q*θ y.2) ⊆ PParabolic.spaceTimeCylinder V A b := by
    intro y hy
    obtain ⟨hx,ht⟩ := hsupport.1 hy
    obtain ⟨hta,htb⟩ := hsθ ht
    exact ⟨hDV hx,hAa.trans hta,htb⟩
  have hi := (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_lipschitz_cutoff_integrable (hE := hEV) hV (hcV.isBounded.subset subset_closure)
    k M hM hC hsupport.2)
  exact ⟨V,A,B,C,hV,hcV,hDV,hAa,hbB,hVU,hEV,hsupport.2,hsη,hC,hη01,
    PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_derivatives hζ q hq1 θ hθ,hi.1,hi.2⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- For a Lipschitz function, every directional first partial satisfies the
distributional integration-by-parts identity against a smooth compactly
supported test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_integral_fderiv {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (v : PParabolic.Space n × ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    (∫ y, f y*fderiv ℝ φ y v) = -(∫ y, fderiv ℝ f y v*φ y) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcφ hφ (by simp)
  have hi := hf.integral_lineDeriv_mul_eq (μ := (volume : Measure (PParabolic.Space n × ℝ))) hD hcφ v
  have hleft : (∫ y, lineDeriv ℝ f y v*φ y) = ∫ y, fderiv ℝ f y v*φ y := by
    apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ)))] with y hy
    rw [hy.lineDeriv_eq_fderiv]
  have hright : (∫ y, lineDeriv ℝ φ y (-v)*f y) = -(∫ y, f y*fderiv ℝ φ y v) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    rw [(hφ.differentiable (by simp) y).lineDeriv_eq_fderiv,map_neg]
    ring
  rw [hleft,hright] at hi
  linarith only [hi]

/-- The product of a Lipschitz spatial-time cutoff and a smooth time cutoff
satisfies the distributional integration-by-parts identity in every direction. -/
private theorem source_cutoff_product_weak_partials {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hcθ : HasCompactSupport θ) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
    let η := fun y => zeta y^q*θ y.2
    ∀ (v : PParabolic.Space n × ℝ) (φ : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, η y*fderiv ℝ φ y v) = -(∫ y, fderiv ℝ η y v*φ y) := by
  obtain ⟨⟨C,hC⟩,_⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_lipschitz hζ hζ01 hq θ hθ hcθ hθ01
  exact fun v φ hφ hcφ => PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_integral_fderiv hC v φ hφ hcφ
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak.Density
open SpatialLpMollification
open scoped Convolution Pointwise
/-- Every actual partial of a compact Lipschitz joint cutoff has every finite
Lp class, derived from its support and actual operator-norm bound. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hc : HasCompactSupport f)
    (p : PParabolic.Exponent) (v : PParabolic.Space n × ℝ) :
    MemLp (fun y => fderiv ℝ f y v) p.q volume := by
  apply Wiener.LocalEnergy.Weak.Density.memLp_of_bounded_compact_test p hc
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v))
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable ((C:ℝ)*‖v‖)
  intro y
  exact ((fderiv ℝ f y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))

/-- A C¹ function's weak time derivative is transported to the head coordinate. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.timeDerivative_coordinate_pullback {n : ℕ} {f : PParabolic.Space (n+1) → ℝ}
    (hf : ContDiff ℝ 1 f) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) y =
      fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate y) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
  have heq : Fin.cons (1:ℝ) (0 : PParabolic.Space n) = PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin (n+1)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [PParabolic.FunctionSpaces.Internal.basisVec]
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.fderiv_spaceTimeCoordinate_pullback_apply
    (hf.differentiable one_ne_zero _) (0,1)).trans (congrArg _ heq)

/-- The actual weak time derivative is transported to the head coordinate,
using the proved joint Lipschitz integration-by-parts identity. -/
private theorem lipschitz_time_coordinate_weak {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn univ (0 : Fin (n+1))
      (fun x => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x))
      (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x)) := by
  intro φ hφ hcφ _
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let ψ := fun y : PParabolic.Space n × ℝ => φ (e y)
  have hψ := hφ.comp e.contDiff
  have hcψ := hcφ.comp_homeomorph e.toHomeomorph
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_integral_fderiv hf (0,1) ψ hψ hcψ
  have hd (y : PParabolic.Space n × ℝ) : fderiv ℝ ψ y (0,1) = fderiv ℝ φ (e y) (PParabolic.FunctionSpaces.Internal.basisVec 0) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.timeDerivative_coordinate_pullback (hφ.of_le (by simp)) y
  rw [Measure.restrict_univ]
  have hmp := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n)
  calc
    _ = ∫ y, f y*fderiv ℝ ψ y (0,1) := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      simp only [e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,hd]
    _ = -(∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y*ψ y) := hi
    _ = _ := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      simp only [e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,ψ]

/-- The weak time derivative commutes pointwise with positive joint mollification
for compactly supported Lipschitz functions. -/
private theorem timeDerivative_jointSmooth_lipschitz {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hc : HasCompactSupport f)
    (p : PParabolic.Exponent) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) y =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate y) := by
  have hfm : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hfc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hfm
  rw [show PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f = (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
    (fun x => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) from rfl]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.timeDerivative_coordinate_pullback ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfc r).of_le (by simp)),
    PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hfc (lipschitz_time_coordinate_weak hf)]

/-- Strong convergence of actual time partials for literal joint smoothing. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_timeDerivative_jointSmooth {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hc : HasCompactSupport f) (p : PParabolic.Exponent) :
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f) y-
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y) p.q volume) atTop (𝓝 0) := by
  have htm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f) p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hf hc p (0,1)
  have htc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp htm
  have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p htc
  apply ht.congr
  intro j
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
    (f := fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm z)) x-
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x))
    ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p htc _).aestronglyMeasurable.sub htc.aestronglyMeasurable)
  simp_rw [Wiener.LocalEnergy.Weak.Density.timeDerivative_jointSmooth_lipschitz hf hc p]
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm
end Wiener.LocalEnergy.Weak.Density

namespace Wiener.LocalEnergy.Weak.Density
open SpatialLpMollification
open scoped Convolution Pointwise
/-- The same literal smoothing has strong physical spatial-gradient convergence. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_spatialGradient_jointSmooth {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hc : HasCompactSupport f) (p : PParabolic.Exponent) :
    Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f) y-
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f y) p.q volume) atTop (𝓝 0) := by
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hgm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hf hc p (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hw : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) :=
    fun i φ hφ hcφ => PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_integral_fderiv hf (PParabolic.FunctionSpaces.Internal.basisVec i,0) φ hφ hcφ
  have hgc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hgm
  have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hgc
  apply ht.congr
  intro j
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
    (f := fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm z)) x-
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x))
    ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgc _).aestronglyMeasurable.sub hgc.aestronglyMeasurable)
  have hform (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f) y =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm z)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate y) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf2 hgm hw (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) y
  simp_rw [← hform] at he
  change eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)
    (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm z)) x-
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm x)) p.q volume = _
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using he.symm

/-- Positivity and normalization of the actual kernel preserve the FULL unit
interval, not just nonnegativity. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_unit_interval {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hc : HasCompactSupport f)
    (hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (p : PParabolic.Exponent) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (y : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f y ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f y ≤ 1 := by
  have hfc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp
    (hf.continuous.memLp_of_hasCompactSupport hc : MemLp f p.q volume)
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_nonneg r (fun z => (hf01 z).1) y,?_⟩
  have hi := PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hfc (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) r).continuous
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) r) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate y)
  have hki : Integrable (PParabolic.Analysis.Internal.SpatialLpMollification.kernel (n+1) r) volume := (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) r).continuous.integrable_of_hasCompactSupport
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) r)
  change (∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.kernel (n+1) r x*f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate y-x))) ≤ 1
  calc
    _ ≤ ∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.kernel (n+1) r x := by
      apply integral_mono hi hki
      intro x
      exact mul_le_of_le_one_right (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg _ _ _) (hf01 _).2
    _ = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel _ _

/-- Actual pointwise convergence of the same joint convolution sequence.
The Lipschitz bound and the kernel support give a quantitative error bound. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_jointSmooth_apply {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (y : PParabolic.Space n × ℝ) :
    Tendsto (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f y) atTop (𝓝 (f y)) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc := fun x => f (e.symm x)
  have hl := hf.comp e.symm.toContinuousLinearMap.lipschitzWith
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun j => ((C*‖e.symm.toContinuousLinearMap‖₊:ℝ≥0):ℝ)*
      (2*(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).val)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.const_mul 2).const_mul
      ((C*‖e.symm.toContinuousLinearMap‖₊:ℝ≥0):ℝ)
  apply squeeze_zero (fun j => dist_nonneg) _ ht
  intro j
  have hsupport : Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.kernel (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)) ⊆
      Metric.ball (0 : PParabolic.Space (n+1)) (2*(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).val) := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) hx).trans_lt
      (by linarith only [(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).property])
  have hb := dist_convolution_le (g := fc) (x₀ := e y) (z₀ := fc (e y))
    (mul_nonneg (NNReal.coe_nonneg (C*‖e.symm.toContinuousLinearMap‖₊))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).property.le))
    hsupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg _ _) (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel _ _) hl.continuous.aestronglyMeasurable
    (fun x hx => (hl.dist_le_mul x (e y)).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le (by positivity)))
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,PParabolic.Analysis.Internal.SpatialLpMollification.smooth,fc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using hb

/-- All supports of the literal joint mollifiers eventually stay in any open
neighborhood of the actual compact support. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_support_eventually {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    (hc : HasCompactSupport f) (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (hs : tsupport f ⊆ Ω) :
    (∀ j, HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f)) ∧
    ∀ᶠ j in atTop, tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f) ⊆ Ω := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc := fun x => f (e.symm x)
  let Kc := e '' tsupport f
  let Ωc := e '' Ω
  let φ := fun j => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) fc
  have hK : IsCompact Kc := hc.image e.continuous
  have hΩc : IsOpen Ωc := e.toHomeomorph.isOpenMap Ω hΩ
  have hKΩ : Kc ⊆ Ωc := Set.image_mono hs
  have hfs : Function.support fc ⊆ Kc := by
    intro x hx
    exact ⟨e.symm x,subset_tsupport f hx,e.apply_symm_apply x⟩
  have hcφ (j : ℕ) : HasCompactSupport (φ j) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)).convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (HasCompactSupport.of_support_subset_isCompact hK hfs)
  refine ⟨fun j => (hcφ j).comp_homeomorph e.toHomeomorph,?_⟩
  obtain ⟨δ,hδ,hδΩ⟩ := hK.exists_cthickening_subset_open hΩc hKΩ
  filter_upwards [PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.eventually (gt_mem_nhds hδ)] with j hj
  have hφs : Function.support (φ j) ⊆ Metric.cthickening δ Kc := by
    intro x hx
    obtain ⟨v,hv,z,hz,hsum⟩ := support_convolution_subset
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
    rw [Metric.mem_cthickening_iff]
    calc
      Metric.infEDist x Kc ≤ edist x z := Metric.infEDist_le_edist_of_mem (hfs hz)
      _ = ENNReal.ofReal ‖v‖ := by rw [← hsum]; simp only [edist_dist,dist_eq_norm,add_sub_cancel_right]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal
        ((PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) hv).trans hj.le)
  have hφts := (closure_minimal hφs Metric.isClosed_cthickening).trans hδΩ
  have heq : tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) f) = e ⁻¹' tsupport (φ j) :=
    tsupport_comp_eq_preimage (φ j) e.toHomeomorph
  intro y hy
  rw [heq] at hy
  obtain ⟨z,hz,hezy⟩ := hφts hy
  exact e.injective hezy ▸ hz
end Wiener.LocalEnergy.Weak.Density

namespace Wiener.LocalEnergy.Weak
/-- Positive joint mollification approximates a compactly supported Lipschitz
cutoff in the time `Lᵖ'` and spatial `Lᵖ` derivative norms, with bounded
pointwise convergence of values. The corresponding pairings converge. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_residual_nonneg {n : ℕ} (p : PParabolic.Exponent)
    {μ : Measure (PParabolic.Space n × ℝ)} (hμ : μ ≤ volume)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (E A : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : MemLp E p.q μ) (hA : Integrable A μ) (hF : MemLp F p.dual.q μ)
    (hsign : ∀ (φ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
      0 ≤ (∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂μ) - (∫ y, A y*φ y ∂μ) +
        ∫ y, inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ)
    {η : PParabolic.Space n × ℝ → ℝ} {C : ℝ≥0} (hη : LipschitzWith C η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ω)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) μ ∧
    Integrable (fun y => A y*η y) μ ∧
    Integrable (fun y => inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) μ ∧
    0 ≤ (∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) - (∫ y, A y*η y ∂μ) +
      ∫ y, inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ := by
  let ψ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) η
  have hηp : MemLp η p.q volume := hη.continuous.memLp_of_hasCompactSupport hcη
  have hψ (j : ℕ) : ContDiff ℝ ∞ (ψ j) := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth p hηp _
  obtain ⟨hcψ,hsψ⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_support_eventually hcη Ω hΩ hsη
  have hψ01 (j : ℕ) (y : PParabolic.Space n × ℝ) : 0 ≤ ψ j y ∧ ψ j y ≤ 1 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_unit_interval hη hcη hη01 p (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) y
  have htGlobal := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_timeDerivative_jointSmooth hη hcη p.dual
  have hgGlobal := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_spatialGradient_jointSmooth hη hcη p
  have htm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) p.dual.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hη hcη p.dual (0,1)).mono_measure hμ
  have hgmGlobal : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hη hcη p (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hgm := hgmGlobal.mono_measure hμ
  have ht : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) y-
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) p.dual.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htGlobal
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hg : Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgGlobal
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have htsm (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j)) p.dual.q μ := by
    have hm : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j)) p.dual.q volume :=
      (((hψ j).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.memLp_of_hasCompactSupport
        ((hcψ j).fderiv_apply ℝ (0,1))
    exact hm.mono_measure hμ
  have hgsm (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j)) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 ((hψ j).of_le (by simp)) (hcψ j) p.q volume).mono_measure hμ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have htime := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hE htm htsm ht
  have hAtop : MemLp η ∞ μ := memLp_top_of_bound hη.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hη01 y).1]; exact (hη01 y).2)
  have hAi : Integrable (fun y => A y*η y) μ := by
    apply (hA.smul_of_top_right hAtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hAval : Tendsto (fun j => ∫ y, A y*ψ j y ∂μ) atTop (𝓝 (∫ y, A y*η y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖A y‖)
    · intro j
      exact hA.1.mul (hψ j).continuous.aestronglyMeasurable
    · exact hA.norm
    · intro j
      filter_upwards with y
      simp only [norm_mul,Real.norm_eq_abs]
      rw [abs_of_nonneg (hψ01 j y).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hψ01 j y).2
    · exact Eventually.of_forall fun y =>
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.tendsto_jointSmooth_apply hη y).const_mul (A y)
  have hcross_eq (w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hw : MemLp w p.q μ) :
      (∫ y, inner ℝ (F y) (w y) ∂μ) = ∑ i, ∫ y, F y i*w y i ∂μ := by
    calc
      _ = ∫ y, ∑ i, F y i*w y i ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply,conj_trivial]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      _ = _ := integral_finsetSum Finset.univ (fun i _ => (hF.eval_piLp i).integrable_mul (hw.eval_piLp i))
  have hcross : Tendsto (fun j => ∫ y, inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ)) := by
    have hcoord (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed (hF.eval_piLp i)
      (hgm.eval_piLp i) (fun j => (hgsm j).eval_piLp i) (by
        apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hg (C := 1)
          (hf := fun j => ((hgsm j).eval_piLp i).aestronglyMeasurable.sub
            (hgm.eval_piLp i).aestronglyMeasurable)
        intro j
        filter_upwards with y
        change ‖(PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i‖ ≤
          1*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y‖
        simpa only [one_mul] using PiLp.norm_apply_le
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y-PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i)
    simpa only [← hcross_eq _ (hgsm _),← hcross_eq _ hgm] using
      tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  refine ⟨hE.integrable_mul htm,hAi,PParabolic.Analysis.Internal.integrable_dual_inner p hF hgm,?_⟩
  apply ge_of_tendsto ((htime.sub hAval).add hcross)
  filter_upwards [hsψ] with j hj
  exact hsign (ψ j) ((hψ j).of_le (by simp)) (hcψ j) hj (hψ01 j)
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Actual capped coefficients in the precise classes needed for the joint
cutoff passage. All classes follow from original energy and the finite cap. -/
private theorem HasEnergyOn.capped_distribution_coefficients {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (k M : ℝ) (hM : 0 < M) :
    MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y) • PParabolic.Equation.pFlux p (G y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hEc := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := hE) hD hb k M hM)
  have hW : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)) ∞ μ := by
    apply memLp_top_of_bound hEc.value_memLp.aestronglyMeasurable M
    filter_upwards with y
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hM.le (le_max_right _ _))]
    exact min_le_left _ _
  have hflux : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp
  have hpow : Integrable (fun y => ‖G y‖^p.val) μ := by
    have hp := hE.gradient_memLp.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hp)
  have hset : NullMeasurableSet {y | k-M < u y ∧ u y < k} μ :=
    (nullMeasurableSet_lt aemeasurable_const hE.value_memLp.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hAm : AEStronglyMeasurable
      (fun y => if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) μ := by
    apply (hpow.1.indicator₀ hset).congr
    filter_upwards with y
    simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_cappedPositiveEnergy hE.value_memLp k M hM.le,?_,hW.smul hflux⟩
  apply hpow.mono' hAm
  filter_upwards with y
  split_ifs
  · rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · simpa only [norm_zero] using Real.rpow_nonneg (norm_nonneg (G y)) p.val

/-- ORIGINAL Raw supersolution capped sign for an actual compact Lipschitz
cutoff. Approximation, coefficient integrability and limits are all constructed
internally; no nonlinear tested inequality is added to the source premises. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (C : ℝ≥0) (hη : LipschitzWith C η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let A := fun y => if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0
    let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
    let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable (fun y => A y*η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable X (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∫ y, A y*η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
      ∫ y, X y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)
  let A := fun y => if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)
  let F := fun y => W y • PParabolic.Equation.pFlux p (G y)
  let hb := hc.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hc a b hab hQ
  obtain ⟨hEm,hAi,hFm⟩ := (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_distribution_coefficients (hE := hE) hD hb k M hM)
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    exact Measure.restrict_le_self
  have hsign (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder D a c) (hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) :
      0 ≤ (∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂μ)-(∫ y, A y*φ y ∂μ)+
        ∫ y, inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ := by
    have hi := ((PParabolic.IsWeakSupersolutionWith.Internal.capped_interior_distribution (hu := hu) D hD hc a b hab hQ k M hM c hcb φ hφ hcφ hsφ hφ01)).2.2
    have hφtop : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hφ01 y).1]; exact (hφ01 y).2)
    have hact : Integrable (fun y => A y*φ y) μ := by
      apply (hAi.smul_of_top_right hφtop).congr
      filter_upwards with y
      exact mul_comm _ _
    have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) p.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hφ hcφ p.q volume).mono_measure hμ
    have hcross : Integrable (fun y => inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) μ :=
      PParabolic.Analysis.Internal.integrable_dual_inner p hFm hgrad
    have heq : (fun y => -φ y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)+
        W y*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) =
        (fun y => -(A y*φ y)+inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := by
      funext y
      rw [real_inner_smul_left]
      dsimp only [A,F]
      ring
    rw [heq] at hi
    change 0 ≤ (∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂μ)+
      (∫ y, -(A y*φ y)+inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ) at hi
    have hsum := integral_add hact.neg hcross
    simp only [Pi.neg_apply] at hsum
    rw [hsum,integral_neg] at hi
    linarith only [hi]
  obtain ⟨hti,hai,hxi,hsgn⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_residual_nonneg p hμ (PParabolic.spaceTimeCylinder D a c)
    (hD.prod isOpen_Ioo) E A F hEm hAi hFm hsign hη hcη hsη hη01
  have hcrossEq : (fun y => inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =
      (fun y => W y*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) := by
    funext y
    exact real_inner_smul_left _ _ _
  rw [hcrossEq] at hxi hsgn
  refine ⟨hti,hai,hxi,?_⟩
  linarith only [hsgn]
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The original open cube and its closure agree almost everywhere, including
in dimension zero. No strict lateral support restriction is introduced. -/
private theorem source_cube_closure_ae (n : ℕ) (R : ℝ) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    closure D =ᵐ[volume] D := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let K : Set (PParabolic.Space n) := Icc (fun _ => -R) (fun _ => R)
  have hD : D = Set.pi univ (fun _ : Fin n => Ioo (-R) R) := by
    ext x
    simp [D,Set.mem_pi,abs_lt]
  have hae : D =ᵐ[volume] K := by
    rw [hD]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hcl : closure D ⊆ K := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact ⟨fun i => (abs_lt.mp (hx i)).1.le,fun i => (abs_lt.mp (hx i)).2.le⟩
  filter_upwards [hae] with x hx
  exact ⟨fun h => hx.mpr (hcl h),fun h => subset_closure h⟩

/-- A pairing supported on the original closed cube and open time interval
transports from a larger ambient cylinder to the ORIGINAL cylinder, with true
integrability preserved. Cube boundary contact is handled by its proved nullity. -/
private theorem source_cube_pairing_transport {n : ℕ} (R a b : ℝ)
    (V : Set (PParabolic.Space n)) (A B : ℝ)
    (hDV : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ⊆ V) (hAa : A < a) (hbB : b < B)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hs : Function.support f ⊆ closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    (Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V A B) ↔ Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V A B) = ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let S := closure D ×ˢ Ioo a b
  let K := PParabolic.spaceTimeCylinder V A B
  have hSK : S ⊆ K := by
    intro y hy
    exact ⟨hDV hy.1,hAa.trans hy.2.1,hy.2.2.trans hbB⟩
  have hSae : S =ᵐ[volume] PParabolic.spaceTimeCylinder D a b := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (source_cube_closure_ae n R) (Filter.EventuallyEqSet.rfl)
  have hSzero (y : PParabolic.Space n × ℝ) (hy : y ∉ S) : f y = 0 :=
    Function.notMem_support.mp (fun h => hy (hs h))
  have hKzero (y : PParabolic.Space n × ℝ) (hy : y ∉ K) : f y = 0 :=
    hSzero y (fun h => hy (hSK h))
  have hSμ : volume.restrict S = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    rw [Measure.restrict_congr_set hSae]
    exact (Measure.prod_restrict D (Ioo a b)).symm
  have hKμ : volume.restrict K = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V A B := (Measure.prod_restrict V (Ioo A B)).symm
  constructor
  · rw [← hKμ,← hSμ]
    exact ⟨fun hi => (IntegrableOn.integrable_of_forall_notMem_eq_zero hi hKzero).integrableOn,
      fun hi => (IntegrableOn.integrable_of_forall_notMem_eq_zero hi hSzero).integrableOn⟩
  · rw [← hKμ,← hSμ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hKzero).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hSzero).symm

/-- Actual spatial derivative support is contained in the original cutoff
support, without any differentiability or boundary regularity premise. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ) :
    tsupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro y hy
  by_contra hn
  apply hy
  apply PiLp.ext
  intro i
  change fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
  exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0))
    (fun h => hn (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0) h))

/-- Assuming `hU`, `hu`, and the stated cutoff hypotheses, the cutoff product
satisfies the capped distributional inequality on the cube, with the stated
integrability conclusions and full cutoff flux. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.source_cutoff_capped_distribution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i| < R})
    (q : ℝ) (hq : p.val ≤ q) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b)
    (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) (k M : ℝ) (hM : 0 < M) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(zeta y^q*deriv θ y.2+
      (θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)
    let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*(zeta y^q*θ y.2)
    let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*q*zeta y^(q-1))*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
    Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable X (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
      ∫ y, X y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let η := fun y => zeta y^q*θ y.2
  obtain ⟨V,A,B,C,hV,hcV,hDV,hAa,hbB,hVU,hEV,hcη,hsη,hη,hη01,hder,_,_⟩ :=
    Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_cutoff_product_data hU hu R a b hR hab hQ
      zeta L hζ hζ01 hζsupport q hq θ hθ hcθ hsθ hθ01 k M hM
  have hAB : A < B := hAa.trans (hab.trans hbB)
  have hi := (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) V hV hcV A B hAB hVU k M hM b hbB η C hη hcη hsη hη01)
  let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
  let Z := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*η y
  let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  have hηS : tsupport η ⊆ closure D ×ˢ Ioo a b := by
    have hs := (Wiener.LocalEnergy.Weak.source_cutoff_product_support (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR).2
      hζsupport q (p.pos.trans_le hq) θ hcθ hsθ).1
    exact hs.trans (Set.prod_mono_right hsθ)
  have hTs : Function.support T ⊆ closure D ×ˢ Ioo a b := by
    intro y hy
    exact hηS (tsupport_fderiv_apply_subset ℝ (0,1)
      (subset_tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) (right_ne_zero_of_mul hy)))
  have hZs : Function.support Z ⊆ closure D ×ˢ Ioo a b := by
    intro y hy
    exact hηS (subset_tsupport η (right_ne_zero_of_mul hy))
  have hXs : Function.support X ⊆ closure D ×ˢ Ioo a b := by
    intro y hy
    have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y ≠ 0 := by
      intro hz
      exact hy (by change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = 0; rw [hz,inner_zero_right,mul_zero])
    exact hηS (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset η (subset_tsupport _ hgrad))
  have ht := Wiener.LocalEnergy.Weak.source_cube_pairing_transport R a b V A B hDV hAa hbB T hTs
  have hz := Wiener.LocalEnergy.Weak.source_cube_pairing_transport R a b V A B hDV hAa hbB Z hZs
  have hx := Wiener.LocalEnergy.Weak.source_cube_pairing_transport R a b V A B hDV hAa hbB X hXs
  have hTlocal : Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := ht.1.mp hi.1
  have hZlocal : Integrable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hz.1.mp hi.2.1
  have hXlocal : Integrable X (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hx.1.mp hi.2.2.1
  have hlocal : (∫ y, Z y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, X y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [← hz.2,← ht.2,← hx.2]
    exact hi.2.2.2
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    exact Measure.restrict_le_self
  have hTformula : T =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*
      (zeta y^q*deriv θ y.2+(θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)) := by
    filter_upwards [ae_mono hμ hder] with y hy
    exact congrArg (fun v => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*v) hy.2
  have hXformula : X =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*
      (θ y.2*q*zeta y^(q-1))*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)) := by
    filter_upwards [ae_mono hμ hder] with y hy
    change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = _
    rw [hy.1,real_inner_smul_right]
    ring
  refine ⟨hTlocal.congr hTformula,hZlocal,hXlocal.congr hXformula,?_⟩
  rw [← integral_congr_ae hTformula,← integral_congr_ae hXformula]
  exact hlocal
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The active-band cutoff estimate. Its constant is selected before every
geometric, state, cutoff and cap parameter; zeros require no division. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant (p : PParabolic.Exponent) (q : ℝ) (hq : p.val ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ w g z d : ℝ,
      0 ≤ w → 0 ≤ g → 0 ≤ z → 0 ≤ d →
      q*w*g^(p.val-1)*z^(q-1)*d ≤
        (1/2:ℝ)*z^q*g^p.val+C*w^p.val*z^(q-p.val)*d^p.val := by
  let c : ℝ := (p.dual.val*(1/2:ℝ))^(-p.val/p.dual.val)/p.val
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos (mul_pos p.dual.pos (by norm_num)) _) p.pos
  have hq0 : 0 < q := p.pos.trans_le hq
  refine ⟨c*q^p.val,mul_pos hc (Real.rpow_pos_of_pos hq0 _),?_⟩
  intro w g z d hw hg hz hd
  let α : ℝ := q*(p.val-1)/p.val
  let β : ℝ := (q-p.val)/p.val
  have hα : 0 ≤ α := div_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr p.one_lt.le)) p.pos.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hq) p.pos.le
  have hsum : α+β=q-1 := by dsimp [α,β]; field_simp [p.pos.ne']; ring
  have hgexp : (p.val-1)*p.dual.val=p.val := p.real_holder_conjugate.sub_one_mul_conj
  have hαexp : α*p.dual.val=q := by
    dsimp [α]
    calc
      q*(p.val-1)/p.val*p.dual.val = q*((p.val-1)*p.dual.val)/p.val := by ring
      _ = q := by rw [hgexp]; exact mul_div_cancel_right₀ q p.pos.ne'
  have hβexp : β*p.val=q-p.val := by dsimp [β]; exact div_mul_cancel₀ _ p.pos.ne'
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.dual.val p.val (1/2)
    (g^(p.val-1)*z^α) (q*w*z^β*d) p.real_holder_conjugate.symm
    (by norm_num) (mul_nonneg (Real.rpow_nonneg hg _) (Real.rpow_nonneg hz _))
    (mul_nonneg (mul_nonneg (mul_nonneg hq0.le hw) (Real.rpow_nonneg hz _)) hd)
  have ha : (g^(p.val-1)*z^α)^p.dual.val = g^p.val*z^q := by
    rw [Real.mul_rpow (Real.rpow_nonneg hg _) (Real.rpow_nonneg hz _),
      ← Real.rpow_mul hg,← Real.rpow_mul hz,hgexp,hαexp]
  have hb : (q*w*z^β*d)^p.val=q^p.val*w^p.val*z^(q-p.val)*d^p.val := by
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg hq0.le hw) (Real.rpow_nonneg hz _)) hd,
      Real.mul_rpow (mul_nonneg hq0.le hw) (Real.rpow_nonneg hz _),
      Real.mul_rpow hq0.le hw,← Real.rpow_mul hz,hβexp]
  have hl : (g^(p.val-1)*z^α)*(q*w*z^β*d)=q*w*g^(p.val-1)*z^(q-1)*d := by
    rw [← hsum,Real.rpow_add_of_nonneg hz hα hβ]
    ring
  rw [ha,hb,hl] at hy
  calc
    _ ≤ (1/2:ℝ)*(g^p.val*z^q)+c*(q^p.val*w^p.val*z^(q-p.val)*d^p.val) := hy
    _ = _ := by ring
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Exact cap splitting, including both clipping thresholds. -/
private theorem cappedPositivePart_split {M s : ℝ} (hM : 0 < M) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M s = (if 0 < s ∧ s < M then max s 0 else 0)+
      (if M ≤ max s 0 then M else 0) := by
  by_cases hs : 0 < s
  · rw [max_eq_left hs.le]
    by_cases hsM : s < M
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hs.le,min_eq_right hsM.le,
        hs,hsM,and_self,ite_true,not_le.mpr hsM,ite_false,add_zero]
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hs.le,min_eq_left (le_of_not_gt hsM),
        hs,hsM,and_false,ite_false,le_of_not_gt hsM,ite_true,zero_add]
  · have hs0 := le_of_not_gt hs
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right hs0,min_eq_right hM.le,hs,
      false_and,ite_false,not_le.mpr hM,add_zero]

/-- Local source Lp produces the actual uncapped lower height in Lp. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (p : PParabolic.Exponent) {u : α → ℝ} (hu : MemLp u p.q μ) (k : ℝ) :
    MemLp (fun y => max (k-u y) 0) p.q μ := by
  have hl : LipschitzWith 1 (fun s : ℝ => max s 0) := LipschitzWith.id.max_const 0
  exact hl.comp_memLp (by norm_num) ((memLp_const k).sub hu)

/-- The actual weighted cutoff-gradient coefficient is bounded. Its bound
may depend on the cutoff, but is used only for integrability and tail DCT. -/
private theorem memLp_lower_cutoff_coefficient {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : 1 ≤ q)
    (μ : Measure (PParabolic.Space n × ℝ)) :
    MemLp (fun y => q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖) ∞ μ := by
  have hz : MemLp (fun y => zeta y^(q-1)) ∞ μ := by
    apply memLp_top_of_bound
      (hζ.continuous.aemeasurable.pow_const (q-1)).aestronglyMeasurable 1
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hζ01 y).1 _)]
    exact Real.rpow_le_one (hζ01 y).1 (hζ01 y).2 (sub_nonneg.mpr hq)
  apply MemLp.ae_eq _ (((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hζ μ).2.norm.const_mul q).smul hz)
  filter_upwards with y
  simp only [smul_eq_mul,Pi.mul_apply]
  ring

/-- Original source/cutoff inactive-cap errors at caps j+1 are integrable and
converge to zero. The error does not depend on the auxiliary time multiplier. -/
private theorem Raw.IsWeakSupersolutionOn.source_inactive_cap_tail {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q) (k : ℝ) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    let T := fun j : ℕ => {y | (j:ℝ)+1 ≤ max (k-u y) 0}.indicator
      (fun y => ((j:ℝ)+1)*‖PParabolic.Equation.pFlux p (G y)‖*
        ‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖)
    (∀ j, Integrable (T j) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
      Tendsto (fun j => ∫ y, T j y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) atTop (𝓝 0) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  have hD := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR
  have hE := hu.1.2.2 D hD.1 hD.2 a b hab hQ
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hD.2.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have ht := inactive_cap_flux_tendsto_zero p (fun y => max (k-u y) 0) G
    (fun y => q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height p hE.value_memLp k) hE.gradient_memLp
    (memLp_lower_cutoff_coefficient hζ hζ01 q (p.one_lt.le.trans hq) _)
  refine ⟨fun j => ?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using ht.1 (j+1)
  · simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using ht.2.comp (tendsto_add_atTop_nat 1)
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Active absorption leaves the complete nonnegative inactive-cap flux.
The same p,q constant works in every physical Hilbert dimension. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_capped_flux_absorption_constant (p : PParabolic.Exponent) (q : ℝ) (hq : p.val ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G d : PParabolic.HilbertVec n) (k r M z θ : ℝ),
      0 < M → 0 ≤ z → 0 ≤ θ → θ ≤ 1 →
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)*(θ*q*z^(q-1))*inner ℝ (PParabolic.Equation.pFlux p G) d ≤
        (1/2:ℝ)*(if k-M < r ∧ r < k then ‖G‖^p.val else 0)*(z^q*θ)+
        C*(max (k-r) 0)^p.val*z^(q-p.val)*‖d‖^p.val*θ+
        (if M ≤ max (k-r) 0 then M*‖PParabolic.Equation.pFlux p G‖*‖q*z^(q-1)*‖d‖‖ else 0) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p q hq
  refine ⟨C,hC,?_⟩
  intro n G d k r M z θ hM hz hθ hθ1
  have hq0 : 0 ≤ q := (p.pos.trans_le hq).le
  have hzpow := Real.rpow_nonneg hz (q-1)
  have hw : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) := le_min hM.le (le_max_right _ _)
  have hcross := mul_le_mul_of_nonneg_left (real_inner_le_norm (PParabolic.Equation.pFlux p G) d)
    (mul_nonneg hw (mul_nonneg (mul_nonneg hθ hq0) hzpow))
  have herror : 0 ≤ C*(max (k-r) 0)^p.val*z^(q-p.val)*‖d‖^p.val*θ := by positivity
  by_cases hband : k-M < r ∧ r < k
  · have hkw : 0 < k-r := sub_pos.mpr hband.2
    have hkm : k-r < M := by linarith only [hband.1]
    have hnotail : ¬ M ≤ max (k-r) 0 := by rw [max_eq_left hkw.le]; exact not_le.mpr hkm
    rw [if_pos hband,if_neg hnotail,add_zero]
    have hcap : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)=max (k-r) 0 :=
      min_eq_right (by rw [max_eq_left hkw.le]; exact hkm.le)
    rw [hcap]
    rw [hcap,PParabolic.Equation.Internal.norm_pFlux] at hcross
    have hy := mul_le_mul_of_nonneg_right
      (hY (max (k-r) 0) ‖G‖ z ‖d‖ (le_max_right _ _) (norm_nonneg _) hz (norm_nonneg _)) hθ
    calc
      _ ≤ max (k-r) 0*(θ*q*z^(q-1))*(‖G‖^(p.val-1)*‖d‖) := hcross
      _ = (q*max (k-r) 0*‖G‖^(p.val-1)*z^(q-1)*‖d‖)*θ := by ring
      _ ≤ ((1/2:ℝ)*z^q*‖G‖^p.val+C*(max (k-r) 0)^p.val*z^(q-p.val)*‖d‖^p.val)*θ := hy
      _ = _ := by ring
  · rw [if_neg hband, mul_zero,zero_mul,zero_add]
    by_cases ht : M ≤ max (k-r) 0
    · rw [if_pos ht]
      have hc : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)=M := min_eq_left ht
      have hb0 : 0 ≤ q*z^(q-1)*‖d‖ := by positivity
      have heq : M*(θ*q*z^(q-1))*(‖PParabolic.Equation.pFlux p G‖*‖d‖)=
          θ*(M*‖PParabolic.Equation.pFlux p G‖*‖q*z^(q-1)*‖d‖‖) := by
        rw [Real.norm_eq_abs,abs_of_nonneg hb0]; ring
      rw [hc]
      rw [hc,heq] at hcross
      exact hcross.trans ((mul_le_of_le_one_left (by positivity) hθ1).trans (le_add_of_nonneg_left herror))
    · rw [if_neg ht,add_zero]
      have hz0 : max (k-r) 0=0 := by
        by_contra hne
        have hp : 0 < max (k-r) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
        have hkr : r < k := by
          by_contra hr
          rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hr))] at hp
          exact (lt_irrefl 0) hp
        have hlt : k-r < M := (le_max_left _ _).trans_lt (lt_of_not_ge ht)
        exact hband ⟨by linarith only [hlt],hkr⟩
      have hc : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)=0 := by
        change min M (max (k-r) 0)=0
        rw [hz0,min_eq_right hM.le]
      rw [hc,zero_mul,zero_mul]
      exact herror
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Unit-interval Lipschitz cutoff powers are actually bounded in L-infinity,
including the zero exponent in the q=p spatial error. -/
private theorem memLp_unit_cutoff_power {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (μ : Measure (PParabolic.Space n × ℝ)) : MemLp (fun y => zeta y^s) ∞ μ := by
  apply memLp_top_of_bound (hζ.continuous.aemeasurable.pow_const s).aestronglyMeasurable 1
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hζ01 y).1 _)]
  exact Real.rpow_le_one (hζ01 y).1 (hζ01 y).2 hs

/-- Every genuine finite-cap time term and the uncapped spatial Young error
are integrable from original Lp, without square-integrability of the source. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.lower_cutoff_energy_terms {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hb : Bornology.IsBounded D)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
    (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) (k M : ℝ) (hM : 0 < M) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q*deriv θ y.2)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => (max (k-u y) 0)^p.val*zeta y^(q-p.val)*
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hq0 : 0 ≤ q := (p.pos.trans_le hq).le
  have hq1 : 0 ≤ q-1 := sub_nonneg.mpr (p.one_lt.le.trans hq)
  have hz0 := Wiener.LocalEnergy.Weak.memLp_unit_cutoff_power hζ hζ01 q hq0 μ
  have hz1 := Wiener.LocalEnergy.Weak.memLp_unit_cutoff_power hζ hζ01 (q-1) hq1 μ
  have hzp := Wiener.LocalEnergy.Weak.memLp_unit_cutoff_power hζ hζ01 (q-p.val) (sub_nonneg.mpr hq) μ
  have htm : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ μ := by
    apply memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable 1
    filter_upwards with y
    change ‖θ y.2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 y.2).1]
    exact (hθ01 y.2).2
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcθ hθ one_ne_zero
  have htd : MemLp (fun y : PParabolic.Space n × ℝ => deriv θ y.2) ∞ μ := by
    apply memLp_top_of_bound ((measurable_deriv θ).comp measurable_snd).aestronglyMeasurable (C:ℝ)
    filter_upwards with y
    exact norm_deriv_le_of_lipschitz hC
  have hfirst := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hζ μ
  have hEi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hE.value_memLp k M hM.le
  have hwp := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height p hE.value_memLp k).integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hwpi : Integrable (fun y => (max (k-u y) 0)^p.val) μ := by
    apply hwp.congr
    filter_upwards with y
    rw [p.q_toReal,Real.norm_of_nonneg (le_max_right _ _)]
  have hgp : MemLp (fun y => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val) ∞ μ := by
    simpa only [p.q_toReal,ENNReal.top_div_of_ne_top p.q_lt_top.ne] using
      hfirst.2.norm_rpow_div (q := p.q) (Or.inl ENNReal.top_ne_zero) p.q_lt_top.ne
  refine ⟨?_,?_,?_⟩
  · apply ((hEi.smul_of_top_right hz0).smul_of_top_right htd).congr
    filter_upwards with y
    change deriv θ y.2*(zeta y^q*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)) = _
    ring
  · apply ((((hEi.smul_of_top_right htm).const_mul q).smul_of_top_right hz1).smul_of_top_right hfirst.1).congr
    filter_upwards with y
    change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y*(zeta y^(q-1)*(q*(θ y.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)))) = _
    ring
  · apply (((hwpi.smul_of_top_right hzp).smul_of_top_right hgp).smul_of_top_right htm).congr
    filter_upwards with y
    change θ y.2*(‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*(zeta y^(q-p.val)*(max (k-u y) 0)^p.val)) = _
    ring

/-- The signed inactive cutoff flux is uniformly bounded by the actual
nonnegative tail, independently of every unit-interval time multiplier. -/
private theorem inactive_cutoff_flux_bound {n : ℕ} (p : PParabolic.Exponent) (q M w z θ : ℝ)
    (G d : PParabolic.HilbertVec n) (hM : 0 ≤ M) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |(if M ≤ w then M else 0)*(θ*q*z^(q-1))*inner ℝ (PParabolic.Equation.pFlux p G) d| ≤
      if M ≤ w then M*‖PParabolic.Equation.pFlux p G‖*‖q*z^(q-1)*‖d‖‖ else 0 := by
  by_cases ht : M ≤ w
  · rw [if_pos ht,if_pos ht,abs_mul,abs_of_nonneg (mul_nonneg hM
      (mul_nonneg (mul_nonneg hθ0 hq) (Real.rpow_nonneg hz _)))]
    calc
      _ ≤ (M*(θ*q*z^(q-1)))*(‖PParabolic.Equation.pFlux p G‖*‖d‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = θ*(M*‖PParabolic.Equation.pFlux p G‖*‖q*z^(q-1)*‖d‖‖) := by
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hθ1
  · simp only [if_neg ht,zero_mul,abs_zero,le_refl]
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Every finite inactive-cap error is dominated by the genuine original
height/flux Holder product; no weighted energy finiteness is used. -/
private theorem inactive_cap_flux_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (w : α → ℝ) (G : α → PParabolic.HilbertVec n)
    (B : α → ℝ) (hw : MemLp w p.q μ) (hG : MemLp G p.q μ) (hB : MemLp B ∞ μ)
    (M : ℝ) (hM : 0 ≤ M) :
    Integrable (fun y => if M ≤ w y then M*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖ else 0) μ := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hflux : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hG
  have hi := (hw.norm.integrable_mul hflux.norm).smul_of_top_right hB.norm
  have hs : NullMeasurableSet {y | M ≤ w y} μ :=
    nullMeasurableSet_le aemeasurable_const hw.aestronglyMeasurable.aemeasurable
  have hm : AEStronglyMeasurable
      (fun y => if M ≤ w y then M*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖ else 0) μ := by
    apply (((hflux.aestronglyMeasurable.norm.const_mul M).mul hB.aestronglyMeasurable.norm).indicator₀
      hs).congr
    filter_upwards with y
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,Pi.mul_apply]
  apply hi.mono' hm
  filter_upwards with y
  change ‖if M ≤ w y then M*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖ else 0‖ ≤
    ‖B y‖*(‖w y‖*‖PParabolic.Equation.pFlux p (G y)‖)
  by_cases hy : M ≤ w y
  · rw [if_pos hy,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ ‖w y‖*‖PParabolic.Equation.pFlux p (G y)‖*‖B y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hy.trans (le_abs_self _)) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · rw [if_neg hy,norm_zero]
    positivity

/-- Finite-cap energy distribution inequality. Young is used only on
the active band; the complete nonnegative inactive error is still present.
The positive constant depends only on p,q, before all source data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_cutoff_capped_energy_constant (p : PParabolic.Exponent) (q : ℝ) (hq : p.val ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (R a b : ℝ), 0 < R → a < b →
      closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
      ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) → ∀ (k M : ℝ), 0 < M →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let P := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q*deriv θ y.2
      let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
      let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*(zeta y^q*θ y.2)
      let S := fun y => (max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
      let E := fun y => if M ≤ max (k-u y) 0 then
        M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0
      Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable E (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (1/2:ℝ)*(∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
        C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, E y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_capped_flux_absorption_constant p q hq
  refine ⟨C,hC,?_⟩
  intro n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ θ hθ hcθ hsθ hθ01 k M hM
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let P := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q*deriv θ y.2
  let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
  let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*(zeta y^q*θ y.2)
  let S := fun y => (max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
  let E := fun y => if M ≤ max (k-u y) 0 then
    M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0
  let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*q*zeta y^(q-1))*
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
  have hD := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR
  have hb : Bornology.IsBounded D := hD.2.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD.1 hD.2 a b hab hQ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  obtain ⟨hP,hT,hS⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.lower_cutoff_energy_terms (hE := hE) hb zeta L hζ hζ01 q hq θ hθ hcθ hθ01 k M hM)
  have htail : Integrable E μ := Wiener.LocalEnergy.Weak.inactive_cap_flux_integrable p (fun y => max (k-u y) 0) G
    (fun y => q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height p hE.value_memLp k) hE.gradient_memLp
    (Wiener.LocalEnergy.Weak.memLp_lower_cutoff_coefficient hζ hζ01 q (p.one_lt.le.trans hq) μ) M hM.le
  have hpde := (PParabolic.IsWeakSupersolutionWith.Internal.source_cutoff_capped_distribution (hu := hu) hU R a b hR hab hQ
    zeta L hζ hζ01 hsζ q hq θ hθ hcθ hsθ hθ01 k M hM)
  have hA : Integrable A μ := hpde.2.1
  have hX : Integrable X μ := hpde.2.2.1
  have htime : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(zeta y^q*deriv θ y.2+
      (θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)) = (fun y => P y+T y) := by
    funext y
    dsimp only [P,T]
    ring
  have hpde' : (∫ y, A y ∂μ) ≤ (∫ y, P y ∂μ)+(∫ y, T y ∂μ)+(∫ y, X y ∂μ) := by
    have ht := hpde.2.2.2
    rw [htime,integral_add hP hT] at ht
    exact ht
  have hbound : (∫ y, X y ∂μ) ≤ (1/2:ℝ)*(∫ y, A y ∂μ)+
      C*(∫ y, S y ∂μ)+(∫ y, E y ∂μ) := by
    have hbnd : ∀ᵐ y ∂μ, X y ≤ (1/2:ℝ)*A y+C*S y+E y := by
      filter_upwards with y
      simpa only [X,A,S,E,mul_assoc] using hY n (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y) k (u y) M (zeta y) (θ y.2)
        hM (hζ01 y).1 (hθ01 y.2).1 (hθ01 y.2).2
    have hh : Integrable (fun y => (1/2:ℝ)*A y) μ := hA.const_mul _
    have hcs : Integrable (fun y => C*S y) μ := hS.const_mul C
    have hi := integral_mono_ae hX ((hh.add hcs).add htail) hbnd
    have hsum1 := integral_add (hh.add hcs) htail
    have hsum2 := integral_add hh hcs
    simp only [Pi.add_apply] at hi hsum1 hsum2
    rw [hsum1,hsum2,integral_const_mul,integral_const_mul] at hi
    exact hi
  refine ⟨hP,hT,hA,hS,htail,?_⟩
  change (1/2:ℝ)*(∫ y, A y ∂μ) ≤ (∫ y, P y ∂μ)+(∫ y, T y ∂μ)+
    C*(∫ y, S y ∂μ)+(∫ y, E y ∂μ)
  linarith only [hpde',hbound]
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The full ORIGINAL inactive spatial cutoff flux tends to zero, uniformly
in every measurable unit-interval time multiplier. The domination and all
integrabilities are derived from the original source/cutoff data. -/
private theorem Raw.IsWeakSupersolutionOn.source_inactive_cutoff_flux_control {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q) (k : ℝ) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    let E := fun j : ℕ => fun y => if (j:ℝ)+1 ≤ max (k-u y) 0 then
      ((j:ℝ)+1)*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0
    (∀ j, Integrable (E j) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    Tendsto (fun j => ∫ y, E j y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) atTop (𝓝 0) ∧
    ∀ (j : ℕ) (θ : ℝ → ℝ), Measurable θ → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      let X := fun y => (if (j:ℝ)+1 ≤ max (k-u y) 0 then (j:ℝ)+1 else 0)*
        (θ y.2*q*zeta y^(q-1))*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
      Integrable X (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      |∫ y, X y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b| ≤ ∫ y, E j y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let E := fun j : ℕ => fun y => if (j:ℝ)+1 ≤ max (k-u y) 0 then
    ((j:ℝ)+1)*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0
  have ht := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_inactive_cap_tail (hu := hu) R a b hR hab hQ zeta L hζ hζ01 q hq k)
  have hEi : ∀ j, Integrable (E j) μ := by
    intro j
    exact ht.1 j
  have hEt : Tendsto (fun j => ∫ y, E j y ∂μ) atTop (𝓝 0) := by
    simpa only [Set.indicator_apply,Set.mem_ofPred_eq] using ht.2
  refine ⟨hEi,hEt,?_⟩
  intro j θ hθ hθ01
  let X := fun y => (if (j:ℝ)+1 ≤ max (k-u y) 0 then (j:ℝ)+1 else 0)*
    (θ y.2*q*zeta y^(q-1))*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
  have hD := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR
  have hE := hu.1.2.2 D hD.1 hD.2 a b hab hQ
  have hw : AEMeasurable (fun y => max (k-u y) 0) μ :=
    (aemeasurable_const.sub hE.value_memLp.aestronglyMeasurable.aemeasurable).max aemeasurable_const
  have hm : AEStronglyMeasurable (fun y => if (j:ℝ)+1 ≤ max (k-u y) 0 then (j:ℝ)+1 else 0) μ := by
    have hs : NullMeasurableSet {y | (j:ℝ)+1 ≤ max (k-u y) 0} μ :=
      nullMeasurableSet_le aemeasurable_const hw
    apply ((aestronglyMeasurable_const : AEStronglyMeasurable
      (fun _ : PParabolic.Space n × ℝ => (j:ℝ)+1) μ).indicator₀ hs).congr
    filter_upwards with y
    simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  have hflux : AEStronglyMeasurable (fun y => PParabolic.Equation.pFlux p (G y)) μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).aestronglyMeasurable
  have hg := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hζ μ).2.aestronglyMeasurable
  have hXm : AEStronglyMeasurable X μ :=
    (hm.mul (((hθ.comp measurable_snd).aestronglyMeasurable.mul_const q).mul
      (hζ.continuous.aemeasurable.pow_const (q-1)).aestronglyMeasurable)).mul (hflux.inner hg)
  have hbnd : ∀ᵐ y ∂μ, ‖X y‖ ≤ E j y := by
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact inactive_cutoff_flux_bound p q ((j:ℝ)+1) (max (k-u y) 0) (zeta y) (θ y.2)
      (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y) (by positivity) (p.pos.trans_le hq).le
      (hζ01 y).1 (hθ01 y.2).1 (hθ01 y.2).2
  refine ⟨(hEi j).mono' hXm hbnd,?_⟩
  exact (Real.norm_eq_abs _).symm ▸ norm_integral_le_of_norm_le (hEi j) hbnd
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Even cap-dependent time multipliers have vanishing ORIGINAL inactive
cutoff flux. Uniform domination was proved from source data, not assumed. -/
private theorem Raw.IsWeakSupersolutionOn.source_inactive_cutoff_flux_tendsto_zero {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q) (k : ℝ)
    (θ : ℕ → ℝ → ℝ) (hθ : ∀ j, Measurable (θ j))
    (hθ01 : ∀ j t, 0 ≤ θ j t ∧ θ j t ≤ 1) :
    Tendsto (fun j : ℕ => ∫ y,
      (if (j:ℝ)+1 ≤ max (k-u y) 0 then (j:ℝ)+1 else 0)*
        (θ j y.2*q*zeta y^(q-1))*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) atTop (𝓝 0) := by
  have hc := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_inactive_cutoff_flux_control (hu := hu) R a b hR hab hQ zeta L hζ hζ01 q hq k)
  apply squeeze_zero_norm _ hc.2.1
  intro j
  rw [Real.norm_eq_abs]
  exact (hc.2.2 j (θ j) (hθ j) (hθ01 j)).2
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Actual original-source finite-cap coefficients are globally L1 on the
original finite cylinder, before any auxiliary temporal test is chosen. -/
private theorem HasEnergyOn.capped_energy_coefficients_integrable {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q)
    (k M : ℝ) (hM : 0 < M) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => (max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => if M ≤ max (k-u y) 0 then
      M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hzq := memLp_unit_cutoff_power hζ hζ01 q (p.pos.trans_le hq).le μ
  have hz1 := memLp_unit_cutoff_power hζ hζ01 (q-1) (sub_nonneg.mpr (p.one_lt.le.trans hq)) μ
  have hzp := memLp_unit_cutoff_power hζ hζ01 (q-p.val) (sub_nonneg.mpr hq) μ
  have hEi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hE.value_memLp k M hM.le
  have hAi := ((Wiener.LocalEnergy.Weak.HasEnergyOn.capped_distribution_coefficients (hE := hE) hD hb k M hM)).2.1
  have hfirst := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hζ μ
  have hgp : MemLp (fun y => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val) ∞ μ := by
    simpa only [p.q_toReal,ENNReal.top_div_of_ne_top p.q_lt_top.ne] using
      hfirst.2.norm_rpow_div (q := p.q) (Or.inl ENNReal.top_ne_zero) p.q_lt_top.ne
  have hwp := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height p hE.value_memLp k).integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hwpi : Integrable (fun y => (max (k-u y) 0)^p.val) μ := by
    apply hwp.congr
    filter_upwards with y
    rw [p.q_toReal,Real.norm_of_nonneg (le_max_right _ _)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (hEi.smul_of_top_right hzq).congr
    filter_upwards with y
    exact mul_comm _ _
  · apply (hAi.smul_of_top_right hzq).congr
    filter_upwards with y
    exact mul_comm _ _
  · apply (((hEi.const_mul q).smul_of_top_right hz1).smul_of_top_right hfirst.1.norm).congr
    filter_upwards with y
    change ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y‖*(zeta y^(q-1)*(q*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y))) = _
    rw [Real.norm_eq_abs]
    ring
  · apply ((hwpi.smul_of_top_right hzp).smul_of_top_right hgp).congr
    filter_upwards with y
    change ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*(zeta y^(q-p.val)*(max (k-u y) 0)^p.val) = _
    ring
  · exact inactive_cap_flux_integrable p (fun y => max (k-u y) 0) G
      (fun y => q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height p hE.value_memLp k) hE.gradient_memLp
      (memLp_lower_cutoff_coefficient hζ hζ01 q (p.one_lt.le.trans hq) μ) M hM.le

/-- Bottom vanishing is a consequence of the actual global Lipschitz cutoff,
without any temporal regularity or trace assertion about the original source. -/
private theorem source_cutoff_le_bottom_distance {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) (a : ℝ) (hbottom : ∀ x, zeta (x,a)=0)
    (x : PParabolic.Space n) (t : ℝ) (ht : a ≤ t) : zeta (x,t) ≤ (L:ℝ)*(t-a) := by
  have hd := hζ.dist_le_mul (x,t) (x,a)
  rw [hbottom,Real.dist_eq,sub_zero,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,
    Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)] at hd
  exact (le_abs_self _).trans hd
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Retain the temporal multiplier on the inactive cap error. This is the
previous pointwise absorption at multiplier one, scaled by the actual theta. -/
private theorem exists_capped_flux_weighted_absorption_constant (p : PParabolic.Exponent) (q : ℝ) (hq : p.val ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G d : PParabolic.HilbertVec n) (k r M z θ : ℝ),
      0 < M → 0 ≤ z → 0 ≤ θ →
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)*(θ*q*z^(q-1))*inner ℝ (PParabolic.Equation.pFlux p G) d ≤
        ((1/2:ℝ)*(if k-M < r ∧ r < k then ‖G‖^p.val else 0)*z^q+
        C*(max (k-r) 0)^p.val*z^(q-p.val)*‖d‖^p.val+
        (if M ≤ max (k-r) 0 then M*‖PParabolic.Equation.pFlux p G‖*‖q*z^(q-1)*‖d‖‖ else 0))*θ := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_capped_flux_absorption_constant p q hq
  refine ⟨C,hC,?_⟩
  intro n G d k r M z θ hM hz hθ
  have h := mul_le_mul_of_nonneg_right (hY n G d k r M z 1 hM hz zero_le_one le_rfl) hθ
  simp only [one_mul,mul_one] at h
  calc
    _ = (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)*(q*z^(q-1))*inner ℝ (PParabolic.Equation.pFlux p G) d)*θ := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Genuine Fubini transport for an actual bounded temporal multiplier. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (θ : ℝ → ℝ) (hθ : Measurable θ) (B : ℝ) (hB : ∀ t, ‖θ t‖ ≤ B) :
    Integrable (fun y => f y*θ y.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun t => (∫ x in D, f (x,t))*θ t) (volume.restrict (Ioo a b)) ∧
    (∫ y, f y*θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ t in Ioo a b, (∫ x in D, f (x,t))*θ t := by
  have hm : MemLp (fun y : PParabolic.Space n × ℝ => θ y.2) ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    memLp_top_of_bound (hθ.comp measurable_snd).aestronglyMeasurable B
      (Eventually.of_forall fun y => hB y.2)
  have hi : Integrable (fun y => f y*θ y.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply (hf.smul_of_top_right hm).congr
    filter_upwards with y
    exact mul_comm _ _
  refine ⟨hi,?_,?_⟩
  · apply hi.integral_prod_right.congr
    filter_upwards with t
    exact integral_mul_const _ _
  change (∫ y, f y*θ y.2 ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with t
  exact integral_mul_const _ _

/-- A true original scalar capped-energy profile, together with the original
AE spatial slice integrability. No every-time source trace is asserted. -/
private theorem HasEnergyOn.capped_spatial_profiles {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q)
    (k M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C) :
    let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
    let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
    let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
      C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
      (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
    let F := fun t => ∫ x in D, f (x,t)
    let K := fun t => ∫ x in D, g (x,t)
    let H := fun t => ∫ x in D, r (x,t)
    Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
    Integrable H (volume.restrict (Ioo a b)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), Integrable (fun x => f (x,t)) (volume.restrict D) ∧
      Integrable (fun x => g (x,t)) (volume.restrict D) ∧ Integrable (fun x => r (x,t)) (volume.restrict D)) ∧
    (∀ t, 0 ≤ F t ∧ 0 ≤ K t ∧ 0 ≤ H t) := by
  let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
  let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
  let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
      C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
      (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
  obtain ⟨hf,ha,ht,hs,he⟩ := (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_energy_coefficients_integrable (hE := hE) hD hb zeta L hζ hζ01 q hq k M hM)
  have hg : Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply (ha.const_mul (1/2:ℝ)).congr
    filter_upwards with y
    dsimp only [g]
    ring
  have hr : Integrable r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply ((ht.add (hs.const_mul C)).add he).congr
    filter_upwards with y
    dsimp only [r]
    simp only [Pi.add_apply]
    ring
  refine ⟨hf,hg,hr,hf.integral_prod_right,hg.integral_prod_right,hr.integral_prod_right,?_,?_⟩
  · filter_upwards [hf.prod_left_ae,hg.prod_left_ae,hr.prod_left_ae] with t ht1 ht2 ht3
    exact ⟨ht1,ht2,ht3⟩
  · intro t
    have hq0 : 0 ≤ q := (p.pos.trans_le hq).le
    have hf0 (y) : 0 ≤ f y := mul_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM.le _) (Real.rpow_nonneg (hζ01 y).1 _)
    have hg0 (y) : 0 ≤ g y := by
      have hz := (hζ01 y).1
      dsimp only [g]
      split_ifs <;> positivity
    have hr0 (y) : 0 ≤ r y := by
      have hEm := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM.le (k-u y)
      have hz := (hζ01 y).1
      dsimp only [r]
      split_ifs <;> positivity
    exact ⟨integral_nonneg fun x => hf0 (x,t),integral_nonneg fun x => hg0 (x,t),
      integral_nonneg fun x => hr0 (x,t)⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- A quantitative original bottom-collar bound. The source height has only
its actual Lp membership; no endpoint slice is evaluated. -/
private theorem capped_bottom_collar_bound {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hb : Bornology.IsBounded D) (hu : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (hbottom : ∀ x, zeta (x,a)=0)
    (q : ℝ) (hq : 1 < q) (k M : ℝ) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
    let F := fun t => ∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u (x,t))*zeta (x,t)^q
    0 ≤ ε⁻¹*(∫ t in Ioo a (a+ε), F t ∂volume.restrict (Ioo a b)) ∧
    ε⁻¹*(∫ t in Ioo a (a+ε), F t ∂volume.restrict (Ioo a b)) ≤
      M*(L:ℝ)^q*ε^(q-1)*(∫ y, |k-u y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let ν := volume.restrict (Ioo a b)
  let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
  let s : Set (PParabolic.Space n × ℝ) := Prod.snd ⁻¹' Ioo a (a+ε)
  let c := s.indicator f
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hEi := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hu k M hM.le
  have hf : Integrable f μ := by
    apply (hEi.smul_of_top_right (memLp_unit_cutoff_power hζ hζ01 q (zero_lt_one.trans hq).le μ)).congr
    filter_upwards with y
    exact mul_comm _ _
  have hc : Integrable c μ := hf.indicator (measurableSet_Ioo.preimage measurable_snd)
  have hheight : Integrable (fun y => |k-u y|) μ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((integrable_const k).sub (hu.integrable p.q_one_lt.le)).norm
  have heq : (∫ y, c y ∂μ) =
      ∫ t in Ioo a (a+ε), (∫ x in D, f (x,t)) ∂ν := by
    change (∫ y, c y ∂(volume.restrict D).prod ν) = _
    rw [integral_prod_symm _ hc]
    rw [← integral_indicator (μ := ν) (s := Ioo a (a+ε))
      (f := fun t => ∫ x in D, f (x,t)) measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioo a (a+ε)
    · rw [Set.indicator_of_mem ht]
      apply integral_congr_ae
      filter_upwards with x
      exact Set.indicator_of_mem (s := s) (a := (x,t)) ht f
    · rw [Set.indicator_of_notMem ht]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      exact Set.indicator_of_notMem (s := s) (a := (x,t)) ht f
  have hnonneg (y) : 0 ≤ c y := by
    apply Set.indicator_nonneg
    intro z _
    exact mul_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM.le _) (Real.rpow_nonneg (hζ01 z).1 _)
  have hbnd : ∀ᵐ y ∂μ, c y ≤ (M*((L:ℝ)*ε)^q)*|k-u y| := by
    filter_upwards with y
    change s.indicator f y ≤ _
    by_cases hy : y ∈ s
    · have htime : a < y.2 ∧ y.2 < a+ε := hy
      have hzle : zeta y ≤ (L:ℝ)*ε :=
        (source_cutoff_le_bottom_distance hζ a hbottom y.1 y.2 htime.1.le).trans
          (mul_le_mul_of_nonneg_left (by linarith only [htime.2]) (NNReal.coe_nonneg L))
      have he : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y) ≤ M*|k-u y| :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear hM.le _).trans
          (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hM.le)
      rw [Set.indicator_of_mem hy]
      change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q ≤ _
      calc
        _ ≤ (M*|k-u y|)*((L:ℝ)*ε)^q :=
          mul_le_mul he (Real.rpow_le_rpow (hζ01 y).1 hzle (zero_lt_one.trans hq).le)
            (Real.rpow_nonneg (hζ01 y).1 _) (mul_nonneg hM.le (abs_nonneg _))
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hy]
      positivity
  have hi := integral_mono_ae hc (hheight.const_mul (M*((L:ℝ)*ε)^q)) hbnd
  rw [integral_const_mul] at hi
  have havg := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hε.le)
  have hscale : ε⁻¹*((M*((L:ℝ)*ε)^q)*(∫ y, |k-u y| ∂μ)) =
      M*(L:ℝ)^q*ε^(q-1)*(∫ y, |k-u y| ∂μ) := by
    rw [Real.mul_rpow (NNReal.coe_nonneg L) hε.le,Real.rpow_sub hε,
      Real.rpow_one]
    ring
  rw [hscale] at havg
  refine ⟨?_,?_⟩
  · change 0 ≤ ε⁻¹*(∫ t in Ioo a (a+ε), (∫ x in D, f (x,t)) ∂ν)
    rw [← heq]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg hnonneg)
  · change ε⁻¹*(∫ t in Ioo a (a+ε), (∫ x in D, f (x,t)) ∂ν) ≤ _
    rw [← heq]
    exact havg

/-- The actual original capped energy has vanishing normalized bottom
collars. This produces the zero-bottom passage without an endpoint trace. -/
private theorem tendsto_capped_bottom_collar {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hb : Bornology.IsBounded D) (hu : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (hbottom : ∀ x, zeta (x,a)=0)
    (q : ℝ) (hq : 1 < q) (k M : ℝ) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => ε⁻¹*(∫ t in Ioo a (a+ε),
      (∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u (x,t))*zeta (x,t)^q)
        ∂volume.restrict (Ioo a b))) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < q-1 := sub_pos.mpr hq
  have he : Tendsto (fun ε : ℝ => ε^(q-1)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa only [Real.zero_rpow hp.ne'] using
      ((Real.continuousAt_rpow_const (0:ℝ) (q-1) (Or.inr hp.le)).continuousWithinAt
        (s := Ioi (0:ℝ))).tendsto
  have hlim := ((tendsto_const_nhds (x := M*(L:ℝ)^q)).mul he).mul_const
    (∫ y, |k-u y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)
  have hlim' : Tendsto (fun ε : ℝ => M*(L:ℝ)^q*ε^(q-1)*
      (∫ y, |k-u y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using hlim
  apply squeeze_zero' _ _ hlim'
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (capped_bottom_collar_bound hb hu zeta L hζ hζ01 hbottom q hq k M hM ε hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (capped_bottom_collar_bound hb hu zeta L hζ hζ01 hbottom q hq k M hM ε hε).2
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Original scalar profiles satisfy the actual weak energy inequality and
have vanishing bottom collars. Every L1 class and AE slice assertion is
produced from the same original source; no trace or good time is supplied. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_scalar_distribution_constant (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (R a b : ℝ), 0 < R → a < b →
      closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
      (∀ x, zeta (x,a)=0) → ∀ (k M : ℝ), 0 < M →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
      let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
      let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
        C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
        (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
      let F := fun t => ∫ x in D, f (x,t)
      let K := fun t => ∫ x in D, g (x,t)
      let H := fun t => ∫ x in D, r (x,t)
      Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
      Integrable H (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), Integrable (fun x => f (x,t)) (volume.restrict D) ∧
        Integrable (fun x => g (x,t)) (volume.restrict D) ∧ Integrable (fun x => r (x,t)) (volume.restrict D)) ∧
      (∀ t, 0 ≤ F t ∧ 0 ≤ K t ∧ 0 ≤ H t) ∧
      Tendsto (fun ε : ℝ => ε⁻¹*(∫ t in Ioo a (a+ε), F t ∂volume.restrict (Ioo a b)))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      Integrable (fun t => F t*deriv θ t) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => K t*θ t) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => H t*θ t) (volume.restrict (Ioo a b)) ∧
      (∫ t in Ioo a b, K t*θ t) ≤ (∫ t in Ioo a b, F t*deriv θ t)+∫ t in Ioo a b, H t*θ t := by
  have hqp : p.val ≤ q := (le_max_left _ _).trans hq
  have hq1 : 1 < q := p.one_lt.trans_le hqp
  obtain ⟨C,hC,hY⟩ := Wiener.LocalEnergy.Weak.exists_capped_flux_weighted_absorption_constant p q hqp
  refine ⟨C,hC,?_⟩
  intro n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ hbottom k M hM
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
  let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
  let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
        C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
        (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
  have hD := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR
  have hb : Bornology.IsBounded D := hD.2.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD.1 hD.2 a b hab hQ
  obtain ⟨hf,hg,hr,hF,hK,hH,hgood,hpos⟩ :=
    (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_spatial_profiles (hE := hE) hD.1 hb zeta L hζ hζ01 q hqp k M C hM hC.le)
  refine ⟨hF,hK,hH,hgood,hpos,?_,?_⟩
  · exact Wiener.LocalEnergy.Weak.tendsto_capped_bottom_collar hb hE.value_memLp zeta L hζ hζ01 hbottom q hq1 k M hM
  intro θ hθ hcθ hsθ hθ01
  obtain ⟨B,hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcθ hθ one_ne_zero
  have hθnorm (t) : ‖θ t‖ ≤ (1:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 t).1]
    exact (hθ01 t).2
  have hfp := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul D a b f hf (deriv θ) (measurable_deriv θ) B
    (fun _ => norm_deriv_le_of_lipschitz hB)
  have hkp := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul D a b g hg θ hθ.continuous.measurable 1 hθnorm
  have hhp := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul D a b r hr θ hθ.continuous.measurable 1 hθnorm
  let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
  let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*q*zeta y^(q-1))*
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
  let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*(zeta y^q*θ y.2)
  have hpde := (PParabolic.IsWeakSupersolutionWith.Internal.source_cutoff_capped_distribution (hu := hu) hU R a b hR hab hQ
    zeta L hζ hζ01 hsζ q hqp θ hθ hcθ hsθ hθ01 k M hM)
  have hT : Integrable T μ :=
    ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.lower_cutoff_energy_terms (hE := hE) hb zeta L hζ hζ01 q hqp θ hθ hcθ hθ01 k M hM)).2.1
  have hX : Integrable X μ := hpde.2.2.1
  have htest : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(zeta y^q*deriv θ y.2+
      (θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)) =
      (fun y => f y*deriv θ y.2+T y) := by
    funext y
    dsimp only [f,T]
    ring
  have hprincipal : A = (fun y => g y*θ y.2+g y*θ y.2) := by
    funext y
    dsimp only [A,g]
    ring
  have hpde' : (∫ y, g y*θ y.2 ∂μ)+(∫ y, g y*θ y.2 ∂μ) ≤
      (∫ y, f y*deriv θ y.2 ∂μ)+(∫ y, T y ∂μ)+(∫ y, X y ∂μ) := by
    have hi := hpde.2.2.2
    change (∫ y, A y ∂μ) ≤ _ at hi
    rw [htest,integral_add hfp.1 hT,hprincipal,integral_add hkp.1 hkp.1] at hi
    exact hi
  have hbnd : ∀ᵐ y ∂μ, T y+X y ≤ g y*θ y.2+r y*θ y.2 := by
    filter_upwards with y
    have hcap0 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM.le (k-u y)
    have hz0 := (hζ01 y).1
    have hq0 := (p.pos.trans_le hqp).le
    have hθ0 := (hθ01 y.2).1
    have ht : T y ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)*θ y.2 := by
      calc
        _ = (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y := by dsimp only [T]; ring
        _ ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*θ y.2*q*zeta y^(q-1))*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ = _ := by ring
    have hx := hY n (G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y) k (u y) M (zeta y) (θ y.2) hM hz0 hθ0
    calc
      _ ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)*θ y.2+
        ((1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q+
          C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
          (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0))*θ y.2 := add_le_add ht hx
      _ = _ := by dsimp only [g,r]; ring
  have hmon := integral_mono_ae (hT.add hX) (hkp.1.add hhp.1) hbnd
  have heq1 := integral_add hT hX
  have heq2 := integral_add hkp.1 hhp.1
  simp only [Pi.add_apply] at heq1 heq2 hmon
  rw [heq1,heq2] at hmon
  have hresult : (∫ y, g y*θ y.2 ∂μ) ≤ (∫ y, f y*deriv θ y.2 ∂μ)+(∫ y, r y*θ y.2 ∂μ) := by
    linarith only [hpde',hmon]
  rw [hkp.2.2,hfp.2.2,hhp.2.2] at hresult
  exact ⟨hfp.2.1,hkp.2.1,hhp.2.1,hresult⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Honest L1 scalar data supply AE original prefix-derivative points. This
is a Lebesgue differentiation statement, not an assumed energy trace. -/
private theorem ae_hasDerivAt_scalar_prefix {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Integrable f (volume.restrict (Ioo a b))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t := by
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hf
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t ht htime
  exact ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self htime) a
    (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl,hab.le⟩)

/-- Every original prefix integral is genuine from L1 on the source interval. -/
private theorem scalar_prefix_integrable {f : ℝ → ℝ} {a b : ℝ}
    (hf : Integrable f (volume.restrict (Ioo a b))) {τ : ℝ} (hτ : τ ≤ b) :
    Integrable f (volume.restrict (Ioo a τ)) :=
  hf.mono_measure (Measure.restrict_mono_set volume fun _ hr => ⟨hr.1,hr.2.trans_le hτ⟩)

/-- Original supersolution data select actual AE terminal candidates at
which BOTH capped-energy and active-gradient spatial slices are integrable
and their actual scalar prefix derivatives have the original slice values.
This does not yet assert a terminal energy inequality. -/
private theorem Raw.IsWeakSupersolutionOn.source_capped_energy_good_times {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
    (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L zeta)
    (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) (q : ℝ) (hq : p.val ≤ q)
    (k M : ℝ) (hM : 0 < M) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
    let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
    let F := fun t => ∫ x in D, f (x,t)
    let K := fun t => ∫ x in D, g (x,t)
    (∀ τ ∈ Icc a b, Integrable F (volume.restrict (Ioo a τ)) ∧
      Integrable K (volume.restrict (Ioo a τ))) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      Integrable (fun x => f (x,t)) (volume.restrict D) ∧
      Integrable (fun x => g (x,t)) (volume.restrict D) ∧
      HasDerivAt (fun s => ∫ r in a..s, F r) (F t) t ∧
      HasDerivAt (fun s => ∫ r in a..s, K r) (K t) t) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  have hD := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR
  have hb : Bornology.IsBounded D := hD.2.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD.1 hD.2 a b hab hQ
  have hp := (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_spatial_profiles (hE := hE) hD.1 hb zeta L hζ hζ01 q hq k M 0 hM le_rfl)
  refine ⟨?_,?_⟩
  · intro τ hτ
    exact ⟨scalar_prefix_integrable hp.2.2.2.1 hτ.2,
      scalar_prefix_integrable hp.2.2.2.2.1 hτ.2⟩
  · filter_upwards [hp.2.2.2.2.2.2.1,
      ae_hasDerivAt_scalar_prefix hab hp.2.2.2.1,
      ae_hasDerivAt_scalar_prefix hab hp.2.2.2.2.1] with t ht htf htg
    exact ⟨ht.1,ht.2.1,htf,htg⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Literal positive smooth temporal window with an interior bottom collar
and an upper transition of width epsilon. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (a τ ε t : ℝ) : ℝ :=
  Real.smoothTransition (1+(τ-t)/ε)-Real.smoothTransition (1+(a+ε-t)/ε)

/-- The actual one-sided upper-endpoint kernel of the literal window. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε s : ℝ) : ℝ :=
  ε⁻¹*deriv Real.smoothTransition (1+s/ε)

private theorem smoothTransition_deriv_support :
    Function.support (deriv Real.smoothTransition) ⊆ Icc (0:ℝ) 1 := by
  intro t ht
  by_contra hmem
  by_cases hneg : t < 0
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
      filter_upwards [eventually_lt_nhds hneg] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    exact ht (by simpa only [deriv_const] using heq.deriv_eq)
  · have hpos : 1 < t := lt_of_not_ge (fun h => hmem ⟨le_of_not_gt hneg,h⟩)
    have heq : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => 1) := by
      filter_upwards [eventually_gt_nhds hpos] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    exact ht (by simpa only [deriv_const] using heq.deriv_eq)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff (ε : ℝ) :
    ContDiff ℝ ∞ (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε) := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)).2
  exact contDiff_const.mul (hd.comp (contDiff_const.add (contDiff_id.div_const ε)))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε s :=
  mul_nonneg (inv_nonneg.mpr hε.le) Real.smoothTransition.monotone.deriv_nonneg

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support {ε : ℝ} (hε : 0 < ε) :
    Function.support (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε) ⊆ Icc (-ε) 0 := by
  intro s hs
  have hd : deriv Real.smoothTransition (1+s/ε) ≠ 0 := right_ne_zero_of_mul hs
  have hh := Wiener.LocalEnergy.Weak.smoothTransition_deriv_support hd
  constructor
  · have h := (le_div_iff₀ hε).mp (show -1 ≤ s/ε by linarith only [hh.1])
    simpa only [neg_one_mul] using h
  · have hd : s/ε ≤ 0 := by linarith only [hh.2]
    simpa only [zero_mul] using (div_le_iff₀ hε).mp hd

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff (a τ ε : ℝ) :
    ContDiff ℝ ∞ (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.add ((contDiff_const.sub contDiff_id).div_const ε))).sub
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.add ((contDiff_const.sub contDiff_id).div_const ε)))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv (a τ ε t : ℝ) :
    deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) t =
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) := by
  have h1 : HasDerivAt (fun t : ℝ => 1+(τ-t)/ε) (-ε⁻¹) t := by
    have h := (hasDerivAt_const t 1).add (((hasDerivAt_const t τ).sub (hasDerivAt_id t)).div_const ε)
    change HasDerivAt (fun s : ℝ => 1+(τ-s)/ε) (0+(0-1)/ε) t at h
    simpa only [zero_sub,zero_add,neg_div,one_div] using h
  have h2 : HasDerivAt (fun t : ℝ => 1+(a+ε-t)/ε) (-ε⁻¹) t := by
    have h := (hasDerivAt_const t 1).add (((hasDerivAt_const t (a+ε)).sub (hasDerivAt_id t)).div_const ε)
    change HasDerivAt (fun s : ℝ => 1+(a+ε-s)/ε) (0+(0-1)/ε) t at h
    simpa only [zero_sub,zero_add,neg_div,one_div] using h
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := ((hS.differentiable (by simp) _).hasDerivAt.comp t h1).sub
    ((hS.differentiable (by simp) _).hasDerivAt.comp t h2)
  change HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) _ t at hd
  rw [hd.deriv]
  dsimp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel]
  ring

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval {a τ ε : ℝ} (hε : 0 < ε)
    (hgap : a+ε ≤ τ) (t : ℝ) :
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε t ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε t ≤ 1 := by
  have horder : 1+(a+ε-t)/ε ≤ 1+(τ-t)/ε :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hgap t) hε.le)
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.monotone horder),
    (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support {a τ ε : ℝ} (hε : 0 < ε)
    (hgap : a+ε ≤ τ) :
    tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) ⊆ Icc (a+ε) (τ+ε) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra hleft
    have hl : t < a+ε := lt_of_not_ge hleft
    have h1 : 1 ≤ 1+(a+ε-t)/ε := by
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hl.le) hε.le)
    have h2 : 1 ≤ 1+(τ-t)/ε := by
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hl.le.trans hgap)) hε.le)
    exact ht (by rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2,sub_self])
  · by_contra hright
    have hr : τ+ε < t := lt_of_not_ge hright
    have hd : (τ-t)/ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith only [hr])
    have h1 : 1+(τ-t)/ε ≤ 0 := by linarith only [hd]
    have h2 : 1+(a+ε-t)/ε ≤ 0 :=
      (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hgap t) hε.le)).trans h1
    exact ht (by rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.zero_of_nonpos h1,
      Real.smoothTransition.zero_of_nonpos h2,sub_self])
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The temporal window is a genuine admissible source time test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible {a b τ ε : ℝ} (hε : 0 < ε)
    (hgap : a+ε ≤ τ) (hupper : τ+ε < b) :
    ContDiff ℝ 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) ∧
    HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) ∧
    tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) ⊆ Ioo a b ∧
    (∀ t, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε t ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε t ≤ 1) := by
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support hε hgap
  exact ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε).of_le (by simp),
    isCompact_Icc.of_isClosed_subset isClosed_closure hs,
    fun t ht => ⟨(lt_add_of_pos_right a hε).trans_le (hs ht).1,(hs ht).2.trans_lt hupper⟩,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval hε hgap⟩

/-- A single finite kernel bound works for every positive scale. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (ε : ℝ), 0 < ε → ∀ s,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε s ≤ B/ε := by
  have hc : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc Wiener.LocalEnergy.Weak.smoothTransition_deriv_support
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous (hS.continuous_deriv (by simp))
  refine ⟨max A 0+1,by positivity,?_⟩
  intro ε hε s
  have hle : deriv Real.smoothTransition (1+s/ε) ≤ max A 0+1 :=
    (le_abs_self _).trans ((hA _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
  change ε⁻¹*deriv Real.smoothTransition (1+s/ε) ≤ _
  simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)

/-- The upper endpoint kernel has unit mass at each positive scale. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel {ε : ℝ} (hε : 0 < ε) :
    (∫ s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε s) = 1 := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc Wiener.LocalEnergy.Weak.smoothTransition_deriv_support
  have hi : Integrable (deriv Real.smoothTransition) volume :=
    (hS.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc
  have hmass : (∫ s, deriv Real.smoothTransition s) = 1 := by
    have hs : Function.support (deriv Real.smoothTransition) ⊆ Ioc (-1:ℝ) 2 := by
      intro s hs
      have hh := Wiener.LocalEnergy.Weak.smoothTransition_deriv_support hs
      exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
      intervalIntegral.integral_deriv_eq_sub (fun s _ => hS.differentiable (by simp) s) hi.intervalIntegrable,
      Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2),
      Real.smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]
    norm_num
  change (∫ s, ε⁻¹*deriv Real.smoothTransition (1+s/ε)) = 1
  rw [integral_const_mul,Measure.integral_comp_div (fun s => deriv Real.smoothTransition (1+s)) ε,
    integral_add_left_eq_self (deriv Real.smoothTransition) 1,hmass,abs_of_pos hε,smul_eq_mul,
    mul_one,inv_mul_cancel₀ hε.ne']
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The literal windows converge to the actual original prefix indicator. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeWindow {a τ : ℝ} (haτ : a < τ)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0))
    (hgap : ∀ j, a+ε j ≤ τ) (t : ℝ) (ht : t ≠ τ) :
    Tendsto (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) atTop
      (𝓝 ((Ioo a τ).indicator (fun _ => (1:ℝ)) t)) := by
  by_cases htime : t ∈ Ioo a τ
  · rw [Set.indicator_of_mem htime]
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (sub_pos.mpr htime.1)))] with j hj
    have hu : 1 ≤ 1+(τ-t)/ε j := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr htime.2.le) (hε j).le)
    have hd : 1+(a+ε j-t)/ε j ≤ 0 := by
      have hh : (a+ε j-t)/ε j ≤ -1 := (div_le_iff₀ (hε j)).mpr (by linarith only [hj])
      linarith only [hh]
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le hu,
      Real.smoothTransition.zero_of_nonpos hd,sub_zero]
  · rw [Set.indicator_of_notMem htime]
    apply tendsto_const_nhds.congr'
    by_cases hta : t ≤ a
    · filter_upwards with j
      have hl : 1 ≤ 1+(a+ε j-t)/ε j :=
        le_add_of_nonneg_right (div_nonneg (by linarith only [hta,hε j]) (hε j).le)
      have hu : 1 ≤ 1+(τ-t)/ε j :=
        le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hta.trans haτ.le)) (hε j).le)
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le hl,
        Real.smoothTransition.one_of_one_le hu,sub_self]
    · have htτ : τ < t := by
        apply lt_of_le_of_ne _ (Ne.symm ht)
        exact le_of_not_gt (fun h => htime ⟨lt_of_not_ge hta,h⟩)
      filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr htτ))] with j hj
      have hu : 1+(τ-t)/ε j ≤ 0 := by
        have hh : (τ-t)/ε j ≤ -1 := (div_le_iff₀ (hε j)).mpr (by linarith only [hj])
        linarith only [hh]
      have hl : 1+(a+ε j-t)/ε j ≤ 0 :=
        (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right (hgap j) t) (hε j).le)).trans hu
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.zero_of_nonpos hl,
        Real.smoothTransition.zero_of_nonpos hu,sub_self]

/-- Genuine L1 dominated convergence for each original bulk profile. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_cappedEnergyTimeWindow {a b τ : ℝ} (haτ : a < τ) (hτb : τ < b)
    {f : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo a b)))
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0))
    (hgap : ∀ j, a+ε j ≤ τ) :
    Tendsto (fun j => ∫ t in Ioo a b, f t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t)
      atTop (𝓝 (∫ t in Ioo a τ, f t)) := by
  let ν := volume.restrict (Ioo a b)
  have hm (j) : AEStronglyMeasurable (fun t => f t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) ν :=
    hf.1.mul (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ (ε j)).continuous.aestronglyMeasurable
  have hb (j) : ∀ᵐ t ∂ν, ‖f t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t‖ ≤ ‖f t‖ := by
    filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t),abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval (hε j) (hgap j) t).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval (hε j) (hgap j) t).2
  have hl : ∀ᵐ t ∂ν, Tendsto (fun j => f t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) atTop
      (𝓝 ((Ioo a τ).indicator f t)) := by
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ τ by simp [ae_iff])] with t ht
    have hl := (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeWindow haτ hε hlim hgap t ht).const_mul (f t)
    by_cases hm : t ∈ Ioo a τ
    · simpa only [Set.indicator_of_mem hm,mul_one] using hl
    · simpa only [Set.indicator_of_notMem hm,mul_zero] using hl
  have hi := tendsto_integral_of_dominated_convergence (fun t => ‖f t‖) hm hf.norm hb hl
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hτb.le)] at hi
  exact hi

/-- Every original finite-cap derivative pairing against a window is a TRUE
integral, and splits into the actual lower and upper endpoint kernels. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv {a b τ ε : ℝ} (hε : 0 < ε)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b))) :
    Integrable (fun t => F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) (volume.restrict (Ioo a b)) ∧
    Integrable (fun t => F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) (volume.restrict (Ioo a b)) ∧
    (∫ t in Ioo a b, F t*deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) t) =
      (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t))-
      ∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) := by
  obtain ⟨B,hB,hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  have hm (s : ℝ) : MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (s-t)) ∞ (volume.restrict (Ioo a b)) := by
    apply memLp_top_of_bound ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (B/ε)
    filter_upwards with t
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (s-t)‖ ≤ B/ε
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)]
    exact hbound ε hε _
  have hi (s : ℝ) : Integrable (fun t => F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (s-t)) (volume.restrict (Ioo a b)) := by
    apply (hF.smul_of_top_right (hm s)).congr
    filter_upwards with t
    exact mul_comm _ _
  refine ⟨hi _,hi _,?_⟩
  simp_rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv,mul_sub]
  exact integral_sub (hi _) (hi _)
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The lower endpoint kernel is controlled by the genuine normalized bottom
collar; its scale bound is independent of the solution and cap. -/
private theorem cappedEnergyTimeKernel_bottom_bound {a b ε : ℝ} (hε : 0 < ε)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b))) (hF0 : ∀ t, 0 ≤ F t)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε s ≤ B/ε) :
    0 ≤ (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) ∧
    (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) ≤
      (3*B)*((3*ε)⁻¹*(∫ t in Ioo a (a+3*ε), F t ∂volume.restrict (Ioo a b))) := by
  let ν := volume.restrict (Ioo a b)
  have hi := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (a := a) (b := b) (τ := a+ε) hε hF).1
  have hci : Integrable ((Ioo a (a+3*ε)).indicator F) ν := hF.indicator measurableSet_Ioo
  have hbound : ∀ᵐ t ∂ν, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) ≤
      (B/ε)*((Ioo a (a+3*ε)).indicator F t) := by
    filter_upwards with t
    by_cases hk : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)=0
    · rw [hk,mul_zero]
      exact mul_nonneg (div_nonneg hB.le hε.le) (Set.indicator_nonneg (fun t _ => hF0 t) _)
    · have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hk
      have hmem : t ∈ Ioo a (a+3*ε) := by constructor <;> linarith only [hs.1,hs.2,hε]
      rw [Set.indicator_of_mem hmem]
      exact (mul_le_mul_of_nonneg_left (hb ε hε _) (hF0 t)).trans_eq (mul_comm _ _)
  have hh := integral_mono_ae hi (hci.const_mul (B/ε)) hbound
  rw [integral_const_mul,integral_indicator measurableSet_Ioo] at hh
  have heq (v : ℝ) : (B/ε)*v=(3*B)*((3*ε)⁻¹*v) := by field_simp [hε.ne']
  rw [heq] at hh
  exact ⟨integral_nonneg (fun t => mul_nonneg (hF0 t) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)),hh⟩

/-- The actual bottom kernel pairing vanishes for every positive shrinking
window scale, using the already proved original bottom-collar limit. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeKernel_bottom {a b : ℝ} {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo a b))) (hF0 : ∀ t, 0 ≤ F t)
    (hbottom : Tendsto (fun δ : ℝ => δ⁻¹*(∫ t in Ioo a (a+δ), F t ∂volume.restrict (Ioo a b)))
      (𝓝[>] 0) (𝓝 0))
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (a+ε j-t)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  have hscale : Tendsto (fun j => 3*ε j) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using hlim.const_mul 3,Eventually.of_forall fun j => (show 0 < 3*ε j from mul_pos (by norm_num) (hε j))⟩
  have hh := (hbottom.comp hscale).const_mul (3*B)
  simp only [mul_zero] at hh
  exact squeeze_zero (fun j => (Wiener.LocalEnergy.Weak.cappedEnergyTimeKernel_bottom_bound (hε j) hF hF0 hB hbound).1)
    (fun j => (Wiener.LocalEnergy.Weak.cappedEnergyTimeKernel_bottom_bound (hε j) hF hF0 hB hbound).2) hh
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- The actual upper-kernel error is controlled by the true local Lebesgue
oscillation of the original scalar profile. -/
private theorem cappedEnergyTimeKernel_error_bound {F : ℝ → ℝ} (hF : Integrable F volume)
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (_hB : 0 < B)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε s ≤ B/ε) :
    ‖(∫ t, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))-F τ‖ ≤
      (B/ε)*(∫ t in Metric.closedBall τ ε, ‖F t-F τ‖) := by
  let κ := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)
  have hkc : HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε)
  have hki : Integrable κ volume :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff ε).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hkc.comp_homeomorph (Homeomorph.subLeft τ))
  have hkm : MemLp κ ∞ volume := by
    apply memLp_top_of_bound hki.1 (B/ε)
    filter_upwards with t
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)]
    exact hb ε hε _
  have hfi : Integrable (fun t => F t*κ t) volume := by
    apply (hF.smul_of_top_right hkm).congr
    filter_upwards with t
    exact mul_comm _ _
  have hmass : (∫ t, κ t) = 1 := by
    change (∫ t, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))=1
    rw [integral_sub_left_eq_self (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε) volume τ,PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel hε]
  have hdiff : IntegrableOn (fun t => F t-F τ) (Metric.closedBall τ ε) volume :=
    hF.integrableOn.sub (integrableOn_const ((isCompact_closedBall τ ε : IsCompact (Metric.closedBall τ ε)).measure_lt_top (μ := volume)).ne)
  have hg : Integrable ((Metric.closedBall τ ε).indicator (fun t => (B/ε)*‖F t-F τ‖)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (hdiff.norm.const_mul (B/ε))
  have heq : (∫ t, F t*κ t)-F τ = ∫ t, (F t-F τ)*κ t := by
    simp_rw [sub_mul]
    rw [integral_sub hfi (hki.const_mul (F τ)),integral_const_mul,hmass,mul_one]
  have hbound : ∀ᵐ t ∂volume, ‖(F t-F τ)*κ t‖ ≤
      (Metric.closedBall τ ε).indicator (fun t => (B/ε)*‖F t-F τ‖) t := by
    filter_upwards with t
    by_cases ht : t ∈ Metric.closedBall τ ε
    · rw [Set.indicator_of_mem ht,norm_mul,Real.norm_eq_abs (κ t),
        abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg hε _)]
      exact (mul_le_mul_of_nonneg_left (hb ε hε _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · have hz : κ t=0 := by
        by_contra hne
        have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hne
        apply ht
        rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
        constructor <;> linarith only [hs.1,hs.2]
      rw [hz,mul_zero,norm_zero,Set.indicator_of_notMem ht]
  have hi := norm_integral_le_of_norm_le hg hbound
  rw [← heq,integral_indicator measurableSet_closedBall,integral_const_mul] at hi
  exact hi

/-- The capped time-kernel integral converges at a center shifted by its
vanishing width for every continuous compactly supported profile. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.tendsto_cappedEnergyTimeKernel_integral_moving_center
    {F : ℝ → ℝ} (hFcont : Continuous F) (hFc : HasCompactSupport F) (τ : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    (hlim : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => ∫ s, F s *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j)
        (τ + ε j - s)) Filter.atTop (𝓝 (F τ)) := by
  have hFint : Integrable F volume := hFcont.integrable_of_hasCompactSupport hFc
  obtain ⟨B, hB, hbound⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := η / (8 * (B + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : ∀ᶠ s in 𝓝 τ, ‖F s - F τ‖ < δ := by
    have hball : ∀ᶠ s in 𝓝 τ, F s ∈ Metric.ball (F τ) δ :=
      hFcont.continuousAt.eventually (Metric.ball_mem_nhds (F τ) hδ)
    filter_upwards [hball] with s hs
    simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hs
  obtain ⟨ρ, hρ, hρnear⟩ := Metric.eventually_nhds_iff.mp hnear
  have hevent : ∀ᶠ j : ℕ in Filter.atTop, ε j < ρ / 2 :=
    hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ρ / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  have hsum : 4 * B * δ + δ < η := by
    dsimp [δ]
    have hden : 0 < 8 * (B + 1) := by positivity
    field_simp
    nlinarith [hη, hB]
  refine ⟨N, fun j hj => ?_⟩
  have hej : ε j < ρ / 2 := hN j hj
  let c : ℝ := τ + ε j
  have hcnear : ‖F c - F τ‖ < δ := by
    apply hρnear
    have hcball : dist c τ < ρ := by
      simpa [c, abs_of_pos (hε j)] using (show ε j < ρ by linarith)
    exact hcball
  have hosc : ∀ s ∈ Metric.closedBall c (ε j), ‖F s - F c‖ ≤ 2 * δ := by
    intro s hs
    have hsdist : dist s c ≤ ε j := Metric.mem_closedBall.mp hs
    have hcdist : dist c τ = ε j := by
      simp [c, abs_of_pos (hε j)]
    have hsnear : ‖F s - F τ‖ < δ := by
      apply hρnear
      have hsball : dist s τ < ρ := calc
        dist s τ ≤ dist s c + dist c τ := dist_triangle s c τ
        _ ≤ ε j + ε j := add_le_add hsdist hcdist.le
        _ < ρ := by linarith
      exact hsball
    calc
      ‖F s - F c‖ = ‖(F s - F τ) + (F τ - F c)‖ := by congr 1; ring
      _ ≤ ‖F s - F τ‖ + ‖F τ - F c‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add hsnear.le (by simpa only [norm_sub_rev] using hcnear.le)
      _ = 2 * δ := by ring
  have hdiff : IntegrableOn (fun s => ‖F s - F c‖)
      (Metric.closedBall c (ε j)) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => F c)
        (Metric.closedBall c (ε j)) volume := integrableOn_const
          ((isCompact_closedBall c (ε j)).measure_lt_top (μ := volume)).ne
    exact (hFint.integrableOn.sub hconst).norm
  have hconst : IntegrableOn (fun _ : ℝ => (2 * δ : ℝ))
      (Metric.closedBall c (ε j)) volume := integrableOn_const
        ((isCompact_closedBall c (ε j)).measure_lt_top (μ := volume)).ne
  have hoscInt : (∫ s in Metric.closedBall c (ε j), ‖F s - F c‖) ≤
      ∫ s in Metric.closedBall c (ε j), (2 * δ : ℝ) := by
    apply integral_mono_ae hdiff hconst
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with s hs
    exact hosc s hs
  have hconstInt : (∫ s in Metric.closedBall c (ε j), (2 * δ : ℝ)) =
      4 * δ * ε j := by
    rw [integral_const]
    simp only [smul_eq_mul]
    have hIcc : c - ε j ≤ c + ε j := by linarith [hε j]
    rw [Real.closedBall_eq_Icc, Measure.real, Measure.restrict_apply MeasurableSet.univ]
    simp only [univ_inter]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hIcc)]
    ring
  have hoscInt' : (∫ s in Metric.closedBall c (ε j), ‖F s - F c‖) ≤
      4 * δ * ε j := by
    rw [← hconstInt]
    exact hoscInt
  have herr := Wiener.LocalEnergy.Weak.cappedEnergyTimeKernel_error_bound hFint c (hε j) hB hbound
  have herr' : ‖(∫ s, F s *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (c - s)) - F c‖ ≤
      4 * B * δ := by
    calc
      _ ≤ (B / ε j) * (∫ s in Metric.closedBall c (ε j), ‖F s - F c‖) := herr
      _ ≤ (B / ε j) * (4 * δ * ε j) :=
        mul_le_mul_of_nonneg_left hoscInt' (div_nonneg hB.le (hε j).le)
      _ = 4 * B * δ := by field_simp [ne_of_gt (hε j)]
  have hfinal : ‖(∫ s, F s *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (c - s)) - F τ‖ < η := by
    calc
      _ = ‖((∫ s, F s *
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (c - s)) - F c) +
          (F c - F τ)‖ := by congr 1; ring
      _ ≤ ‖(∫ s, F s *
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (c - s)) - F c‖ +
          ‖F c - F τ‖ := norm_add_le _ _
      _ ≤ 4 * B * δ + δ := add_le_add herr' hcnear.le
      _ < η := hsum
  simpa only [dist_eq_norm] using hfinal
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Actual upper-window pairings converge at AE ORIGINAL scalar times.
The only source class needed is L1; all Lebesgue-point data are derived. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper {a b : ℝ} {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo a b))) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun ε : ℝ => ∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))
        (𝓝[>] 0) (𝓝 (F τ)) := by
  let E := (Ioo a b).indicator F
  have hE : Integrable E volume := (integrable_indicator_iff measurableSet_Ioo).mpr hF
  obtain ⟨B,hB,hbound⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_cappedEnergyTimeKernel_bound
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hE.locallyIntegrable 0
  filter_upwards [ae_restrict_of_ae hleb,ae_restrict_mem measurableSet_Ioo] with τ hτ htime
  have hav : Tendsto (fun ε : ℝ => ⨍ t in Metric.closedBall τ ε, ‖E t-E τ‖)
      (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    exact hτ (fun _ => τ) id tendsto_id (Eventually.of_forall fun ε => by simp)
  have hbnd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖(∫ t, E t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))-E τ‖ ≤
        (2*B)*(⨍ t in Metric.closedBall τ ε, ‖E t-E τ‖) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hi := Wiener.LocalEnergy.Weak.cappedEnergyTimeKernel_error_bound hE τ hε hB hbound
    have heq : (B/ε)*(∫ t in Metric.closedBall τ ε, ‖E t-E τ‖) =
        (2*B)*(⨍ t in Metric.closedBall τ ε, ‖E t-E τ‖) := by
      rw [setAverage_eq,Real.closedBall_eq_Icc,Real.volume_real_Icc_of_le (by linarith only [show 0 < ε from hε]),smul_eq_mul]
      rw [show τ+ε-(τ-ε)=2*ε by ring]
      field_simp [ne_of_gt (show 0 < ε from hε)]
    exact hi.trans_eq heq
  have hu : Tendsto (fun ε : ℝ => ∫ t, E t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t))
      (𝓝[>] 0) (𝓝 (E τ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbnd
    simpa only [mul_zero] using hav.const_mul (2*B)
  have heq (ε : ℝ) : (∫ t, E t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t)) =
      ∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (τ-t) := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioo a b
    · simp only [E,Set.indicator_of_mem ht]
    · simp only [E,Set.indicator_of_notMem ht,zero_mul]
  simp_rw [heq] at hu
  simpa only [E,Set.indicator_of_mem htime] using hu
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Actual scalar weak energy inequalities with a vanishing bottom collar
produce AE ORIGINAL terminal bounds, using the literal smooth windows. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_terminal_energy_of_capped_distribution {a b : ℝ} (_hab : a < b)
    {F K H : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Ioo a b)))
    (hK : Integrable K (volume.restrict (Ioo a b)))
    (hH : Integrable H (volume.restrict (Ioo a b)))
    (hF0 : ∀ t, 0 ≤ F t)
    (hbottom : Tendsto (fun δ : ℝ => δ⁻¹*(∫ t in Ioo a (a+δ), F t ∂volume.restrict (Ioo a b)))
      (𝓝[>] 0) (𝓝 0))
    (hweak : ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ t in Ioo a b, K t*θ t) ≤ (∫ t in Ioo a b, F t*deriv θ t)+∫ t in Ioo a b, H t*θ t) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Integrable K (volume.restrict (Ioo a τ)) ∧ Integrable H (volume.restrict (Ioo a τ)) ∧
      F τ+(∫ t in Ioo a τ, K t) ≤ ∫ t in Ioo a τ, H t := by
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hF,ae_restrict_mem measurableSet_Ioo] with τ hu hτ
  let d : ℝ := min (τ-a) (b-τ)/4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hτ.1) (sub_pos.mpr hτ.2)) (by norm_num)
  let ε := fun j : ℕ => d/((j:ℝ)+1)
  have hε (j) : 0 < ε j := div_pos hd (by positivity)
  have hεle (j) : ε j ≤ d := div_le_self hd.le (by norm_num)
  have hlim : Tendsto ε atTop (𝓝 (0:ℝ)) := by
    simpa only [ε,div_eq_mul_inv,one_mul,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d
  have hgap (j) : a+ε j ≤ τ := by
    have hh := hεle j
    have hm := min_le_left (τ-a) (b-τ)
    dsimp only [d] at hh
    linarith only [hh,hm,hτ.1]
  have hupper (j) : τ+ε j < b := by
    have hh := hεle j
    have hm := min_le_right (τ-a) (b-τ)
    dsimp only [d] at hh
    linarith only [hh,hm,hτ.2]
  have hposlim : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hε⟩
  have hbottomlim := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeKernel_bottom hF hF0 hbottom hε hlim
  have hupperlim := hu.comp hposlim
  have hKlim := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_cappedEnergyTimeWindow hτ.1 hτ.2 hK hε hlim hgap
  have hHlim := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_cappedEnergyTimeWindow hτ.1 hτ.2 hH hε hlim hgap
  have hi (j : ℕ) :
      (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (τ-t))+
        (∫ t in Ioo a b, K t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) ≤
      (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (a+ε j-t))+
        (∫ t in Ioo a b, H t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) := by
    obtain ⟨hθ,hcθ,hsθ,hθ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible (hε j) (hgap j) (hupper j)
    have hw := hweak (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j)) hθ hcθ hsθ hθ01
    rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (hε j) hF).2.2] at hw
    linarith only [hw]
  refine ⟨Wiener.LocalEnergy.Weak.scalar_prefix_integrable hK hτ.2.le,Wiener.LocalEnergy.Weak.scalar_prefix_integrable hH hτ.2.le,?_⟩
  have hh := le_of_tendsto_of_tendsto (hupperlim.add hKlim) (hbottomlim.add hHlim) (Eventually.of_forall hi)
  simpa only [zero_add] using hh
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Assuming `hq`, there is a positive constant such that every raw weak
supersolution and admissible cutoff satisfy the stated almost-everywhere
finite-cap terminal energy bound. -/
private theorem exists_source_capped_terminal_energy_constant (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (R a b : ℝ), 0 < R → a < b →
      closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
      (∀ x, zeta (x,a)=0) → ∀ (k M : ℝ), 0 < M →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
      let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
      let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
        C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
        (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
      let F := fun t => ∫ x in D, f (x,t)
      let K := fun t => ∫ x in D, g (x,t)
      let H := fun t => ∫ x in D, r (x,t)
      Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
      Integrable H (volume.restrict (Ioo a b)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        Integrable (fun x => f (x,τ)) (volume.restrict D) ∧
        Integrable (fun x => g (x,τ)) (volume.restrict D) ∧
        Integrable (fun x => r (x,τ)) (volume.restrict D) ∧
        Integrable K (volume.restrict (Ioo a τ)) ∧ Integrable H (volume.restrict (Ioo a τ)) ∧
        F τ+(∫ t in Ioo a τ, K t) ≤ ∫ t in Ioo a τ, H t) := by
  obtain ⟨C,hC,hsource⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_scalar_distribution_constant p q hq
  refine ⟨C,hC,?_⟩
  intro n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ hbottom k M hM
  obtain ⟨hF,hK,hH,hgood,hpos,hcollar,hweak⟩ :=
    hsource n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ hbottom k M hM
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_terminal_energy_of_capped_distribution hab hF hK hH
    (fun t => (hpos t).1) hcollar
    (fun θ hθ hcθ hsθ hθ01 => (hweak θ hθ hcθ hsθ hθ01).2.2.2)
  refine ⟨hF,hK,hH,?_⟩
  filter_upwards [hgood,ht] with τ hτ hterm
  exact ⟨hτ.1,hτ.2.1,hτ.2.2,hterm.1,hterm.2.1,hterm.2.2⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- A common full-measure set of ORIGINAL terminal times works for all
natural positive caps, with the SAME p,q constant and original witnesses. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_terminal_common_constant (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (R a b : ℝ), 0 < R → a < b →
      closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
      (∀ x, zeta (x,a)=0) → ∀ (k : ℝ),
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j : ℕ,
      let M : ℝ := (j:ℝ)+1
      let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
      let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
      let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
        C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
        (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
      let F := fun t => ∫ x in D, f (x,t)
      let K := fun t => ∫ x in D, g (x,t)
      let H := fun t => ∫ x in D, r (x,t)
      Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
      Integrable H (volume.restrict (Ioo a b)) ∧
      Integrable (fun x => f (x,τ)) (volume.restrict D) ∧
      Integrable (fun x => g (x,τ)) (volume.restrict D) ∧
      Integrable (fun x => r (x,τ)) (volume.restrict D) ∧
      Integrable K (volume.restrict (Ioo a τ)) ∧ Integrable H (volume.restrict (Ioo a τ)) ∧
      F τ+(∫ t in Ioo a τ, K t) ≤ ∫ t in Ioo a τ, H t := by
  obtain ⟨C,hC,hsource⟩ := Wiener.LocalEnergy.Weak.exists_source_capped_terminal_energy_constant p q hq
  refine ⟨C,hC,?_⟩
  intro n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ hbottom k
  apply ae_all_iff.mpr
  intro j
  have hi := hsource n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ hbottom k ((j:ℝ)+1) (by positivity)
  filter_upwards [hi.2.2.2] with τ ht
  exact ⟨hi.1,hi.2.1,hi.2.2.1,ht⟩
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Genuine monotone cap removal for the original active-gradient coefficient.
The extended integral is retained even when the limit diverges. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lintegral_active_lower_caps {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u v : α → ℝ) (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv0 : ∀ᵐ y ∂μ, 0 ≤ v y) (k : ℝ) :
    Tendsto (fun j : ℕ => ∫⁻ y, ENNReal.ofReal
      (if k-((j:ℝ)+1) < u y ∧ u y < k then v y else 0) ∂μ) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (if u y < k then v y else 0) ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro j
    have hs : NullMeasurableSet {y | k-((j:ℝ)+1) < u y ∧ u y < k} μ :=
      (nullMeasurableSet_lt aemeasurable_const hu).inter (nullMeasurableSet_lt hu aemeasurable_const)
    have hm := (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hv).indicator₀ hs
    apply hm.congr
    filter_upwards with y
    by_cases hy : k-((j:ℝ)+1) < u y ∧ u y < k
    · rw [if_pos hy]
      exact Set.indicator_of_mem (s := {y | k-((j:ℝ)+1) < u y ∧ u y < k}) (a := y) hy _
    · rw [if_neg hy,ENNReal.ofReal_zero]
      exact Set.indicator_of_notMem (s := {y | k-((j:ℝ)+1) < u y ∧ u y < k}) (a := y) hy _
  · filter_upwards [hv0] with y hy
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    by_cases hi : k-((i:ℝ)+1) < u y ∧ u y < k
    · have hj : k-((j:ℝ)+1) < u y ∧ u y < k :=
        ⟨by have hc : (i:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr hij; linarith only [hc,hi.1],hi.2⟩
      rw [if_pos hi,if_pos hj]
    · rw [if_neg hi]
      split_ifs
      · exact hy
      · exact le_rfl
  · filter_upwards with y
    by_cases hy : u y < k
    · apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually
        (eventually_gt_atTop (k-u y))] with j hj
      rw [if_pos hy,if_pos ⟨by linarith only [hj],hy⟩]
    · apply tendsto_const_nhds.congr'
      filter_upwards with j
      rw [if_neg hy,if_neg (fun h => hy h.2)]

/-- Finite extended RHS gives genuine real integrability internally. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y) (hfin : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≠ (∞ : ℝ≥0∞)) :
    Integrable f μ :=
  ⟨hf,(hasFiniteIntegral_iff_ofReal hf0).mpr (lt_top_iff_ne_top.mpr hfin)⟩

/-- A real finite-cap bound with a vanishing error passes to a TRUE extended
integral limit. There is no conversion of an infinite integral to a real. -/
private theorem lintegral_le_of_integral_limit_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {F : α → ℝ≥0∞}
    (hf : ∀ j, Integrable (f j) μ) (hf0 : ∀ j, ∀ᵐ y ∂μ, 0 ≤ f j y)
    (hlim : Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (f j y) ∂μ) atTop (𝓝 (∫⁻ y, F y ∂μ)))
    (A : ℝ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ j, (∫ y, f j y ∂μ) ≤ A+e j) :
    (∫⁻ y, F y ∂μ) ≤ ENNReal.ofReal A := by
  have hi (j) : (∫⁻ y, ENNReal.ofReal (f j y) ∂μ) ≤ ENNReal.ofReal (A+e j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (hf0 j)]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have hr : Tendsto (fun j => ENNReal.ofReal (A+e j)) atTop (𝓝 (ENNReal.ofReal A)) := by
    simpa only [add_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (he.const_add A)
  exact le_of_tendsto_of_tendsto hlim hr (Eventually.of_forall hi)

/-- AE bounds for genuine nonnegative prefixes control the full time
integral. Only the integral primitive, not the source profile, is continuous. -/
private theorem integral_le_of_ae_prefix_le {a b B : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Ioo a b)))
    (hb : ∀ᵐ τ ∂volume.restrict (Ioo a b), (∫ t in Ioo a τ, f t) ≤ B) :
    (∫ t in Ioo a b, f t) ≤ B := by
  let P := fun τ => ∫ t in a..τ, f t
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hf
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  suffices hfinal : P b ≤ B by
    change (∫ t in a..b, f t) ≤ B at hfinal
    rwa [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo] at hfinal
  by_contra hbad
  have hgt : B < P b := lt_of_not_ge hbad
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hPc b ⟨hab.le,le_rfl⟩) (lt_mem_nhds hgt))
  let c := max a (b-δ/2)
  have hcb : c < b := max_lt hab (by linarith only [hδ])
  have hsub : Ioo c b ⊆ Ioo a b := fun _ ht => ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  have hae := ae_mono (Measure.restrict_mono_set volume hsub) hb
  obtain ⟨τ,hτ,hτB⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo c b) ≠ 0 by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)).ne') hae
  have hball : τ ∈ Metric.ball b δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hτ.2)]
    have hh := (le_max_right a (b-δ/2)).trans_lt hτ.1
    linarith only [hh,hδ]
  have hPτ : B < P τ := hs ⟨hball,⟨(hsub hτ).1.le,hτ.2.le⟩⟩
  have hPτB : P τ ≤ B := by
    change (∫ t in a..τ, f t) ≤ B
    rw [intervalIntegral.integral_of_le (hsub hτ).1.le,integral_Ioc_eq_integral_Ioo]
    exact hτB
  exact (not_lt_of_ge hPτB) hPτ
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Every cap primitive lies below the true quadratic primitive. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s ≤ (max s 0)^2/2 := by
  let N := max M (max s 0)
  have hN : 0 ≤ N := hM.trans (le_max_left _ _)
  have hsN : s ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hm := Wiener.LocalEnergy.Weak.cappedPositiveEnergy_mono hM (le_max_left M (max s 0)) s
  rwa [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hN hsN] at hm

/-- Removing a factor one half is valid in the extended nonnegative reals,
including infinite integrals. -/
private theorem lintegral_le_twice_of_half_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (A : ℝ)
    (h : (∫⁻ y, ENNReal.ofReal ((1/2:ℝ)*f y) ∂μ) ≤ ENNReal.ofReal A) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal (2*A) := by
  have heq : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) =
      (2:ℝ≥0∞)*(∫⁻ y, ENNReal.ofReal ((1/2:ℝ)*f y) ∂μ) := by
    rw [← lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
    apply lintegral_congr
    intro y
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [heq]
  calc
    _ ≤ (2:ℝ≥0∞)*ENNReal.ofReal A := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Genuine finite-cap terminal inequalities pass to extended energy and
full gradient estimates. Every cap error vanishes in the true real integral;
the limiting energies may be infinite until the conclusion bounds them. -/
private theorem extended_energy_of_capped_terminal_profiles {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {a b : ℝ} (hab : a < b)
    (f g r : ℕ → α × ℝ → ℝ) (E V : α × ℝ → ℝ≥0∞)
    (_hf : ∀ j, Integrable (f j) (μ.prod (volume.restrict (Ioo a b))))
    (hg : ∀ j, Integrable (g j) (μ.prod (volume.restrict (Ioo a b))))
    (hr : ∀ j, Integrable (r j) (μ.prod (volume.restrict (Ioo a b))))
    (hf0 : ∀ j y, 0 ≤ f j y) (hg0 : ∀ j y, 0 ≤ g j y) (hr0 : ∀ j y, 0 ≤ r j y)
    (hterm : ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j,
      Integrable (fun x => f j (x,τ)) μ ∧
      (∫ x, f j (x,τ) ∂μ)+(∫ t in Ioo a τ, ∫ x, g j (x,t) ∂μ) ≤
        ∫ t in Ioo a τ, ∫ x, r j (x,t) ∂μ)
    (hElim : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (f j (x,τ)) ∂μ) atTop (𝓝 (∫⁻ x, E (x,τ) ∂μ)))
    (hVlim : Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (g j y) ∂μ.prod (volume.restrict (Ioo a b)))
      atTop (𝓝 (∫⁻ y, V y ∂μ.prod (volume.restrict (Ioo a b)))))
    (A : ℝ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hrbound : ∀ j, (∫ y, r j y ∂μ.prod (volume.restrict (Ioo a b))) ≤ A+e j) :
    (essSup (fun τ => ∫⁻ x, E (x,τ) ∂μ) (volume.restrict (Ioo a b)))+
      (∫⁻ y, V y ∂μ.prod (volume.restrict (Ioo a b))) ≤ 2*ENNReal.ofReal A := by
  have hbounds : ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j,
      (∫ x, f j (x,τ) ∂μ) ≤ A+e j ∧
      (∫ t in Ioo a τ, ∫ x, g j (x,t) ∂μ) ≤ A+e j := by
    filter_upwards [hterm,ae_restrict_mem measurableSet_Ioo] with τ ht hτ
    intro j
    have hR := integral_mono_measure
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hτ.2.le))
      (Eventually.of_forall fun t => integral_nonneg (fun x => hr0 j (x,t)))
      (hr j).integral_prod_right
    rw [← integral_prod_symm _ (hr j)] at hR
    have hF0 : (0:ℝ) ≤ ∫ x, f j (x,τ) ∂μ := integral_nonneg (fun x => hf0 j (x,τ))
    have hG0 : (0:ℝ) ≤ ∫ t in Ioo a τ, ∫ x, g j (x,t) ∂μ :=
      integral_nonneg (fun t => integral_nonneg (fun x => hg0 j (x,t)))
    have hb := (ht j).2
    have hfull := hrbound j
    constructor <;> linarith only [hb,hR,hF0,hG0,hfull]
  have hV : (∫⁻ y, V y ∂μ.prod (volume.restrict (Ioo a b))) ≤ ENNReal.ofReal A := by
    apply lintegral_le_of_integral_limit_bound hg (fun j => Eventually.of_forall (hg0 j)) hVlim A he
    intro j
    rw [integral_prod_symm _ (hg j)]
    apply integral_le_of_ae_prefix_le hab (hg j).integral_prod_right
    filter_upwards [hbounds] with τ ht
    exact (ht j).2
  have hE : ∀ᵐ τ ∂volume.restrict (Ioo a b), (∫⁻ x, E (x,τ) ∂μ) ≤ ENNReal.ofReal A := by
    filter_upwards [hterm,hbounds,hElim] with τ ht hb hl
    exact lintegral_le_of_integral_limit_bound (fun j => (ht j).1)
      (fun j => Eventually.of_forall (fun x => hf0 j (x,τ))) hl A he (fun j => (hb j).1)
  calc
    _ ≤ ENNReal.ofReal A+ENNReal.ofReal A := add_le_add (essSup_le_of_ae_le _ hE) hV
    _ = _ := by ring
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
/-- Positive natural caps recover the FULL weighted square in the extended
integral; this is the true monotone primitive passage, without finiteness. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lintegral_twice_cappedPositiveEnergy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s w : α → ℝ) (hs : AEMeasurable s μ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) :
    Tendsto (fun j : ℕ => ∫⁻ x, ENNReal.ofReal (2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x)*w x)) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (w x*(max (s x) 0)^2) ∂μ)) := by
  have ht := (Wiener.LocalEnergy.Weak.tendsto_lintegral_cappedPositiveEnergy s (fun x => 2*w x) hs (hw.const_mul 2)
    (hw0.mono fun x hx => mul_nonneg (by norm_num) hx)).comp (tendsto_add_atTop_nat 1)
  have hseq (j : ℕ) (x : α) : (2*w x)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x) =
      2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x)*w x) := by ring
  have hval (x : α) : (2*w x)*((max (s x) 0)^2/2) =
      w x*(max (s x) 0)^2 := by ring
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_one] at ht
  simp_rw [hseq,hval] at ht
  exact ht
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended (p : PParabolic.Exponent) (q : ℝ)
    (_hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u g →
      ∀ (R a b k : ℝ), 0 < R → a < b →
      (let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
       closure D ×ˢ Icc a b ⊆ U →
       ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
       (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
       (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆ closure D) →
       (∀ x, zeta (x,a) = 0) →
       let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
         ((max (k-u y) 0)^p.val*zeta y^(q-p.val)*
           ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val +
          (max (k-u y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
       (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
          (zeta (x,t)^q*(max (k-u (x,t)) 0)^2))
         (volume.restrict (Ioo a b))) +
         (∫⁻ y, ENNReal.ofReal
           (zeta y^q*‖if u y < k then -g y else 0‖^p.val)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs) := by
  have hqp : p.val ≤ q := (le_max_left _ _).trans _hq
  have hq0 : 0 < q := p.pos.trans_le hqp
  obtain ⟨C,hC,hsource⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_terminal_common_constant p q _hq
  have hD0 : 0 < C+q := add_pos hC hq0
  refine ⟨4*(C+q),mul_pos (by norm_num) hD0,?_⟩
  intro n U hU u G hu R a b k hR hab
  dsimp only
  intro hQ zeta L hζ hζ01 hsζ hbottom
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let S := fun y => (max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val
  let T := fun y => (max (k-u y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|
  let W := fun y => S y+T y
  have hS0 (y) : 0 ≤ S y := by have hz := (hζ01 y).1; dsimp only [S]; positivity
  have hT0 (y) : 0 ≤ T y := by have hz := (hζ01 y).1; dsimp only [T]; positivity
  have hW0 (y) : 0 ≤ W y := add_nonneg (hS0 y) (hT0 y)
  change (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
      (zeta (x,t)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo a b)))+
    (∫⁻ y, ENNReal.ofReal (zeta y^q*‖if u y < k then -G y else 0‖^p.val) ∂μ) ≤
    ENNReal.ofReal (4*(C+q))*(∫⁻ y, ENNReal.ofReal (W y) ∂μ)
  by_cases hfin : (∫⁻ y, ENNReal.ofReal (W y) ∂μ) = (∞ : ℝ≥0∞)
  · rw [hfin,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 4) hD0)).ne']
    exact le_top
  have hcube := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR
  have hb : Bornology.IsBounded D := hcube.2.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hcube.1 hcube.2 a b hab hQ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hpartials := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hζ μ
  have hwm : AEMeasurable (fun y => max (k-u y) 0) μ :=
    (aemeasurable_const.sub hE.value_memLp.aestronglyMeasurable.aemeasurable).max aemeasurable_const
  have hzm : AEMeasurable zeta μ := hζ.continuous.aemeasurable
  have hSm : AEMeasurable S μ :=
    ((hwm.pow_const p.val).mul (hzm.pow_const (q-p.val))).mul
      (hpartials.2.aestronglyMeasurable.norm.aemeasurable.pow_const p.val)
  have hTm : AEMeasurable T μ := by
    have hm := (((hwm.mul hwm).mul (hzm.pow_const (q-1))).mul hpartials.1.aestronglyMeasurable.norm.aemeasurable)
    apply hm.congr
    filter_upwards with y
    change (max (k-u y) 0*max (k-u y) 0)*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y‖ = T y
    simp only [T,pow_two,Real.norm_eq_abs]
  have hWi : Integrable W μ := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top
    (hSm.add hTm).aestronglyMeasurable (Eventually.of_forall hW0) hfin
  let tail := fun j : ℕ => fun y => if (j:ℝ)+1 ≤ max (k-u y) 0 then
    ((j:ℝ)+1)*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0
  let f := fun j : ℕ => fun y => 2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (k-u y)*zeta y^q)
  let g := fun j : ℕ => fun y => 2*((1/2:ℝ)*
    (if k-((j:ℝ)+1) < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q)
  let r := fun j : ℕ => fun y => 2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
    C*S y+tail j y)
  let E := fun y => ENNReal.ofReal (zeta y^q*(max (k-u y) 0)^2)
  let V := fun y => ENNReal.ofReal (zeta y^q*‖if u y < k then -G y else 0‖^p.val)
  have hprofs (j : ℕ) := (Wiener.LocalEnergy.Weak.HasEnergyOn.capped_spatial_profiles (hE := hE) hcube.1 hb zeta L hζ hζ01 q hqp k ((j:ℝ)+1) C (by positivity) hC.le)
  have hf (j) : Integrable (f j) μ := (hprofs j).1.const_mul 2
  have hg (j) : Integrable (g j) μ := (hprofs j).2.1.const_mul 2
  have hr (j) : Integrable (r j) μ := by
    apply ((hprofs j).2.2.1.const_mul 2).congr
    filter_upwards with y
    dsimp only [r,S,tail]
    ring
  have hf0 (j) (y) : 0 ≤ f j y := by
    have hEm := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (k-u y)
    have hz := (hζ01 y).1
    dsimp only [f]
    positivity
  have hg0 (j) (y) : 0 ≤ g j y := by
    have hz := (hζ01 y).1
    dsimp only [g]
    split_ifs <;> positivity
  have hr0 (j) (y) : 0 ≤ r j y := by
    have hEm := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (k-u y)
    have hz := (hζ01 y).1
    have hS := hS0 y
    dsimp only [r,tail]
    split_ifs <;> positivity
  have hraw := hsource n U hU u G hu R a b hR hab hQ zeta L hζ hζ01 hsζ hbottom k
  have hterm : ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j,
      Integrable (fun x => f j (x,τ)) (volume.restrict D) ∧
      (∫ x in D, f j (x,τ))+(∫ t in Ioo a τ, ∫ x in D, g j (x,t)) ≤
        ∫ t in Ioo a τ, ∫ x in D, r j (x,t) := by
    filter_upwards [hraw] with τ ht
    intro j
    obtain ⟨_,_,_,hfτ,_,_,_,_,hbound⟩ := ht j
    refine ⟨hfτ.const_mul 2,?_⟩
    have hdouble := mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2)
    dsimp only [f,g,r,S,tail]
    simp_rw [integral_const_mul]
    simpa only [mul_add,mul_assoc,D] using hdouble
  have htail := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.source_inactive_cap_tail (hu := hu) R a b hR hab hQ zeta L hζ hζ01 q hqp k)
  have hti (j) : Integrable (tail j) μ := htail.1 j
  have htl : Tendsto (fun j => ∫ y, tail j y ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [tail,Set.indicator_apply,Set.mem_ofPred_eq] using htail.2
  have hElim : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun j => ∫⁻ x in D, ENNReal.ofReal (f j (x,τ))) atTop (𝓝 (∫⁻ x in D, E (x,τ))) := by
    filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp] with τ huτ
    have hwτ : AEMeasurable (fun x => zeta (x,τ)^q) (volume.restrict D) :=
      ((hζ.continuous.comp (continuous_id.prodMk continuous_const)).aemeasurable.pow_const q)
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lintegral_twice_cappedPositiveEnergy (fun x => k-u (x,τ))
      (fun x => zeta (x,τ)^q) (aemeasurable_const.sub huτ.aestronglyMeasurable.aemeasurable) hwτ
      (Eventually.of_forall fun x => Real.rpow_nonneg (hζ01 (x,τ)).1 _)
  have hVlim : Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (g j y) ∂μ) atTop (𝓝 (∫⁻ y, V y ∂μ)) := by
    have hvm : AEMeasurable (fun y => ‖G y‖^p.val*zeta y^q) μ :=
      (hE.gradient_memLp.aestronglyMeasurable.norm.aemeasurable.pow_const p.val).mul (hzm.pow_const q)
    have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lintegral_active_lower_caps u (fun y => ‖G y‖^p.val*zeta y^q)
      hE.value_memLp.aestronglyMeasurable.aemeasurable hvm
      (Eventually.of_forall fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hζ01 y).1 _)) k
    have hgj (j) (y) : g j y = (if k-((j:ℝ)+1) < u y ∧ u y < k then ‖G y‖^p.val*zeta y^q else 0) := by
      dsimp only [g]
      split_ifs <;> ring
    have hV (y) : (if u y < k then ‖G y‖^p.val*zeta y^q else 0) = zeta y^q*‖if u y < k then -G y else 0‖^p.val := by
      by_cases hy : u y < k
      · rw [if_pos hy,if_pos hy,norm_neg,mul_comm]
      · rw [if_neg hy,if_neg hy,norm_zero,Real.zero_rpow p.pos.ne',mul_zero]
    simp_rw [hgj]
    simp_rw [hV] at ht
    exact ht
  have hrbound (j : ℕ) : (∫ y, r j y ∂μ) ≤
      2*(C+q)*(∫ y, W y ∂μ)+2*(∫ y, tail j y ∂μ) := by
    have hpoint : ∀ᵐ y ∂μ, r j y ≤ (2*(C+q))*W y+2*tail j y := by
      filter_upwards with y
      have hz := (hζ01 y).1
      have hc := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic (show 0 ≤ (j:ℝ)+1 by positivity) (k-u y)
      have hcoef : 0 ≤ q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y| := by positivity
      have htime : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y| ≤ (q/2)*T y := by
        calc
          _ = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (k-u y)*(q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|) := by ring
          _ ≤ ((max (k-u y) 0)^2/2)*(q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|) := mul_le_mul_of_nonneg_right hc hcoef
          _ = _ := by dsimp only [T]; ring
      have hS := mul_nonneg hq0.le (hS0 y)
      have hT := mul_nonneg (add_nonneg hC.le (half_pos hq0).le) (hT0 y)
      dsimp only [r,W]
      nlinarith only [htime,hS,hT]
    have hi := integral_mono_ae (hr j) ((hWi.const_mul (2*(C+q))).add ((hti j).const_mul 2)) hpoint
    have heq := integral_add (hWi.const_mul (2*(C+q))) ((hti j).const_mul 2)
    simp only [Pi.add_apply] at heq hi
    rw [heq] at hi
    simpa only [r,integral_const_mul] using hi
  have hbnd := Wiener.LocalEnergy.Weak.extended_energy_of_capped_terminal_profiles (volume.restrict D) hab f g r E V
    hf hg hr hf0 hg0 hr0 hterm hElim hVlim (2*(C+q)*(∫ y, W y ∂μ))
    (by simpa only [mul_zero] using htl.const_mul 2) hrbound
  change (essSup (fun τ => ∫⁻ x in D, E (x,τ)) (volume.restrict (Ioo a b)))+
    (∫⁻ y, V y ∂μ) ≤ _
  calc
    _ ≤ 2*ENNReal.ofReal (2*(C+q)*(∫ y, W y ∂μ)) := hbnd
    _ = ENNReal.ofReal (4*(C+q))*(∫⁻ y, ENNReal.ofReal (W y) ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall hW0),
        show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (mul_pos (by norm_num : (0:ℝ) < 4) hD0).le]
      congr 1
      ring
end Wiener.LocalEnergy.Weak
