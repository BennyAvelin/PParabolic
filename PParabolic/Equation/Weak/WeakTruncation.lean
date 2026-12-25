/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
public import PParabolic.Equation.Weak.PrimitiveDifference.Constant
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff

namespace Wiener.LocalEnergy.Weak
open Wiener.Evolution

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue {n : ℕ} (h : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ := PParabolic.Analysis.Internal.movingTimeAverage h (fun t => u (y.1,t)) y.2

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient {n : ℕ} (h : ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n := PParabolic.Analysis.Internal.movingTimeAverage h (fun t => G (y.1,t)) y.2

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux {n : ℕ} (p : PParabolic.Exponent) (h : ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.pFlux p (G (y.1,t))) y.2

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope (k d r : ℝ) : ℝ := if k-d < r ∧ r < k then -d⁻¹ else 0

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand {n : ℕ} (p : PParabolic.Exponent) (k d : ℝ)
    (u phi : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)

@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand {n : ℕ} (p : PParabolic.Exponent) (k d h : ℝ)
    (u phi : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y +
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y)*
      inner ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y) +
    phi y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y)*
      inner ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y) (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G y)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.essInf_min_positive_measure {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ)
    (E : Set (PParabolic.Space n × ℝ)) (hE : MeasurableSet E) (hpos : 0 < volume E) :
    essInf (fun y => (min (u y) k : EReal)) (volume.restrict E) =
      min (essInf (fun y => (u y : EReal)) (volume.restrict E)) (k : EReal) := by
  have _ := hE
  have hmu : volume.restrict E ≠ 0 := fun he =>
    (ne_of_gt hpos) (Measure.restrict_eq_zero.mp he)
  let : NeZero (volume.restrict E) := ⟨hmu⟩
  have hmin : (fun y => (min (u y) k : EReal)) =
      (fun y => min (u y : EReal) (k : EReal)) := by
    funext y
    norm_cast
  rw [hmin]
  apply le_antisymm
  · apply le_min
    · exact essInf_mono_ae (ae_of_all _ fun y => min_le_left _ _)
    · calc
        essInf (fun y => min (u y : EReal) (k : EReal)) (volume.restrict E) ≤
          essInf (fun _ => (k : EReal)) (volume.restrict E) :=
            essInf_mono_ae (ae_of_all _ fun y => min_le_right _ _)
        _ = k := essInf_const' _
  · exact le_essInf_of_ae_le _ (by
      filter_upwards [ae_essInf_le (μ := volume.restrict E) (f := fun y => (u y : EReal))] with y hy
      exact min_le_min hy le_rfl)

/-- The non-null measure is essential: the empty essential infimum is top. -/
private theorem essInf_min_of_ne_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ ≠ 0) (u : α → ℝ) (k : ℝ) :
    essInf (fun y => (min (u y) k : EReal)) μ =
      min (essInf (fun y => (u y : EReal)) μ) (k : EReal) := by
  let : NeZero μ := ⟨hμ⟩
  have hmin : (fun y => (min (u y) k : EReal)) =
      (fun y => min (u y : EReal) (k : EReal)) := by
    funext y
    norm_cast
  rw [hmin]
  apply le_antisymm
  · apply le_min
    · exact essInf_mono_ae (ae_of_all _ fun y => min_le_left _ _)
    · calc
        essInf (fun y => min (u y : EReal) (k : EReal)) μ ≤
          essInf (fun _ => (k : EReal)) μ :=
            essInf_mono_ae (ae_of_all _ fun y => min_le_right _ _)
        _ = k := essInf_const' _
  · exact le_essInf_of_ae_le _ (by
      filter_upwards [ae_essInf_le (μ := μ) (f := fun y => (u y : EReal))] with y hy
      exact min_le_min hy le_rfl)

/-- Canonical lower regularization commutes with a constant upper truncation
on every open set, without a PDE or finiteness hypothesis. -/
private theorem canonicalLower_min {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ) (z : U) :
    PParabolic.essLiminf U (fun y => min (u y) k) z =
      min (PParabolic.essLiminf U u z) (k : EReal) := by
  rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball,
    PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_iSup_ball]
  have hm (r : ℝ) (hr : 0 < r) :
      (volume.restrict U).restrict (Metric.ball z.val r) ≠ 0 := by
    intro heq
    have hp : 0 < volume (Metric.ball z.val r ∩ U) :=
      Measure.measure_pos_of_mem_nhds volume
        (inter_mem (Metric.ball_mem_nhds z.val hr) (hU.mem_nhds z.property))
    have hmass : ((volume.restrict U).restrict (Metric.ball z.val r)) univ =
        volume (Metric.ball z.val r ∩ U) := by
      rw [Measure.restrict_apply_univ, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    rw [heq] at hmass
    simpa only [Measure.coe_zero, Pi.zero_apply] using hp.ne' hmass.symm
  trans ⨆ r : ℝ, ⨆ _ : 0 < r,
    min (essInf (fun y => (u y : EReal))
      ((volume.restrict U).restrict (Metric.ball z.val r))) (k : EReal)
  · apply iSup_congr
    intro r
    apply iSup_congr
    intro hr
    exact essInf_min_of_ne_zero _ (hm r hr) u k
  · change (⨆ r : ℝ, ⨆ _ : 0 < r, _ ⊓ (k : EReal)) =
      (⨆ r : ℝ, ⨆ _ : 0 < r, _) ⊓ (k : EReal)
    rw [iSup_inf_eq]
    congr 1
    funext r
    rw [iSup_inf_eq]

/-- Literal spatial min rule, including the corner level through the
zero-gradient-on-level theorem. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.min_const_weakGradient {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) (k : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => min (w x) k)
      (fun x i => if w x < k then w.grad x i else 0) := by
  have hw := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w (fun r => min r k) 1
    (LipschitzWith.id.min_const k)
  have hd (r : ℝ) (hr : r ≠ k) :
      deriv (fun s => min s k) r = if r < k then 1 else 0 := by
    rcases lt_or_gt_of_ne hr with hr | hr
    · rw [if_pos hr]
      apply HasDerivAt.deriv
      apply (hasDerivAt_id r).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hr] with s hs
      exact min_eq_left (show s < k from hs).le
    · rw [if_neg (not_lt_of_ge hr.le)]
      apply HasDerivAt.deriv
      apply (hasDerivAt_const r k).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact min_eq_right (show k < s from hs).le
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {k} (measure_singleton _)
  filter_upwards [hz] with x hx
  by_cases he : w x = k
  · have hh := hx (by simpa only [mem_singleton_iff] using he)
    simp only [hh, Pi.zero_apply, mul_zero, ite_self]
  · rw [hd (w x) he]
    split_ifs <;> simp only [one_mul, zero_mul]

/-- Upper truncation preserves the full Raw local energy class, with the
same original gradient on the strict sublevel set. No PDE sign is assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.min_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) := by
  have hscalar : Continuous (fun r : ℝ => min r k) :=
    (LipschitzWith.id.min_const k).continuous
  have hmask : NullMeasurableSet {y | u y < k} (volume.restrict U) :=
    nullMeasurableSet_lt hu.1.aemeasurable aemeasurable_const
  have hgm : AEStronglyMeasurable (fun y => if u y < k then G y else 0)
      (volume.restrict U) := hu.2.1.indicator₀ hmask
  refine ⟨hscalar.comp_aestronglyMeasurable hu.1, hgm, ?_⟩
  intro D hD hc a b hab hDU
  have hE := hu.2.2 D hD hc a b hab hDU
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hv : MemLp (fun y => min (u y) k) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply ((hE.value_memLp.norm).add (memLp_const |k|)).mono'
      (hscalar.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs]
    rcases le_total (u y) k with hy | hy
    · rw [min_eq_left hy]
      exact le_add_of_nonneg_right (abs_nonneg k)
    · rw [min_eq_right hy]
      exact le_add_of_nonneg_left (norm_nonneg (u y))
  have hmaskD : NullMeasurableSet {y | u y < k} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hg : MemLp (fun y => if u y < k then G y else 0)
      p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply hE.gradient_memLp.norm.mono' (hE.gradient_memLp.aestronglyMeasurable.indicator₀ hmaskD)
    filter_upwards with y
    change ‖if u y < k then G y else 0‖ ≤ ‖G y‖
    split_ifs
    · exact le_rfl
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
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.min_const_weakGradient p D hD hb w k
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  filter_upwards with x
  split_ifs <;> rfl

/-- The source lower test is exactly the normalized bounded cap. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap {k d r : ℝ} (hd : 0 < d) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-r)/d := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
  calc
    min 1 (max 0 ((k-r)/d)) = min (d/d) (max (0/d) ((k-r)/d)) := by
      rw [div_self hd.ne', zero_div]
    _ = min d (max (k-r) 0)/d := by
      rw [max_div_div_right hd.le, min_div_div_right hd.le, max_comm 0 (k-r)]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds {k d r : ℝ} (_hd : 0 < d) :
    0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous (k d : ℝ) :
    Continuous (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d) :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const d))

/-- The normalized capped energy gives the ACTUAL source primitive, with its
normalization at zero retained. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_eq_cap {k d : ℝ} (hd : 0 < d) (r : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d r =
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d k-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-r))/d := by
  let H : ℝ → ℝ := fun s => -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-s)/d
  have hder (s : ℝ) : HasDerivAt H (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d s) s := by
    have hh := ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt d (k-s)).comp s
      ((hasDerivAt_const s k).sub (hasDerivAt_id s))).neg.div_const d
    simpa only [H, Function.comp_def, Pi.neg_apply, zero_sub, mul_neg, mul_one, neg_neg,
      PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap hd] using hh
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hder s) ((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous k d).intervalIntegrable 0 r)
  change (∫ s in (0:ℝ)..r, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d s) = _
  rw [hi]
  dsimp only [H]
  ring_nf

/-- The linear branch of the finite cap primitive. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_linear {M s : ℝ} (hM : 0 ≤ M) (hMs : M ≤ s) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s = M*s-M^2/2 := by
  have hc := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 M) (hc.intervalIntegrable M s)
  have he : (∫ r in M..s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r) = M*(s-M) := by
    calc
      _ = ∫ _ in M..s, M := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hMs] at hr
        exact min_eq_left (hr.1.trans (le_max_left _ _))
      _ = M*(s-M) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hstart := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hM (le_refl M)
  rw [max_eq_left hM] at hstart
  change (∫ r in (0:ℝ)..s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M r) = _
  rw [← hi, he]
  change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M M + M*(s-M) = _
  rw [hstart]
  ring_nf

/-- Division is only by positive caps; the limit keeps the whole positive part. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_cappedPositiveEnergy (s : ℝ) :
    Tendsto (fun d => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d s/d) (𝓝[>] (0:ℝ)) (𝓝 (max s 0)) := by
  by_cases hs : 0 < s
  · rw [max_eq_left hs.le]
    have he : (fun d => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d s/d) =ᶠ[𝓝[>] (0:ℝ)]
        (fun d => s-d/2) := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hs)] with d hd hds
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_linear (show 0 < d from hd).le (show d < s from hds).le]
      field_simp [(show 0 < d from hd).ne']
    apply Tendsto.congr' he.symm
    simpa only [zero_div, sub_zero] using
      (tendsto_const_nhds.sub ((show Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).div_const (2:ℝ)))
  · have hs0 : s ≤ 0 := le_of_not_gt hs
    rw [max_eq_right hs0]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos (show 0 < d from hd).le hs0, zero_div]

/-- The source primitive converges with exactly its normalization H(0)=0. -/
private theorem tendsto_lowerTruncationPrimitive (k r : ℝ) :
    Tendsto (fun d => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d r) (𝓝[>] (0:ℝ))
      (𝓝 (min r k-min 0 k)) := by
  have ht := (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_cappedPositiveEnergy k).sub
    (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_cappedPositiveEnergy (k-r))
  have he : max k 0-max (k-r) 0 = min r k-min 0 k := by
    rcases le_total 0 k with hk | hk <;> rcases le_total r k with hr | hr
    · rw [max_eq_left hk, max_eq_left (sub_nonneg.mpr hr), min_eq_left hr, min_eq_left hk]
      ring_nf
    · rw [max_eq_left hk, max_eq_right (sub_nonpos.mpr hr), min_eq_right hr, min_eq_left hk]
    · rw [max_eq_right hk, max_eq_left (sub_nonneg.mpr hr), min_eq_left hr, min_eq_right hk]
      ring_nf
    · rw [max_eq_right hk, max_eq_right (sub_nonpos.mpr hr), min_eq_right hr, min_eq_right hk]
      ring_nf
  rw [he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_eq_cap (show 0 < d from hd), sub_div]

/-- The normalized primitive is dominated by the ORIGINAL linear datum. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cappedPositiveEnergy_bound {d : ℝ} (hd : 0 < d) (s : ℝ) :
    ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d s/d‖ ≤ ‖s‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hd.le s) hd.le), div_le_iff₀ hd]
  simpa only [Real.norm_eq_abs, mul_comm] using
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear hd.le s).trans
      (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hd.le)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lowerTruncationTest (k r : ℝ) :
    Tendsto (fun d => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r) (𝓝[>] (0:ℝ))
      (𝓝 (if r < k then 1 else 0)) := by
  by_cases hr : r < k
  · rw [if_pos hr]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr hr))] with d hd hds
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap (show 0 < d from hd)]
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, min_eq_left
      ((show d < k-r from hds).le.trans (le_max_left _ _)), div_self (show 0 < d from hd).ne']
  · rw [if_neg hr]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap (show 0 < d from hd), PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hr)), min_eq_right (show 0 < d from hd).le, zero_div]

/-- Genuine L1 dominated convergence for the two nonenergy terms. These are
honest coefficient hypotheses, later derived from the original source classes. -/
private theorem normalized_lower_pairings_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v a b : α → ℝ) (hv : Integrable v μ)
    (ha : MemLp a ∞ μ) (hb : Integrable b μ) :
    (∀ d : ℝ, 0 < d →
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (v y)/d*a y) μ ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 d (-v y)*b y) μ) ∧
    Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (v y)/d*a y ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, max (v y) 0*a y ∂μ)) ∧
    Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 d (-v y)*b y ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, if 0 < v y then b y else 0 ∂μ)) := by
  have hbound : Integrable (fun y => ‖v y‖*‖a y‖) μ := by
    apply (hv.norm.mul_of_top_right ha.norm).congr
    filter_upwards with y
    exact mul_comm _ _
  have hEm (d : ℝ) : AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (v y)/d*a y) μ :=
    by
      apply ((((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff d).continuous.comp_aestronglyMeasurable hv.1).mul
        (aestronglyMeasurable_const (b := d⁻¹))).mul ha.aestronglyMeasurable).congr
      filter_upwards with y
      simp only [Pi.mul_apply, div_eq_mul_inv]
  have hTm (d : ℝ) : AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 d (-v y)*b y) μ :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous 0 d).comp_aestronglyMeasurable hv.1.neg).mul hb.1
  have hEb (d : ℝ) (hd : 0 < d) : ∀ᵐ y ∂μ,
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (v y)/d*a y‖ ≤ ‖v y‖*‖a y‖ := by
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cappedPositiveEnergy_bound hd _) (norm_nonneg _)
  have hTb (d : ℝ) (hd : 0 < d) : ∀ᵐ y ∂μ,
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 d (-v y)*b y‖ ≤ ‖b y‖ := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).2
  refine ⟨fun d hd => ⟨hbound.mono' (hEm d) (hEb d hd), hb.norm.mono' (hTm d) (hTb d hd)⟩, ?_, ?_⟩
  · have hbev : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᵐ y ∂μ,
        ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (v y)/d*a y‖ ≤ ‖v y‖*‖a y‖ := by
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact hEb d (show 0 < d from hd)
    exact tendsto_integral_filter_of_dominated_convergence (fun y => ‖v y‖*‖a y‖)
      (Eventually.of_forall hEm) hbev hbound (Eventually.of_forall fun y =>
        (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_cappedPositiveEnergy (v y)).mul tendsto_const_nhds)
  · have hbev : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᵐ y ∂μ,
        ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 d (-v y)*b y‖ ≤ ‖b y‖ := by
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact hTb d (show 0 < d from hd)
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖b y‖)
      (Eventually.of_forall hTm) hbev hb.norm
    filter_upwards with y
    have ht := (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lowerTruncationTest 0 (-v y)).mul
      (tendsto_const_nhds (x := b y))
    simpa only [neg_lt_zero, ite_mul, one_mul, zero_mul] using ht

/-- The ORIGINAL supersolution supplies the full normalized finite-delta
inequality, including the favorable energy on its actual active band. -/
private theorem Raw.IsWeakSupersolutionOn.lower_delta_distribution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k d : ℝ) (hd : 0 < d) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-u y)/d*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
    let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    let A := fun y => (if k-d < u y ∧ u y < k then ‖G y‖^p.val else 0)*η y/d
    Integrable T μ ∧ Integrable X μ ∧ Integrable A μ ∧
      0 ≤ ∫ y, A y ∂μ ∧
      (∫ y, A y ∂μ) ≤ (∫ y, T y ∂μ)+(∫ y, X y ∂μ) := by
  obtain ⟨L,hL⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz hη hcη
  obtain ⟨hTi,hAi,hXi,hsgn⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) D hD hc a b hab hQ
    k d hd c hcb η L hL hcη hsη hη01)
  dsimp only
  have hT : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-u y)/d*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) =
      (fun y => (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)/d) := by
    funext y
    ring_nf
  have hX : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =
      (fun y => (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-u y)*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))/d) := by
    funext y
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap hd]
    ring_nf
  rw [hT,hX]
  refine ⟨hTi.div_const d,hXi.div_const d,hAi.div_const d,?_,?_⟩
  · apply integral_nonneg
    intro y
    exact div_nonneg (mul_nonneg (by split_ifs <;> positivity) (hη01 y).1) hd.le
  · rw [integral_div,integral_div,integral_div,← add_div]
    exact (div_le_div_iff_of_pos_right hd).mpr hsgn

/-- The actual two remaining source pairings pass delta to zero by L1
majorants derived from the original local Lp data, in every dimension. -/
private theorem Raw.IsWeakSupersolutionOn.lower_delta_nonenergy_limit {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k : ℝ) (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-u y)/d*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, max (k-u y) 0*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)) ∧
    Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, if u y < k then
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) else 0 ∂μ)) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    exact Measure.restrict_le_self
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ∞ μ :=
    (((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))).mono_measure hμ
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hη hcη p.q volume).mono_measure hμ
  have hpair := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp) hgrad
  have hv : Integrable (fun y => k-u y) μ :=
    (integrable_const k).sub (hE.value_memLp.integrable p.q_one_lt.le)
  have ht := (normalized_lower_pairings_tendsto μ (fun y => k-u y)
    (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))
    hv hdt hpair).2
  refine ⟨ht.1,?_⟩
  have htest (d r : ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 d (-(k-r)) =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest
    congr 3
    ring_nf
  simpa only [htest,sub_pos] using ht.2

/-- A compact C1 test has genuine weak pairings with the original energy
class; no source L2 or temporal continuity is used. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand_C1 {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) {η : PParabolic.Space n × ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G η) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) from
      Measure.prod_restrict D (Ioo a b)]
    exact Measure.restrict_le_self
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))).mono_measure hμ
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hη hcη p.q volume).mono_measure hμ
  have := p.holder_conjugate
  exact (hE.value_memLp.neg.integrable_mul hdt).add
    (PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp) hgrad)

theorem _root_.PParabolic.Equation.LocalEnergy.Weak.integral_timeDerivative_cylinder_eq_zero {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {η : PParabolic.Space n × ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
  have heq : (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂(volume.restrict D).prod volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    have hleft : (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂volume.prod volume) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂volume.prod volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun hm => hy (hsη hm)),zero_apply]
    have hright : (∫ y in D ×ˢ (univ : Set ℝ), PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂volume.prod volume) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂volume.prod volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, fderiv_of_notMem_tsupport ℝ
        (fun hm => hy ⟨(hsη hm).1,mem_univ _⟩),zero_apply]
    change (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂volume.prod volume) = _
    rw [hleft,← hright,← Measure.prod_restrict,Measure.restrict_univ]
  rw [heq]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_timeDerivative_eq_zero hη hcη D

/-- The delta passage produces the ACTUAL min supersolution inequality for
an interior compact test. All pairings and the nonlinear tested sign are derived
from the original Raw supersolution, with its same designated gradient. -/
private theorem Raw.IsWeakSupersolutionOn.min_const_interior_test {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) η) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hEm := (hu.1.min_const k).2.2 D hD hc a b hab hQ
  have hi := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand_C1 (hE := hEm) hη hcη)
  refine ⟨hi,?_⟩
  obtain ⟨ht,hx⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.lower_delta_nonenergy_limit (hu := hu) D hD hc a b hab hQ k η hη hcη)
  have hpos : 0 ≤ (∫ y, max (k-u y) 0*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)+
      ∫ y, if u y < k then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) else 0 ∂μ := by
    apply ge_of_tendsto (ht.add hx)
    filter_upwards [self_mem_nhdsWithin] with d hd
    obtain ⟨_,_,_,ha,hsgn⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.lower_delta_distribution (hu := hu) D hD hc a b hab hQ
      k d (show 0 < d from hd) c hcb η hη hcη hsη hη01)
    exact ha.trans hsgn
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    exact ⟨(hsη hy).1,(hsη hy).2.1,(hsη hy).2.2.trans hcb⟩
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    exact Measure.restrict_le_self
  have hdt : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) μ :=
    (((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))).mono_measure hμ
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hη hcη p.q volume).mono_measure hμ
  have hmasked : MemLp (fun y => if u y < k then G y else 0) p.q μ := hEm.gradient_memLp
  have hflux := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hmasked) hgrad
  have hfluxeq : (fun y => inner ℝ (PParabolic.Equation.pFlux p (if u y < k then G y else 0))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =
      (fun y => if u y < k then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) else 0) := by
    funext y
    split_ifs <;> simp only [PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
  rw [hfluxeq] at hflux
  have htime : Integrable (fun y => max (k-u y) 0*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) μ := by
    apply ((hi.sub hflux).add (hdt.const_mul k)).congr
    filter_upwards with y
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) η y -
      (if u y < k then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) else 0)+
      k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = _
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,congrFun hfluxeq y]
    rcases le_total (u y) k with hy | hy
    · rw [min_eq_left hy,max_eq_left (sub_nonneg.mpr hy)]
      ring_nf
    · rw [min_eq_right hy,max_eq_right (sub_nonpos.mpr hy)]
      ring_nf
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) η =
      (fun y => max (k-u y) 0*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y+
        (if u y < k then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) else 0)-
        k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) := by
    funext y
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,congrFun hfluxeq y]
    rcases le_total (u y) k with hy | hy
    · rw [min_eq_left hy,max_eq_left (sub_nonneg.mpr hy)]
      ring_nf
    · rw [min_eq_right hy,max_eq_right (sub_nonpos.mpr hy)]
      ring_nf
  have hsplt := integral_sub (htime.add hflux) (hdt.const_mul k)
  simp only [Pi.add_apply] at hsplt
  rw [heq,hsplt,integral_add htime hflux,
    integral_const_mul,PParabolic.Equation.LocalEnergy.Weak.integral_timeDerivative_cylinder_eq_zero hη hcη hsηb,mul_zero,sub_zero]
  exact hpos

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_const_smul_test {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {η : PParabolic.Space n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (s : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (s • η) = fun y => s*PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G η y := by
  have hdt (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (s • η) y = s*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [fderiv_const_smul (hη.differentiable one_ne_zero y)]
    rfl
  have hgrad (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (s • η) y = s • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y := by
    apply PiLp.ext
    intro i
    change (fderiv ℝ (s • η) y) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = s*(fderiv ℝ η y) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [fderiv_const_smul (hη.differentiable one_ne_zero y)]
    rfl
  funext y
  rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hdt,hgrad,inner_smul_right]
  unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
  ring_nf

/-- Every nonnegative compact smooth test on an original interior cylinder,
with no unit bound or extra terminal-support premise. -/
private theorem Raw.IsWeakSupersolutionOn.min_const_cylinder_test {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k : ℝ) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (hφ : ∀ y, 0 ≤ φ.val y) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) φ.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  have hφ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
  have hEm := (hu.1.min_const k).2.2 D hD hc a b hab hQ
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand_C1 (hE := hEm) hφ1 φ.property.2.1),?_⟩
  obtain ⟨V,_,_,hVD,α,c,hα,_,hcb,hs⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  obtain ⟨B,hB⟩ := φ.property.1.continuous.norm.bddAbove_range_of_hasCompactSupport
    φ.property.2.1.norm
  have hB0 : 0 ≤ B := (norm_nonneg (φ.val 0)).trans (hB (mem_range_self 0))
  have hN : 0 < B+1 := by linarith only [hB0]
  let η : PParabolic.Space n × ℝ → ℝ := (B+1)⁻¹ • φ.val
  have hη : ContDiff ℝ 1 η := by
    simpa only [η,Pi.smul_def] using hφ1.const_smul ((B+1)⁻¹)
  have hcη : HasCompactSupport η := φ.property.2.1.smul_left
  have hsηφ : tsupport η ⊆ tsupport φ.val :=
    tsupport_smul_subset_right (fun _ => (B+1)⁻¹) φ.val
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c := by
    intro y hy
    have hh := hs (hsηφ hy)
    exact ⟨hVD (subset_closure hh.1),hα.trans hh.2.1,hh.2.2⟩
  have hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    change 0 ≤ (B+1)⁻¹*φ.val y ∧ (B+1)⁻¹*φ.val y ≤ 1
    refine ⟨mul_nonneg (inv_pos.mpr hN).le (hφ y),?_⟩
    have hy : φ.val y ≤ B+1 := (show φ.val y ≤ ‖φ.val y‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans ((hB (mem_range_self y)).trans (by linarith))
    simpa only [inv_mul_cancel₀ hN.ne'] using
      mul_le_mul_of_nonneg_left hy (inv_pos.mpr hN).le
  have hpos := ((Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.min_const_interior_test (hu := hu) D hD hc a b hab hQ k c hcb
    η hη hcη hsη hη01)).2
  change 0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => min (u y) k)
    (fun y => if u y < k then G y else 0) ((B+1)⁻¹ • φ.val) y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b at hpos
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_const_smul_test p _ _ hφ1,integral_const_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (inv_pos.mpr hN)

/-- A source point has a genuine compact ambient cylinder, with the ENTIRE
closed spatial/time product inside its original open set. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (y : U) :
    ∃ (D : Set (PParabolic.Space n)) (a b : ℝ), IsOpen D ∧ IsCompact (closure D) ∧ a < b ∧
      closure D ×ˢ Icc a b ⊆ U ∧ y.val ∈ PParabolic.spaceTimeCylinder D a b := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds y.property)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  refine ⟨Metric.ball y.val.1 r,y.val.2-r,y.val.2+r,Metric.isOpen_ball,
    (isCompact_closedBall y.val.1 r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,by linarith only [hr],?_,?_⟩
  · intro z hz
    apply he
    rw [Metric.mem_ball,Prod.dist_eq]
    have hx : dist z.1 y.val.1 ≤ r := Metric.closure_ball_subset_closedBall hz.1
    have ht : dist z.2 y.val.2 ≤ r := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith only [hz.2.1,hz.2.2]
    exact (max_le hx ht).trans_lt (by dsimp only [r]; linarith only [hε])
  · exact ⟨Metric.mem_ball_self hr,sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩

/-- Finite smooth localization on the actual joint ambient carrier. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition {n : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (V : ι → Set (PParabolic.Space n × ℝ))
    (ho : ∀ i, IsOpen (V i)) (hb : ∀ i, Bornology.IsBounded (V i))
    (hcover : K ⊆ ⋃ i, V i) :
    ∃ χ : ι → PParabolic.Space n × ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ V i) ∧ (∀ i y, 0 ≤ χ i y) ∧
      (∀ y ∈ K, ∑ i, χ i y = 1) := by
  open scoped Manifold in
    obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
      (I := 𝓘(ℝ, PParabolic.Space n × ℝ)) hK.isClosed V ho hcover
    refine ⟨fun i => f i,fun i => (f i).contMDiff.contDiff,?_,hf,
      fun i y => f.nonneg i y,?_⟩
    · intro i
      exact Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨isClosed_tsupport _,(hb i).subset (hf i)⟩
    · intro y hy
      simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one hy

/-- The weak integrand is genuinely linear in finite sums of smooth tests. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test {n : ℕ} {ι : Type*} [Fintype ι] (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ : ι → PParabolic.Space n × ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ 1 (ψ i)) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (∑ i, ψ i) = fun y => ∑ i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ i) y := by
  funext y
  have hd := fderiv_sum (u := Finset.univ) (fun i _ => (hψ i).differentiable one_ne_zero y)
  have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (∑ i, ψ i) y = ∑ i, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ i) y := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [hd]
    simp only [sum_apply]
  have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (∑ i, ψ i) y = ∑ i, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ i) y := by
    apply PiLp.ext
    intro j
    change (fderiv ℝ (∑ i,ψ i) y) (PParabolic.FunctionSpaces.Internal.basisVec j,0) = _
    rw [hd]
    simp only [sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hdt,hgrad,inner_sum,Finset.mul_sum,Finset.sum_add_distrib]

/-- Full weak supersolution preservation on arbitrary open U. The compact
original test is localized internally; no cylindrical shape or trace premise is
imposed on U or on the source. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.min_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) := by
  classical
  refine ⟨hu.1.min_const k,?_⟩
  intro φ hφ
  choose D a b hD hc hab hQ hy using (PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU)
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (D y) (a y) (b y)
  have ho (y : U) : IsOpen (V y) := (hD y).prod isOpen_Ioo
  have hb (y : U) : Bornology.IsBounded (V y) := by
    have hprod : IsCompact (closure (D y) ×ˢ Icc (a y) (b y)) := (hc y).prod isCompact_Icc
    apply hprod.isBounded.subset
    intro z hz
    exact ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hcover : tsupport φ.val ⊆ ⋃ y : U, V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,φ.property.2.2 hz⟩,hy ⟨z,φ.property.2.2 hz⟩⟩
  obtain ⟨s,hs⟩ := φ.property.2.1.elim_finite_subcover V ho hcover
  let I := {y : U // y ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {y // y ∈ s})
  have hcoverI : tsupport φ.val ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩
  obtain ⟨χ,hχ,hcχ,hsχ,hχ0,hχ1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1
    (fun i : I => V i.val) (fun i => ho i.val) (fun i => hb i.val) hcoverI
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y*φ.val y
  have hψ (i : I) : ContDiff ℝ ∞ (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ V i.val :=
    (tsupport_mul_subset_left (f := χ i) (g := φ.val)).trans (hsχ i)
  have hsum : (∑ i,ψ i) = φ.val := by
    funext z
    simp only [Finset.sum_apply,ψ]
    change (∑ i,χ i z*φ.val z) = φ.val z
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ.val
    · rw [hχ1 z hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  let v := fun y => min (u y) k
  let H := fun y => if u y < k then G y else 0
  have hlocal (i : I) : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H (ψ i)) volume ∧
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H (ψ i) y ∂volume := by
    let Φ : PParabolic.Analysis.smoothTestSubmodule (V i.val) := ⟨ψ i,hψ i,hcψ i,hsψ i⟩
    have hΦ : ∀ y, 0 ≤ Φ.val y := fun y => mul_nonneg (hχ0 i y) (hφ y)
    obtain ⟨hi,hpos⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.min_const_cylinder_test (hu := hu) (D i.val) (hD i.val) (hc i.val)
      (a i.val) (b i.val) (hab i.val) (hQ i.val) k Φ hΦ)
    have hsupp : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H (ψ i)) ⊆ V i.val := by
      intro y hyw
      by_contra hny
      exact hyw (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v H (ψ i)
        (fun hm => hny (hsψ i hm)))
    have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H (ψ i)) volume := by
      have hion : IntegrableOn (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H (ψ i)) (V i.val)
          (volume : Measure (PParabolic.Space n × ℝ)) := by
        rw [IntegrableOn,Measure.volume_eq_prod]
        change Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H (ψ i))
          ((volume.prod volume).restrict (D i.val ×ˢ Ioo (a i.val) (b i.val)))
        rw [← Measure.prod_restrict]
        exact hi
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hion
    have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p v H (hsψ i)
    rw [← Measure.volume_eq_prod] at heq
    exact ⟨hglobal,heq ▸ hpos⟩
  have hlin := PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p v H ψ (fun i => (hψ i).of_le (by simp))
  rw [hsum] at hlin
  have hglobal : 0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y ∂volume := by
    rw [hlin,integral_finsetSum Finset.univ (fun i _ => (hlocal i).1)]
    exact Finset.sum_nonneg fun i _ => (hlocal i).2
  have heq : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y ∂volume.restrict U) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hyU
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v H φ.val
      (fun hm => hyU (φ.property.2.2 hm))
  rw [heq]
  exact hglobal

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_hasDerivAt (k d r : ℝ) :
    HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d) (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r) r := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous k d).intervalIntegrable 0 r)
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous k d).stronglyMeasurableAtFilter _ _)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous k d).continuousAt

private theorem lowerTruncationPrimitive_bound {k d : ℝ} (hd : 0 < d) (r : ℝ) :
    ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d r‖ ≤ ‖r‖ := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := r) (f := PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d) (C := 1) (by
      intro s _
      rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).1]
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).2)
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive,one_mul,sub_zero,Real.norm_eq_abs] using hh

/-- Literal source H_delta/T_delta convergence with honest coefficient L1
majorants. No PDE inequality is an input to this scalar pairing lemma. -/
private theorem lower_primitive_pairings_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u a b : α → ℝ) (k : ℝ) (hu : Integrable u μ)
    (ha : MemLp a ∞ μ) (hb : Integrable b μ) :
    let F := fun d y => -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (u y)*a y+
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*b y
    let f := fun y => -(min (u y) k-min 0 k)*a y+
      (if u y < k then b y else 0)
    (∀ d : ℝ, 0 < d → Integrable (F d) μ) ∧ Integrable f μ ∧
      Tendsto (fun d => ∫ y, F d y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, f y ∂μ)) := by
  dsimp only
  let B := fun y => ‖u y‖*‖a y‖+‖b y‖
  have hBi : Integrable B μ := by
    apply ((hu.norm.mul_of_top_right ha.norm).add hb.norm).congr
    filter_upwards with y
    change ‖a y‖*‖u y‖+‖b y‖ = _
    dsimp only [B]
    rw [mul_comm]
  have hFm (d : ℝ) : AEStronglyMeasurable
      (fun y => -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (u y)*a y+
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*b y) μ := by
    have hc : Continuous (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d) :=
      continuous_iff_continuousAt.mpr fun r => (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_hasDerivAt k d r).continuousAt
    exact ((hc.comp_aestronglyMeasurable hu.aestronglyMeasurable).neg.mul ha.aestronglyMeasurable).add
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous k d).comp_aestronglyMeasurable hu.aestronglyMeasurable).mul hb.1)
  have hFb (d : ℝ) (hd : 0 < d) : ∀ᵐ y ∂μ,
      ‖-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (u y)*a y+
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*b y‖ ≤ B y := by
    filter_upwards with y
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_right (lowerTruncationPrimitive_bound hd _) (norm_nonneg _)
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).2
  have hfm : AEStronglyMeasurable (fun y => -(min (u y) k-min 0 k)*a y+
      (if u y < k then b y else 0)) μ := by
    have hm := ((LipschitzWith.id.min_const k).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    exact (((hm.sub aestronglyMeasurable_const).neg.mul ha.aestronglyMeasurable).add
      (hb.1.indicator₀ (nullMeasurableSet_lt hu.aestronglyMeasurable.aemeasurable aemeasurable_const)))
  have hfb : ∀ᵐ y ∂μ, ‖-(min (u y) k-min 0 k)*a y+
      (if u y < k then b y else 0)‖ ≤ B y := by
    filter_upwards with y
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul,norm_neg]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [NNReal.coe_one,one_mul,sub_zero,id_eq] using
        (LipschitzWith.id.min_const k).norm_sub_le (u y) 0
    · split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (b y)
  have hbev : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᵐ y ∂μ,
      ‖-PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (u y)*a y+
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)*b y‖ ≤ B y := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact hFb d (show 0 < d from hd)
  refine ⟨fun d hd => hBi.mono' (hFm d) (hFb d hd),hBi.mono' hfm hfb,?_⟩
  apply tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hFm) hbev hBi
  filter_upwards with y
  have ht := ((tendsto_lowerTruncationPrimitive k (u y)).neg.mul
    (tendsto_const_nhds (x := a y))).add
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lowerTruncationTest k (u y)).mul (tendsto_const_nhds (x := b y)))
  simpa only [ite_mul,one_mul,zero_mul] using ht

/-- The original source itself supplies L1 value and flux on every compact
subset of U; global integrability on U is neither assumed nor asserted. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrableOn_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn u K volume ∧ IntegrableOn (fun y => ‖PParabolic.Equation.pFlux p (G y)‖) K volume := by
  have hlu : LocallyIntegrableOn u U volume := by
    intro y hy
    obtain ⟨D,a,b,hD,hc,hab,hQ,hym⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU ⟨y,hy⟩
    have hE := hu.2.2 D hD hc a b hab hQ
    have hbD := hc.isBounded.subset subset_closure
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
    refine ⟨PParabolic.spaceTimeCylinder D a b,nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hym),?_⟩
    rw [IntegrableOn,Measure.volume_eq_prod]
    change Integrable u ((volume.prod volume).restrict (D ×ˢ Ioo a b))
    rw [← Measure.prod_restrict]
    exact hE.value_memLp.integrable p.q_one_lt.le
  have hlF : LocallyIntegrableOn (fun y => ‖PParabolic.Equation.pFlux p (G y)‖) U volume := by
    intro y hy
    obtain ⟨D,a,b,hD,hc,hab,hQ,hym⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU ⟨y,hy⟩
    have hE := hu.2.2 D hD hc a b hab hQ
    have hbD := hc.isBounded.subset subset_closure
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
    refine ⟨PParabolic.spaceTimeCylinder D a b,nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hym),?_⟩
    rw [IntegrableOn,Measure.volume_eq_prod]
    change Integrable (fun y => ‖PParabolic.Equation.pFlux p (G y)‖) ((volume.prod volume).restrict (D ×ˢ Ioo a b))
    rw [← Measure.prod_restrict]
    exact ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).integrable p.dual.q_one_lt.le).norm
  exact ⟨hlu.integrableOn_compact_subset hKU hK,hlF.integrableOn_compact_subset hKU hK⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand_eq_zero_of_notMem_tsupport {n : ℕ} (p : PParabolic.Exponent)
    (k d : ℝ) (u φ : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport φ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ G y = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hy
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y = 0 := by
    apply PiLp.ext
    intro i
    change (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hd,zero_apply]
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hd,zero_apply,hg,inner_zero_right,mul_zero,add_zero]

/-- Assuming `hu` is a Raw weak supersolution and `_hphi` is nonnegative,
upper truncation at `k` has the stated residual limit and preserves the weak
supersolution property and canonical lower representative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weak_min_delta_limit {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ)
    (phi : PParabolic.Analysis.smoothTestSubmodule U) (_hphi : ∀ y, 0 ≤ phi.val y) :
    let v := fun y => min (u y) k
    let H := fun y => if u y < k then G y else 0
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val) (volume.restrict U) ∧
    Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂volume.restrict U)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val y ∂volume.restrict U)) ∧
    (∀ r : ℝ, Tendsto (fun d => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d r) (𝓝[>] (0:ℝ))
      (𝓝 (min r k-min 0 k))) ∧
    PParabolic.IsWeakSupersolutionWith p U v H ∧
    (∀ z : U, PParabolic.essLiminf U v z =
      min (PParabolic.essLiminf U u z) (k : EReal)) := by
  classical
  let K := tsupport phi.val
  let μ := volume.restrict K
  let v := fun y => min (u y) k
  let H := fun y => if u y < k then G y else 0
  let B := fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
  let L := fun y => -(min (u y) k-min 0 k)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
    (if u y < k then B y else 0)
  have hK : IsCompact K := phi.property.2.1
  have hKU : K ⊆ U := phi.property.2.2
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨huK,hFK⟩ := hu.1.integrableOn_compact hU hK hKU
  have hphi1 : ContDiff ℝ 1 phi.val := phi.property.1.of_le (by simp)
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative phi.property.1 phi.property.2.1 ∞ volume).restrict K
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient phi.property.1 phi.property.2.1 ∞ volume).restrict K
  have hGm : AEStronglyMeasurable G μ :=
    hu.1.2.1.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hBm : AEStronglyMeasurable B μ :=
    ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hGm).inner hgrad.aestronglyMeasurable
  have hBi : Integrable B μ := by
    apply (hFK.mul_of_top_right hgrad.norm).mono' hBm
    filter_upwards with y
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  obtain ⟨_,hLi,hlim⟩ := Wiener.LocalEnergy.Weak.lower_primitive_pairings_tendsto μ u (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val) B k huK hdt hBi
  have hfluxeq (y : PParabolic.Space n × ℝ) : inner ℝ (PParabolic.Equation.pFlux p (H y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y) =
      if u y < k then B y else 0 := by
    dsimp only [H,B]
    split_ifs <;> simp only [PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
  have hLeq : L = fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val y+
      min 0 k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y := by
    funext y
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hfluxeq]
    dsimp only [L,v]
    ring_nf
  have hdt1 : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val) μ := hdt.integrable (by simp)
  have hwi : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val) μ := by
    apply (hLi.sub (hdt1.const_mul (min 0 k))).congr
    filter_upwards with y
    change L y-min 0 k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y = _
    rw [hLeq]
    exact add_sub_cancel_right _ _
  have hws : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val) ⊆ K := by
    intro y hy
    by_contra hny
    exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v H phi.val hny)
  have hwig : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val) volume :=
    (integrableOn_iff_integrable_of_support_subset hws).mp hwi
  have heqW (S : Set (PParabolic.Space n × ℝ)) (hKS : K ⊆ S) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val y ∂volume.restrict S) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v H phi.val (fun hm => hy (hKS hm))
  have heqN (d : ℝ) (S : Set (PParabolic.Space n × ℝ)) (hKS : K ⊆ S) :
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂volume.restrict S) =
      ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand_eq_zero_of_notMem_tsupport p k d u phi.val G
      (fun hm => hy (hKS hm))
  have hdtzero : (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y ∂μ) = 0 := by
    have heq : (∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y ∂μ) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,fderiv_of_notMem_tsupport ℝ hy,zero_apply]
    rw [heq]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero hphi1 phi.property.2.1
  have hLinteg : (∫ y, L y ∂μ) = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val y ∂volume.restrict U := by
    rw [hLeq,integral_add hwi (hdt1.const_mul (min 0 k)),integral_const_mul,hdtzero,mul_zero,add_zero]
    exact (heqW K subset_rfl).trans (heqW U hKU).symm
  refine ⟨hwig.mono_measure Measure.restrict_le_self,?_,Wiener.LocalEnergy.Weak.tendsto_lowerTruncationPrimitive k,
    hu.min_const hU k,Wiener.LocalEnergy.Weak.canonicalLower_min U hU u k⟩
  change Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂volume.restrict U)
    (𝓝[>] (0:ℝ)) (𝓝 (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H phi.val y ∂volume.restrict U))
  have heqFun : (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂volume.restrict U) =
      (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂μ) := by
    funext d
    exact (heqN d U hKU).trans (heqN d K subset_rfl).symm
  rw [heqFun]
  change Tendsto (fun d => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂μ)
    (𝓝[>] (0:ℝ)) (𝓝 (∫ y, L y ∂μ)) at hlim
  rw [hLinteg] at hlim
  exact hlim

/-- The whole weak-truncation lemma: full PDE preservation and the canonical
pointwise identity on the original arbitrary open source. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weak_truncation {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun y => min (u y) k)
      (fun y => if u y < k then G y else 0) ∧
    ∀ z : U, PParabolic.essLiminf U (fun y => min (u y) k) z =
      min (PParabolic.essLiminf U u z) (k : EReal) := by
  exact ⟨hu.min_const hU k,Wiener.LocalEnergy.Weak.canonicalLower_min U hU u k⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_gradient_power_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun y => ‖G y‖^p.val) K volume := by
  have hl : LocallyIntegrableOn (fun y => ‖G y‖^p.val) U volume := by
    intro y hy
    obtain ⟨D,a,b,hD,hc,hab,hQ,hym⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU ⟨y,hy⟩
    have hE := hu.2.2 D hD hc a b hab hQ
    have hpow : Integrable (fun y => ‖G y‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
      have hp := hE.gradient_memLp.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
      exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hp)
    refine ⟨PParabolic.spaceTimeCylinder D a b,nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hym),?_⟩
    rw [IntegrableOn,Measure.volume_eq_prod]
    change Integrable (fun y => ‖G y‖^p.val) ((volume.prod volume).restrict (D ×ˢ Ioo a b))
    rw [← Measure.prod_restrict]
    exact hpow
  exact hl.integrableOn_compact_subset hKU hK

private theorem deltaSlope_bounds {k d r : ℝ} (hd : 0 < d) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d r ≤ 0 ∧ ‖PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d r‖ ≤ d⁻¹ := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope
  split_ifs
  · exact ⟨neg_nonpos.mpr (inv_pos.mpr hd).le,by rw [norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]⟩
  · exact ⟨le_rfl,by simpa only [norm_zero] using (inv_pos.mpr hd).le⟩

/-- Assuming `hu` is a Raw weak supersolution and `hphi` is nonnegative, the
favorable-sign energy pairing is integrable and has nonnegative negative
integral for every `p > 1`. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weak_min_favorable_energy {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k d : ℝ) (hd : 0 < d)
    (phi : PParabolic.Analysis.smoothTestSubmodule U) (hphi : ∀ y, 0 ≤ phi.val y) :
    Integrable (fun y => phi.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val) (volume.restrict U) ∧
    0 ≤ -∫ y, phi.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val ∂volume.restrict U := by
  let K := tsupport phi.val
  let μ := volume.restrict K
  let f := fun y => phi.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val
  have hpow := hu.1.integrable_gradient_power_compact hU phi.property.2.1 phi.property.2.2
  have hum : AEStronglyMeasurable u μ :=
    hu.1.1.mono_measure (Measure.restrict_mono phi.property.2.2 le_rfl)
  have hband : NullMeasurableSet {y | k-d < u y ∧ u y < k} μ :=
    (nullMeasurableSet_lt aemeasurable_const hum.aemeasurable).inter
      (nullMeasurableSet_lt hum.aemeasurable aemeasurable_const)
  have hδm : AEStronglyMeasurable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)) μ := by
    apply ((aestronglyMeasurable_const (b := -d⁻¹)).indicator₀ hband).congr
    filter_upwards with y
    simp only [Set.indicator_apply,mem_ofPred_eq,PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope]
  have hδ : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)) ∞ μ :=
    memLp_top_of_bound hδm d⁻¹ (Eventually.of_forall fun _ => (Wiener.LocalEnergy.Weak.deltaSlope_bounds hd).2)
  have hφ : MemLp phi.val ∞ μ :=
    (phi.property.1.continuous.memLp_of_hasCompactSupport phi.property.2.1).restrict K
  have hfi : Integrable f μ := by
    apply ((hpow.mul_of_top_right hδ).mul_of_top_right hφ).congr
    filter_upwards with y
    dsimp only [f]
    simp only [Pi.mul_apply]
    ring_nf
  have hs : Function.support f ⊆ K := by
    intro y hy
    by_contra hny
    apply hy
    dsimp only [f]
    rw [image_eq_zero_of_notMem_tsupport hny,zero_mul,zero_mul]
  have hfig : Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset hs).mp hfi
  refine ⟨hfig.mono_measure Measure.restrict_le_self,?_⟩
  apply neg_nonneg.mpr
  apply integral_nonpos
  intro y
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hphi y) (Wiener.LocalEnergy.Weak.deltaSlope_bounds hd).1)
    (Real.rpow_nonneg (norm_nonneg _) _)

end Wiener.LocalEnergy.Weak
