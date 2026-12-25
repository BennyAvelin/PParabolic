/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Spatial translation and Banach-valued mollification in Lp. The kernel below is
a polynomial expression built from `smoothTransition`.
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.SpatialLpMollification
end Wiener.SpatialLpMollification


/-! Global spatial Lp smoothing on the original coordinate carrier.

Contraction and convergence use the target norm, including the physical
Euclidean norm when the target is `HilbertVec n`. No global L1 or state cap
is required. These results concern function values and do not assert a
weak-gradient commutation identity.
-/

@[expose] public section

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

noncomputable section

namespace Wiener.SpatialLpMollification

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X]

/-- Assuming `hf` is in `Lp`, every right translate remains in `Lp`; no
boundedness assumption is needed. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.memLp_translate (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) (s : PParabolic.Space n) :
    MemLp (fun t => f (t - s)) p.q volume :=
  hf.comp_measurePreserving (measurePreserving_sub_right volume s)

/-- Assuming `hf` is in `Lp`, the translation difference tends to zero in the
`Lp` seminorm. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_translate_sub (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) :
    Tendsto (fun s : PParabolic.Space n => eLpNorm (fun t => f (t - s) - f t) p.q volume)
      (𝓝 0) (𝓝 0) := by
  have : Fact (p.q ≠ ∞) := ⟨by exact ENNReal.ofReal_ne_top⟩
  have hc : Continuous (fun s : PParabolic.Space n =>
      edist ((DomAddAct.mk (-s) : (PParabolic.Space n)ᵈᵃᵃ) +ᵥ hf.toLp f) (hf.toLp f)) := by
    fun_prop
  have heq (s : PParabolic.Space n) :
      edist ((DomAddAct.mk (-s) : (PParabolic.Space n)ᵈᵃᵃ) +ᵥ hf.toLp f) (hf.toLp f) =
        eLpNorm (fun t => f (t - s) - f t) p.q volume := by
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    congr 1
    funext t
    simp only [Pi.sub_apply, vadd_eq_add, sub_eq_add_neg, add_comm (-s)]
  have hz : edist ((DomAddAct.mk (-(0 : PParabolic.Space n)) : (PParabolic.Space n)ᵈᵃᵃ) +ᵥ hf.toLp f)
      (hf.toLp f) = 0 := by simp
  simpa only [hz, heq] using (hc.tendsto (0 : PParabolic.Space n))

variable [NormedSpace ℝ X]

section Average
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
private theorem average_bound (p : PParabolic.Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) hF.integral_prod_right', p.q_toReal, one_div]
  apply (ENNReal.rpow_inv_le_iff p.pos).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ p.val ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_eNorm ht] using
            eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun s => F (t, s))
               (show 1 ≤ p.q from Fact.out))
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) ht,
        p.q_toReal, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ p.val ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ p.val ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC, hF.prodMk_right] with s hs hsm
      rw [eLpNorm_eq_eLpNorm' (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) hsm, p.q_toReal] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
      exact ENNReal.rpow_le_rpow hs p.pos.le
    _ = C ^ p.val := by simp only [lintegral_const, measure_univ, mul_one]

/-- The probability-average estimate used by this averaging construction. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.eLpNorm_probability_average_le (p : PParabolic.Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C :=
  average_bound p hF hC
end Average

private theorem kernel_probability {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (κ s))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn), hi, ENNReal.ofReal_one]

private theorem kernel_integral {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hn : ∀ s, 0 ≤ κ s) (g : PParabolic.Space n → X) :
    (∫ s, g s ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      ∫ s, κ s • g s := by
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

omit [NormedSpace ℝ X] in
private theorem translation_product (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) (ν : Measure (PParabolic.Space n)) [SFinite ν] :
    AEStronglyMeasurable (fun z : PParabolic.Space n × PParabolic.Space n => f (z.1 - z.2)) (volume.prod ν) :=
  hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
    (measurePreserving_sub_prod volume ν)

/-- Assuming `hf` is in `Lp` and `κ` is continuous, compactly supported,
nonnegative, and normalized, convolution contracts the global Banach-valued
`Lp` seminorm. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.eLpNorm_convolution_le (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (κ ⋆[lsmul ℝ ℝ, volume] f) p.q volume ≤ eLpNorm f p.q volume := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := Wiener.SpatialLpMollification.kernel_probability hc hs hn hi
  have hb := Wiener.SpatialLpMollification.average_bound p (Wiener.SpatialLpMollification.translation_product p hf ν)
    (C := eLpNorm f p.q volume) (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_sub_right volume s)).le)
  dsimp only [ν] at hb
  change eLpNorm (fun t => ∫ s, κ s • f (t - s)) p.q volume ≤ _
  simpa only [Wiener.SpatialLpMollification.kernel_integral hc hn] using hb

/-- Assuming `hf` is in `Lp` and `κ` is continuous, compactly supported,
nonnegative, and normalized, the convolution is globally in `Lp`, even when
the input is not globally `L1`. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.memLp_convolution (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    MemLp (κ ⋆[lsmul ℝ ℝ, volume] f) p.q volume := by
  exact (memLp_iff_eLpNorm_of_pos (p := p.q) (ENNReal.ofReal_pos.mpr p.pos)).2
    ((PParabolic.Analysis.Internal.SpatialLpMollification.eLpNorm_convolution_le p hf hc hs hn hi).trans_lt hf.eLpNorm_lt_top)

/-- Assuming `hf` is in `Lp`, the convolution integral of a compactly supported
continuous kernel exists at every time. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) : ConvolutionExists κ f (lsmul ℝ ℝ) volume :=
  hs.convolutionExists_left (lsmul ℝ ℝ) hc (hf.locallyIntegrable Fact.out)

section Approximation
variable [CompleteSpace X]

private theorem convolution_sub_eq_average (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) (t : PParabolic.Space n) :
    (∫ s, (f (t - s) - f t) ∂(volume.withDensity (fun s => ENNReal.ofReal (κ s)))) =
      (κ ⋆[lsmul ℝ ℝ, volume] f) t - f t := by
  rw [kernel_integral hc hn]
  simp_rw [smul_sub]
  have hex : Integrable (fun s => κ s • f (t - s)) volume :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hf hc hs t
  rw [integral_sub hex
    ((hc.integrable_of_hasCompactSupport hs).smul_const (f t)), integral_smul_const,
    hi, one_smul]
  rfl

private theorem convolution_sub_bound (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) {κ : PParabolic.Space n → ℝ} (hc : Continuous κ)
    (hs : HasCompactSupport κ) (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1)
    {C : ℝ≥0∞} (hC : ∀ s, κ s ≠ 0 →
      eLpNorm (fun t => f (t - s) - f t) p.q volume ≤ C) :
    eLpNorm (fun t => (κ ⋆[lsmul ℝ ℝ, volume] f) t - f t) p.q volume ≤ C := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  have : IsProbabilityMeasure ν := kernel_probability hc hs hn hi
  have hprod := (translation_product p hf ν).sub hf.aestronglyMeasurable.comp_fst
  have hb := average_bound p hprod (C := C) ?_
  · dsimp only [ν] at hb
    simpa only [Pi.sub_apply, convolution_sub_eq_average p hf hc hs hn hi] using hb
  · apply (ae_withDensity_iff hc.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun s hs' =>
      hC s (fun hz => hs' (by simp only [hz, ENNReal.ofReal_zero]))

/-- Assuming `hf` is in `Lp`, each `κ i` is continuous, compactly supported,
nonnegative, and normalized, and `hr` and `hκr` give shrinking supports, the
convolutions converge strongly in `Lp`. Continuous kernels suffice; no global
`L1` bound or separability of the target is needed. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → X} (hf : MemLp f p.q volume)
    {κ : ι → PParabolic.Space n → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Continuous (κ i)) (hs : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0)) (hκr : ∀ i s, κ i s ≠ 0 → ‖s‖ ≤ r i) :
    Tendsto (fun i => eLpNorm (fun t => (κ i ⋆[lsmul ℝ ℝ, volume] f) t - f t)
      p.q volume) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ht := (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_translate_sub p hf).eventually
    (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 ht
  have hw : ∀ᶠ i in l, r i < δ := hr.eventually (gt_mem_nhds hδ)
  filter_upwards [hw] with i hwi
  exact Wiener.SpatialLpMollification.convolution_sub_bound p hf (hc i) (hs i) (hn i) (hi i) fun s hsi =>
    (hd (by simpa only [Metric.mem_ball, dist_zero_right] using
      (hκr i s hsi).trans_lt hwi)).le

/-- Under the same assumptions as `tendsto_eLpNorm_convolution_sub`, the
convolutions converge in the Banach space of `Lp` equivalence classes. -/
theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_convolution_toLp {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → X} (hf : MemLp f p.q volume)
    {κ : ι → PParabolic.Space n → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Continuous (κ i)) (hs : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0)) (hκr : ∀ i s, κ i s ≠ 0 → ‖s‖ ≤ r i) :
    Tendsto (fun i => (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_convolution p hf (hc i) (hs i) (hn i) (hi i)).toLp
      (κ i ⋆[lsmul ℝ ℝ, volume] f)) l (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [Lp.edist_toLp_toLp]
  exact PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hf hc hs hn hi hr hκr


end Approximation

/-- A positive radius, so normalization has no off-domain branch. -/
abbrev _root_.PParabolic.Analysis.Internal.SpatialLpMollification.Radius := {r : ℝ // 0 < r}

/-- An explicit smooth cutoff in the physical squared Euclidean length. -/
def _root_.PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) : ℝ :=
  Real.smoothTransition (2 - 2 * (∑ i, x i ^ 2) / r.val ^ 2)

@[simp] theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel_zero (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r 0 = 1 := by
  simp only [PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero, zero_div, sub_zero]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

private theorem rawKernel_nonneg (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) :
    0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x := Real.smoothTransition.nonneg _

private theorem contDiff_rawKernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r) := by
  apply Real.smoothTransition.contDiff.comp
  exact contDiff_const.sub ((contDiff_const.mul
    (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2)).div_const _)

private theorem norm_le_radius_of_rawKernel_ne_zero {n : ℕ} (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) {x : PParabolic.Space n}
    (hx : PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x ≠ 0) : ‖x‖ ≤ r.val := by
  have hpos : 0 < 2 - 2 * (∑ i, x i ^ 2) / r.val ^ 2 :=
    lt_of_not_ge (fun h => hx (Real.smoothTransition.zero_of_nonpos h))
  have hsum : (∑ i, x i ^ 2) ≤ r.val ^ 2 := by
    have hdiv : 2 * (∑ i, x i ^ 2) / r.val ^ 2 < 2 := by linarith only [hpos]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos r.property)).1 hdiv
    linarith only [hmul]
  apply (pi_norm_le_iff_of_nonneg r.property.le).2
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq ((Finset.single_le_sum (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i)).trans hsum) r.property.le

private theorem hasCompactSupport_rawKernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : PParabolic.Space n) r.val)
  intro x hx
  by_contra hne
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_radius_of_rawKernel_ne_zero r hne

private theorem integral_rawKernel_pos (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    0 < ∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x :=
  (contDiff_rawKernel n r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_rawKernel n r) (rawKernel_nonneg n r)
    (by rw [PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel_zero]; exact one_ne_zero)

/-- Literal normalization of the explicit cutoff, with respect to original volume. -/
def _root_.PParabolic.Analysis.Internal.SpatialLpMollification.kernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) : ℝ :=
  PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x / ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r y

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) := (Wiener.SpatialLpMollification.contDiff_rawKernel n r).div_const _

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) := by
  apply HasCompactSupport.of_support_subset_isCompact (Wiener.SpatialLpMollification.hasCompactSupport_rawKernel n r).isCompact
  intro x hx
  exact subset_tsupport _ (fun h => hx (by simp only [PParabolic.Analysis.Internal.SpatialLpMollification.kernel, h, zero_div]))

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n) : 0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r x :=
  div_nonneg (Wiener.SpatialLpMollification.rawKernel_nonneg n r x) (Wiener.SpatialLpMollification.integral_rawKernel_pos n r).le

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n : ℕ) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : ∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r x = 1 := by
  change (∫ x, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r x / ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.rawKernel n r y) = 1
  rw [integral_div, div_self (Wiener.SpatialLpMollification.integral_rawKernel_pos n r).ne']

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero {n : ℕ} (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) {x : PParabolic.Space n}
    (hx : PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r x ≠ 0) : ‖x‖ ≤ r.val := by
  apply Wiener.SpatialLpMollification.norm_le_radius_of_rawKernel_ne_zero r
  intro h
  apply hx
  simp only [PParabolic.Analysis.Internal.SpatialLpMollification.kernel, h, zero_div]

/-- Actual global spatial convolution; this keeps the physical target norm. -/
def _root_.PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (f : PParabolic.Space n → X) : PParabolic.Space n → X :=
  PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r ⋆[lsmul ℝ ℝ, volume] f

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) :=
  (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r).contDiff_convolution_left (lsmul ℝ ℝ)
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r) (hf.locallyIntegrable Fact.out)

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : MemLp (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) p.q volume :=
  PParabolic.Analysis.Internal.SpatialLpMollification.memLp_convolution p hf (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r) (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r) (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r)

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.eLpNorm_smooth_le (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    eLpNorm (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) p.q volume ≤ eLpNorm f p.q volume :=
  PParabolic.Analysis.Internal.SpatialLpMollification.eLpNorm_convolution_le p hf (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r) (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r) (PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r)

/-- Explicit shrinking radii, including every natural index. -/
def _root_.PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k : ℕ) : PParabolic.Analysis.Internal.SpatialLpMollification.Radius := ⟨1 / ((k : ℝ) + 1), by positivity⟩

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius :
    Tendsto (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val) atTop (𝓝 0) := by
  simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius] using tendsto_one_div_add_atTop_nhds_zero_nat

variable [CompleteSpace X]

theorem _root_.PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub (p : PParabolic.Exponent) {f : PParabolic.Space n → X}
    (hf : MemLp f p.q volume) :
    Tendsto (fun k => eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f x - f x)
      p.q volume) atTop (𝓝 0) :=
  PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hf
    (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).continuous)
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k))
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)) PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    (fun k _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) hx)

end Wiener.SpatialLpMollification
