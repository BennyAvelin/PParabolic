/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.WeakGradientLocal
public import PParabolic.Analysis.SpatialLpMollification
import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothGraph
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PParabolic.FunctionSpaces.Sobolev.Periodic.MetricHaar

@[expose] public section

open MeasureTheory Set Topology ContinuousLinearMap
open Filter
open scoped ENNReal Convolution
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

open PParabolic.Analysis.Internal.SpatialLpMollification

/-- The torus mollification obtained by evaluating Euclidean smoothing of the periodic lift at a
chosen chart representative. -/
def periodicSmooth {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : FlatTorus n ℓ → E) (z : FlatTorus n ℓ) : E :=
  smooth (sequenceRadius k) (f ∘ quotient ℓ) (chartRep ℓ z)

private theorem smooth_lattice_periodic {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Radius) (f : Space n → E)
    (hper : ∀ x (k : Fin n → ℤ), f (x + latticeShift ℓ k) = f x)
    (x : Space n) (k : Fin n → ℤ) :
    smooth r f (x + latticeShift ℓ k) = smooth r f x := by
  change (kernel n r ⋆[lsmul ℝ ℝ, volume] f) (x + latticeShift ℓ k) =
    (kernel n r ⋆[lsmul ℝ ℝ, volume] f) x
  rw [convolution_def, convolution_def]
  apply integral_congr_ae
  filter_upwards with s
  have harg : x + latticeShift ℓ k - s = (x - s) + latticeShift ℓ k := by abel
  rw [harg, hper]

theorem periodicSmooth_pullback {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : FlatTorus n ℓ → E) (x : Space n) :
    periodicSmooth k f (quotient ℓ x) = smooth (sequenceRadius k) (f ∘ quotient ℓ) x := by
  let F : Space n → E := f ∘ quotient ℓ
  have hper (y : Space n) (j : Fin n → ℤ) :
      F (y + latticeShift ℓ j) = F y := by
    change f (quotient ℓ (y + latticeShift ℓ j)) = f (quotient ℓ y)
    apply congrArg f
    apply (quotient_eq_iff_latticeShift ℓ _ _).2
    exact ⟨j, rfl⟩
  have hq : quotient ℓ (chartRep ℓ (quotient ℓ x)) = quotient ℓ x :=
    quotient_chartRep ℓ (quotient ℓ x)
  obtain ⟨j, hj⟩ := (quotient_eq_iff_latticeShift ℓ _ _).1 hq
  change smooth (sequenceRadius k) F (chartRep ℓ (quotient ℓ x)) =
    smooth (sequenceRadius k) F x
  rw [hj]
  exact smooth_lattice_periodic (sequenceRadius k) F hper x j

private theorem periodicLift_locallyIntegrable {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} {E : Type*} [NormedAddCommGroup E]
    {f : FlatTorus n ℓ → E} (hf : MemLp f p.q (torusVolume n ℓ)) :
    LocallyIntegrable (f ∘ quotient ℓ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let μ : Measure (Space n) := volume.restrict K
  have hfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume.restrict K) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  letI := hfinite
  have hmem : MemLp (f ∘ quotient ℓ) p.q μ := by
    simpa [μ] using memLp_quotient_restrict_of_isBounded hf hK.isBounded
  exact hmem.integrable Fact.out

private theorem periodicSmooth_apply {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {f : FlatTorus n ℓ → HilbertVec n}
    (hf : MemLp f p.q (torusVolume n ℓ)) (k : ℕ) (z : FlatTorus n ℓ) (i : Fin n) :
    periodicSmooth k f z i = periodicSmooth k (fun z => f z i) z := by
  let r := sequenceRadius k
  let F : Space n → HilbertVec n := f ∘ quotient ℓ
  let L : HilbertVec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hF : LocallyIntegrable F volume := by
    exact periodicLift_locallyIntegrable hf
  have hconv : ConvolutionExistsAt (kernel n r) F (chartRep ℓ z) (lsmul ℝ ℝ) volume :=
    (hasCompactSupport_kernel n r).convolutionExists_left (L := lsmul ℝ ℝ)
      (contDiff_kernel n r).continuous hF (chartRep ℓ z)
  have hconvInt : Integrable
      (fun x : Space n => kernel n r x • F (chartRep ℓ z - x)) volume := hconv.integrable
  change L (smooth r F (chartRep ℓ z)) = smooth r (fun x => L (F x)) (chartRep ℓ z)
  change L (∫ x, kernel n r x • F (chartRep ℓ z - x)) =
    ∫ x, kernel n r x * L (F (chartRep ℓ z - x))
  rw [← ContinuousLinearMap.integral_comp_comm L hconvInt]
  apply integral_congr_ae
  filter_upwards with x
  simp [L, PiLp.proj_apply]

private theorem average_bound {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
    (p : Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top), p.q_toReal, one_div]
  apply (ENNReal.rpow_inv_le_iff p.pos).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ p.val ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_enorm] using
            eLpNorm_le_eLpNorm_of_exponent_le (show 1 ≤ p.q from Fact.out) ht)
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top),
        p.q_toReal, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ p.val ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ p.val ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC] with s hs
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top), p.q_toReal] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
      exact ENNReal.rpow_le_rpow hs p.pos.le
    _ = C ^ p.val := by simp

private noncomputable def torusKernelMeasure {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (r : Radius) : Measure (FlatTorus n ℓ) :=
  Measure.map (quotient ℓ)
    (volume.withDensity (fun x => ENNReal.ofReal (kernel n r x)))

private theorem kernel_probability (n : ℕ) (r : Radius) :
    IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (kernel n r x))) := by
  have hc : Continuous (kernel n r) := (contDiff_kernel n r).continuous
  have hs : HasCompactSupport (kernel n r) := hasCompactSupport_kernel n r
  have hn : ∀ x, 0 ≤ kernel n r x := kernel_nonneg n r
  have hi : ∫ x, kernel n r x = 1 := integral_kernel n r
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn), hi, ENNReal.ofReal_one]

private theorem torusKernelMeasure_isProbability {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (r : Radius) : IsProbabilityMeasure (torusKernelMeasure (n := n) (ℓ := ℓ) r) := by
  letI : IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (kernel n r x))) := kernel_probability n r
  constructor
  change Measure.map (quotient ℓ)
      (volume.withDensity (fun x => ENNReal.ofReal (kernel n r x))) Set.univ = 1
  rw [Measure.map_apply (quasiMeasurePreserving_quotient ℓ).measurable MeasurableSet.univ,
    preimage_univ]
  exact measure_univ

private theorem torusKernelMeasure_absolutelyContinuous {n : ℕ} {ℓ : ℝ}
    [Fact (0 < ℓ)] (r : Radius) :
    torusKernelMeasure (n := n) (ℓ := ℓ) r ≪ torusVolume n ℓ := by
  have hsrc : volume.withDensity (fun x => ENNReal.ofReal (kernel n r x)) ≪ volume :=
    withDensity_absolutelyContinuous volume _
  have hq := (quasiMeasurePreserving_quotient ℓ).mono_left hsrc
  simpa [torusKernelMeasure] using hq.absolutelyContinuous

private theorem measurePreserving_sub_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (y : FlatTorus n ℓ) :
    MeasurePreserving (fun z : FlatTorus n ℓ => z - y) (torusVolume n ℓ) (torusVolume n ℓ) := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_torus (-y)

private theorem measurePreserving_torus_sub_left {n : ℕ} {ℓ : ℝ}
    [Fact (0 < ℓ)] (z : FlatTorus n ℓ) :
    MeasurePreserving (fun y : FlatTorus n ℓ => z - y)
      (torusVolume n ℓ) (torusVolume n ℓ) := by
  have hneg : MeasurePreserving (fun y : FlatTorus n ℓ => -y)
      (torusVolume n ℓ) (torusVolume n ℓ) := Measure.measurePreserving_neg (torusVolume n ℓ)
  have hadd := measurePreserving_add_torus z
  convert hadd.comp hneg using 1
  ext y i
  simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  exact add_comm _ _

private theorem periodicSmooth_integral_representation {n : ℕ} {ℓ : ℝ}
    [Fact (0 < ℓ)] {p : Exponent}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : FlatTorus n ℓ → E} (hf : MemLp f p.q (torusVolume n ℓ)) (k : ℕ)
    (z : FlatTorus n ℓ) :
    periodicSmooth k f z =
      ∫ y, f (z - y) ∂torusKernelMeasure (ℓ := ℓ) (sequenceRadius k) := by
  let r := sequenceRadius k
  let ν : Measure (FlatTorus n ℓ) := torusKernelMeasure (ℓ := ℓ) r
  have hνac : ν ≪ torusVolume n ℓ := torusKernelMeasure_absolutelyContinuous (n := n) r
  have hshift : ∀ z : FlatTorus n ℓ,
      Measure.QuasiMeasurePreserving (fun y : FlatTorus n ℓ => z - y) ν
        (torusVolume n ℓ) := by
    intro z
    exact (measurePreserving_torus_sub_left z).quasiMeasurePreserving.mono_left hνac
  have hmeas (z : FlatTorus n ℓ) : AEStronglyMeasurable (fun y => f (z - y)) ν :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (hshift z)
  have hmap (z : FlatTorus n ℓ) :
      (∫ y, f (z - y) ∂ν) =
        ∫ x, f (z - quotient ℓ x) ∂(volume.withDensity
          (fun x => ENNReal.ofReal (kernel n r x))) := by
    change (∫ y, f (z - y) ∂(Measure.map (quotient ℓ)
        (volume.withDensity (fun x => ENNReal.ofReal (kernel n r x))))) = _
    exact integral_map (quasiMeasurePreserving_quotient ℓ).measurable.aemeasurable (hmeas z)
  have hden (z : FlatTorus n ℓ) :
      (∫ x, f (z - quotient ℓ x) ∂(volume.withDensity
          (fun x => ENNReal.ofReal (kernel n r x)))) =
        ∫ x, kernel n r x • f (z - quotient ℓ x) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal (contDiff_kernel n r).continuous.measurable)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
      (fun x => f (z - quotient ℓ x))]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (kernel_nonneg n r x)]
  calc
    periodicSmooth k f z = smooth r (f ∘ quotient ℓ) (chartRep ℓ z) := by
      calc
        periodicSmooth k f z = periodicSmooth k f (quotient ℓ (chartRep ℓ z)) :=
          congrArg (periodicSmooth k f) (quotient_chartRep ℓ z).symm
        _ = smooth r (f ∘ quotient ℓ) (chartRep ℓ z) := periodicSmooth_pullback k f _
    _ = ∫ x, kernel n r x • (f ∘ quotient ℓ) (chartRep ℓ z - x) := by
      change (kernel n r ⋆[lsmul ℝ ℝ, volume] (f ∘ quotient ℓ)) (chartRep ℓ z) = _
      rw [convolution_lsmul]
    _ = ∫ x, kernel n r x • f (z - quotient ℓ x) := by
      apply integral_congr_ae
      filter_upwards with x
      change kernel n r x • f (quotient ℓ (chartRep ℓ z - x)) =
        kernel n r x • f (z - quotient ℓ x)
      have hq : quotient ℓ (chartRep ℓ z - x) = z - quotient ℓ x := by
        funext i
        change (chartRep ℓ z i : AddCircle ℓ) - (x i : AddCircle ℓ) =
          z i - (x i : AddCircle ℓ)
        exact congrArg (fun w : AddCircle ℓ => w - (x i : AddCircle ℓ))
          (congrFun (quotient_chartRep ℓ z) i)
      rw [hq]
    _ = ∫ y, f (z - y) ∂ν := by
      rw [← hden z, ← hmap z]

private theorem periodicSmooth_congr_ae {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Exponent} {f g : FlatTorus n ℓ → E}
    (hf : MemLp f p.q (torusVolume n ℓ)) (hg : MemLp g p.q (torusVolume n ℓ))
    (hfg : f =ᵐ[torusVolume n ℓ] g) (k : ℕ) :
    periodicSmooth k f = periodicSmooth k g := by
  funext z
  rw [periodicSmooth_integral_representation hf k z,
    periodicSmooth_integral_representation hg k z]
  apply integral_congr_ae
  have hνac := torusKernelMeasure_absolutelyContinuous (n := n) (ℓ := ℓ)
    (sequenceRadius k)
  have hshift : Measure.QuasiMeasurePreserving (fun y : FlatTorus n ℓ => z - y)
      (torusKernelMeasure (ℓ := ℓ) (sequenceRadius k)) (torusVolume n ℓ) :=
    (measurePreserving_torus_sub_left z).quasiMeasurePreserving.mono_left hνac
  filter_upwards [hshift.ae_eq hfg] with y hy
  exact hy

private theorem memLp_continuous_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    (f : FlatTorus n ℓ → E) (hf : Continuous f) :
    MemLp f q (torusVolume n ℓ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards with z
  exact hC (f z) ⟨z, Set.mem_univ _, rfl⟩

private theorem periodicSmooth_eLpNorm_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Exponent} {f : FlatTorus n ℓ → E}
    (hf : MemLp f p.q (torusVolume n ℓ)) (k : ℕ) :
    eLpNorm (periodicSmooth k f) p.q (torusVolume n ℓ) ≤ eLpNorm f p.q (torusVolume n ℓ) := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let ν : Measure (FlatTorus n ℓ) := torusKernelMeasure (ℓ := ℓ) (sequenceRadius k)
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change torusVolume n ℓ Set.univ < ∞
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure μ := hμ
  letI : IsProbabilityMeasure ν := torusKernelMeasure_isProbability (ℓ := ℓ) (sequenceRadius k)
  let F : FlatTorus n ℓ × FlatTorus n ℓ → E := fun q => f (q.1 - q.2)
  have hshear : MeasurePreserving (fun q : FlatTorus n ℓ × FlatTorus n ℓ => (q.1 - q.2, q.2))
      (μ.prod ν) (μ.prod ν) := by
    exact measurePreserving_sub_prod μ ν
  have hfirst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hq : Measure.QuasiMeasurePreserving (fun q : FlatTorus n ℓ × FlatTorus n ℓ => q.1 - q.2)
      (μ.prod ν) μ := by
    have hcomp := hfirst.quasiMeasurePreserving.comp hshear.quasiMeasurePreserving
    have heq : (fun q : FlatTorus n ℓ × FlatTorus n ℓ => q.1 - q.2) =
        Prod.fst ∘ fun q => (q.1 - q.2, q.2) := by
      funext q
      rfl
    rw [heq]
    exact hcomp
  have hF : AEStronglyMeasurable F (μ.prod ν) := by
    change AEStronglyMeasurable (f ∘ fun q : FlatTorus n ℓ × FlatTorus n ℓ => q.1 - q.2)
      (μ.prod ν)
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hC : ∀ᵐ y ∂ν, eLpNorm (fun z : FlatTorus n ℓ => F (z, y)) p.q μ ≤
      eLpNorm f p.q μ := by
    filter_upwards with y
    have he := eLpNorm_comp_measurePreserving (p := p.q) hf.aestronglyMeasurable
      (measurePreserving_sub_torus y)
    simpa only [Function.comp_def, Pi.sub_apply] using he.le
  have hb := average_bound p hF hC
  have hrepr : periodicSmooth k f =ᵐ[μ]
      fun z => ∫ y, F (z, y) ∂ν := by
    filter_upwards with z
    exact periodicSmooth_integral_representation hf k z
  rw [eLpNorm_congr_ae hrepr]
  exact hb

private theorem periodicSmooth_sub {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Exponent} {f g : FlatTorus n ℓ → E}
    (hf : MemLp f p.q (torusVolume n ℓ)) (hg : MemLp g p.q (torusVolume n ℓ)) (k : ℕ) :
    periodicSmooth k (f - g) = periodicSmooth k f - periodicSmooth k g := by
  funext z
  let r := sequenceRadius k
  let κ := kernel n r
  let F : Space n → E := f ∘ quotient ℓ
  let G : Space n → E := g ∘ quotient ℓ
  have hc : Continuous κ := (contDiff_kernel n r).continuous
  have hs : HasCompactSupport κ := hasCompactSupport_kernel n r
  have hF : LocallyIntegrable F volume := periodicLift_locallyIntegrable hf
  have hG : LocallyIntegrable G volume := periodicLift_locallyIntegrable hg
  have hFG : LocallyIntegrable (F - G) volume := hF.sub hG
  have hFconv : ConvolutionExists κ F (lsmul ℝ ℝ) volume :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hc hF
  have hGconv : ConvolutionExists κ G (lsmul ℝ ℝ) volume :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hc hG
  have hFGconv : ConvolutionExists κ (F - G) (lsmul ℝ ℝ) volume :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hc hFG
  change smooth r ((f - g) ∘ quotient ℓ) (chartRep ℓ z) =
    smooth r F (chartRep ℓ z) - smooth r G (chartRep ℓ z)
  have hcomp : (f - g) ∘ quotient ℓ = F - G := rfl
  rw [hcomp]
  change (κ ⋆[lsmul ℝ ℝ, volume] (F - G)) (chartRep ℓ z) =
    (κ ⋆[lsmul ℝ ℝ, volume] F) (chartRep ℓ z) -
      (κ ⋆[lsmul ℝ ℝ, volume] G) (chartRep ℓ z)
  rw [convolution_def, convolution_def, convolution_def]
  rw [← integral_sub (hFconv (chartRep ℓ z)) (hGconv (chartRep ℓ z))]
  apply integral_congr_ae
  filter_upwards with s
  simp only [lsmul_apply, Pi.sub_apply, smul_sub]

theorem periodicSmooth_contDiff {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : Exponent) {f : FlatTorus n ℓ → E} (hf : MemLp f p.q (torusVolume n ℓ)) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicSmooth k f ∘ quotient ℓ) := by
  let r := sequenceRadius k
  let F : Space n → E := f ∘ quotient ℓ
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (smooth r F) := by
    exact (hasCompactSupport_kernel n r).contDiff_convolution_left
      (L := lsmul ℝ ℝ) (contDiff_kernel n r) (periodicLift_locallyIntegrable hf)
  have hEq : periodicSmooth k f ∘ quotient ℓ = smooth r F := by
    funext x
    simpa [r, F] using periodicSmooth_pullback k f x
  rw [hEq]
  simpa [r] using hcont

private theorem periodicSmooth_continuous_tendsto_sub {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Exponent} {f : FlatTorus n ℓ → E} (hf : Continuous f) :
    Tendsto (fun k => eLpNorm (periodicSmooth k f - f) p.q (torusVolume n ℓ)) atTop (𝓝 0) := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change torusVolume n ℓ Set.univ < ∞
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure μ := hμ
  have hp0 : p.q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)
  have hpTop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hM : μ Set.univ ^ (1 / ENNReal.toReal p.q) ≠ ∞ := by finiteness
  have hconstCont : Continuous (fun a : ℝ => eLpNorm (fun _ : FlatTorus n ℓ => a) p.q μ) := by
    convert (ENNReal.continuous_mul_const hM).comp
      (ENNReal.continuous_ofReal.comp continuous_abs) using 1
    funext a
    rw [eLpNorm_const' a hp0 hpTop]
    simp only [Real.enorm_eq_ofReal_abs, Function.comp_apply]
  have hquot : Continuous (quotient ℓ : Space n → FlatTorus n ℓ) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Space n => (x i : AddCircle ℓ))
    exact (AddCircle.continuous_mk' ℓ).comp (continuous_apply i)
  have hcontinuousLift : Continuous (f ∘ quotient ℓ) := hf.comp hquot
  have hcontinuousLiftMeas : AEStronglyMeasurable (f ∘ quotient ℓ) volume :=
    hcontinuousLift.aestronglyMeasurable
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hzero : eLpNorm (fun _ : FlatTorus n ℓ => (0 : ℝ)) p.q μ < ε := by simpa using hε
  have hpre : ∀ᶠ a : ℝ in 𝓝 0, eLpNorm (fun _ : FlatTorus n ℓ => a) p.q μ < ε :=
    hconstCont.continuousAt.eventually (Iio_mem_nhds hzero)
  obtain ⟨η, hη, hηball⟩ := Metric.mem_nhds_iff.mp hpre
  let α : ℝ := η / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hαsmall : eLpNorm (fun _ : FlatTorus n ℓ => α) p.q μ < ε := by
    apply hηball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hα]
    dsimp [α]
    linarith
  have huniform : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huniform α hα
  have hsmallRadius : ∀ᶠ k : ℕ in atTop, 2 * (sequenceRadius k).val < δ := by
    have hhalf : 0 < δ / 2 := by linarith
    filter_upwards [tendsto_sequenceRadius.eventually (gt_mem_nhds hhalf)] with k hk
    dsimp [sequenceRadius] at hk ⊢
    linarith
  have herror : ∀ᶠ k : ℕ in atTop,
      eLpNorm (periodicSmooth k f - f) p.q μ < ε := by
    filter_upwards [hsmallRadius] with k hk
    let r := sequenceRadius k
    have hsupport : Function.support (kernel n r) ⊆ Metric.ball (0 : Space n) (2 * r.val) := by
      apply Function.support_subset_iff'.2
      intro x hx
      by_contra hne
      have hrad : ‖x‖ ≤ r.val := norm_le_radius_of_kernel_ne_zero r hne
      have hxnorm : 2 * r.val ≤ ‖x‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      nlinarith [r.property]
    have hnear (x₀ : Space n) (x : Space n) (hx : x ∈ Metric.ball x₀ (2 * r.val)) :
        dist ((f ∘ quotient ℓ) x) ((f ∘ quotient ℓ) x₀) ≤ α := by
      have hnorm : ‖x - x₀‖ < 2 * r.val := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hdist : dist (quotient ℓ x) (quotient ℓ x₀) < δ :=
        (quotient_dist_le x x₀).1.trans_lt (hnorm.trans hk)
      exact (hmod hdist).le
    have hpoint : ∀ z : FlatTorus n ℓ, ‖periodicSmooth k f z - f z‖ ≤ α := by
      intro z
      have happrox : dist (smooth r (f ∘ quotient ℓ) (chartRep ℓ z))
          ((f ∘ quotient ℓ) (chartRep ℓ z)) ≤ α := by
        simpa [smooth] using (dist_convolution_le
          (f := kernel n r) (g := f ∘ quotient ℓ) (x₀ := chartRep ℓ z)
          (R := 2 * r.val) (ε := α)
          (z₀ := (f ∘ quotient ℓ) (chartRep ℓ z)) hα.le hsupport
          (kernel_nonneg n r) (integral_kernel n r) hcontinuousLiftMeas
          (hnear (chartRep ℓ z)))
      have hEq : periodicSmooth k f z = smooth r (f ∘ quotient ℓ) (chartRep ℓ z) := by
        calc
          periodicSmooth k f z = periodicSmooth k f (quotient ℓ (chartRep ℓ z)) := by
            rw [quotient_chartRep]
          _ = smooth r (f ∘ quotient ℓ) (chartRep ℓ z) := periodicSmooth_pullback k f _
      have hF : (f ∘ quotient ℓ) (chartRep ℓ z) = f z := by
        change f (quotient ℓ (chartRep ℓ z)) = f z
        rw [quotient_chartRep]
      have hdist : dist (periodicSmooth k f z) (f z) ≤ α := by
        simpa only [hEq, hF] using happrox
      simpa only [dist_eq_norm] using hdist
    have hbound : eLpNorm (periodicSmooth k f - f) p.q μ ≤
        eLpNorm (fun _ : FlatTorus n ℓ => α) p.q μ :=
      eLpNorm_mono_ae_real (Eventually.of_forall hpoint)
    exact hbound.trans_lt hαsmall
  filter_upwards [herror] with k hk
  simpa [μ] using hk.le

private theorem periodicGradient_add_translate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {φ : FlatTorus n ℓ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ)) (y : FlatTorus n ℓ) :
    periodicGradient ℓ (fun z => φ (z + y)) = fun z => periodicGradient ℓ φ (z + y) := by
  let a := chartRep ℓ y
  let ψ : FlatTorus n ℓ → ℝ := fun z => φ (z + y)
  have hq (x : Space n) : quotient ℓ (x + a) = quotient ℓ x + y := by
    funext i
    change (x i + a i : AddCircle ℓ) = (x i : AddCircle ℓ) + y i
    have ha : (a i : AddCircle ℓ) = y i := by
      simpa [a, quotient] using congrFun (quotient_chartRep ℓ y) i
    rw [ha]
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => x + a) := by fun_prop
  have hfun : (ψ ∘ quotient ℓ) = (φ ∘ quotient ℓ) ∘ fun x : Space n => x + a := by
    funext x
    change φ (quotient ℓ x + y) = φ (quotient ℓ (x + a))
    exact congrArg φ (hq x).symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ quotient ℓ) := by
    rw [hfun]
    exact hφ.comp hshift
  have hderiv (x : Space n) (i : Fin n) :
      fderiv ℝ (ψ ∘ quotient ℓ) x (basisVec i) =
        fderiv ℝ (φ ∘ quotient ℓ) (x + a) (basisVec i) := by
    rw [hfun]
    change fderiv ℝ (fun x : Space n => (φ ∘ quotient ℓ) (x + a)) x (basisVec i) = _
    rw [fderiv_comp_add_right]
  funext z
  have hψp := periodicGradient_pullback hψ (chartRep ℓ z)
  have hφp := periodicGradient_pullback hφ (chartRep ℓ z + a)
  rw [quotient_chartRep ℓ z] at hψp
  have hqz : quotient ℓ (chartRep ℓ z + a) = z + y := by
    rw [hq, quotient_chartRep]
  rw [hqz] at hφp
  apply PiLp.ext
  intro i
  have hψi := congrArg (fun w : HilbertVec n => w i) hψp
  have hφi := congrArg (fun w : HilbertVec n => w i) hφp
  calc
    periodicGradient ℓ ψ z i = fderiv ℝ (ψ ∘ quotient ℓ) (chartRep ℓ z) (basisVec i) := by
      simpa using hψi
    _ = fderiv ℝ (φ ∘ quotient ℓ) (chartRep ℓ z + a) (basisVec i) := hderiv _ _
    _ = periodicGradient ℓ φ (z + y) i := by simpa using hφi.symm

private theorem integrable_mul_continuous_of_memLp {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ≥0∞} {f g : α → ℝ}
    (hq : 1 ≤ q) (hf : MemLp f q μ) (hg : Continuous g) : Integrable (fun x => f x * g x) μ := by
  have hf1 : MemLp f 1 μ := hf.mono_exponent hq
  have hfi : Integrable f μ := hf1.integrable le_rfl
  obtain ⟨C, hC⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  have hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C :=
    ae_of_all _ fun x => hC (g x) ⟨x, Set.mem_univ _, rfl⟩
  simpa only [mul_comm] using hfi.bdd_mul hg.aestronglyMeasurable hbound

private theorem periodicSmooth_preserves_weakGradient {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} (u : Graph n ℓ p) (k : ℕ) :
    IsPeriodicWeakGradient (periodicSmooth k (value u : FlatTorus n ℓ → ℝ))
      (periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n)) := by
  intro φ hφ i
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let ν : Measure (FlatTorus n ℓ) := torusKernelMeasure (ℓ := ℓ) (sequenceRadius k)
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change torusVolume n ℓ Set.univ < ∞
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure μ := hμ
  letI : IsProbabilityMeasure ν := torusKernelMeasure_isProbability (ℓ := ℓ) (sequenceRadius k)
  have hvalue : MemLp (value u : FlatTorus n ℓ → ℝ) p.q μ := Lp.memLp _
  have hgrad : MemLp (gradient u : FlatTorus n ℓ → HilbertVec n) p.q μ := Lp.memLp _
  have hcoord : MemLp (fun z : FlatTorus n ℓ => gradient u z i) p.q μ := by
    have hmeas : AEStronglyMeasurable (fun z : FlatTorus n ℓ => gradient u z i) μ := by fun_prop
    refine hgrad.norm.of_le hmeas ?_
    filter_upwards with z
    calc
      ‖gradient u z i‖ ≤ ‖gradient u z‖ := PiLp.norm_apply_le (gradient u z) i
      _ = ‖‖gradient u z‖‖ := by simp
  let subMap : FlatTorus n ℓ × FlatTorus n ℓ → FlatTorus n ℓ := fun q => q.1 - q.2
  have hsub : MeasurePreserving subMap (μ.prod ν) μ := by
    have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
    have hshear : MeasurePreserving (fun q : FlatTorus n ℓ × FlatTorus n ℓ =>
        (q.1 - q.2, q.2)) (μ.prod ν) (μ.prod ν) := measurePreserving_sub_prod μ ν
    have heq : subMap = Prod.fst ∘ fun q => (q.1 - q.2, q.2) := by
      funext q
      rfl
    rw [heq]
    exact hfst.comp hshear
  let dφ : FlatTorus n ℓ → ℝ := fun z => periodicGradient ℓ φ z i
  have hdφ : Continuous dφ := by
    have hgradφ : Continuous (periodicGradient ℓ φ) := continuous_periodicGradient hφ
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp hgradφ)
  let fprod : FlatTorus n ℓ × FlatTorus n ℓ → ℝ := fun q => value u (subMap q)
  let gprod : FlatTorus n ℓ × FlatTorus n ℓ → ℝ := fun q => gradient u (subMap q) i
  have hfprod : MemLp fprod p.q (μ.prod ν) := by
    exact hvalue.comp_measurePreserving hsub
  have hgprod : MemLp gprod p.q (μ.prod ν) := hcoord.comp_measurePreserving hsub
  let ftest : FlatTorus n ℓ × FlatTorus n ℓ → ℝ := fun q => dφ q.1
  let gtest : FlatTorus n ℓ × FlatTorus n ℓ → ℝ := fun q => φ q.1
  have hftest : Continuous ftest := hdφ.comp continuous_fst
  have hgtest : Continuous gtest := (continuous_of_continuous_quotient_lift hφ.continuous).comp continuous_fst
  have hF : Integrable (fun q => fprod q * ftest q) (μ.prod ν) :=
    integrable_mul_continuous_of_memLp Fact.out hfprod hftest
  have hG : Integrable (fun q => gprod q * gtest q) (μ.prod ν) :=
    integrable_mul_continuous_of_memLp Fact.out hgprod hgtest
  let F : FlatTorus n ℓ × FlatTorus n ℓ → ℝ := fun q => fprod q * ftest q
  let G : FlatTorus n ℓ × FlatTorus n ℓ → ℝ := fun q => gprod q * gtest q
  let addMap : FlatTorus n ℓ × FlatTorus n ℓ → FlatTorus n ℓ × FlatTorus n ℓ :=
    fun q => (q.1 + q.2, q.2)
  have hadd : MeasurePreserving addMap (μ.prod ν) (μ.prod ν) := measurePreserving_add_prod μ ν
  let addEquiv : (FlatTorus n ℓ × FlatTorus n ℓ) ≃ᵐ (FlatTorus n ℓ × FlatTorus n ℓ) :=
    (MeasurableEquiv.prodComm (α := FlatTorus n ℓ) (β := FlatTorus n ℓ)).trans
      ((MeasurableEquiv.shearAddRight (FlatTorus n ℓ)).trans
        (MeasurableEquiv.prodComm (α := FlatTorus n ℓ) (β := FlatTorus n ℓ)))
  have haddEq : (fun q : FlatTorus n ℓ × FlatTorus n ℓ => addEquiv q) = addMap := by
    funext q
    simp [addEquiv, addMap, MeasurableEquiv.shearAddRight, MeasurableEquiv.prodComm,
      Equiv.prodShear, Equiv.addLeft, add_comm]
  have haddEquiv : MeasurePreserving addEquiv (μ.prod ν) (μ.prod ν) := by
    change MeasurePreserving (fun q => addEquiv q) (μ.prod ν) (μ.prod ν)
    rw [haddEq]
    exact hadd
  have hFadd : Integrable (F ∘ addMap) (μ.prod ν) := by
    rw [← haddEq]
    exact haddEquiv.integrable_comp_of_integrable hF
  have hGadd : Integrable (G ∘ addMap) (μ.prod ν) := by
    rw [← haddEq]
    exact haddEquiv.integrable_comp_of_integrable hG
  have hFchange : (∫ q, F q ∂(μ.prod ν)) = ∫ q, F (addMap q) ∂(μ.prod ν) := by
    have hc := haddEquiv.integral_comp' F
    simpa only [haddEq, Function.comp_apply] using hc.symm
  have hGchange : (∫ q, G q ∂(μ.prod ν)) = ∫ q, G (addMap q) ∂(μ.prod ν) := by
    have hc := haddEquiv.integral_comp' G
    simpa only [haddEq, Function.comp_apply] using hc.symm
  have hFswap : (∫ q, F (addMap q) ∂(μ.prod ν)) =
      ∫ y, ∫ x, F (addMap (x, y)) ∂μ ∂ν := by
    exact integral_prod_symm (F ∘ addMap) hFadd
  have hGswap : (∫ q, G (addMap q) ∂(μ.prod ν)) =
      ∫ y, ∫ x, G (addMap (x, y)) ∂μ ∂ν := by
    exact integral_prod_symm (G ∘ addMap) hGadd
  have hweakY (y : FlatTorus n ℓ) :
      (∫ x, value u x * dφ (x + y) ∂μ) =
        -(∫ x, gradient u x i * φ (x + y) ∂μ) := by
    let ψ : FlatTorus n ℓ → ℝ := fun z => φ (z + y)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ quotient ℓ) := by
      let a := chartRep ℓ y
      have hq (x : Space n) : quotient ℓ (x + a) = quotient ℓ x + y := by
        funext j
        change (x j + a j : AddCircle ℓ) = (x j : AddCircle ℓ) + y j
        have ha : (a j : AddCircle ℓ) = y j := by
          simpa [a, quotient] using congrFun (quotient_chartRep ℓ y) j
        rw [ha]
      have hfun : (ψ ∘ quotient ℓ) = (φ ∘ quotient ℓ) ∘ fun x : Space n => x + a := by
        funext x
        change φ (quotient ℓ x + y) = φ (quotient ℓ (x + a))
        exact congrArg φ (hq x).symm
      rw [hfun]
      exact hφ.comp (by fun_prop)
    have hgradψ := periodicGradient_add_translate hφ y
    have hweak := u.property.2 ψ hψ i
    calc
      (∫ x, value u x * dφ (x + y) ∂μ) =
          ∫ x, value u x * periodicGradient ℓ ψ x i ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [dφ, ψ]
        rw [← congrArg (fun v : HilbertVec n => v i) (congrFun hgradψ x)]
      _ = -(∫ x, gradient u x i * ψ x ∂μ) := hweak
      _ = -(∫ x, gradient u x i * φ (x + y) ∂μ) := by
        congr 1
  have hweakInt :
      (∫ y, ∫ x, F (addMap (x, y)) ∂μ ∂ν) =
        -(∫ y, ∫ x, G (addMap (x, y)) ∂μ ∂ν) := by
    calc
      (∫ y, ∫ x, F (addMap (x, y)) ∂μ ∂ν) =
          ∫ y, -(∫ x, G (addMap (x, y)) ∂μ) ∂ν := by
        apply integral_congr_ae
        filter_upwards with y
        simpa [F, G, fprod, gprod, ftest, gtest, addMap, subMap, dφ] using hweakY y
      _ = -(∫ y, ∫ x, G (addMap (x, y)) ∂μ ∂ν) := by rw [integral_neg]
  have hprodWeak : (∫ q, F q ∂(μ.prod ν)) = -(∫ q, G q ∂(μ.prod ν)) := by
    calc
      (∫ q, F q ∂(μ.prod ν)) = ∫ q, F (addMap q) ∂(μ.prod ν) := hFchange
      _ = ∫ y, ∫ x, F (addMap (x, y)) ∂μ ∂ν := hFswap
      _ = -(∫ y, ∫ x, G (addMap (x, y)) ∂μ ∂ν) := hweakInt
      _ = -(∫ q, G (addMap q) ∂(μ.prod ν)) := by rw [← hGswap]
      _ = -(∫ q, G q ∂(μ.prod ν)) := by rw [hGchange]
  have hleft : (∫ z, periodicSmooth k (value u : FlatTorus n ℓ → ℝ) z * dφ z ∂μ) =
      ∫ q, F q ∂(μ.prod ν) := by
    rw [integral_prod F hF]
    apply integral_congr_ae
    filter_upwards with z
    rw [periodicSmooth_integral_representation hvalue k z]
    simp only [F, fprod, ftest, subMap, dφ]
    rw [integral_mul_const]
  have hright : (∫ z, periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n) z i * φ z ∂μ) =
      ∫ q, G q ∂(μ.prod ν) := by
    rw [integral_prod G hG]
    apply integral_congr_ae
    filter_upwards with z
    rw [periodicSmooth_apply hgrad k z i]
    rw [periodicSmooth_integral_representation hcoord k z]
    simp only [G, gprod, gtest, subMap]
    rw [integral_mul_const]
  calc
    (∫ z, periodicSmooth k (value u : FlatTorus n ℓ → ℝ) z * dφ z ∂μ) =
        ∫ q, F q ∂(μ.prod ν) := hleft
    _ = -(∫ q, G q ∂(μ.prod ν)) := hprodWeak
    _ = -(∫ z, periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n) z i * φ z ∂μ) := by
      rw [hright]

private theorem continuous_torus_vec_ae_eq {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f g : FlatTorus n ℓ → HilbertVec n} (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[torusVolume n ℓ] g) : f = g := by
  funext z
  apply PiLp.ext
  intro i
  have hcoord : (fun z => f z i) =ᵐ[torusVolume n ℓ] fun z => g z i :=
    hfg.mono fun z hz => congrArg (fun v : HilbertVec n => v i) hz
  have hfcoord : Continuous (fun z => f z i) :=
    (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp hf)
  have hgcoord : Continuous (fun z => g z i) :=
    (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp hg)
  have hle : ∀ z, f z i ≤ g z i := by
    apply continuous_torus_ae_le hfcoord hgcoord
    exact hcoord.mono fun z hz => le_of_eq hz
  have hge : ∀ z, g z i ≤ f z i := by
    apply continuous_torus_ae_le hgcoord hfcoord
    exact hcoord.symm.mono fun z hz => le_of_eq hz
  exact le_antisymm (hle z) (hge z)

theorem periodicSmooth_gradient {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
        (periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ) ∘ quotient ℓ) ∧
      periodicGradient ℓ (periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ)) =
        periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n) := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let f₀ : FlatTorus n ℓ → ℝ := periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ)
  let g₀ : FlatTorus n ℓ → HilbertVec n :=
    periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n)
  have hvalueEq : (value u : FlatTorus n ℓ → ℝ) =ᵐ[μ]
      (value2 u : FlatTorus n ℓ → ℝ) := u.property.1
  have hvalue2p : MemLp (value2 u : FlatTorus n ℓ → ℝ) p.q μ :=
    (Lp.memLp (value u)).ae_eq hvalueEq
  have hgrad : MemLp (gradient u : FlatTorus n ℓ → HilbertVec n) p.q μ := Lp.memLp _
  have hf₀Diff : ContDiff ℝ (⊤ : ℕ∞) (f₀ ∘ quotient ℓ) := by
    exact periodicSmooth_contDiff p hvalue2p k
  have hg₀Diff : ContDiff ℝ (⊤ : ℕ∞) (g₀ ∘ quotient ℓ) := by
    exact periodicSmooth_contDiff p hgrad k
  have hf₀cont : Continuous f₀ := continuous_of_continuous_quotient_lift hf₀Diff.continuous
  have hg₀cont : Continuous g₀ := continuous_of_continuous_quotient_lift hg₀Diff.continuous
  have hgradClassCont : Continuous (periodicGradient ℓ f₀) := continuous_periodicGradient hf₀Diff
  have hf₀Lp : MemLp f₀ p.q μ := memLp_continuous_torus f₀ hf₀cont
  have hf₀L2 : MemLp f₀ 2 μ := memLp_continuous_torus f₀ hf₀cont
  have hg₀Lp : MemLp g₀ p.q μ := memLp_continuous_torus g₀ hg₀cont
  have hsmValueEq : periodicSmooth k (value u : FlatTorus n ℓ → ℝ) = f₀ := by
    exact periodicSmooth_congr_ae (Lp.memLp (value u)) hvalue2p hvalueEq k
  let wprod : GraphProduct n ℓ p := WithLp.toLp 1
    ((hf₀Lp.toLp f₀ : ValueLp n ℓ p),
      WithLp.toLp 1 ((hg₀Lp.toLp g₀ : GradientLp n ℓ p),
        (hf₀L2.toLp f₀ : ValueL2 n ℓ)))
  have hwprod : GraphConditions wprod := by
    constructor
    · filter_upwards [hf₀Lp.coeFn_toLp, hf₀L2.coeFn_toLp] with z hz₁ hz₂
      exact hz₁.trans hz₂.symm
    · intro φ hφ i
      have hweak : IsPeriodicWeakGradient f₀ g₀ := by
        have hweak := periodicSmooth_preserves_weakGradient u k
        rw [hsmValueEq] at hweak
        simpa [f₀, g₀] using hweak
      have hweak' := hweak φ hφ i
      calc
        (∫ z, wprod.fst z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) =
            ∫ z, f₀ z * periodicGradient ℓ φ z i ∂torusVolume n ℓ := by
          apply integral_congr_ae
          filter_upwards [hf₀Lp.coeFn_toLp] with z hz
          have hz' : wprod.fst z = f₀ z := by
            change (hf₀Lp.toLp f₀) z = f₀ z
            exact hz
          rw [hz']
        _ = -(∫ z, g₀ z i * φ z ∂torusVolume n ℓ) := hweak'
        _ = -(∫ z, wprod.snd.fst z i * φ z ∂torusVolume n ℓ) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hg₀Lp.coeFn_toLp] with z hz
          have hz' : wprod.snd.fst z = g₀ z := by
            change (hg₀Lp.toLp g₀) z = g₀ z
            exact hz
          rw [hz']
  let w : Graph n ℓ p := ⟨wprod, hwprod⟩
  obtain ⟨v, _, hvgrad, hv2⟩ := exists_smooth_graph p hf₀Diff
  have hvalue2AE : (value2 v : FlatTorus n ℓ → ℝ) =ᵐ[μ]
      (value2 w : FlatTorus n ℓ → ℝ) := by
    filter_upwards [hv2, hf₀L2.coeFn_toLp] with z hz₁ hz₂
    change value2 v z = (hf₀L2.toLp f₀) z
    rw [hz₁, hz₂]
  have hvalue2eq : value2 v = value2 w := Lp.ext hvalue2AE
  have hvw : v = w := graph_ext_value2 hvalue2eq
  have hgradClasses : gradient v = gradient w := congrArg gradient hvw
  have hgradAE : (gradient v : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ]
      (gradient w : FlatTorus n ℓ → HilbertVec n) := Lp.ext_iff.mp hgradClasses
  have hgradW : (gradient w : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ] g₀ := by
    exact hg₀Lp.coeFn_toLp
  have hclassAE : periodicGradient ℓ f₀ =ᵐ[μ] g₀ := by
    calc
      periodicGradient ℓ f₀ =ᵐ[μ] (gradient v : FlatTorus n ℓ → HilbertVec n) := hvgrad.symm
      _ =ᵐ[μ] (gradient w : FlatTorus n ℓ → HilbertVec n) := hgradAE
      _ =ᵐ[μ] g₀ := hgradW
  have hclassEq := continuous_torus_vec_ae_eq hgradClassCont hg₀cont hclassAE
  exact ⟨hf₀Diff, hclassEq⟩

theorem tendsto_periodicSmooth_sub {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : Exponent) {f : FlatTorus n ℓ → E} (hf : MemLp f p.q (torusVolume n ℓ)) :
    Tendsto (fun k => eLpNorm (periodicSmooth k f - f) p.q (torusVolume n ℓ)) atTop (𝓝 0) := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change torusVolume n ℓ Set.univ < ∞
    rw [torusVolume_univ]
    finiteness
  letI : IsFiniteMeasure μ := hμ
  have hpTop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η : ℝ≥0∞ := ε / 3
  have hηpos : 0 < η := by
    dsimp [η]
    exact ENNReal.div_pos (ne_of_gt hε) (by norm_num)
  have hηne : η ≠ 0 := ne_of_gt hηpos
  have hsum : η + (η + η) = ε := by
    calc
      η + (η + η) = (3 : ℝ≥0∞) * η := by ring
      _ = ε := by
        dsimp [η]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  obtain ⟨g, hfg, hg⟩ :=
    hf.exists_boundedContinuous_eLpNorm_sub_le hpTop hηne
  have hsg := periodicSmooth_continuous_tendsto_sub (p := p) (f := (g : FlatTorus n ℓ → E))
    g.continuous
  have hsgBound : ∀ᶠ k : ℕ in atTop,
      eLpNorm (periodicSmooth k (g : FlatTorus n ℓ → E) - (g : FlatTorus n ℓ → E))
        p.q μ ≤ η := (ENNReal.tendsto_nhds_zero.mp hsg) η hηpos
  have happrox : eLpNorm (f - (g : FlatTorus n ℓ → E)) p.q μ ≤ η := by
    simpa [μ] using hfg
  have happroxRev : eLpNorm ((g : FlatTorus n ℓ → E) - f) p.q μ ≤ η := by
    rw [eLpNorm_sub_comm]
    exact happrox
  have herror : ∀ᶠ k : ℕ in atTop,
      eLpNorm (periodicSmooth k f - f) p.q μ ≤ ε := by
    filter_upwards [hsgBound] with k hk
    have hSfCont : Continuous (periodicSmooth k f) :=
      continuous_of_continuous_quotient_lift (periodicSmooth_contDiff p hf k).continuous
    have hSgCont : Continuous (periodicSmooth k (g : FlatTorus n ℓ → E)) :=
      continuous_of_continuous_quotient_lift
        (periodicSmooth_contDiff p hg k).continuous
    have hSf : AEStronglyMeasurable (periodicSmooth k f) μ := hSfCont.aestronglyMeasurable
    have hSg : AEStronglyMeasurable (periodicSmooth k (g : FlatTorus n ℓ → E)) μ :=
      hSgCont.aestronglyMeasurable
    have hfirst : eLpNorm (periodicSmooth k f - periodicSmooth k (g : FlatTorus n ℓ → E))
        p.q μ ≤ η := by
      rw [← periodicSmooth_sub hf hg k]
      exact (periodicSmooth_eLpNorm_le (hf.sub hg) k).trans happrox
    have hsecond :
        eLpNorm (periodicSmooth k (g : FlatTorus n ℓ → E) - f) p.q μ ≤
          eLpNorm (periodicSmooth k (g : FlatTorus n ℓ → E) - (g : FlatTorus n ℓ → E))
              p.q μ + eLpNorm ((g : FlatTorus n ℓ → E) - f) p.q μ := by
      calc
        eLpNorm (periodicSmooth k (g : FlatTorus n ℓ → E) - f) p.q μ =
            eLpNorm ((periodicSmooth k (g : FlatTorus n ℓ → E) - (g : FlatTorus n ℓ → E)) +
              ((g : FlatTorus n ℓ → E) - f)) p.q μ := by
          congr 1
          funext z
          change periodicSmooth k (g : FlatTorus n ℓ → E) z - f z =
            (periodicSmooth k (g : FlatTorus n ℓ → E) z - (g : FlatTorus n ℓ → E) z) +
              ((g : FlatTorus n ℓ → E) z - f z)
          abel
        _ ≤ _ := eLpNorm_add_le (hSg.sub hg.1) (hg.1.sub hf.1) Fact.out
    have htotal : eLpNorm (periodicSmooth k f - f) p.q μ ≤ η + (η + η) := by
      calc
        eLpNorm (periodicSmooth k f - f) p.q μ =
            eLpNorm ((periodicSmooth k f - periodicSmooth k (g : FlatTorus n ℓ → E)) +
              (periodicSmooth k (g : FlatTorus n ℓ → E) - f)) p.q μ := by
          congr 1
          funext z
          change periodicSmooth k f z - f z =
            (periodicSmooth k f z - periodicSmooth k (g : FlatTorus n ℓ → E) z) +
              (periodicSmooth k (g : FlatTorus n ℓ → E) z - f z)
          abel
        _ ≤ _ := eLpNorm_add_le (hSf.sub hSg) (hSg.sub hf.1) Fact.out
        _ ≤ η + (η + η) := add_le_add hfirst (hsecond.trans (add_le_add hk happroxRev))
    exact hsum ▸ htotal
  filter_upwards [herror] with k hk
  simpa [μ] using hk

end PParabolic.FunctionSpaces.Internal.Periodic
