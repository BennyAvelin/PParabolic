/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener


/-! Segment averaging and the smooth Euclidean translation estimate. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace Wiener

/-- The default maximum norm is bounded by the actual Euclidean length,
including in dimension zero. -/
theorem _root_.PParabolic.FunctionSpaces.norm_le_spatialLength {n : ℕ} (h : PParabolic.Space n) : ‖h‖ ≤ PParabolic.spatialLength h := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  apply pi_norm_le_iff_of_nonneg (norm_nonneg _ ) |>.2
  intro i
  exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec h) i

/-- The function `x ↦ |x|^p` is convex on `ℝ` for `p ≥ 1`. -/
private theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := convexOn_univ_norm
  have h2 : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ p) := convexOn_rpow hp
  have h3 : MonotoneOn (fun t : ℝ => t ^ p) (Set.Ici 0) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow ha hab (le_trans zero_le_one hp)
  have himg : (fun x : ℝ => |x|) '' Set.univ ⊆ Set.Ici 0 := by
    intro y hy
    rcases hy with ⟨x, -, rfl⟩
    exact abs_nonneg x
  have himg_convex : Convex ℝ ((fun x : ℝ => |x|) '' Set.univ) := by
    have heq : (fun x : ℝ => |x|) '' Set.univ = Set.Ici 0 := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
      constructor
      · rintro ⟨x, rfl⟩
        exact abs_nonneg x
      · intro hy
        exact ⟨y, abs_of_nonneg hy⟩
    rw [heq]
    exact convex_Ici 0
  exact (h2.subset himg himg_convex).comp h1 (h3.mono himg)

/-- Jensen's inequality for `x ↦ |x|^p` against a probability measure. -/
private theorem jensen_abs_rpow_integral
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : Integrable f μ) (hfpow : Integrable (fun x => |f x| ^ p) μ) :
    |∫ x, f x ∂μ| ^ p ≤ ∫ x, |f x| ^ p ∂μ := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := convexOn_abs_rpow hp
  have hcont : ContinuousOn (fun x : ℝ => |x| ^ p) Set.univ := by
    exact (continuous_abs.rpow_const fun _ => Or.inr (le_trans zero_le_one hp)).continuousOn
  have hclosed : IsClosed (Set.univ : Set ℝ) := isClosed_univ
  have hfs : ∀ᵐ x ∂μ, f x ∈ Set.univ := Filter.Eventually.of_forall (fun _ => Set.mem_univ _)
  exact hconv.map_integral_le hcont hclosed hfs hf hfpow

private noncomputable def unitSegmentMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance unitSegmentMeasure_isProbability :
    IsProbabilityMeasure unitSegmentMeasure := by
  constructor
  rw [unitSegmentMeasure, Measure.restrict_apply_univ]
  simp [Real.volume_Ioc]

private def segmentAverage {n : ℕ} (f : PParabolic.Space n → ℝ) (h : PParabolic.Space n)
    (x : PParabolic.Space n) : ℝ :=
  ∫ t, f (x + t • h) ∂unitSegmentMeasure

private theorem eLpNorm_segmentAverage_le {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) (hf : Continuous f)
    (h : PParabolic.Space n) :
    eLpNorm (segmentAverage f h) p.q volume ≤ eLpNorm f p.q volume := by
  let μ : Measure ℝ := unitSegmentMeasure
  have hp0 : 0 < p.val := lt_trans zero_lt_one p.one_lt
  have hq0 : p.q ≠ 0 := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hqtop : p.q ≠ ∞ := by
    exact ENNReal.ofReal_ne_top
  let H : PParabolic.Space n × ℝ → ℝ := fun z => f (z.1 + z.2 • h)
  have hHcont : Continuous H := by
    exact hf.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hHmeas : Measurable H := hHcont.measurable
  have hprodmeas : Measurable fun z : PParabolic.Space n × ℝ =>
      (ENNReal.ofReal |H z|) ^ p.val := by
    exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hHmeas))
      |>.pow_const p.val
  have hpoint : ∀ x,
      (‖segmentAverage f h x‖ₑ) ^ p.val ≤
        ∫⁻ t, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂μ := by
    intro x
    have hcontx : Continuous fun t : ℝ => f (x + t • h) :=
      hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hpowcont : Continuous fun t : ℝ => |f (x + t • h)| ^ p.val :=
      (continuous_abs.comp hcontx).rpow_const (fun _ => Or.inr hp0.le)
    have hint : Integrable (fun t => f (x + t • h)) μ := by
      exact (hcontx.integrableOn_Ioc).integrable
    have hintpow : Integrable (fun t => |f (x + t • h)| ^ p.val) μ := by
      exact hpowcont.integrableOn_Ioc.integrable
    have hj := jensen_abs_rpow_integral μ p.one_lt.le hint hintpow
    have hpow_lintegral :
        ∫⁻ t, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂μ =
          ENNReal.ofReal (∫ t, |f (x + t • h)| ^ p.val ∂μ) := by
      calc
        ∫⁻ t, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂μ =
            ∫⁻ t, ENNReal.ofReal (|f (x + t • h)| ^ p.val) ∂μ := by
              apply lintegral_congr
              intro t
              rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        _ = ENNReal.ofReal (∫ t, |f (x + t • h)| ^ p.val ∂μ) := by
              symm
              exact ofReal_integral_eq_lintegral_ofReal hintpow
                (ae_of_all _ fun t => Real.rpow_nonneg (abs_nonneg _) _)
    calc
      (‖segmentAverage f h x‖ₑ) ^ p.val =
          ENNReal.ofReal (|∫ t, f (x + t • h) ∂μ| ^ p.val) := by
            simp [segmentAverage, μ, Real.enorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      _ ≤ ENNReal.ofReal (∫ t, |f (x + t • h)| ^ p.val ∂μ) :=
            ENNReal.ofReal_le_ofReal hj
      _ = ∫⁻ t, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂μ :=
            hpow_lintegral.symm
  have hpoint_integrated :
      ∫⁻ x, (‖segmentAverage f h x‖ₑ) ^ p.val ∂volume ≤
        ∫⁻ t, ∫⁻ x, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂volume ∂μ := by
    calc
      ∫⁻ x, (‖segmentAverage f h x‖ₑ) ^ p.val ∂volume ≤
          ∫⁻ x, ∫⁻ t, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂μ ∂volume :=
        lintegral_mono fun x => hpoint x
      _ = ∫⁻ t, ∫⁻ x, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂volume ∂μ := by
        exact (lintegral_lintegral_swap (μ := volume) (ν := μ)
          (f := fun x t => (ENNReal.ofReal |f (x + t • h)|) ^ p.val)
          hprodmeas.aemeasurable)
  have htrans (t : ℝ) :
      ∫⁻ x, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂volume =
        ∫⁻ x, (ENNReal.ofReal |f x|) ^ p.val ∂volume := by
    let g : PParabolic.Space n → ℝ≥0∞ := fun x => (ENNReal.ofReal |f x|) ^ p.val
    have hg : Measurable g :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf.measurable))
        |>.pow_const p.val
    exact (measurePreserving_add_right volume (t • h)).lintegral_comp hg
  have hmass : μ Set.univ = 1 := by
    change unitSegmentMeasure Set.univ = 1
    rw [unitSegmentMeasure, Measure.restrict_apply_univ]
    simp [Real.volume_Ioc]
  have hsum :
      ∫⁻ t, ∫⁻ x, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂volume ∂μ =
        ∫⁻ x, (ENNReal.ofReal |f x|) ^ p.val ∂volume := by
    simp_rw [htrans]
    rw [lintegral_const, hmass, mul_one]
  have hm : AEStronglyMeasurable (segmentAverage f h) (volume : Measure (PParabolic.Space n)) :=
    hHcont.aestronglyMeasurable.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf.aestronglyMeasurable]
  simp only [PParabolic.Exponent.q, ENNReal.toReal_ofReal hp0.le]
  have hpow := calc
      ∫⁻ x, (‖segmentAverage f h x‖ₑ) ^ p.val ∂volume ≤
          ∫⁻ t, ∫⁻ x, (ENNReal.ofReal |f (x + t • h)|) ^ p.val ∂volume ∂μ := hpoint_integrated
      _ = ∫⁻ x, (ENNReal.ofReal |f x|) ^ p.val ∂volume := hsum
  simpa only [Real.enorm_eq_ofReal_abs] using
    (ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / p.val))

private def lineGradientMajorant {n : ℕ} (f : PParabolic.Space n → ℝ)
    (h : PParabolic.Space n) : PParabolic.Space n → ℝ :=
  fun x => ∑ i : Fin n, |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|

theorem _root_.PParabolic.FunctionSpaces.Internal.smooth_value_translation_bound {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h : PParabolic.Space n) :
    eLpNorm (fun x => f (x + h) - f x) p.q volume ≤
      ENNReal.ofReal (PParabolic.spatialLength h) *
        ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume := by
  have hpq : (1 : ℝ≥0∞) ≤ p.q := by
    rw [PParabolic.Exponent.q, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt p.one_lt)
  let Q := Wiener.lineGradientMajorant f h
  have hDcont (i : Fin n) :
      Continuous (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    simpa using (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQcont : Continuous Q := by
    dsimp [Q, Wiener.lineGradientMajorant]
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (continuous_abs.comp (hDcont i))
  have hdecomp : h = ∑ i : Fin n, h i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    simpa [PParabolic.FunctionSpaces.Internal.basisVec] using (pi_eq_sum_univ' h)
  have hdirection (y : PParabolic.Space n) :
      |(fderiv ℝ f y) h| ≤ Q y := by
    rw [hdecomp]
    dsimp [Q, Wiener.lineGradientMajorant]
    calc
      |(fderiv ℝ f y) (∑ i : Fin n, h i • PParabolic.FunctionSpaces.Internal.basisVec i)| =
          |∑ i : Fin n, h i * (fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
            simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin n, |h i * (fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |h i| * |(fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
            simp [abs_mul]
  have hpoint (x : PParabolic.Space n) :
      ‖f (x + h) - f x‖ ≤ Wiener.segmentAverage Q h x := by
    let line : ℝ → PParabolic.Space n := fun t => x + t • h
    let deriv : ℝ → ℝ := fun t => (fderiv ℝ f (line t)) h
    have hpath (t : ℝ) : HasDerivAt line h t := by
      simpa [line] using ((hasDerivAt_id t).smul_const h).const_add x
    have hlineDeriv (t : ℝ) : HasDerivAt (fun s => f (line s)) (deriv t) t := by
      have hfderiv : HasFDerivAt f (fderiv ℝ f (line t)) (line t) :=
        ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
      exact hfderiv.comp_hasDerivAt t (hpath t)
    have hderivCont : Continuous deriv := by
      dsimp [deriv, line]
      exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hint : IntervalIntegrable deriv volume 0 1 := hderivCont.intervalIntegrable 0 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := fun t => f (line t)) (f' := deriv)
      (fun t ht => hlineDeriv t) hint
    have hFTC' : (∫ t in (0 : ℝ)..1, deriv t ∂volume) =
        f (x + h) - f x := by
      simpa [line] using hFTC
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := deriv) (a := (0 : ℝ)) (b := 1) (by norm_num)
    have hmajor : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv t| ≤ Q (line t) := by
      intro t ht
      exact hdirection (line t)
    have hQlineCont : Continuous (fun t => Q (line t)) :=
      hQcont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hQlineInt : IntervalIntegrable (fun t => Q (line t)) volume 0 1 :=
      hQlineCont.intervalIntegrable 0 1
    have hderivAbsCont : Continuous (fun t => |deriv t|) := continuous_abs.comp hderivCont
    have hderivAbsInt : IntervalIntegrable (fun t => |deriv t|) volume 0 1 :=
      hderivAbsCont.intervalIntegrable 0 1
    have hmajorInt : (∫ t in (0 : ℝ)..1, |deriv t| ∂volume) ≤
        ∫ t in (0 : ℝ)..1, Q (line t) ∂volume := by
      exact intervalIntegral.integral_mono_on
        (a := (0 : ℝ)) (b := 1) (μ := volume) (by norm_num)
        hderivAbsInt hQlineInt (fun t ht => hmajor t ht)
    have havg : (∫ t in (0 : ℝ)..1, Q (line t) ∂volume) = Wiener.segmentAverage Q h x := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp [Wiener.segmentAverage, line, Wiener.unitSegmentMeasure]
    have hnorm' : |∫ t in (0 : ℝ)..1, deriv t ∂volume| ≤
        ∫ t in (0 : ℝ)..1, |deriv t| ∂volume := by
      simpa only [Real.norm_eq_abs] using hnorm
    rw [Real.norm_eq_abs, ← hFTC', ← havg]
    exact hnorm'.trans hmajorInt
  have hQnonneg (x : PParabolic.Space n) : 0 ≤ Q x := by
    dsimp [Q, Wiener.lineGradientMajorant]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have haverageNonneg (x : PParabolic.Space n) : 0 ≤ Wiener.segmentAverage Q h x := by
    apply integral_nonneg
    intro t
    exact hQnonneg (x + t • h)
  have hpointNorm (x : PParabolic.Space n) :
      ‖f (x + h) - f x‖ ≤ ‖Wiener.segmentAverage Q h x‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (haverageNonneg x)]
    exact hpoint x
  have hfirst :
      eLpNorm (fun x => f (x + h) - f x) p.q volume ≤
        eLpNorm (Wiener.segmentAverage Q h) p.q volume :=
    eLpNorm_mono_ae
      (((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall hpointNorm)
  have hsecond := Wiener.eLpNorm_segmentAverage_le p Q hQcont h
  have hsum : eLpNorm Q p.q volume ≤
      ∑ i : Fin n, eLpNorm (fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|)
        p.q volume := by
    calc
      eLpNorm Q p.q volume = eLpNorm
          (∑ i ∈ (Finset.univ : Finset (Fin n)),
            fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume := by
              congr 1
              funext x
              simp [Q, Wiener.lineGradientMajorant]
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
            eLpNorm (fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|)
              p.q volume :=
      eLpNorm_sum_le (s := Finset.univ) (p := p.q) (μ := volume)
        (f := fun i x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|)
        hpq
      _ = ∑ i : Fin n,
          eLpNorm (fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume := by simp
  have hscale (i : Fin n) :
      eLpNorm (fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume ≤
        ENNReal.ofReal |h i| *
          eLpNorm (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume := by
    calc
      eLpNorm (fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume =
          eLpNorm (|h i| • (fun x => |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|))
            p.q volume := by
              rfl
      _ ≤ ‖|h i|‖ₑ * eLpNorm
          (fun x => |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume :=
        eLpNorm_const_smul_le (c := |h i|)
          (f := fun x => |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|)
          (p := p.q) (μ := volume)
      _ = _ := by
        rw [Real.enorm_eq_ofReal_abs, abs_abs]
        exact congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal |h i| * r)
          (show eLpNorm (fun x => |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume =
              eLpNorm (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume by
            simpa only [Real.norm_eq_abs] using
              (eLpNorm_norm _ (p := p.q) (hDcont i).aestronglyMeasurable (μ := volume)))
  have hcoord (i : Fin n) : |h i| ≤ PParabolic.spatialLength h := by
    calc
      |h i| = ‖h i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h‖ := norm_le_pi_norm h i
      _ ≤ PParabolic.spatialLength h := PParabolic.FunctionSpaces.norm_le_spatialLength h
  calc
    eLpNorm (fun x => f (x + h) - f x) p.q volume ≤
        eLpNorm (Wiener.segmentAverage Q h) p.q volume := hfirst
    _ ≤ eLpNorm Q p.q volume := hsecond
    _ ≤ ∑ i : Fin n,
          eLpNorm (fun x => |h i| * |(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)|) p.q volume := hsum
    _ ≤ ∑ i : Fin n,
          ENNReal.ofReal (PParabolic.spatialLength h) *
            eLpNorm (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume := by
          apply Finset.sum_le_sum
          intro i hi
          exact (hscale i).trans <| mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (hcoord i)) bot_le
    _ = ENNReal.ofReal (PParabolic.spatialLength h) *
          ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume := by
          rw [Finset.mul_sum]


end Wiener
end
