/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Resolutivity.Data.DifferenceQuotients
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Data

open MeasureTheory Filter Set
open scoped Topology ContDiff

private theorem forwardDifferenceQuotient_tendsto_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop
      (𝓝 ((fderiv ℝ f x) v)) := by
  let g : ℝ → ℝ := fun s => f (x + s • v)
  have hpath : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    have hconst : HasDerivAt (fun s : ℝ => x) 0 0 := hasDerivAt_const 0 x
    have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      have hmul : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id (0 : ℝ)
      simpa only [one_smul] using hmul.smul_const v
    have hsum := hconst.add hsmul
    have hfun : (fun s : ℝ => x) + (fun s => s • v) =
        (fun s : ℝ => x + s • v) := by
      funext s
      rfl
    rw [hfun] at hsum
    simpa only [zero_add] using hsum
  have hg : HasDerivAt g ((fderiv ℝ f x) v) 0 := by
    have houter : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hf.hasFDerivAt
    change HasDerivAt (fun s : ℝ => f (x + s • v)) ((fderiv ℝ f x) v) 0
    exact houter.comp_hasDerivAt (0 : ℝ) hpath
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards with k
    exact ne_of_gt (by positivity)
  have hslope := hg.tendsto_slope_zero.comp hδ
  apply hslope.congr'
  filter_upwards with k
  simp [PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient, g, div_eq_mul_inv, smul_eq_mul]
  ring

private theorem lipschitz_integral_fderiv_space {n : ℕ}
    {f : PParabolic.Space n → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    (v : PParabolic.Space n) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ x, f x * fderiv ℝ φ x v ∂(volume : Measure (PParabolic.Space n))) =
      -(∫ x, fderiv ℝ f x v * φ x ∂(volume : Measure (PParabolic.Space n))) := by
  let : (volume : Measure (PParabolic.Space n)).IsAddHaarMeasure := by infer_instance
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcφ hφ (by simp)
  have hi := hf.integral_lineDeriv_mul_eq
    (μ := (volume : Measure (PParabolic.Space n))) hD hcφ v
  have hleft :
      (∫ x, lineDeriv ℝ f x v * φ x ∂(volume : Measure (PParabolic.Space n))) =
        ∫ x, fderiv ℝ f x v * φ x ∂(volume : Measure (PParabolic.Space n)) := by
    apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n)))] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have hright :
      (∫ x, lineDeriv ℝ φ x (-v) * f x ∂(volume : Measure (PParabolic.Space n))) =
        -(∫ x, f x * fderiv ℝ φ x v ∂(volume : Measure (PParabolic.Space n))) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [hleft, hright] at hi
  linarith only [hi]

private theorem sourceSpatialSliceLipschitz {n : ℕ} {T Lx : ℝ}
    (hLx : 0 ≤ Lx)
    {F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ}
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖) (t : Icc (0 : ℝ) T) :
    ∃ C : NNReal, LipschitzWith C (fun x : PParabolic.Space n => F (x, t)) := by
  let K : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  have hK : 0 ≤ K := norm_nonneg _
  let Cval : ℝ := Lx * K
  have hCval : 0 ≤ Cval := mul_nonneg hLx hK
  let C : NNReal := ⟨Cval, hCval⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hnorm : ‖PParabolic.HilbertVec.ofVec (x - y)‖ ≤ K * ‖x - y‖ := by
    simpa [K, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).le_opNorm (x - y)
  calc
    dist (F (x, t)) (F (y, t)) ≤ Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖ := hsp t x y
    _ ≤ Lx * (K * dist x y) := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hnorm hLx
    _ = (C : ℝ) * dist x y := by
      change Lx * (K * ‖x - y‖) = Lx * K * ‖x - y‖
      ring

private theorem fderiv_direction_bound {n : ℕ} {f : PParabolic.Space n → ℝ}
    {x v : PParabolic.Space n} {Lx : ℝ}
    (hsp : ∀ y z, dist (f y) (f z) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (y - z)‖)
    (hf : DifferentiableAt ℝ f x) :
    |(fderiv ℝ f x) v| ≤ Lx * ‖PParabolic.HilbertVec.ofVec v‖ := by
  have hlim := forwardDifferenceQuotient_tendsto_of_differentiableAt
    (f := f) (x := x) (v := v) hf
  have hbound (k : ℕ) :
      |PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x| ≤ Lx * ‖PParabolic.HilbertVec.ofVec v‖ := by
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hdist := hsp x (x + δ • v)
    have hvnorm : ‖PParabolic.HilbertVec.ofVec (x - (x + δ • v))‖ =
        δ * ‖PParabolic.HilbertVec.ofVec v‖ := by
      rw [show x - (x + δ • v) = -(δ • v) by abel]
      have hmap : PParabolic.HilbertVec.ofVec (-(δ • v)) =
          -(δ • PParabolic.HilbertVec.ofVec v) := by
        apply PiLp.ext
        intro i
        simp [PParabolic.HilbertVec.ofVec]
      rw [hmap, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have hnum : |f (x + δ • v) - f x| ≤
        Lx * (δ * ‖PParabolic.HilbertVec.ofVec v‖) := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm,
        hvnorm] using hdist
    change |(f (x + δ • v) - f x) / δ| ≤
      Lx * ‖PParabolic.HilbertVec.ofVec v‖
    rw [abs_div, abs_of_pos hδ]
    apply (div_le_iff₀ hδ).2
    nlinarith [hnum]
  have habs : Tendsto
      (fun k => |PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x|) atTop
      (𝓝 |(fderiv ℝ f x) v|) := by
    simpa only [Real.norm_eq_abs] using hlim.norm
  exact le_of_tendsto habs (Eventually.of_forall hbound)

/-- Directional difference quotients recover the Euclidean pairing with the source
coordinate representative, whose sharp spatial Lipschitz bound holds almost everywhere
for space-time product measure. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.directional_difference_quotients_and_sharp_bound
    {n : ℕ} {T Lx Lt : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hF : Continuous F)
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖)
    (htime : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t) :
    (∀ t : Icc (0 : ℝ) T, ∀ e : PParabolic.HilbertVec n,
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
          (fun y : PParabolic.Space n => F (y, t)) (PParabolic.HilbertVec.toVec e) k x)
          atTop (𝓝 (inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t))))) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ e : PParabolic.HilbertVec n,
      ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, F (x, t) * fderiv ℝ φ x (PParabolic.HilbertVec.toVec e)
          ∂(volume : Measure (PParabolic.Space n))) =
        -(∫ x, inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)) * φ x
          ∂(volume : Measure (PParabolic.Space n)))) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z‖ ≤ Lx) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ e : PParabolic.HilbertVec n, ‖e‖ = 1 →
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
          (fun y : PParabolic.Space n => F (y, t)) (PParabolic.HilbertVec.toVec e) k x)
          atTop (𝓝 (inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)))) ∧
        |inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t))| ≤ Lx) := by
  have hDQ := PParabolic.Equation.Internal.Resolutivity.Data.difference_quotients_borel_weak_derivatives
    hT hLx hLt F hF hsp htime
  have hcoords (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ i : Fin n,
        Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) i k (x, t)) atTop
          (𝓝 (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
            (x, t) i)) := by
    apply ae_all_iff.mpr
    intro i
    exact hDQ.2.2.2.1 t i
  have hslice (t : Icc (0 : ℝ) T) :
      ∃ C : NNReal, LipschitzWith C (fun x : PParabolic.Space n => F (x, t)) :=
    Wiener.Resolutivity.Data.sourceSpatialSliceLipschitz hLx hsp t
  have hdirectional :
      ∀ t : Icc (0 : ℝ) T, ∀ e : PParabolic.HilbertVec n,
        ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
          Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
            (fun y : PParabolic.Space n => F (y, t)) (PParabolic.HilbertVec.toVec e) k x)
            atTop (𝓝 (inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
              (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)))) := by
    intro t e
    obtain ⟨C, hLip⟩ := hslice t
    have hdiff := hLip.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n)))
    filter_upwards [hdiff, hcoords t] with x hxDiff hxCoords
    let ft : PParabolic.Space n → ℝ := fun y => F (y, t)
    have hcoord (i : Fin n) :
        PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t) i =
          (fderiv ℝ ft x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      have hsliceLim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
        (f := ft) (v := PParabolic.FunctionSpaces.Internal.basisVec i) (x := x) (by
          simpa [ft] using hxDiff)
      have hseq : (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient ft (PParabolic.FunctionSpaces.Internal.basisVec i) k x) =ᶠ[atTop]
          (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) i k (x, t)) := by
        filter_upwards with k
        simp [PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient, PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient, ft,
          PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, max_eq_left t.2.1,
          min_eq_left t.2.2]
      have hsliceLim' := Filter.Tendsto.congr' hseq hsliceLim
      have hcoordsLim : Tendsto
          (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) i k (x, t)) atTop
          (𝓝 (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
            (x, t) i)) := hxCoords i
      exact tendsto_nhds_unique hcoordsLim hsliceLim'
    have hdecomp (v : PParabolic.Space n) :
        (∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i) = v := by
      funext j
      simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply, Finset.sum_apply]
    have hlinear :
        (fderiv ℝ ft x) (PParabolic.HilbertVec.toVec e) =
          inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)) := by
      calc
        _ = (fderiv ℝ ft x)
            (∑ i : Fin n, e i • PParabolic.FunctionSpaces.Internal.basisVec i) := by rw [hdecomp]
        _ = ∑ i : Fin n, e i *
            (fderiv ℝ ft x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
              simp only [map_sum, map_smul, smul_eq_mul]
        _ = ∑ i : Fin n, e i *
            PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
              (x, t) i := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [(hcoord i).symm]
        _ = inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)) := by
              rw [PiLp.inner_apply]
              simp only [RCLike.inner_apply, conj_trivial]
              apply Finset.sum_congr rfl
              intro i hi
              ring
    simpa only [ft, hlinear] using
      Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
        (f := ft) (v := PParabolic.HilbertVec.toVec e) (x := x) (by
          simpa [ft] using hxDiff)
  have hderivative (t : Icc (0 : ℝ) T) (e : PParabolic.HilbertVec n) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        (fderiv ℝ (fun y : PParabolic.Space n => F (y, t)) x) (PParabolic.HilbertVec.toVec e) =
          inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)) := by
    obtain ⟨C, hLip⟩ := hslice t
    have hdiff := hLip.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n)))
    filter_upwards [hdiff, hdirectional t e] with x hxDiff hdir
    have hlim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
      (f := fun y : PParabolic.Space n => F (y, t)) (v := PParabolic.HilbertVec.toVec e)
      (x := x) hxDiff
    exact tendsto_nhds_unique hlim hdir

  have hsharp (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
          (x, t)‖ ≤ Lx := by
    obtain ⟨C, hLip⟩ := hslice t
    have hdiff := hLip.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n)))
    filter_upwards [hdiff, hcoords t] with x hxDiff hxCoords
    let ft : PParabolic.Space n → ℝ := fun y => F (y, t)
    have hcoord (i : Fin n) :
        PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t) i =
          (fderiv ℝ ft x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      have hsliceLim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
        (f := ft) (v := PParabolic.FunctionSpaces.Internal.basisVec i) (x := x) (by simpa [ft] using hxDiff)
      have hseq : (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient ft (PParabolic.FunctionSpaces.Internal.basisVec i) k x) =ᶠ[atTop]
          (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) i k (x, t)) := by
        filter_upwards with k
        simp [PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient, PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient, ft,
          PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, max_eq_left t.2.1,
          min_eq_left t.2.2]
      have hsliceLim' := Filter.Tendsto.congr' hseq hsliceLim
      exact tendsto_nhds_unique (hxCoords i) hsliceLim'
    let v : PParabolic.Space n := fun i => PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
      (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t) i
    have hdecomp : (∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i) = v := by
      funext j
      simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply, Finset.sum_apply, v]
    have hderiv : (fderiv ℝ ft x) v =
        ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ ^ 2 := by
      calc
        _ = ∑ i : Fin n, v i * (fderiv ℝ ft x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
          calc
            _ = (fderiv ℝ ft x) (∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i) :=
              congrArg (fderiv ℝ ft x) hdecomp.symm
            _ = ∑ i : Fin n, v i * (fderiv ℝ ft x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
              simp only [map_sum, map_smul, smul_eq_mul]
        _ = ∑ i : Fin n, v i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← hcoord i]
          simp only [v]
          ring
        _ = ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ ^ 2 := by
          rw [PParabolic.HilbertVec.norm_sq_eq_sum_sq]
    have hdir := Wiener.Resolutivity.Data.fderiv_direction_bound (v := v)
      (fun y z => hsp t y z) (by simpa [ft] using hxDiff)
    rw [hderiv, abs_of_nonneg (sq_nonneg _)] at hdir
    have hn : 0 ≤ ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
        (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ := norm_nonneg _
    have hbound : ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
        (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ ≤ Lx := by
      have hnorm : ‖PParabolic.HilbertVec.ofVec v‖ =
          ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ := by
        apply congrArg norm
        apply PiLp.ext
        intro i
        rfl
      rw [hnorm] at hdir
      nlinarith
    exact hbound
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
  have haMeas : Measurable a := hDQ.1
  have hset : MeasurableSet {z : PParabolic.Space n × ℝ | ‖a z‖ ≤ Lx} :=
    measurableSet_le haMeas.norm measurable_const
  have hsection (s : ℝ) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ‖a (x, s)‖ ≤ Lx := by
    let tc := PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT s
    have ht := hsharp tc
    have htc : PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (tc : ℝ) = tc := by
      apply Subtype.ext
      change min (max (tc : ℝ) 0) T = (tc : ℝ)
      rw [max_eq_left tc.property.1, min_eq_left tc.property.2]
    have hEq : ∀ x : PParabolic.Space n, a (x, s) = a (x, (tc : ℝ)) := by
      intro x
      change PParabolic.HilbertVec.ofVec (fun i =>
          PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
            (PParabolic.FunctionSpaces.Internal.basisVec i, 0) (x, s)) =
        PParabolic.HilbertVec.ofVec (fun i =>
          PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
            (PParabolic.FunctionSpaces.Internal.basisVec i, 0) (x, (tc : ℝ)))
      apply congrArg PParabolic.HilbertVec.ofVec
      funext i
      unfold PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit
      have hq : (fun k : ℕ => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) k (x, s)) =
          (fun k : ℕ => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) k (x, (tc : ℝ))) := by
        funext k
        simp [PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, tc, htc,
          Prod.smul_def]
      rw [hq]
    filter_upwards [ht] with x hx
    rw [hEq x]
    exact hx
  have hsections : ∀ᵐ s ∂(volume : Measure ℝ),
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ‖a (x, s)‖ ≤ Lx :=
    Filter.Eventually.of_forall hsection
  have hproduct := (Measure.ae_prod_iff_ae_ae hset).mpr
    ((Measure.ae_ae_comm hset).mpr hsections)
  have hsharpSpaceTime :
      ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), ‖a z‖ ≤ Lx := by
    simpa only [Measure.volume_eq_prod] using hproduct
  refine ⟨hdirectional, ⟨?_, ⟨hsharpSpaceTime, ?_⟩⟩⟩
  · intro t e φ hφ hfc
    obtain ⟨C, hLip⟩ := hslice t
    have hparts := Wiener.Resolutivity.Data.lipschitz_integral_fderiv_space hLip
      (PParabolic.HilbertVec.toVec e) φ hφ hfc
    calc
      (∫ x, F (x, t) * fderiv ℝ φ x (PParabolic.HilbertVec.toVec e)
        ∂(volume : Measure (PParabolic.Space n))) =
          -(∫ x, (fderiv ℝ (fun y : PParabolic.Space n => F (y, t)) x)
            (PParabolic.HilbertVec.toVec e) * φ x ∂(volume : Measure (PParabolic.Space n))) := hparts
      _ = -(∫ x, inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)) * φ x
            ∂(volume : Measure (PParabolic.Space n))) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hderivative t e] with x hx
          rw [hx]
  · intro t e he
    filter_upwards [hdirectional t e, hsharp t] with x hdir hx
    refine ⟨hdir, ?_⟩
    calc
      |inner ℝ e (PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t))| ≤
          ‖e‖ * ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ := abs_real_inner_le_norm e _
      _ = ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (x, t)‖ := by rw [he]; simp
      _ ≤ Lx := hx

end Wiener.Resolutivity.Data

end
