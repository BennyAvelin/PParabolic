/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Relations between coordinate difference quotients and weak derivatives. -/
module

public import PParabolic.Equation.Resolutivity.Data.DerivativesDetail
public import PParabolic.Equation.Resolutivity.Data.DirectionalBound
public import PParabolic.Equation.Resolutivity.Data.SliceFubini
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
open scoped ENNReal Topology ContDiff

private theorem all_punctured_directional_quotient_tendsto
    {n : ℕ} {f : PParabolic.Space n → ℝ} {x v : PParabolic.Space n}
    (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => (f (x + h • v) - f x) / h)
      (nhdsWithin (0 : ℝ) ({0}ᶜ))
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
  have hslope := hg.tendsto_slope_zero
  apply hslope.congr'
  filter_upwards with h
  simp [g, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem source_spatial_slice_lipschitz
    {n : ℕ} {T Lx : ℝ} (hLx : 0 ≤ Lx)
    {F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ}
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * PParabolic.spatialLength (x - y)) (t : Icc (0 : ℝ) T) :
    ∃ C : NNReal, LipschitzWith C (fun x : PParabolic.Space n => F (x, t)) := by
  let K : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  have hK : 0 ≤ K := norm_nonneg _
  let Cval : ℝ := Lx * K
  have hCval : 0 ≤ Cval := mul_nonneg hLx hK
  let C : NNReal := ⟨Cval, hCval⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hlength : PParabolic.spatialLength (x - y) ≤ K * ‖x - y‖ := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    simpa [K, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).le_opNorm (x - y)
  calc
    dist (F (x, t)) (F (y, t)) ≤ Lx * PParabolic.spatialLength (x - y) := hsp t x y
    _ ≤ Lx * (K * dist x y) := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hlength hLx
    _ = (C : ℝ) * dist x y := by
      change Lx * (K * ‖x - y‖) = Lx * K * ‖x - y‖
      ring

/-- Directional distribution identities, unrestricted positive-increment
limits, and the sharp spatial bound for the quotient fields of every
separately Lipschitz source F, with no resolvent data assumed. -/
private theorem separately_lipschitz_directional_facts
    {n : ℕ} (_hn : 1 ≤ n) {T Lx Lt : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hF : Continuous F)
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * PParabolic.spatialLength (x - y))
    (hLipT : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t) :
    let Fbar := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
    let a := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
    let b := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
    (Measurable a ∧ Measurable b) ∧
    (∀ (t : Icc (0 : ℝ) T) (e : PParabolic.HilbertVec n)
      (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      (∫ x, F (x, t) * fderiv ℝ φ x (PParabolic.HilbertVec.toVec e)
        ∂(volume : Measure (PParabolic.Space n))) =
        -(∫ x, inner ℝ e (a (x, (t : ℝ))) * φ x
          ∂(volume : Measure (PParabolic.Space n)))) ∧
    (∀ (t : Icc (0 : ℝ) T) (e : PParabolic.HilbertVec n), ‖e‖ = 1 →
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun h : ℝ =>
          (F (x + h • PParabolic.HilbertVec.toVec e, t) - F (x, t)) / h)
          (nhdsWithin (0 : ℝ) ({0}ᶜ))
          (𝓝 (inner ℝ e (a (x, (t : ℝ))))) ∧
        |inner ℝ e (a (x, (t : ℝ)))| ≤ Lx) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), ‖a z‖ ≤ Lx) ∧
    (∀ (φ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
      -(∫ z, Fbar z * (fderiv ℝ φ z (0, 1))
          ∂(volume : Measure (PParabolic.Space n × ℝ))) =
        ∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ))) := by
  let Fbar : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  have hspHilbert : ∀ t x y,
      dist (F (x, t)) (F (y, t)) ≤
        Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖ := by
    intro t x y
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hsp t x y
  have hDer := PParabolic.Equation.Internal.Resolutivity.Data.jointly_borel_spatial_time_derivatives
    hT hLx hLt F hF hspHilbert hLipT
  rcases hDer with ⟨haMeas, hbMeas, _haBound, _hbBound, _hspWeak,
    hTimeDerivative, _hlocalLp⟩
  have hDir := PParabolic.Equation.Internal.Resolutivity.Data.directional_difference_quotients_and_sharp_bound
    hT hLx hLt F hF hspHilbert hLipT
  rcases hDir with ⟨_hAllSeq, hDistribution, hSharp, hUnitSeq⟩
  refine ⟨⟨haMeas, hbMeas⟩, hDistribution, ?_, hSharp, ?_⟩
  · intro t e he
    obtain ⟨C, hLip⟩ := source_spatial_slice_lipschitz hLx hsp t
    have hDiff : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        DifferentiableAt ℝ (fun y : PParabolic.Space n => F (y, t)) x :=
      hLip.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n)))
    filter_upwards [hDiff, hUnitSeq t e he] with x hxDiff ⟨hSeq, hbound⟩
    let f : PParabolic.Space n → ℝ := fun y => F (y, t)
    have hAllPunctured := all_punctured_directional_quotient_tendsto
      (f := f) (x := x) (v := PParabolic.HilbertVec.toVec e) (by
        simpa [f] using hxDiff)
    have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop
        (nhdsWithin (0 : ℝ) ({0}ᶜ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with k
      exact ne_of_gt (by positivity)
    have hSeqDerivative :
        Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f
          (PParabolic.HilbertVec.toVec e) k x) atTop
          (𝓝 ((fderiv ℝ f x) (PParabolic.HilbertVec.toVec e))) := by
      have hcomp := hAllPunctured.comp hδ
      apply hcomp.congr'
      filter_upwards with k
      simp [PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient]
    have hSeq' : Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f
        (PParabolic.HilbertVec.toVec e) k x) atTop
        (𝓝 (inner ℝ e (a (x, (t : ℝ))))) := by
      simpa [f, a, Fbar] using hSeq
    have heq : (fderiv ℝ f x) (PParabolic.HilbertVec.toVec e) =
        inner ℝ e (a (x, (t : ℝ))) := tendsto_nhds_unique hSeqDerivative hSeq'
    refine ⟨?_, hbound⟩
    simpa only [f, heq] using hAllPunctured
  · intro φ hφ hcompact hsupport
    have h := hTimeDerivative φ hφ hcompact hsupport
    calc
      -(∫ z, Fbar z * (fderiv ℝ φ z (0, 1))
          ∂(volume : Measure (PParabolic.Space n × ℝ))) =
          -(-(∫ z, b z * φ z
            ∂(volume : Measure (PParabolic.Space n × ℝ)))) := by
              rw [h]
      _ = ∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ)) := by ring

/-- The full E:source-bridges composition: its directional claims are
unconditional, followed by the resolver conclusion under exactly its extra
data and Euler equation. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.source_bridges
    {n : ℕ} (_hn : 1 ≤ n) {T Lx Lt : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hF : Continuous F)
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * PParabolic.spatialLength (x - y))
    (hLipT : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t) :
    let Fbar := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
    let a := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
    let b := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
    (Measurable a ∧ Measurable b) ∧
    (∀ (t : Icc (0 : ℝ) T) (e : PParabolic.HilbertVec n)
      (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      (∫ x, F (x, t) * fderiv ℝ φ x (PParabolic.HilbertVec.toVec e)
        ∂(volume : Measure (PParabolic.Space n))) =
        -(∫ x, inner ℝ e (a (x, (t : ℝ))) * φ x
          ∂(volume : Measure (PParabolic.Space n)))) ∧
    (∀ (t : Icc (0 : ℝ) T) (e : PParabolic.HilbertVec n), ‖e‖ = 1 →
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun h : ℝ =>
          (F (x + h • PParabolic.HilbertVec.toVec e, t) - F (x, t)) / h)
          (nhdsWithin (0 : ℝ) ({0}ᶜ))
          (𝓝 (inner ℝ e (a (x, (t : ℝ))))) ∧
        |inner ℝ e (a (x, (t : ℝ)))| ≤ Lx) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), ‖a z‖ ≤ Lx) ∧
    (∀ (φ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
      -(∫ z, Fbar z * (fderiv ℝ φ z (0, 1))
          ∂(volume : Measure (PParabolic.Space n × ℝ))) =
        ∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ))) ∧
    (∀ (p : PParabolic.Exponent) (lam : ℝ)
      (g : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
      (u : Icc (0 : ℝ) T → PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p),
      0 < lam →
      Measurable g →
      (∀ K : Set (PParabolic.Space n × Icc (0 : ℝ) T), IsCompact K →
        ∃ C : ℝ, ∀ z ∈ K, ‖g z‖ ≤ C) →
      (∀ t : Icc (0 : ℝ) T,
        MemLp (fun x : PParabolic.Space n => g (x, t)) (2 : ℝ≥0∞)) →
      (∀ t : Icc (0 : ℝ) T,
        (fun x : PParabolic.Space n => F (x, t)) =ᵐ[volume]
          ((u t).val.fst : PParabolic.Space n → ℝ)) →
      (∀ (t : Icc (0 : ℝ) T)
        (v : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p),
        (∫ x : PParabolic.Space n,
          (((u t).val.fst : PParabolic.Space n → ℝ) x - g (x, t)) *
            ((v.val.fst : PParabolic.Space n → ℝ) x) ∂volume) +
          lam * (∫ x : PParabolic.Space n,
            inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (v.val.snd x) ∂volume) = 0) →
      (∀ t : Icc (0 : ℝ) T,
        (fun x : PParabolic.Space n => a (x, (t : ℝ))) =ᵐ[volume]
          (u t).val.snd) ∧
      Measurable (fun z => PParabolic.Equation.pFlux p (a z)) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖PParabolic.Equation.pFlux p (a z)‖ ≤ Lx ^ (p.val - 1)) ∧
      (∀ (φ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ →
        tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
        Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) volume ∧
        Integrable (fun z =>
          ((g (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) - Fbar z) / lam) * φ z)
          volume ∧
        Integrable (fun z => Fbar z * (fderiv ℝ φ z (0, 1))) volume ∧
        Integrable (fun z => b z * φ z) volume ∧
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
            ∂(volume : Measure (PParabolic.Space n × ℝ))) =
          ∫ z,
            ((g (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) - Fbar z) / lam) * φ z
            ∂(volume : Measure (PParabolic.Space n × ℝ)) ∧
        -(∫ z, Fbar z * (fderiv ℝ φ z (0, 1))
            ∂(volume : Measure (PParabolic.Space n × ℝ))) =
          ∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ)))) := by
  let Fbar : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  have hFacts := Wiener.Resolutivity.Data.separately_lipschitz_directional_facts
    _hn hT hLx hLt F hF hsp hLipT
  rcases hFacts with ⟨hMeas, hDistribution, hAllPositive,
    hSharp, hTimeIdentity⟩
  have hspHilbert : ∀ t x y,
      dist (F (x, t)) (F (y, t)) ≤
        Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖ := by
    intro t x y
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hsp t x y
  refine ⟨hMeas, hDistribution, hAllPositive, hSharp, hTimeIdentity, ?_⟩
  intro p lam g u hlam hG hGlocal hGtwo hRep hEuler
  let gbar : PParabolic.Space n × ℝ → ℝ := fun z =>
    g (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
  have hSlice := PParabolic.Equation.Internal.Resolutivity.Data.resolvent_slice_fubini p hT hLx hLt hlam
    F hF hspHilbert hLipT g hG hGlocal hGtwo u hRep hEuler
  rcases hSlice with ⟨hGrad, hFluxMeas, hFluxBound, hTest⟩
  refine ⟨hGrad, hFluxMeas, hFluxBound, ?_⟩
  intro φ hφ hcompact hsupport
  rcases hTest φ hφ hcompact hsupport with
    ⟨hFluxInt, hSourceInt, hTimeLeftInt, hTimeRightInt, hFluxEq, _hTimeEq⟩
  have hTimeEq := hTimeIdentity φ hφ hcompact hsupport
  exact ⟨hFluxInt, hSourceInt, hTimeLeftInt, hTimeRightInt, hFluxEq, hTimeEq⟩

end Wiener.Resolutivity.Data
