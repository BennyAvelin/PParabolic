/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Coordinate difference quotients and their relation to weak derivatives. -/
module

public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import PParabolic.Equation.Weak.TruncatedEnergy
public import Mathlib.Analysis.Calculus.Rademacher
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal

namespace Wiener.Resolutivity.Data

/-- A forward difference quotient in a fixed direction, with the source
sequence of positive steps tending to zero. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v : E) (k : ℕ) (x : E) : ℝ :=
  (f (x + (1 / ((k : ℝ) + 1)) • v) - f x) / (1 / ((k : ℝ) + 1))

/-- The source representative: take the quotient limit when it exists and use
zero when the sequence does not converge. For the bounded quotient sequences
below, convergence is detected by equality of the liminf and limsup. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v : E) (x : E) : ℝ :=
  let q := fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x
  if Filter.liminf q atTop = Filter.limsup q atTop then
    Filter.limsup q atTop else 0

private theorem forwardDifferenceQuotientLimit_eq_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {v x : E} {l : ℝ}
    (h : Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop (𝓝 l)) :
    PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit f v x = l := by
  have hEq : Filter.liminf
      (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop =
      Filter.limsup (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop :=
    h.liminf_eq.trans h.limsup_eq.symm
  simp [PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit, hEq, h.limsup_eq]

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

/-- At a point of differentiability, the forward difference-quotient limit in direction `v` is
the classical directional derivative `fderiv ℝ f x v`; this identifies the derivatives of a smooth
datum in the proof of `lem:r-data`. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit_eq_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit f v x =
      fderiv ℝ f x v := by
  exact forwardDifferenceQuotientLimit_eq_of_tendsto
    (forwardDifferenceQuotient_tendsto_of_differentiableAt hf)

/-- Spatial forward quotients of a function on space-time. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient {n : ℕ}
    (F : PParabolic.Space n × ℝ → ℝ) (i : Fin n) (k : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient F (PParabolic.FunctionSpaces.Internal.basisVec i, 0) k z

/-- Temporal forward quotients of a function on space-time. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient {n : ℕ}
    (F : PParabolic.Space n × ℝ → ℝ) (k : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient F (0, 1) k z

/-- The Borel vector field made from the spatial coordinate quotient limits. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit {n : ℕ}
    (F : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit F (PParabolic.FunctionSpaces.Internal.basisVec i, 0) z

/-- The Borel scalar field made from the temporal quotient limit. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit {n : ℕ}
    (F : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit F (0, 1) z

/-- Clamp a real time to the source interval. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.clampedTime {T : ℝ} (hT : 0 < T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨min (max t 0) T,
    ⟨le_min (le_max_right _ _) (le_of_lt hT), min_le_right _ _⟩⟩

/-- Extend source data on a closed time interval by clamping time. -/
def _root_.PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension {n : ℕ} {T : ℝ} (hT : 0 < T)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun z => F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)

private theorem clampedTime_real_lipschitz (T : ℝ) :
    LipschitzWith 1 (fun t : ℝ => min (max t 0) T) :=
  by simpa [min_comm] using (LipschitzWith.id.max_const 0).const_min T

private theorem clampedTime_lipschitz {T : ℝ} (hT : 0 < T) :
    LipschitzWith 1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (min (max s 0) T) (min (max t 0) T) ≤
    (1 : ℝ≥0) * dist s t
  simpa only [NNReal.coe_one] using (clampedTime_real_lipschitz T).dist_le_mul s t

private theorem clampedExtension_continuous {n : ℕ} {T : ℝ}
    (hT : 0 < T) {F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ}
    (hF : Continuous F) : Continuous (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) := by
  apply hF.comp
  exact Continuous.prodMk continuous_fst
    ((clampedTime_lipschitz hT).continuous.comp continuous_snd)

private theorem clampedExtension_lipschitz {n : ℕ} {T Lx Lt : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    {F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ}
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖)
    (htime : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t) :
    ∃ C : ℝ≥0, LipschitzWith C (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) := by
  let K : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  let Cval : ℝ := Lx * K + Lt
  have hK : 0 ≤ K := norm_nonneg _
  have hCval : 0 ≤ Cval := add_nonneg (mul_nonneg hLx hK) hLt
  let C : ℝ≥0 := ⟨Cval, hCval⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul ?_⟩
  intro z w
  have hxnorm : ‖PParabolic.HilbertVec.ofVec (z.1 - w.1)‖ ≤ K * ‖z.1 - w.1‖ := by
    simpa [K, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).le_opNorm (z.1 - w.1)
  have hclamp := (clampedTime_lipschitz hT).dist_le_mul z.2 w.2
  have hclamp' : dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT w.2) ≤ dist z.2 w.2 := by
    simpa only [one_mul, NNReal.coe_one] using hclamp
  have hxprod : ‖z.1 - w.1‖ ≤ ‖z - w‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have htprod : dist z.2 w.2 ≤ ‖z - w‖ := by
    rw [dist_eq_norm, Prod.norm_def]
    exact le_max_right _ _
  have htriangle := dist_triangle
    ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z) (F (w.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2))
    ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) w)
  have hspace :
      dist (F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) (F (w.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) ≤
        (Lx * K) * ‖z - w‖ := by
    calc
      _ ≤ Lx * ‖PParabolic.HilbertVec.ofVec (z.1 - w.1)‖ := hsp _ _ _
      _ ≤ Lx * (K * ‖z.1 - w.1‖) :=
        mul_le_mul_of_nonneg_left hxnorm hLx
      _ ≤ (Lx * K) * ‖z - w‖ := by
        have hnorm := mul_le_mul_of_nonneg_left hxprod (mul_nonneg hLx hK)
        nlinarith [hnorm]
  have htime' :
      dist (F (w.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) (F (w.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT w.2)) ≤
        Lt * ‖z - w‖ := by
    calc
      _ ≤ Lt * dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2) (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT w.2) := htime _ _ _
      _ ≤ Lt * dist z.2 w.2 := mul_le_mul_of_nonneg_left hclamp' hLt
      _ ≤ Lt * ‖z - w‖ := mul_le_mul_of_nonneg_left htprod hLt
  have hsum := add_le_add hspace htime'
  change dist ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z) ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) w) ≤
    (C : ℝ) * dist z w
  calc
    _ ≤ dist ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) z) (F (w.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) +
        dist (F (w.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) ((PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) w) := htriangle
    _ ≤ (Lx * K) * ‖z - w‖ + Lt * ‖z - w‖ := hsum
    _ = (C : ℝ) * dist z w := by
      rw [dist_eq_norm z w]
      change (Lx * K) * ‖z - w‖ + Lt * ‖z - w‖ =
        (Lx * K + Lt) * ‖z - w‖
      ring

private theorem source_spatial_slice_lipschitz {n : ℕ} {T Lx : ℝ}
    (hLx : 0 ≤ Lx) {F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ}
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖)
    (t : Icc (0 : ℝ) T) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x : PParabolic.Space n => F (x, t)) := by
  let K : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  have hK : 0 ≤ K := norm_nonneg _
  let Cval : ℝ := Lx * K
  have hCval : 0 ≤ Cval := mul_nonneg hLx hK
  let C : ℝ≥0 := ⟨Cval, hCval⟩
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

private theorem continuous_forwardDifferenceQuotient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : Continuous f) (v : E) (k : ℕ) :
    Continuous (fun x => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) := by
  simp only [PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient]
  fun_prop

private theorem measurable_forwardDifferenceQuotientLimit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {f : E → ℝ} (hf : Continuous f) (v : E) :
    Measurable (fun x => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit f v x) := by
  have hq : ∀ k, Measurable (fun x => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) := by
    intro k
    exact (continuous_forwardDifferenceQuotient hf v k).measurable
  have hlow : Measurable (fun x =>
      Filter.liminf (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop) :=
    Measurable.liminf hq
  have hhigh : Measurable (fun x =>
      Filter.limsup (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop) :=
    Measurable.limsup hq
  have hset : MeasurableSet {x |
      Filter.liminf (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop =
        Filter.limsup (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop} :=
    measurableSet_eq_fun hlow hhigh
  change Measurable (fun x => if
    Filter.liminf (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop =
      Filter.limsup (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop then
    Filter.limsup (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient f v k x) atTop else 0)
  exact Measurable.ite hset hhigh measurable_const

private theorem lipschitz_integral_fderiv_space {n : ℕ}
    {f : PParabolic.Space n → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (v : PParabolic.Space n) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ x, f x * fderiv ℝ φ x v ∂(volume : Measure (PParabolic.Space n))) =
      -(∫ x, fderiv ℝ f x v * φ x ∂(volume : Measure (PParabolic.Space n))) := by
  let : (volume : Measure (PParabolic.Space n)).IsAddHaarMeasure := by infer_instance
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcφ hφ (by simp)
  have hi := hf.integral_lineDeriv_mul_eq (μ := (volume : Measure (PParabolic.Space n))) hD hcφ v
  have hleft :
      (∫ x, lineDeriv ℝ f x v * φ x ∂(volume : Measure (PParabolic.Space n))) =
        ∫ x, fderiv ℝ f x v * φ x ∂(volume : Measure (PParabolic.Space n)) := by
    apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n)))] with x hx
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

/-- Separate spatial and time difference quotients of the source function
produce joint Borel representatives, every fixed spatial-slice weak identity,
and the spacetime time-derivative identity. The quotient representatives are
the pointwise limits of the source sequence `h_k = 1/(k+1)` where those limits
exist, and zero elsewhere. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.difference_quotients_borel_weak_derivatives {n : ℕ} {T Lx Lt : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hF : Continuous F)
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖)
    (htime : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t) :
    let Fbar := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
    let a := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
    let b := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
    Measurable a ∧ Measurable b ∧
    (∀ x : PParabolic.Space n, ∀ t : Icc (0 : ℝ) T, Fbar (x, (t : ℝ)) = F (x, t)) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient Fbar i k (x, t))
          atTop (𝓝 (a (x, t) i))) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i (fun x => F (x, t))
        (fun x => a (x, t) i)) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient Fbar k z)
        atTop (𝓝 (b z))) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
      (∫ z, Fbar z * fderiv ℝ φ z (0, 1)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
      -(∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ)))) := by
  let Fbar : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  have hFbar_cont : Continuous Fbar := Wiener.Resolutivity.Data.clampedExtension_continuous hT hF
  obtain ⟨C, hFbar_lip⟩ := Wiener.Resolutivity.Data.clampedExtension_lipschitz hT hLx hLt hsp htime
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hcoord_meas : ∀ i : Fin n,
      Measurable (fun z : PParabolic.Space n × ℝ =>
        PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit Fbar (PParabolic.FunctionSpaces.Internal.basisVec i, 0) z) := by
    intro i
    exact Wiener.Resolutivity.Data.measurable_forwardDifferenceQuotientLimit hFbar_cont (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have hcoords : Measurable (fun z : PParabolic.Space n × ℝ => fun i : Fin n =>
      PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit Fbar (PParabolic.FunctionSpaces.Internal.basisVec i, 0) z) := by
    exact measurable_pi_lambda _ hcoord_meas
  have hameas : Measurable a := by
    change Measurable (fun z => PParabolic.HilbertVec.ofVec (fun i =>
      PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit Fbar (PParabolic.FunctionSpaces.Internal.basisVec i, 0) z))
    exact (PParabolic.HilbertVec.ofVecL n).continuous.measurable.comp hcoords
  have hbmeas : Measurable b := by
    change Measurable (fun z => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit Fbar (0, 1) z)
    exact Wiener.Resolutivity.Data.measurable_forwardDifferenceQuotientLimit hFbar_cont (0, 1)
  have hFbar_eq_source : ∀ x : PParabolic.Space n, ∀ t : Icc (0 : ℝ) T,
      Fbar (x, (t : ℝ)) = F (x, t) := by
    intro x t
    simp [Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, max_eq_left t.2.1, min_eq_left t.2.2]
  have hae_spatial : ∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        Tendsto (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient Fbar i k (x, t))
          atTop (𝓝 (a (x, t) i)) := by
    intro t i
    let ft : PParabolic.Space n → ℝ := fun x => F (x, t)
    obtain ⟨Csp, hslice⟩ := Wiener.Resolutivity.Data.source_spatial_slice_lipschitz hLx hsp t
    filter_upwards [hslice.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n)))] with x hx
    have hlim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
      (f := ft) (x := x) (v := PParabolic.FunctionSpaces.Internal.basisVec i) hx
    have hquot : ∀ k,
        PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient Fbar i k (x, t) =
          PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient ft (PParabolic.FunctionSpaces.Internal.basisVec i) k x := by
      intro k
      simp [PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient, PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient, ft,
        Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, max_eq_left t.2.1, min_eq_left t.2.2]
    have hseqEq : (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient ft (PParabolic.FunctionSpaces.Internal.basisVec i) k x) =ᶠ[atTop]
        (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient Fbar i k (x, t)) := by
      filter_upwards with k
      exact (hquot k).symm
    have hlim' := Filter.Tendsto.congr' hseqEq hlim
    have hvalue := Wiener.Resolutivity.Data.forwardDifferenceQuotientLimit_eq_of_tendsto hlim'
    have hEq : a (x, t) i = (fderiv ℝ ft x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      simpa [a, PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit, PParabolic.HilbertVec.ofVec,
        PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient] using hvalue
    rw [hEq]
    exact hlim'
  have ha_ae_deriv : ∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      (fun x => a (x, t) i) =ᵐ[volume]
        (fun x => fderiv ℝ (fun x => F (x, t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro t i
    let ft : PParabolic.Space n → ℝ := fun x => F (x, t)
    obtain ⟨Csp, hslice⟩ := Wiener.Resolutivity.Data.source_spatial_slice_lipschitz hLx hsp t
    filter_upwards [hslice.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n)))] with x hx
    have hlim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
      (f := ft) (x := x) (v := PParabolic.FunctionSpaces.Internal.basisVec i) hx
    have hseqEq : (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient ft (PParabolic.FunctionSpaces.Internal.basisVec i) k x) =ᶠ[atTop]
        (fun k => PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient Fbar i k (x, t)) := by
      filter_upwards with k
      simp [PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient, PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient, ft,
        Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, max_eq_left t.2.1, min_eq_left t.2.2]
    have hlim' := Filter.Tendsto.congr' hseqEq hlim
    have hvalue := Wiener.Resolutivity.Data.forwardDifferenceQuotientLimit_eq_of_tendsto hlim'
    simpa [a, PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit, PParabolic.HilbertVec.ofVec,
      PParabolic.Equation.Internal.Resolutivity.Data.spatialForwardDifferenceQuotient, ft] using hvalue
  have hspatial_identity : ∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i (fun x => F (x, t))
        (fun x => a (x, t) i) := by
    intro t i φ hφ hcompact _hsub
    obtain ⟨Csp, hsliceLip⟩ := Wiener.Resolutivity.Data.source_spatial_slice_lipschitz hLx hsp t
    have hid := Wiener.Resolutivity.Data.lipschitz_integral_fderiv_space hsliceLip (PParabolic.FunctionSpaces.Internal.basisVec i) φ hφ hcompact
    simpa only [Measure.restrict_univ] using (calc
      (∫ x, F (x, t) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
        ∂(volume : Measure (PParabolic.Space n))) =
        -(∫ x, fderiv ℝ (fun x => F (x, t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x
          ∂(volume : Measure (PParabolic.Space n))) := hid
      _ = -(∫ x, a (x, t) i * φ x ∂(volume : Measure (PParabolic.Space n))) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [ha_ae_deriv t i] with x hx
        rw [hx])
  have hb_ae_deriv : b =ᵐ[volume]
      (fun z => fderiv ℝ Fbar z (0, 1)) := by
    filter_upwards [hFbar_lip.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n × ℝ)))] with z hz
    have hlim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
      (f := Fbar) (x := z) (v := (0, 1)) hz
    have hvalue := Wiener.Resolutivity.Data.forwardDifferenceQuotientLimit_eq_of_tendsto hlim
    simpa [b, PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit, PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient,
      PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient] using hvalue
  have htime_identity : ∀ (φ : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, Fbar z * fderiv ℝ φ z (0, 1)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
      -(∫ z, fderiv ℝ Fbar z (0, 1) * φ z
        ∂(volume : Measure (PParabolic.Space n × ℝ))) := by
    intro φ hφ hcompact
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_integral_fderiv
      hFbar_lip (0, 1) φ hφ hcompact
  refine ⟨hameas, hbmeas, hFbar_eq_source, hae_spatial, hspatial_identity, ?_, ?_⟩
  · filter_upwards [hFbar_lip.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n × ℝ)))] with z hz
    have hlim := Wiener.Resolutivity.Data.forwardDifferenceQuotient_tendsto_of_differentiableAt
      (f := Fbar) (x := z) (v := (0, 1)) hz
    have hEq : b z = (fderiv ℝ Fbar z) (0, 1) := by
      have hvalue := Wiener.Resolutivity.Data.forwardDifferenceQuotientLimit_eq_of_tendsto hlim
      simpa [b, PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit, PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient,
        PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient] using hvalue
    have hseqEq :
        (fun k => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient Fbar (0, 1) k z) =ᶠ[atTop]
          (fun k => PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient Fbar k z) := by
      filter_upwards with k
      rfl
    have hlim' := Filter.Tendsto.congr' hseqEq hlim
    rw [← hEq] at hlim'
    simpa [b, PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit, PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient] using hlim'
  · intro φ hφ hcompact hsupport
    calc
      (∫ z, Fbar z * fderiv ℝ φ z (0, 1)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
        -(∫ z, fderiv ℝ Fbar z (0, 1) * φ z
          ∂(volume : Measure (PParabolic.Space n × ℝ))) := htime_identity φ hφ hcompact
      _ = -(∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ))) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hb_ae_deriv] with z hz
        rw [hz]

end Wiener.Resolutivity.Data
