/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Resolutivity.Data.DifferenceQuotients
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Graphs
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Data

private theorem spatialSliceClosedEmbedding {n : ℕ} (t : ℝ) :
    Topology.IsClosedEmbedding (fun x : PParabolic.Space n => (x, t)) := by
  let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun x => (x, t)
  have hrange : Set.range f = {z | z.2 = t} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hz
      change z.2 = t at hz
      exact ⟨z.1, Prod.ext rfl hz.symm⟩
  have hclosed : IsClosed (Set.range f) := by
    rw [hrange]
    exact isClosed_singleton.preimage continuous_snd
  let e : PParabolic.Space n ≃ₜ Set.range f :=
    Homeomorph.mk
      { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
        invFun := fun z => z.1.1
        left_inv := by intro x; rfl
        right_inv := by
          intro z
          apply Subtype.ext
          rcases z.2 with ⟨x, hx⟩
          change f z.1.1 = z.1
          have hfirst : z.1.1 = x := by
            have h := congrArg Prod.fst hx
            simpa [f] using h.symm
          rw [hfirst]
          exact hx }
      (by fun_prop)
      (by exact continuous_fst.comp continuous_subtype_val)
  have hrangeVal : Set.range (fun z : Set.range f =>
      (z : PParabolic.Space n × ℝ)) = Set.range f := by
    ext z
    simp
  have hsub : Topology.IsClosedEmbedding
      (fun z : Set.range f => (z : PParabolic.Space n × ℝ)) := by
    refine ⟨⟨⟨rfl⟩, ?_⟩, ?_⟩
    · intro z w h
      exact Subtype.ext h
    · rw [hrangeVal]
      exact hclosed
  have he : Topology.IsClosedEmbedding (fun x : PParabolic.Space n =>
      (e x : PParabolic.Space n × ℝ) : PParabolic.Space n → PParabolic.Space n × ℝ) :=
    hsub.comp e.isClosedEmbedding
  change Topology.IsClosedEmbedding (fun x => (e x : PParabolic.Space n × ℝ))
  exact he

theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.slice_contDiff_compact {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => φ (x, t)) ∧
    HasCompactSupport (fun x => φ (x, t)) := by
  constructor
  · exact hφ.comp (by fun_prop)
  · change HasCompactSupport (φ ∘ fun x : PParabolic.Space n => (x, t))
    exact hc.comp_isClosedEmbedding (Wiener.Resolutivity.Data.spatialSliceClosedEmbedding t)


theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.fderiv_slice_apply {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) (x : PParabolic.Space n)
    (i : Fin n) :
    (fderiv ℝ (fun y : PParabolic.Space n => φ (y, t)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
      (fderiv ℝ φ (x, t)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
  let g : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have hg : HasFDerivAt g
      (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (PParabolic.Space n)) 0) x := by
    have hid : HasFDerivAt (fun y : PParabolic.Space n => y)
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := hasFDerivAt_id x
    have hc : HasFDerivAt (fun _ : PParabolic.Space n => t)
        (0 : PParabolic.Space n →L[ℝ] ℝ) x := hasFDerivAt_const t x
    simpa [g] using hid.prodMk hc
  have houter : HasFDerivAt φ (fderiv ℝ φ (x, t)) (x, t) :=
    (hφ.differentiable (by simp) (x, t)).hasFDerivAt
  have hcomp := houter.comp x hg
  change HasFDerivAt (fun y : PParabolic.Space n => φ (y, t))
    ((fderiv ℝ φ (x, t)).comp (ContinuousLinearMap.prod
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)) 0)) x at hcomp
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]


def _root_.PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec fun i =>
    (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)

private theorem sourceSpatialGradient_continuous_compact {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Continuous (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ) ∧ HasCompactSupport (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ) := by
  constructor
  · change Continuous (fun z => PParabolic.HilbertVec.ofVec (fun i =>
      (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
    exact (PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi fun i =>
        ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  · refine HasCompactSupport.intro hc.isCompact ?_
    intro z hz
    have hz' : z ∉ tsupport φ := hz
    apply PiLp.ext
    intro i
    simp [PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient, fderiv_of_notMem_tsupport ℝ hz']

private theorem fderiv_slice_eq_spatialGradient {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (t : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y, t)) x =
      PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t) := by
  apply PiLp.ext
  intro i
  simp [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient,
    PParabolic.Equation.Internal.Resolutivity.Data.fderiv_slice_apply hφ t x i]

private theorem integrable_of_ae_bound_hasCompactSupport
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {f : X → ℝ} (C : ℝ)
    (hf : AEStronglyMeasurable f μ) (hc : HasCompactSupport f)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : Integrable f μ := by
  let K := tsupport f
  have hKcompact : IsCompact K := hc.isCompact
  have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
  have hKfinite : μ K < (⊤ : ℝ≥0∞) := hKcompact.measure_lt_top
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hKfinite⟩
  have hboundK : ∀ᵐ x ∂μ.restrict K, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [hbound] with x hx hxK
    exact hx
  have hKInt : Integrable f (μ.restrict K) :=
    @Integrable.of_bound X ℝ _ _ (μ.restrict K) hKfin f hf.restrict C hboundK
  have hInd : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hKmeas).2 hKInt
  have hEq : f =ᵐ[μ] K.indicator f := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hzero : f x = 0 := by
        exact image_eq_zero_of_notMem_tsupport hx
      simp [hx, hzero]
  exact hInd.congr hEq.symm

private noncomputable def smoothGraphTest {n : ℕ} (p : PParabolic.Exponent)
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p := by
  let hm : MemLp φ 2 (volume : Measure (PParabolic.Space n)) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have hg : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q
      (volume : Measure (PParabolic.Space n)) := by
    simpa only [Measure.restrict_univ] using
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := Set.univ) hφ hc)
  let vf : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := hm.toLp φ
  let gf : Lp (PParabolic.HilbertVec n) p.q
      (volume : Measure (PParabolic.Space n)) := hg.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)
  refine ⟨WithLp.toLp 1 (vf, gf), ?_⟩
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ φ
      (fun x i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth hφ
  have hv : (fun x : PParabolic.Space n => (vf : PParabolic.Space n → ℝ) x) =ᵐ[volume] φ :=
    hm.coeFn_toLp
  have hgrad : ∀ i : Fin n,
      (fun x : PParabolic.Space n => (gf x) i) =ᵐ[volume]
        fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    intro i
    filter_upwards [hg.coeFn_toLp] with x hx
    exact congrArg (fun y : PParabolic.HilbertVec n => y i) hx
  have hv' : (fun x : PParabolic.Space n => (vf : PParabolic.Space n → ℝ) x) =ᵐ[volume.restrict Set.univ] φ := by
    simpa only [Measure.restrict_univ] using hv
  have hgrad' : ∀ i : Fin n,
      (fun x : PParabolic.Space n => (gf x) i) =ᵐ[volume.restrict Set.univ]
        fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    intro i
    simpa only [Measure.restrict_univ] using hgrad i
  have hgraph := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hv'.symm (fun i => (hgrad' i).symm))
  change PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
    (fun x : PParabolic.Space n => (vf : PParabolic.Space n → ℝ) x)
    (fun x i => (gf x) i)
  exact hgraph



private theorem smoothGraphTest_value_ae {n : ℕ} (p : PParabolic.Exponent)
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (((smoothGraphTest p hφ hc).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] φ) := by
  let hm : MemLp φ 2 (volume : Measure (PParabolic.Space n)) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  change (hm.toLp φ : PParabolic.Space n → ℝ) =ᵐ[volume] φ
  exact hm.coeFn_toLp

private theorem smoothGraphTest_gradient_ae {n : ℕ} (p : PParabolic.Exponent)
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (fun x : PParabolic.Space n => (smoothGraphTest p hφ hc).val.snd x) =ᵐ[volume]
      PParabolic.FunctionSpaces.smoothSpatialGradient φ := by
  have hg : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q
      (volume : Measure (PParabolic.Space n)) := by
    simpa only [Measure.restrict_univ] using
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := Set.univ) hφ hc)
  change (hg.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) :
    PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume] PParabolic.FunctionSpaces.smoothSpatialGradient φ
  exact hg.coeFn_toLp


namespace InternalDirectional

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

/-- Directional difference quotients recover the Euclidean pairing with the
source coordinate representative, and that representative has the sharp
spatial Lipschitz bound on every time slice. -/
private theorem directional_difference_quotients_and_sharp_bound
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
    (∀ t : Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        ‖PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
          (x, t)‖ ≤ Lx) ∧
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
    sourceSpatialSliceLipschitz hLx hsp t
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
      have hsliceLim := forwardDifferenceQuotient_tendsto_of_differentiableAt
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
      forwardDifferenceQuotient_tendsto_of_differentiableAt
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
    have hlim := forwardDifferenceQuotient_tendsto_of_differentiableAt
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
      have hsliceLim := forwardDifferenceQuotient_tendsto_of_differentiableAt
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
    have hdir := fderiv_direction_bound (v := v)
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
  refine ⟨hdirectional, ⟨?_, ⟨hsharp, ?_⟩⟩⟩
  · intro t e φ hφ hfc
    obtain ⟨C, hLip⟩ := hslice t
    have hparts := lipschitz_integral_fderiv_space hLip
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

end InternalDirectional

private theorem locallyIntegrableOn_univ_of_measurable_ae_bound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [BorelSpace X] [LocallyCompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    LocallyIntegrableOn f Set.univ μ := by
  rw [MeasureTheory.locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hK hKcompact
  have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
  have hKfinite : μ K < (⊤ : ℝ≥0∞) := hKcompact.measure_lt_top
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hKfinite⟩
  have hboundK : ∀ᵐ x ∂μ.restrict K, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [hbound] with x hx hxK
    exact hx
  have hmeasK : AEStronglyMeasurable f (μ.restrict K) :=
    hf.aestronglyMeasurable.restrict
  exact @Integrable.of_bound X ℝ _ _ (μ.restrict K) hKfin f hmeasK C hboundK

private theorem exists_norm_bound_on_compact
    {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ}
    (hf : Continuous f) : ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image ((continuous_norm.comp hf).continuousOn)
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩


private theorem resolvent_slice_gradient_eq
    {n : ℕ} {T Lx : ℝ} (p : PParabolic.Exponent)
    {F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ}
    {a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {u : Icc (0 : ℝ) T → PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p}
    (hRep : ∀ t : Icc (0 : ℝ) T,
      (fun x : PParabolic.Space n => F (x, t)) =ᵐ[volume]
        ((u t).val.fst : PParabolic.Space n → ℝ))
    (hWeak : ∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i (fun x => F (x, t))
        (fun x => a (x, t) i))
    (hAmeas : Measurable a)
    (hSharp : ∀ t : Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ‖a (x, t)‖ ≤ Lx) :
    ∀ t : Icc (0 : ℝ) T,
      (fun x : PParabolic.Space n => a (x, t)) =ᵐ[volume]
        fun x => (u t).val.snd x := by
  intro t
  let f : PParabolic.Space n → ℝ := fun x => F (x, t)
  let G : PParabolic.Space n → PParabolic.Space n := fun x => PParabolic.HilbertVec.toVec ((u t).val.snd x)
  have hUweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ f G := by
    have hval : ((u t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict Set.univ] f := by
      simpa only [Measure.restrict_univ] using (hRep t).symm
    have h := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (u t).property) hval (fun _ => Filter.EventuallyEq.rfl))
    simpa [f, G] using h
  have hAweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ f
      (fun x i => a (x, t) i) := by
    intro i
    simpa [f] using hWeak t i
  have hCoord : ∀ i : Fin n,
      (fun x : PParabolic.Space n => a (x, t) i) =ᵐ[volume.restrict Set.univ]
        fun x => G x i := by
    intro i
    have hsectionMeas : Measurable (fun x : PParabolic.Space n => a (x, t)) := by
      exact hAmeas.comp (measurable_id.prodMk measurable_const)
    have hcoordMeas : Measurable (fun x : PParabolic.Space n => a (x, t) i) := by
      have heval : Continuous (fun v : PParabolic.HilbertVec n => v.ofLp i) :=
        PiLp.continuous_apply 2 _ i
      exact heval.measurable.comp hsectionMeas
    have hcoordBound : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        ‖a (x, t) i‖ ≤ Lx := by
      filter_upwards [hSharp t] with x hx
      exact (le_trans (PiLp.norm_apply_le (a (x, t)) i) hx)
    have hAloc : LocallyIntegrableOn (fun x => a (x, t) i)
        Set.univ (volume : Measure (PParabolic.Space n)) :=
      locallyIntegrableOn_univ_of_measurable_ae_bound hcoordMeas Lx hcoordBound
    have hGradLp : MemLp (fun x : PParabolic.Space n => G x i) p.q
        (volume : Measure (PParabolic.Space n)) := by
      have hGmem : MemLp (fun x : PParabolic.Space n => (u t).val.snd x)
          p.q (volume : Measure (PParabolic.Space n)) := Lp.memLp (u t).val.snd
      simpa only [G, PParabolic.HilbertVec.toVec] using hGmem.eval_piLp i
    have hGloc : LocallyIntegrableOn (fun x => G x i)
        Set.univ (volume : Measure (PParabolic.Space n)) := by
      apply PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn isOpen_univ p
      simpa only [Measure.restrict_univ] using hGradLp
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.ae_eq isOpen_univ hAloc hGloc
      (hAweak i) (hUweak i)
  have hVec : (fun x : PParabolic.Space n => a (x, t)) =ᵐ[volume.restrict Set.univ]
      fun x => (u t).val.snd x := by
    filter_upwards [Filter.eventually_all.mpr hCoord] with x hx
    apply PiLp.ext
    intro i
    simpa [G, PParabolic.HilbertVec.toVec] using hx i
  simpa only [Measure.restrict_univ] using hVec

private theorem clampedTimeLipschitz {T : ℝ} (hT : 0 < T) :
    LipschitzWith 1 (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (min (max s 0) T) (min (max t 0) T) ≤
    (1 : NNReal) * dist s t
  have h := (LipschitzWith.id.max_const (0 : ℝ)).const_min T
  simpa [min_comm] using h.dist_le_mul s t

private theorem integrable_of_ae_bound_zero_outside_compact
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [BorelSpace X] [LocallyCompactSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {f : X → ℝ} {K : Set X}
    (hK : IsCompact K) (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (hzero : ∀ x, x ∉ K → f x = 0) : Integrable f μ := by
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKfinite : μ K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hKfinite⟩
  have hboundK : ∀ᵐ x ∂μ.restrict K, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [hbound] with x hx hxK
    exact hx
  have hKInt : Integrable f (μ.restrict K) :=
    @Integrable.of_bound X ℝ _ _ (μ.restrict K) hKfin f hf.restrict C hboundK
  have hInd : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hKmeas).2 hKInt
  have hEq : f =ᵐ[μ] K.indicator f := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hzero x hx]
  exact hInd.congr hEq.symm

/-- The space-time Fubini step for a resolvent. It identifies every spatial
slice gradient with the coordinate difference representative, records the
joint measurable bounded flux, and gives the integrable products and both
space-time identities on the original source data. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.resolvent_slice_fubini
    {n : ℕ} (p : PParabolic.Exponent) {T Lx Lt lam : ℝ}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt) (hlam : 0 < lam)
    (F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hF : Continuous F)
    (hsp : ∀ t x y, dist (F (x, t)) (F (y, t)) ≤
      Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖)
    (hLipT : ∀ x s t, dist (F (x, s)) (F (x, t)) ≤ Lt * dist s t)
    (g : PParabolic.Space n × Icc (0 : ℝ) T → ℝ)
    (hG : Measurable g)
    (hGlocal : ∀ K : Set (PParabolic.Space n × Icc (0 : ℝ) T), IsCompact K →
      ∃ C : ℝ, ∀ z ∈ K, ‖g z‖ ≤ C)
    (_hGtwo : ∀ t : Icc (0 : ℝ) T,
      MemLp (fun x : PParabolic.Space n => g (x, t)) (2 : ℝ≥0∞))
    (u : Icc (0 : ℝ) T → PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (hRep : ∀ t : Icc (0 : ℝ) T,
      (fun x : PParabolic.Space n => F (x, t)) =ᵐ[volume]
        ((u t).val.fst : PParabolic.Space n → ℝ))
    (hEuler : ∀ (t : Icc (0 : ℝ) T)
      (v : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p),
      (∫ x : PParabolic.Space n,
        (((u t).val.fst : PParabolic.Space n → ℝ) x - g (x, t)) *
          ((v.val.fst : PParabolic.Space n → ℝ) x) ∂volume) +
        lam * (∫ x : PParabolic.Space n,
          inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (v.val.snd x) ∂volume) = 0) :
    let Fbar := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
    let gbar : PParabolic.Space n × ℝ → ℝ := fun z =>
      g (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
    let a := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
    let b := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
    (∀ t : Icc (0 : ℝ) T,
      (fun x : PParabolic.Space n => a (x, (t : ℝ))) =ᵐ[volume]
        (u t).val.snd) ∧
    Measurable (fun z => PParabolic.Equation.pFlux p (a z)) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ‖PParabolic.Equation.pFlux p (a z)‖ ≤ Lx ^ (p.val - 1)) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
      Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) volume ∧
      Integrable (fun z => ((gbar z - Fbar z) / lam) * φ z) volume ∧
      Integrable (fun z => Fbar z * (fderiv ℝ φ z (0, 1))) volume ∧
      Integrable (fun z => b z * φ z) volume ∧
      (∫ z, inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
      ∫ z, ((gbar z - Fbar z) / lam) * φ z
        ∂(volume : Measure (PParabolic.Space n × ℝ)) ∧
      -(∫ z, Fbar z * (fderiv ℝ φ z (0, 1))
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
      ∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ))) := by
  let Fbar : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let gbar : PParabolic.Space n × ℝ → ℝ := fun z =>
    g (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  have hDQ := PParabolic.Equation.Internal.Resolutivity.Data.difference_quotients_borel_weak_derivatives
    hT hLx hLt F hF hsp hLipT
  rcases hDQ with ⟨haMeas, hbMeas, _hsource, _hcoord, hWeak, htimeDQ, htimeId⟩
  have hDirectional := Wiener.Resolutivity.Data.InternalDirectional.directional_difference_quotients_and_sharp_bound
    hT hLx hLt F hF hsp hLipT
  rcases hDirectional with ⟨_hdirectional, _hdistribution, hSharp, _hunit⟩
  have hGrad := Wiener.Resolutivity.Data.resolvent_slice_gradient_eq p hRep hWeak haMeas hSharp
  have hFbar : Continuous Fbar := by
    apply hF.comp
    exact Continuous.prodMk continuous_fst
      ((Wiener.Resolutivity.Data.clampedTimeLipschitz hT).continuous.comp continuous_snd)
  have hClamp : Continuous (fun z : PParabolic.Space n × ℝ =>
      (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) := by
    exact Continuous.prodMk continuous_fst
      ((Wiener.Resolutivity.Data.clampedTimeLipschitz hT).continuous.comp continuous_snd)
  have hgbar : Measurable gbar := hG.comp hClamp.measurable
  have hfluxMeas : Measurable (fun z => PParabolic.Equation.pFlux p (a z)) :=
    (PParabolic.Equation.Internal.continuous_pFlux p).measurable.comp haMeas
  have hspatialBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ‖a z‖ ≤ Lx := by
    have hset : MeasurableSet {z : PParabolic.Space n × ℝ | ‖a z‖ ≤ Lx} :=
      measurableSet_le (haMeas.norm) measurable_const
    have hsection (t : ℝ) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        ‖a (x, t)‖ ≤ Lx := by
      let tc := PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t
      have h := hSharp tc
      have htc : PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT (tc : ℝ) = tc := by
        apply Subtype.ext
        change min (max (tc : ℝ) 0) T = (tc : ℝ)
        rw [max_eq_left tc.property.1, min_eq_left tc.property.2]
      have hEq : ∀ x : PParabolic.Space n, a (x, t) = a (x, (tc : ℝ)) := by
        intro x
        change PParabolic.HilbertVec.ofVec (fun i =>
          PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) (x, t)) =
          PParabolic.HilbertVec.ofVec (fun i =>
          PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit
            (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
              (PParabolic.FunctionSpaces.Internal.basisVec i, 0) (x, (tc : ℝ)))
        apply congrArg PParabolic.HilbertVec.ofVec
        funext i
        unfold PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotientLimit
        have hq :
            (fun k : ℕ => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
              (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
              (PParabolic.FunctionSpaces.Internal.basisVec i, 0) k (x, t)) =
            (fun k : ℕ => PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
              (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F)
              (PParabolic.FunctionSpaces.Internal.basisVec i, 0) k (x, (tc : ℝ))) := by
          funext k
          simp [PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient,
            PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, tc, htc, Prod.smul_def]
        rw [hq]
      filter_upwards [h] with x hx
      rw [hEq x]
      exact hx
    have hsections : ∀ᵐ t ∂(volume : Measure ℝ),
        ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ‖a (x, t)‖ ≤ Lx :=
      Filter.Eventually.of_forall hsection
    have hprod := (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsections)
    simpa only [Measure.volume_eq_prod] using hprod
  have hfluxBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ‖PParabolic.Equation.pFlux p (a z)‖ ≤ Lx ^ (p.val - 1) := by
    filter_upwards [hspatialBound] with z hz
    calc
      ‖PParabolic.Equation.pFlux p (a z)‖ = ‖a z‖ ^ (p.val - 1) := by rw [PParabolic.Equation.Internal.norm_pFlux]
      _ ≤ Lx ^ (p.val - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) hz (sub_pos.mpr p.one_lt).le
  have htimeLip : ∀ (x : PParabolic.Space n) (s t : ℝ),
      dist (Fbar (x, s)) (Fbar (x, t)) ≤ Lt * dist s t := by
    intro x s t
    have hc := (Wiener.Resolutivity.Data.clampedTimeLipschitz hT).dist_le_mul s t
    have hcd : dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT s)
        (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t) ≤ dist s t := by
      simpa only [one_mul, NNReal.coe_one] using hc
    calc
      _ = dist (F (x, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT s))
          (F (x, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t)) := rfl
      _ ≤ Lt * dist (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT s)
          (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t) :=
            hLipT x (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT s)
              (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t)
      _ ≤ Lt * dist s t := mul_le_mul_of_nonneg_left hcd hLt
  have hbBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ‖b z‖ ≤ Lt := by
    have hquot (z : PParabolic.Space n × ℝ) (k : ℕ) :
        ‖PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient Fbar k z‖ ≤ Lt := by
      let δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hdist := htimeLip z.1 z.2 (z.2 + δ)
      have hdist' : dist (Fbar (z.1, z.2 + δ)) (Fbar (z.1, z.2)) ≤ Lt * δ := by
        calc
          _ = dist (Fbar (z.1, z.2)) (Fbar (z.1, z.2 + δ)) := dist_comm _ _
          _ ≤ Lt * dist z.2 (z.2 + δ) := hdist
          _ = Lt * δ := by simp [dist_eq_norm, abs_of_pos hδ]
      have hnum : |Fbar (z.1, z.2 + δ) - Fbar (z.1, z.2)| ≤ Lt * δ := by
        simpa only [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hdist'
      have hquotEq :
          PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient Fbar k z =
            (Fbar (z.1, z.2 + δ) - Fbar (z.1, z.2)) / δ := by
        have hstep : z + δ • ((0 : PParabolic.Space n), (1 : ℝ)) =
            (z.1, z.2 + δ) := by
          ext <;> simp [δ]
        unfold PParabolic.Equation.Internal.Resolutivity.Data.temporalForwardDifferenceQuotient
          PParabolic.Equation.Internal.Resolutivity.Data.forwardDifferenceQuotient
        rw [hstep]
      rw [hquotEq, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
      exact (div_le_iff₀ hδ).2 (by nlinarith)
    filter_upwards [htimeDQ] with z hz
    have hlim := hz.norm
    exact le_of_tendsto hlim (Filter.Eventually.of_forall (hquot z))
  have hFbarMeas : Measurable Fbar := hFbar.measurable
  have htestResults : ∀ (φ : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo (0 : ℝ) T →
      Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) volume ∧
      Integrable (fun z => ((gbar z - Fbar z) / lam) * φ z) volume ∧
      Integrable (fun z => Fbar z * (fderiv ℝ φ z (0, 1))) volume ∧
      Integrable (fun z => b z * φ z) volume ∧
      (∫ z, inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
      ∫ z, ((gbar z - Fbar z) / lam) * φ z
        ∂(volume : Measure (PParabolic.Space n × ℝ)) ∧
      -(∫ z, Fbar z * (fderiv ℝ φ z (0, 1))
        ∂(volume : Measure (PParabolic.Space n × ℝ))) =
      ∫ z, b z * φ z ∂(volume : Measure (PParabolic.Space n × ℝ)) := by
    intro φ hφ hcφ hsupp
    let K : Set (PParabolic.Space n × ℝ) := tsupport φ
    have hK : IsCompact K := hcφ.isCompact
    have hφcont : Continuous φ := hφ.continuous
    have hgradCont : Continuous (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ) :=
      (Wiener.Resolutivity.Data.sourceSpatialGradient_continuous_compact hφ hcφ).1
    let dφ : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ φ z (0, 1)
    have hdφcont : Continuous dφ := by
      exact ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    obtain ⟨CgRaw, hCgRaw⟩ := hGlocal
      ((fun z : PParabolic.Space n × ℝ =>
        (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)) '' K)
      (hK.image hClamp)
    obtain ⟨CFraw, hCFraw⟩ := Wiener.Resolutivity.Data.exists_norm_bound_on_compact hK hFbar
    obtain ⟨Cφraw, hCφraw⟩ := Wiener.Resolutivity.Data.exists_norm_bound_on_compact hK hφcont
    obtain ⟨Cdφraw, hCdφraw⟩ := Wiener.Resolutivity.Data.exists_norm_bound_on_compact hK hdφcont
    obtain ⟨CgradRaw, hCgradRaw⟩ := Wiener.Resolutivity.Data.exists_norm_bound_on_compact hK
      (continuous_norm.comp hgradCont)
    let Cg : ℝ := |CgRaw| + 1
    let CF : ℝ := |CFraw| + 1
    let Cφ : ℝ := |Cφraw| + 1
    let Cdφ : ℝ := |Cdφraw| + 1
    let Cgrad : ℝ := |CgradRaw| + 1
    have hCgpos : 0 ≤ Cg := by dsimp [Cg]; positivity
    have hCFpos : 0 ≤ CF := by dsimp [CF]; positivity
    have hCφpos : 0 ≤ Cφ := by dsimp [Cφ]; positivity
    have hCdφpos : 0 ≤ Cdφ := by dsimp [Cdφ]; positivity
    have hCgradpos : 0 ≤ Cgrad := by dsimp [Cgrad]; positivity
    have hgboundK : ∀ z ∈ K, ‖gbar z‖ ≤ Cg := by
      intro z hz
      have h := hCgRaw (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT z.2)
        ⟨z, hz, rfl⟩
      dsimp [gbar, Cg] at h ⊢
      calc
        _ ≤ CgRaw := h
        _ ≤ |CgRaw| + 1 := by linarith [le_abs_self CgRaw]
    have hFboundK : ∀ z ∈ K, ‖Fbar z‖ ≤ CF := by
      intro z hz
      dsimp [CF]
      calc
        _ ≤ CFraw := hCFraw z hz
        _ ≤ |CFraw| + 1 := by linarith [le_abs_self CFraw]
    have hφboundK : ∀ z ∈ K, ‖φ z‖ ≤ Cφ := by
      intro z hz
      dsimp [Cφ]
      calc
        _ ≤ Cφraw := hCφraw z hz
        _ ≤ |Cφraw| + 1 := by linarith [le_abs_self Cφraw]
    have hdφboundK : ∀ z ∈ K, ‖dφ z‖ ≤ Cdφ := by
      intro z hz
      dsimp [dφ, Cdφ]
      calc
        _ ≤ Cdφraw := hCdφraw z hz
        _ ≤ |Cdφraw| + 1 := by linarith [le_abs_self Cdφraw]
    have hgradboundK : ∀ z ∈ K, ‖PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z‖ ≤ Cgrad := by
      intro z hz
      dsimp [Cgrad]
      calc
        _ ≤ CgradRaw := by simpa using hCgradRaw z hz
        _ ≤ |CgradRaw| + 1 := by linarith [le_abs_self CgradRaw]
    have hfluxProductMeas : AEStronglyMeasurable
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
        (volume : Measure (PParabolic.Space n × ℝ)) := by
      exact hfluxMeas.aestronglyMeasurable.inner hgradCont.aestronglyMeasurable
    have hfluxProductZero : ∀ z, z ∉ K →
        inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z) = 0 := by
      intro z hz
      have hzero : PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z = 0 := by
        apply PiLp.ext
        intro i
        simp [PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient, fderiv_of_notMem_tsupport ℝ hz]
      simp [hzero]
    have hfluxProductBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)‖ ≤
          (Lx ^ (p.val - 1)) * Cgrad := by
      filter_upwards [hfluxBound] with z hz
      by_cases hzK : z ∈ K
      · calc
          _ ≤ ‖PParabolic.Equation.pFlux p (a z)‖ * ‖PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z‖ := norm_inner_le_norm _ _
          _ ≤ (Lx ^ (p.val - 1)) * Cgrad :=
            mul_le_mul hz (hgradboundK z hzK) (norm_nonneg _) (by positivity)
      · rw [hfluxProductZero z hzK]
        simpa [norm_zero] using
          (mul_nonneg (Real.rpow_nonneg hLx (p.val - 1)) hCgradpos)
    have hfluxInt := Wiener.Resolutivity.Data.integrable_of_ae_bound_zero_outside_compact hK
      hfluxProductMeas ((Lx ^ (p.val - 1)) * Cgrad) hfluxProductBound hfluxProductZero
    have hsource : ∀ z, z ∉ K → ((gbar z - Fbar z) / lam) * φ z = 0 := by
      intro z hz
      have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hφzero]
    have hsourceBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖((gbar z - Fbar z) / lam) * φ z‖ ≤ ((Cg + CF) / lam) * Cφ := by
      filter_upwards [] with z
      by_cases hz : z ∈ K
      · rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hlam]
        calc
          _ ≤ ((‖gbar z‖ + ‖Fbar z‖) / lam) * ‖φ z‖ := by
            have hnorm : |gbar z - Fbar z| ≤ ‖gbar z‖ + ‖Fbar z‖ := by
              simpa only [Real.norm_eq_abs] using norm_sub_le (gbar z) (Fbar z)
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hnorm (le_of_lt hlam))
              (norm_nonneg _)
          _ ≤ ((Cg + CF) / lam) * Cφ := by
            exact mul_le_mul
              (div_le_div_of_nonneg_right
                (add_le_add (hgboundK z hz) (hFboundK z hz)) (le_of_lt hlam))
              (hφboundK z hz) (norm_nonneg _) (by positivity)
      · rw [hsource z hz]
        simpa using
          (mul_nonneg (div_nonneg (add_nonneg hCgpos hCFpos) (le_of_lt hlam)) hCφpos)
    have hsourceMeas : AEStronglyMeasurable
        (fun z => ((gbar z - Fbar z) / lam) * φ z)
        (volume : Measure (PParabolic.Space n × ℝ)) := by
      exact (((hgbar.sub hFbarMeas).div_const lam).mul hφcont.measurable).aestronglyMeasurable
    have hsourceInt := Wiener.Resolutivity.Data.integrable_of_ae_bound_zero_outside_compact hK
      hsourceMeas (((Cg + CF) / lam) * Cφ) hsourceBound hsource
    have htimeProduct : ∀ z, z ∉ K → Fbar z * dφ z = 0 := by
      intro z hz
      have hderiv : fderiv ℝ φ z (0, 1) = 0 := by
        exact congrArg (fun L : PParabolic.Space n × ℝ →L[ℝ] ℝ => L (0, 1))
          (fderiv_of_notMem_tsupport ℝ hz)
      simp [dφ, hderiv]
    have htimeProductBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖Fbar z * dφ z‖ ≤ CF * Cdφ := by
      filter_upwards [] with z
      by_cases hz : z ∈ K
      · rw [norm_mul]
        exact mul_le_mul (hFboundK z hz) (hdφboundK z hz)
          (norm_nonneg _) hCFpos
      · rw [htimeProduct z hz]
        simpa [norm_zero] using (mul_nonneg hCFpos hCdφpos)
    have htimeProductMeas : AEStronglyMeasurable
        (fun z => Fbar z * dφ z) (volume : Measure (PParabolic.Space n × ℝ)) := by
      exact hFbarMeas.aestronglyMeasurable.mul hdφcont.measurable.aestronglyMeasurable
    have htimeProductInt := Wiener.Resolutivity.Data.integrable_of_ae_bound_zero_outside_compact hK
      htimeProductMeas (CF * Cdφ) htimeProductBound htimeProduct
    have hbProduct : ∀ z, z ∉ K → b z * φ z = 0 := by
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    have hbProductBound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        ‖b z * φ z‖ ≤ Lt * Cφ := by
      filter_upwards [hbBound] with z hz
      by_cases hzK : z ∈ K
      · rw [norm_mul]
        exact mul_le_mul hz (hφboundK z hzK) (norm_nonneg _) hLt
      · rw [hbProduct z hzK]
        simpa [norm_zero] using (mul_nonneg hLt hCφpos)
    have hbProductMeas : AEStronglyMeasurable
        (fun z => b z * φ z) (volume : Measure (PParabolic.Space n × ℝ)) := by
      exact hbMeas.aestronglyMeasurable.mul hφcont.measurable.aestronglyMeasurable
    have hbProductInt := Wiener.Resolutivity.Data.integrable_of_ae_bound_zero_outside_compact hK
      hbProductMeas (Lt * Cφ) hbProductBound hbProduct
    have hslice : ∀ t : ℝ,
        (∫ x : PParabolic.Space n,
          inner ℝ (PParabolic.Equation.pFlux p (a (x, t))) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) ∂volume) =
        ∫ x : PParabolic.Space n, ((gbar (x, t) - Fbar (x, t)) / lam) * φ (x, t) ∂volume := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) T
      · let ts : Icc (0 : ℝ) T := ⟨t, ht⟩
        have hsliceφ := PParabolic.Equation.Internal.Resolutivity.Data.slice_contDiff_compact hφ hcφ t
        let ψ : PParabolic.Space n → ℝ := fun x => φ (x, t)
        let v := Wiener.Resolutivity.Data.smoothGraphTest p hsliceφ.1 hsliceφ.2
        have hEuler' := hEuler ts v
        have hval := Wiener.Resolutivity.Data.smoothGraphTest_value_ae p hsliceφ.1 hsliceφ.2
        have hgradTest := Wiener.Resolutivity.Data.smoothGraphTest_gradient_ae p hsliceφ.1 hsliceφ.2
        have hgradU := hGrad ts
        have hsourceEuler :
            (∫ x : PParabolic.Space n, (F (x, ts) - g (x, ts)) * ψ x ∂volume) +
              lam * (∫ x : PParabolic.Space n,
                inner ℝ (PParabolic.Equation.pFlux p (a (x, t)))
                  (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) ∂volume) = 0 := by
          have hvalEq :
              (fun x : PParabolic.Space n =>
                (((u ts).val.fst : PParabolic.Space n → ℝ) x - g (x, ts)) *
                  ((v.val.fst : PParabolic.Space n → ℝ) x)) =ᵐ[volume]
              fun x => (F (x, ts) - g (x, ts)) * ψ x := by
            filter_upwards [hRep ts, hval] with x hu hv
            rw [← hu, hv]
          have hgradEq :
              (fun x : PParabolic.Space n =>
                inner ℝ (PParabolic.Equation.pFlux p ((u ts).val.snd x)) (v.val.snd x)) =ᵐ[volume]
              fun x => inner ℝ (PParabolic.Equation.pFlux p (a (x, t)))
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) := by
            filter_upwards [hgradU, hgradTest] with x hu hv
            rw [← hu, hv, Wiener.Resolutivity.Data.fderiv_slice_eq_spatialGradient hφ t x]
          have hvalInt := integral_congr_ae hvalEq
          have hgradInt := integral_congr_ae hgradEq
          rw [hvalInt, hgradInt] at hEuler'
          exact hEuler'
        have hsrcReplace : ∀ x : PParabolic.Space n,
            F (x, ts) = Fbar (x, t) ∧ g (x, ts) = gbar (x, t) := by
          intro x
          have hclamp : PParabolic.Equation.Internal.Resolutivity.Data.clampedTime hT t = ts := by
            apply Subtype.ext
            change min (max t 0) T = t
            rw [max_eq_left ht.1, min_eq_left ht.2]
          simp [Fbar, gbar, ts, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, hclamp]
        have hsourceIntEq :
            (∫ x : PParabolic.Space n, (F (x, ts) - g (x, ts)) * ψ x ∂volume) =
              ∫ x : PParabolic.Space n, (Fbar (x, t) - gbar (x, t)) * φ (x, t) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          rcases hsrcReplace x with ⟨hFreplace, hGreplace⟩
          simp [ψ, hFreplace, hGreplace]
        have hEuler'' := hsourceEuler
        rw [hsourceIntEq] at hEuler''
        have hscaled :
            (∫ x : PParabolic.Space n,
              inner ℝ (PParabolic.Equation.pFlux p (a (x, t)))
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) ∂volume) =
              ∫ x : PParabolic.Space n,
                ((gbar (x, t) - Fbar (x, t)) / lam) * φ (x, t) ∂volume := by
          have hswap :
              (∫ x : PParabolic.Space n, (Fbar (x, t) - gbar (x, t)) * φ (x, t) ∂volume) =
                - (∫ x : PParabolic.Space n,
                  (gbar (x, t) - Fbar (x, t)) * φ (x, t) ∂volume) := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards with x
            ring
          have hconst :
              (∫ x : PParabolic.Space n,
                ((gbar (x, t) - Fbar (x, t)) / lam) * φ (x, t) ∂volume) =
                (1 / lam) * (∫ x : PParabolic.Space n,
                  (gbar (x, t) - Fbar (x, t)) * φ (x, t) ∂volume) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with x
            ring
          rw [hswap] at hEuler''
          have hB : lam *
              (∫ x : PParabolic.Space n,
                inner ℝ (PParabolic.Equation.pFlux p (a (x, t)))
                  (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) ∂volume) =
              ∫ x : PParabolic.Space n,
                (gbar (x, t) - Fbar (x, t)) * φ (x, t) ∂volume := by
            linarith [hEuler'']
          have hD : lam *
              (∫ x : PParabolic.Space n,
                ((gbar (x, t) - Fbar (x, t)) / lam) * φ (x, t) ∂volume) =
              ∫ x : PParabolic.Space n,
                (gbar (x, t) - Fbar (x, t)) * φ (x, t) ∂volume := by
            rw [hconst]
            field_simp [ne_of_gt hlam]
          exact mul_left_cancel₀ hlam.ne' (hB.trans hD.symm)
        simpa [hsrcReplace] using hscaled
      · have hzero : ∀ x : PParabolic.Space n, φ (x, t) = 0 := by
          intro x
          apply image_eq_zero_of_notMem_tsupport
          intro hxK
          have htime := (Set.mem_prod.mp (hsupp hxK)).2
          exact ht (Ioo_subset_Icc_self htime)
        have hfluxzero : ∀ x : PParabolic.Space n,
            inner ℝ (PParabolic.Equation.pFlux p (a (x, t)))
              (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) = 0 := by
          intro x
          have hxnot : (x, t) ∉ tsupport φ := by
            intro hxK
            have htime := (Set.mem_prod.mp (hsupp hxK)).2
            exact ht (Ioo_subset_Icc_self htime)
          have hgradzero : PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t) = 0 := by
            apply PiLp.ext
            intro i
            simp [PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient, fderiv_of_notMem_tsupport ℝ hxnot]
          simp [hgradzero]
        have hsourcezero : ∀ x : PParabolic.Space n,
            ((gbar (x, t) - Fbar (x, t)) / lam) * φ (x, t) = 0 := by
          intro x
          simp [hzero x]
        simp [hfluxzero, hsourcezero]
    have hfluxProdInt : Integrable
        (fun z : PParabolic.Space n × ℝ =>
          inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
        ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
      simpa only [Measure.volume_eq_prod] using hfluxInt
    have hsourceProdInt : Integrable
        (fun z : PParabolic.Space n × ℝ => ((gbar z - Fbar z) / lam) * φ z)
        ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
      simpa only [Measure.volume_eq_prod] using hsourceInt
    have hfluxFubini := integral_prod_symm
      (fun z : PParabolic.Space n × ℝ =>
        inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) hfluxProdInt
    have hsourceFubini := integral_prod_symm
      (fun z : PParabolic.Space n × ℝ => ((gbar z - Fbar z) / lam) * φ z) hsourceProdInt
    have hspaceTimeEq :
        (∫ z : PParabolic.Space n × ℝ,
          inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)
          ∂(volume : Measure (PParabolic.Space n × ℝ))) =
        ∫ z : PParabolic.Space n × ℝ, ((gbar z - Fbar z) / lam) * φ z
          ∂(volume : Measure (PParabolic.Space n × ℝ)) := by
      calc
        _ = ∫ t : ℝ, ∫ x : PParabolic.Space n,
            inner ℝ (PParabolic.Equation.pFlux p (a (x, t)))
              (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ (x, t)) ∂volume ∂volume := by
          simpa only [Measure.volume_eq_prod] using hfluxFubini
        _ = ∫ t : ℝ, ∫ x : PParabolic.Space n,
            ((gbar (x, t) - Fbar (x, t)) / lam) * φ (x, t) ∂volume ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hslice
        _ = _ := by
          simpa only [Measure.volume_eq_prod] using hsourceFubini.symm
    have htimeBase := htimeId φ hφ hcφ hsupp
    have htimeFinal :
        -(∫ z : PParabolic.Space n × ℝ, Fbar z * dφ z
          ∂(volume : Measure (PParabolic.Space n × ℝ))) =
          ∫ z : PParabolic.Space n × ℝ, b z * φ z
            ∂(volume : Measure (PParabolic.Space n × ℝ)) := by
      change -(∫ z, Fbar z * fderiv ℝ φ z (0, 1)
        ∂(volume : Measure (PParabolic.Space n × ℝ))) = _
      rw [htimeBase]
      ring
    exact ⟨hfluxInt, hsourceInt, htimeProductInt, hbProductInt,
      hspaceTimeEq, by simpa [dφ] using htimeFinal⟩
  refine ⟨hGrad, hfluxMeas, hfluxBound, htestResults⟩

end Wiener.Resolutivity.Data
end
