/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingLimits
import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullLift
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace Wiener.Replacement
open Wiener.Evolution

/-- Each literal source closed-time slice belongs to every finite spatial Lr. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.memLp_lifting_value
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (r : ℝ≥0∞) :
    MemLp (fun x : PParabolic.Space n => F.toFun (x,t.val)) r (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let : IsFiniteMeasure ν := ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  obtain ⟨C,_hC,hbound⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_value_bound hb F
  have hmem : MemLp (fun x : D => F.toFun (x.val,t.val)) r ν :=
    MemLp.of_bound ((PParabolic.Existence.Internal.Replacement.continuous_lifting_closed F).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable C
      (Eventually.of_forall (fun x => hbound x t))
  have hmp : MeasurePreserving (Subtype.val : D → PParabolic.Space n) ν (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe ho.measurableSet volume⟩
  rw [← hmp.map_eq]
  exact (MeasurableEmbedding.subtype_coe ho.measurableSet).memLp_map_measure_iff.mpr hmem

/-- The original lifting has a continuous H-valued representative, including
both closed time endpoints, without any extension or canonical fallback. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_lifting_HPath
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a b, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let g := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => fun x : PParabolic.Space n => F.toFun (x,t.val)
  have hg (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : MemLp (g t) 2 μ := PParabolic.Existence.Internal.Replacement.memLp_lifting_value ho hb F t 2
  let L := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => (hg t).toLp (g t)
  obtain ⟨C,hC,hbound⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_value_bound hb F
  have hcont : Continuous L := by
    apply continuous_iff_seqContinuous.mpr
    intro v t hvt
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => g (v j)) (fun j => hg (v j)) (g t) (hg t)).mpr
    let p₂ : PParabolic.Exponent := ⟨2,by norm_num⟩
    have hm (j : ℕ) : AEStronglyMeasurable (fun x => g (v j) x-g t x) μ :=
      ((hg (v j)).sub (hg t)).aestronglyMeasurable
    have hbnd (j : ℕ) : ∀ᵐ x ∂μ, ‖g (v j) x-g t x‖≤2*C := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact (norm_sub_le _ _).trans (by linarith only [hbound ⟨x,hx⟩ (v j),hbound ⟨x,hx⟩ t])
    have hpoint : ∀ᵐ x ∂μ, Tendsto (fun j => g (v j) x-g t x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have hc : Continuous (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => F.toFun (x,s.val)) :=
        (PParabolic.Existence.Internal.Replacement.continuous_lifting_closed F).comp
          ((continuous_const : Continuous (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => (⟨x,hx⟩ : D))).prodMk continuous_id)
      have hl := (hc.tendsto t).comp hvt
      simpa only [Function.comp_def,sub_self] using hl.sub_const (F.toFun (x,t.val))
    simp only [Pi.sub_def]
    simpa only [p₂,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using
      PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p₂ _ hm (2*C) (by positivity) hbnd hpoint
  exact ⟨⟨L,hcont⟩,fun t => (hg t).coeFn_toLp⟩

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- A source smooth lifting agrees locally with one global compact smooth
function at every point of the original closed cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension
    {n : ℕ} {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ G : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
      ∀ z∈closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun := by
  obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (hb.isCompact_closure.prod isCompact_Icc) F.isOpen F.contains
  let G := fun z => χ z*F.toFun z
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z∈tsupport χ
    · exact hχ.contDiffAt.mul (F.smooth.contDiffAt (F.isOpen.mem_nhds (hsχ hz)))
    · have he : G =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        change χ y*F.toFun y=0
        simp only [hy,Pi.zero_apply,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨G,hG,hcχ.mul_right,?_⟩
  intro z hz
  filter_upwards [eventually_nhdsSet_iff_forall.mp hχone z hz] with y hy
  change χ y*F.toFun y=F.toFun y
  rw [hy,one_mul]

/-- Bounded measurable spatial fields continuous in their parameter give
continuous actual Lp classes. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent) (g : ℝ → α → E)
    (hg : ∀ t, MemLp (g t) p.q μ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖≤C)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun t => g t x)) :
    Continuous (fun t => (hg t).toLp (g t)) := by
  apply continuous_iff_seqContinuous.mpr
  intro v t hvt
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => g (v j)) (fun j => hg (v j)) (g t) (hg t)).mpr
  simp only [Pi.sub_def]
  apply PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p (fun j x => g (v j) x-g t x)
    (fun j => ((hg (v j)).sub (hg t)).aestronglyMeasurable) (2*C) (by positivity)
  · intro j
    filter_upwards [hbound (v j),hbound t] with x hx ht
    exact (norm_sub_le _ _).trans (by linarith only [hx,ht])
  · filter_upwards [hcont] with x hx
    simpa only [Function.comp_def,sub_self] using ((hx.tendsto t).comp hvt).sub_const (g t x)

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- A genuine global compact smooth scalar has its continuous full Sobolev
profile with literal scalar and physical spatial-gradient representatives. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (G : PParabolic.Space n × ℝ → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hcG : HasCompactSupport G) :
    ∃ l : ℝ → PParabolic.Sobolev p ho, Continuous l ∧
      (∀ t, ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t))) ∧
      ∀ t, ((l t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => G (x,t)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)))
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  let H := fun z : PParabolic.Space n × ℝ => T (B z)
  have hBc : Continuous B := (hG.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hHc : Continuous H := T.continuous.comp hBc
  have hHsupport : HasCompactSupport H := by
    have hh := (hcG.fderiv (𝕜 := ℝ)).comp_left (g := fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ =>
      T (A.comp (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ))) (by
        simp only [ContinuousLinearMap.zero_comp,map_zero])
    exact hh
  obtain ⟨C,hC⟩ := hG.continuous.bounded_above_of_compact_support hcG
  obtain ⟨K,hK⟩ := hHc.bounded_above_of_compact_support hHsupport
  let gv := fun t : ℝ => fun x : PParabolic.Space n => G (x,t)
  let gh := fun t : ℝ => fun x : PParabolic.Space n => H (x,t)
  have hv (t : ℝ) : MemLp (gv t) p.q μ := MemLp.of_bound
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (max C 0) (Eventually.of_forall (fun x => (hC (x,t)).trans (le_max_left _ _)))
  have hh (t : ℝ) : MemLp (gh t) p.q μ := MemLp.of_bound
    (hHc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (max K 0) (Eventually.of_forall (fun x => (hK (x,t)).trans (le_max_left _ _)))
  have hspat (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gv t) :=
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hgrad (t : ℝ) (x : PParabolic.Space n) : PParabolic.FunctionSpaces.smoothSpatialGradient (gv t) x=gh t x := by
    have hd : HasFDerivAt (fun y : PParabolic.Space n => G (y,t)) (B (x,t)) x :=
      (hG.differentiable (by norm_num) (x,t)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x t)
    change T (fderiv ℝ (gv t) x)=T (B (x,t))
    rw [hd.fderiv]
  let pair := fun t => WithLp.toLp p.q ((hv t).toLp (gv t),(hh t).toLp (gh t))
  have hp (t : ℝ) : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D (pair t) := by
    have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D (gv t) (fun x i => PParabolic.FunctionSpaces.smoothSpatialGradient (gv t) x i) :=
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (hspat t)
    simp_rw [hgrad] at hw
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) (hv t).coeFn_toLp.symm)
    intro i
    filter_upwards [(hh t).coeFn_toLp] with x hx
    exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx.symm
  let l := fun t => (⟨pair t,hp t⟩ : PParabolic.Sobolev p ho)
  have hvc : Continuous (fun t => (hv t).toLp (gv t)) :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded μ p gv hv (max C 0) (le_max_right _ _)
      (fun t => Eventually.of_forall (fun x => (hC (x,t)).trans (le_max_left _ _)))
      (Eventually.of_forall (fun x => hG.continuous.comp (continuous_const.prodMk continuous_id)))
  have hhc : Continuous (fun t => (hh t).toLp (gh t)) :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded μ p gh hh (max K 0) (le_max_right _ _)
      (fun t => Eventually.of_forall (fun x => (hK (x,t)).trans (le_max_left _ _)))
      (Eventually.of_forall (fun x => hHc.comp (continuous_const.prodMk continuous_id)))
  have hlc : Continuous l :=
    ((WithLp.prod_continuous_toLp p.q _ _).comp (hvc.prodMk hhc)).subtype_mk _
  refine ⟨l,hlc,fun t => (hv t).coeFn_toLp,fun t => ?_⟩
  filter_upwards [(hh t).coeFn_toLp] with x hx
  exact hx.trans (hgrad t x).symm

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- The local equality on the source cylinder identifies both literal
spatial and temporal derivatives, including the closed time endpoints. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hEq : ∀ z∈closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    PParabolic.Existence.Internal.Replacement.liftingGradient F x t=PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => G (y,t.val)) x.val ∧
    PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x t=(fderiv ℝ G (x.val,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
  have he := hEq (x.val,t.val) ⟨subset_closure x.property,t.property⟩
  have hx : (fun y : PParabolic.Space n => G (y,t.val)) =ᶠ[𝓝 x.val]
      (fun y => F.toFun (y,t.val)) :=
    he.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto x.val)
  have ht : (fun s : ℝ => G (x.val,s)) =ᶠ[𝓝 t.val]
      (fun s => F.toFun (x.val,s)) :=
    he.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto t.val)
  constructor
  · ext i
    change (fderiv ℝ (fun y => F.toFun (y,t.val)) x.val) (Pi.single i 1)=
      (fderiv ℝ (fun y => G (y,t.val)) x.val) (PParabolic.FunctionSpaces.Internal.basisVec i)
    rw [hx.fderiv_eq]
    rfl
  · have hcurve : HasDerivAt (fun s : ℝ => (x.val,s)) ((0 : PParabolic.Space n),(1 : ℝ)) t.val := by
      simpa using HasDerivAt.prodMk (hasDerivAt_const t.val x.val) (hasDerivAt_id t.val)
    have hd : HasDerivAt (fun s => G (x.val,s))
        ((fderiv ℝ G (x.val,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) t.val :=
      (hG.differentiable (by norm_num) (x.val,t.val)).hasFDerivAt.comp_hasDerivAt t.val hcurve
    exact ht.deriv_eq.symm.trans hd.deriv

/-- A compact smooth space-time function has its exact scalar differentiated
H pairing for every original H vector, with a continuous derivative. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.hasDerivAt_compact_smooth_pairing
    {n : ℕ} {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hcG : HasCompactSupport G) (v : PParabolic.FunctionSpaces.ValueLp D) :
    let J := fun t : ℝ => ∫ x, G (x,t)*v x ∂PParabolic.FunctionSpaces.spatialMeasure D
    let K := fun t : ℝ => ∫ x, (fderiv ℝ G (x,t)) ((0 : PParabolic.Space n),(1 : ℝ))*v x ∂PParabolic.FunctionSpaces.spatialMeasure D
    Continuous K ∧ ∀ t, HasDerivAt J (K t) t := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let A := fun z : PParabolic.Space n × ℝ => (fderiv ℝ G z) ((0 : PParabolic.Space n),(1 : ℝ))
  have hAc : Continuous A := (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hAs : HasCompactSupport A := hcG.fderiv_apply (𝕜 := ℝ) ((0 : PParabolic.Space n),(1 : ℝ))
  obtain ⟨C,hC⟩ := hAc.bounded_above_of_compact_support hAs
  obtain ⟨B,hB⟩ := hG.continuous.bounded_above_of_compact_support hcG
  have hv : Integrable (fun x => v x) μ := memLp_one_iff_integrable.mp
    ((Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞)≤2))
  have hAi (t : ℝ) : Integrable (fun x => A (x,t)*v x) μ :=
    hv.bdd_mul (hAc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall (fun x => hC (x,t)))
  have hGi (t : ℝ) : Integrable (fun x => G (x,t)*v x) μ :=
    hv.bdd_mul (hG.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall (fun x => hB (x,t)))
  have hbound : ∀ᵐ x ∂μ, ∀ t : ℝ, ‖A (x,t)*v x‖≤max C 0*‖v x‖ :=
    Eventually.of_forall (fun x t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC (x,t)).trans (le_max_left _ _)) (norm_nonneg _))
  have hKi : Integrable (fun x => max C 0*‖v x‖) μ := hv.norm.const_mul _
  constructor
  · exact continuous_of_dominated (fun t => (hAi t).1)
      (fun t => hbound.mono (fun x hx => hx t)) hKi
      (Eventually.of_forall (fun x => (hAc.comp (continuous_const.prodMk continuous_id)).mul continuous_const))
  · intro t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (Filter.univ_mem)
      (Eventually.of_forall (fun s => (hGi s).1)) (hGi t) (hAi t).1
      (hbound.mono (fun x hx s _ => hx s)) hKi
      (Eventually.of_forall (fun x s _ => by
        have hc : HasDerivAt (fun s : ℝ => (x,s)) ((0 : PParabolic.Space n),(1 : ℝ)) s := by
          simpa using HasDerivAt.prodMk (hasDerivAt_const s x) (hasDerivAt_id s)
        exact ((hG.differentiable (by norm_num) (x,s)).hasFDerivAt.comp_hasDerivAt s hc).mul_const (v x)))).2

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- The actual source F_t dual density is the distributional derivative of
any continuous H representative of the original smooth lifting. -/
private theorem hasDistributionalTimeDerivative_smooth_lifting
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x,t.val)))
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      f t v=∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he L f := by
  obtain ⟨G,hG,hcG,hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hb F
  intro v φ hφ hcφ hsφ
  let vH := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)
  let J := fun t : ℝ => ∫ x, G (x,t)*vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let K := fun t : ℝ => ∫ x, (fderiv ℝ G (x,t)) ((0 : PParabolic.Space n),(1 : ℝ))*vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  obtain ⟨hKc,hJd⟩ := PParabolic.Existence.Internal.Replacement.hasDerivAt_compact_smooth_pairing hb G hG hcG vH
  change Continuous K at hKc
  change ∀ t, HasDerivAt J (K t) t at hJd
  have hJc : Continuous J := continuous_iff_continuousAt.mpr (fun t => (hJd t).continuousAt)
  have hφdc : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := φ) (v' := deriv φ)
    (fun t _ => hJd t) (fun t _ => (hφ.differentiable (by norm_num) t).hasDerivAt)
    ((hJc.mul hφdc).integrable_of_hasCompactSupport hcφ.deriv.mul_left)
    ((hKc.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hJc.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
  have hpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) : inner ℝ (L.interior t) vH=J t.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ae_restrict_mem ho.measurableSet] with x hx hxD
    have hval := (hEq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    change L.interior t x=F.toFun (x,t.val) at hx
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hx,← hval]
    ring
  have hfK : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, f t v=K t.val := by
    filter_upwards [hf] with t ht
    rw [(ht v).2]
    calc
      _ = ∫ x : D, (fderiv ℝ G (x.val,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))*vH x.val
          ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*vH x.val=
          (fderiv ℝ G (x.val,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))*vH x.val
        exact congrArg (fun z => z*vH x.val)
          (PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hEq x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).2
      _ = _ := PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho (fun x =>
        (fderiv ℝ G (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))*vH x)
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (L.interior t) vH*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, J t.val*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => congrArg (fun z => z*deriv φ t.val) (hpair t))
  have hright : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K t.val*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hfK] with t ht
    rw [ht]
  have hleftTime : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, J t.val*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=
      ∫ t : ℝ, J t*deriv φ t := by
    calc
      _ = ∫ t in Ioo a b, J t*deriv φ t := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => J t*deriv φ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [deriv_of_notMem_tsupport (fun h => ht (hsφ h)),mul_zero]
  have hrightTime : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K t.val*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=
      ∫ t : ℝ, K t*φ t := by
    calc
      _ = ∫ t in Ioo a b, K t*φ t := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => K t*φ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hsφ h)),mul_zero]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (L.interior t) vH*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=_
  rw [hleft,hright,hleftTime,hrightTime]
  exact hIBP

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Construct the smooth lifting's full Sobolev energy witness from the
literal source function and its original all-V time derivative density. -/
private theorem exists_smooth_lifting_full_energy_profile
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x,t.val)))
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hdf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      f t v=∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) :
    ∃ l : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho,
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb he L l f ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x : D => (l t).val.snd x.val)
        =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) := by
  obtain ⟨G,hG,hcG,hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hb F
  obtain ⟨l,hlc,hlv,hlg⟩ := PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p ho hb G hG hcG
  have hval (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ((l t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (L.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hlv t.val,hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ae_restrict_mem ho.measurableSet] with x hx hLx hxD
    have hval := (hEq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    exact hx.trans (hval.trans hLx.symm)
  refine ⟨fun t => l t.val,⟨PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hlc p.q,hdf,
    Eventually.of_forall hval,hasDistributionalTimeDerivative_smooth_lifting hn p ho hb he F L hL f hf⟩,?_⟩
  apply Eventually.of_forall
  intro t
  have hs := (ae_restrict_iff_subtype ho.measurableSet).mp (hlg t.val)
  filter_upwards [hs] with x hx
  exact hx.trans (PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hEq x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).1.symm

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Full smooth lifting, arbitrary initial correction, and homogeneous reconstructed u. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (a b : ℝ) (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W ∧
      (∀ W' : PParabolic.FunctionSpaces.Evolution.HPath D a b, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W' → W'=W) ∧
      ∃ (L U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
        (l s : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
        (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
        (du : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => F.toFun (x,t.val)) ∧
        U = W + L ∧ U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = q + L (PParabolic.FunctionSpaces.Evolution.initialTime hab) ∧
        MemLp l p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ MemLp s p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) he) = W.interior t ∧
          (l t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val)) ∧
          (fun x : D => (l t).val.snd x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
            (fun x => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
          s t = l t + PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho (w t).toClass ∧
          (s t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ)) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he U du ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p ((s t).val.snd x)) (v.gradientLp x))
            (PParabolic.FunctionSpaces.spatialMeasure D) ∧
          du t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((s t).val.snd x)) (v.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0) := by
  classical
  obtain ⟨_C,_hC,hdata⟩ := PParabolic.Existence.Internal.Replacement.exists_lifted_euler_limits n hn p _hp D ho hb _hl he a b hab
  obtain ⟨_,_,_,_,_,_,_,_,W,_,_,_,_,_,_,hPackedSmoothSolution⟩ := hdata F q
  rcases hPackedSmoothSolution with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hW,huniq⟩
  have hWsave := hW
  obtain ⟨w,e,f,hw,hde,hdf,hshare,hder,hinit,_hforcing,hflux⟩ := hW
  obtain ⟨L,hL⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath ho hb F
  obtain ⟨l,hlfull,hlgrad⟩ :
      ∃ l : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb he L l f ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x : D => (l t).val.snd x.val)
          =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) := by
    exact Wiener.Replacement.exists_smooth_lifting_full_energy_profile hn p ho hb he F L hL f hdf _hforcing
  let s := fun t => l t+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)
  have hfull := hlfull.add_dirichlet he hw hde hshare hder
  rw [add_comm L W] at hfull
  refine ⟨W,hWsave,huniq,L,W+L,l,s,w,(fun t => f t+e t),hL,rfl,?_,hlfull.1,
    hfull.1,hw,hfull.2.1,?_,hfull.2.2.2,?_⟩
  · change W (PParabolic.FunctionSpaces.Evolution.initialTime hab)+L (PParabolic.FunctionSpaces.Evolution.initialTime hab)=q+L (PParabolic.FunctionSpaces.Evolution.initialTime hab)
    rw [hinit]
  · filter_upwards [hshare,hlfull.2.2.1,hlgrad,hfull.2.2.1] with t hwv hlv hlg hsv
    exact ⟨hwv,hlv.trans (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)),hlg,rfl,hsv⟩
  · filter_upwards [hlgrad,hflux] with t hlg hft
    intro v
    have hsum : (fun x : D => (s t).val.snd x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => (l t).val.snd x.val+(w t).gradientLp x.val) :=
      (ae_restrict_iff_subtype ho.measurableSet).mp
        (Lp.coeFn_add (l t).val.snd (w t).gradientLp)
    have hEq : (fun x : D => inner ℝ (PParabolic.Equation.pFlux p ((s t).val.snd x.val)) (v.gradientLp x.val))
        =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => inner ℝ
          (PParabolic.Equation.pFlux p ((w t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) (v.gradientLp x.val)) := by
      filter_upwards [hsum,hlg] with x hs hx
      rw [hs,hx,add_comm]
    have hI : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((s t).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)=
        ∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
      rw [← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
      exact integral_congr_ae hEq
    refine ⟨(PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff ho _).mpr ((hft v).1.congr hEq.symm),?_⟩
    change f t v+e t v+_ = 0
    rw [hI]
    linarith only [(hft v).2]

end Wiener.Replacement
