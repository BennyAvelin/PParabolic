/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import PParabolic.Equation.Resolutivity.Data.SliceFubini
public import PParabolic.Equation.Operator.ClassicalResidualDefs
import PParabolic.Equation.Operator.Euler.FluxRegularity
import PParabolic.Equation.Resolutivity.Data.DerivativesDetail

/-! For `p ≥ 2`, a smooth datum with compact spatial support has a bounded classical source (the `p ≥ 2` shortcut
in the proof of `lem:r-data`). -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Wiener.Resolutivity.Data

/-- For `p ≥ 2`, the p-flux `|∇G|^{p-2} ∇G` of a smooth datum `G` is C¹ in space-time; the
regularity behind the `p ≥ 2` shortcut in the proof of `lem:r-data`. -/
private theorem contDiff_pFlux_sourceSpatialGradient_of_two_le
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    {G : PParabolic.Space n × ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ 1 (fun z => PParabolic.Equation.pFlux p
      (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G z)) := by
  have hgrad : ContDiff ℝ 1
      (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G) := by
    change ContDiff ℝ 1 (fun z => PParabolic.HilbertVec.ofVec fun i =>
      (fderiv ℝ G z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
    refine (PParabolic.HilbertVec.ofVecL n).contDiff.comp ?_
    refine contDiff_pi.mpr fun i => ?_
    exact ((hG.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const)
  rcases hp.lt_or_eq with hp2 | hp2
  · exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp2).comp hgrad
  · have hid : (fun z => PParabolic.Equation.pFlux p
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G z)) =
        PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G := by
      funext z
      rw [PParabolic.Equation.pFlux, ← hp2, sub_self, Real.rpow_zero, one_smul]
    rw [hid]
    exact hgrad

/-- Integration by parts: for a smooth datum `G` with C¹ p-flux and a compactly supported smooth
test `φ`, the weak pairing `∫ (-G φ_t + ⟨|∇G|^{p-2} ∇G, ∇φ⟩)` equals `∫ (G_t - Δ_p G) φ`, with
the classical residual as source; used in the `p ≥ 2` shortcut of the proof of `lem:r-data`. -/
private theorem integral_pFlux_pairing_eq_classicalResidual
    {n : ℕ} (p : PParabolic.Exponent)
    {G : PParabolic.Space n × ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hflux : ContDiff ℝ 1 (fun z => PParabolic.Equation.pFlux p
      (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G z)))
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ z, (-G z * fderiv ℝ φ z (0, 1) +
        inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G z))
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) ∂volume) =
      ∫ z, PParabolic.Equation.classicalResidual p G z * φ z ∂volume := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  let J := fun z => PParabolic.Equation.pFlux p
    (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient G z)
  let Ji (i : Fin n) (z : PParabolic.Space n × ℝ) := J z i
  let ei (i : Fin n) : PParabolic.Space n × ℝ :=
    (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have hparts {f : PParabolic.Space n × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
      (v : PParabolic.Space n × ℝ) :
      Integrable (fun z => f z * fderiv ℝ φ z v) volume ∧
        Integrable (fun z => fderiv ℝ f z v * φ z) volume ∧
        (∫ z, f z * fderiv ℝ φ z v ∂volume) =
          -(∫ z, fderiv ℝ f z v * φ z ∂volume) := by
    have hφ' := (hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous (fun _ : PParabolic.Space n × ℝ => v))
    have hf' := (hf.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous (fun _ : PParabolic.Space n × ℝ => v))
    have hleft := (hf.continuous.mul hφ').integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v).mul_left (μ := volume)
    have hright := (hf'.mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left (μ := volume)
    refine ⟨hleft, hright, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hright hleft
      ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hφ.differentiable (by simp) z)⟩
  have htime := hparts (f := G) (hG.of_le (by simp)) (0, 1)
  have hspace (i : Fin n) := hparts (f := Ji i) ((contDiff_piLp 2).mp hflux i) (ei i)
  have hpairing (z : PParabolic.Space n × ℝ) :
      inner ℝ (J z) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z) =
        ∑ i : Fin n, Ji i z * fderiv ℝ φ z (ei i) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial,
      PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hresidual (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.classicalResidual p G z =
        fderiv ℝ G z (0, 1) - ∑ i : Fin n, fderiv ℝ (Ji i) z (ei i) := rfl
  have hneg : Integrable (fun z => -G z * fderiv ℝ φ z (0, 1)) volume := by
    simpa only [neg_mul, Pi.neg_def] using htime.1.neg
  have htime_eq : (∫ z, -G z * fderiv ℝ φ z (0, 1) ∂volume) =
      ∫ z, fderiv ℝ G z (0, 1) * φ z ∂volume := by
    simp_rw [neg_mul]
    rw [integral_neg, htime.2.2, neg_neg]
  have hgrad : Integrable
      (fun z => ∑ i : Fin n, Ji i z * fderiv ℝ φ z (ei i)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hspace i).1)
  have hdiv : Integrable
      (fun z => ∑ i : Fin n, fderiv ℝ (Ji i) z (ei i) * φ z) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hspace i).2.1)
  change (∫ z, (-G z * fderiv ℝ φ z (0, 1) +
    inner ℝ (J z) (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z))
      ∂volume) = _
  simp_rw [hpairing, hresidual, sub_mul, Finset.sum_mul]
  rw [integral_add hneg hgrad, htime_eq, integral_finsetSum _ (fun i _ => (hspace i).1)]
  simp_rw [(hspace _).2.2]
  rw [integral_sub htime.2.1 hdiv, integral_finsetSum _ (fun i _ => (hspace i).2.1)]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

open Set
open scoped Topology

/-- A C¹ space-time function vanishing outside a compact spatial set has uniform Lipschitz
constants in space and in time on the closed slab `ℝⁿ × [0, T]`; these give the `W^{1,∞}` bounds
of `eq:r-data-class` in the `p ≥ 2` shortcut of the proof of `lem:r-data`. -/
private theorem exists_slab_lipschitz_constants_of_contDiff
    {n : ℕ} {T : ℝ} {G : PParabolic.Space n × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hGzero : ∀ t y, y ∉ K → G (y,t) = 0) :
    ∃ Lx Lt : ℝ, 0 ≤ Lx ∧ 0 ≤ Lt ∧
      (∀ (t : Icc (0 : ℝ) T) (x y : PParabolic.Space n),
        dist (G (x, (t : ℝ))) (G (y, (t : ℝ))) ≤ Lx * ‖PParabolic.HilbertVec.ofVec (x - y)‖) ∧
      (∀ (x : PParabolic.Space n) (s t : Icc (0 : ℝ) T),
        dist (G (x, (s : ℝ))) (G (x, (t : ℝ))) ≤ Lt * dist s t) := by
  let S := (fun z => ‖fderiv ℝ G z‖) '' (K ×ˢ Icc (0 : ℝ) T)
  have hS : IsCompact S :=
    (hK.prod isCompact_Icc).image (hG.continuous_fderiv one_ne_zero).norm
  let M := max (sSup S) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) T) :
      ‖fderiv ℝ G z‖ ≤ M := by
    by_cases hzK : z.1 ∈ K
    · exact (le_csSup hS.isBounded.bddAbove ⟨z, ⟨hzK, hz⟩, rfl⟩).trans (le_max_left _ _)
    · have hnear : (Kᶜ ×ˢ (univ : Set ℝ)) ∈ 𝓝 z :=
        (hK.isClosed.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hzK, mem_univ _⟩
      have hzero : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hnear] with w hw
        exact hGzero w.2 w.1 hw.1
      simpa only [hzero.fderiv_eq, fderiv_const_apply, norm_zero] using hM
  have hdiff := hG.differentiable one_ne_zero
  let toSpace := (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap
  have hnorm (v : PParabolic.Space n) :
      ‖v‖ ≤ ‖toSpace‖ * ‖PParabolic.HilbertVec.ofVec v‖ := by
    rw [← PParabolic.HilbertVec.ofVecL_apply]
    calc
      ‖v‖ = ‖toSpace (PParabolic.HilbertVec.ofVecL n v)‖ :=
        congrArg norm ((PParabolic.HilbertVec.continuousLinearEquivVec n).apply_symm_apply v).symm
      _ ≤ _ := toSpace.le_opNorm _
  refine ⟨M * ‖toSpace‖, M, mul_nonneg hM (norm_nonneg _), hM, ?_, ?_⟩
  · intro t x y
    have hline : Convex ℝ ((univ : Set (PParabolic.Space n)) ×ˢ {(t : ℝ)}) :=
      convex_univ.prod (convex_singleton _)
    have hmean := hline.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z)
      (fun z (hz : z ∈ (univ : Set (PParabolic.Space n)) ×ˢ {(t : ℝ)}) =>
        hbound z ((mem_singleton_iff.mp hz.2).symm ▸ t.property))
      (mk_mem_prod (mem_univ y) (mem_singleton (t : ℝ)))
      (mk_mem_prod (mem_univ x) (mem_singleton (t : ℝ)))
    have hspace : ‖(x, (t : ℝ)) - (y, (t : ℝ))‖ = ‖x - y‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        max_eq_left (norm_nonneg _)]
    rw [dist_eq_norm]
    calc
      _ ≤ M * ‖x - y‖ := hspace ▸ hmean
      _ ≤ M * (‖toSpace‖ * ‖PParabolic.HilbertVec.ofVec (x - y)‖) :=
        mul_le_mul_of_nonneg_left (hnorm (x - y)) hM
      _ = _ := (mul_assoc _ _ _).symm
  · intro x s t
    have hline : Convex ℝ ({x} ×ˢ Icc (0 : ℝ) T) :=
      (convex_singleton _).prod (convex_Icc _ _)
    have hmean := hline.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) (fun z (hz : z ∈ {x} ×ˢ Icc (0 : ℝ) T) => hbound z hz.2)
      (mk_mem_prod (mem_singleton x) t.property) (mk_mem_prod (mem_singleton x) s.property)
    have htime : ‖(x, (s : ℝ)) - (x, (t : ℝ))‖ = dist s t := by
      change ‖(x, (s : ℝ)) - (x, (t : ℝ))‖ = dist (s : ℝ) (t : ℝ)
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        max_eq_right (norm_nonneg _), dist_eq_norm]
    rw [dist_eq_norm]
    exact htime ▸ hmean

open Filter
open PParabolic (Space)
open PParabolic.Equation (pFlux)
open PParabolic.Equation.Internal.Resolutivity.Data
open PParabolic.FunctionSpaces.Internal (basisVec)
open scoped ENNReal

/-- For `p ≥ 2`, a smooth datum with compact spatial support already lies in the data class
`eq:r-data-class` on `D × (0, T)`, with the bounded classical residual `G_t - Δ_p G` as source;
the `p ≥ 2` shortcut in the proof of `lem:r-data`. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.smooth_datum_bounded_source
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val) {T : ℝ} (hT : 0 < T)
    {G : PParabolic.Space n × ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hGzero : ∀ t y, y ∉ K → G (y,t) = 0)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (0 : ℝ) T
    let F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ := fun z => G (z.1, (z.2 : ℝ))
    let Fbar := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
    let a := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
    let b := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
    let source := PParabolic.Equation.classicalResidual p G
    Continuous F ∧ Measurable a ∧
    MemLp Fbar (⊤ : ℝ≥0∞) (volume.restrict Q) ∧ MemLp a (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
    MemLp a p.q (volume.restrict Q) ∧ MemLp b (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i (fun x => F (x,t))
        (fun x => a (x,t) i)) ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      -(∫ z in Q, Fbar z * fderiv ℝ φ z (0,1) ∂volume) = ∫ z in Q, b z * φ z ∂volume) ∧
    Measurable source ∧
    (∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, (-Fbar z * fderiv ℝ φ z (0,1) +
        inner ℝ (PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) ∂volume) =
        ∫ z in Q, source z * φ z ∂volume) ∧
    ∃ C : ℝ, ∀ᵐ z ∂(volume.restrict Q), |source z| ≤ C := by
  intro Q F Fbar a b source
  have hQmeas : MeasurableSet Q := (hD.prod isOpen_Ioo).measurableSet
  have hQbdd : Bornology.IsBounded Q := hDb.prod (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQbdd.measure_lt_top.ne
  have hF : Continuous F :=
    hG.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨Lx, Lt, hLx, hLt, hsp, htime⟩ :=
    exists_slab_lipschitz_constants_of_contDiff (hG.of_le (by simp)) hK hGzero
  obtain ⟨haMeas, _, _, _, hweak, htimeWeak, hmem⟩ :=
    jointly_borel_spatial_time_derivatives hT hLx hLt F hF hsp htime
  obtain ⟨haTop, hbTop⟩ := hmem D hD hDb
  have hFbarMem : MemLp Fbar ⊤ (volume.restrict Q) := by
    have hFbar : Continuous Fbar := by
      change Continuous (fun z : Space n × ℝ => G (z.1, min (max z.2 0) T))
      exact hG.continuous.comp
        (continuous_fst.prodMk ((continuous_snd.max continuous_const).min continuous_const))
    obtain ⟨M, hM⟩ := ((hK.prod isCompact_Icc).image hG.continuous.norm).isBounded.bddAbove
    apply memLp_top_of_bound hFbar.aestronglyMeasurable (max M 0)
    refine Filter.Eventually.of_forall fun z => ?_
    let t := clampedTime hT z.2
    change ‖G (z.1, (t : ℝ))‖ ≤ max M 0
    by_cases hz : z.1 ∈ K
    · exact (hM ⟨(z.1, (t : ℝ)), ⟨hz, t.property⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hGzero _ _ hz, norm_zero]
      exact le_max_right _ _
  have hFbar_eq {z : Space n × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) T) : Fbar z = G z := by
    change G (z.1, min (max z.2 0) T) = G z
    rw [max_eq_left hz.1.le, min_eq_left hz.2.le]
  have ha_eq {z : Space n × ℝ} (hz : z ∈ Q) : a z = sourceSpatialGradient G z := by
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ (univ : Set (Space n)) ×ˢ Ioo (0 : ℝ) T :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz.2⟩
    have heq : Fbar =ᶠ[𝓝 z] G := hnear.mono fun _ hw => hFbar_eq hw.2
    have hdiff : DifferentiableAt ℝ Fbar z :=
      (hG.differentiable (by simp) z).congr_of_eventuallyEq heq
    apply PiLp.ext
    intro i
    change forwardDifferenceQuotientLimit Fbar (basisVec i, 0) z =
      fderiv ℝ G z (basisVec i, 0)
    rw [forwardDifferenceQuotientLimit_eq_fderiv hdiff, heq.fderiv_eq]
  have hflux := contDiff_pFlux_sourceSpatialGradient_of_two_le p hp hG
  have hsource : Continuous source := by
    let J := fun z => pFlux p (sourceSpatialGradient G z)
    change Continuous (fun z => fderiv ℝ G z (0, 1) -
      ∑ i : Fin n, fderiv ℝ (fun w => J w i) z (basisVec i, 0))
    refine ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).sub ?_
    refine continuous_finsetSum _ fun i _ => ?_
    have hi : ContDiff ℝ 1 (fun w => J w i) := (contDiff_piLp 2).mp hflux i
    exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hF, haMeas, hFbarMem, haTop, haTop.mono_exponent le_top, hbTop, ?_, ?_,
    hsource.measurable, ?_, ?_⟩
  · intro t i ψ hψ hψc hψD
    have hψzero {x : Space n} (hx : x ∉ D) : x ∉ tsupport ψ := fun hm => hx (hψD hm)
    have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := D)
      (f := fun x => F (x, t) * fderiv ℝ ψ x (basisVec i)) fun _ hx => by
        rw [fderiv_of_notMem_tsupport ℝ (hψzero hx), zero_apply, mul_zero]
    have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := D)
      (f := fun x => a (x, t) i * ψ x) fun _ hx => by
        rw [image_eq_zero_of_notMem_tsupport (hψzero hx), mul_zero]
    rw [hleft, hright]
    simpa only [Measure.restrict_univ] using hweak t i ψ hψ hψc (subset_univ _)
  · intro φ hφ hφc hφQ
    have hφzero {z : Space n × ℝ} (hz : z ∉ Q) : z ∉ tsupport φ := fun hm => hz (hφQ hm)
    have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Q)
      (f := fun z => Fbar z * fderiv ℝ φ z (0, 1)) fun _ hz => by
        rw [fderiv_of_notMem_tsupport ℝ (hφzero hz), zero_apply, mul_zero]
    have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Q)
      (f := fun z => b z * φ z) fun _ hz => by
        rw [image_eq_zero_of_notMem_tsupport (hφzero hz), mul_zero]
    have hQsub : Q ⊆ (univ : Set (Space n)) ×ˢ Ioo (0 : ℝ) T :=
      prod_mono (subset_univ _) Subset.rfl
    rw [hleft, hright, htimeWeak φ hφ hφc (hφQ.trans hQsub), neg_neg]
  · intro φ hφ hφc hφQ
    let integrand := fun z => -G z * fderiv ℝ φ z (0, 1) +
      inner ℝ (pFlux p (sourceSpatialGradient G z)) (sourceSpatialGradient φ z)
    have hagree : (∫ z in Q, (-Fbar z * fderiv ℝ φ z (0, 1) +
        inner ℝ (pFlux p (a z)) (sourceSpatialGradient φ z)) ∂volume) =
        ∫ z in Q, integrand z ∂volume := by
      apply setIntegral_congr_fun hQmeas
      intro z hz
      dsimp only [integrand]
      rw [hFbar_eq hz.2, ha_eq hz]
    have hφzero {z : Space n × ℝ} (hz : z ∉ Q) : z ∉ tsupport φ := fun hm => hz (hφQ hm)
    have hleft : (∫ z in Q, integrand z ∂volume) = ∫ z, integrand z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hd := fderiv_of_notMem_tsupport ℝ (hφzero hz)
      have hgrad : sourceSpatialGradient φ z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ φ z (basisVec i, 0) = 0
        rw [hd, zero_apply]
      simp only [integrand, hd, zero_apply, mul_zero, hgrad,
        inner_zero_right, add_zero]
    have hright := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Q)
      (f := fun z => source z * φ z) fun _ hz => by
        rw [image_eq_zero_of_notMem_tsupport (hφzero hz), mul_zero]
    rw [hagree, hleft, hright]
    exact integral_pFlux_pairing_eq_classicalResidual p hG hflux hφ hφc
  · have hcompact : IsCompact (closure D ×ˢ Icc (0 : ℝ) T) :=
      hDb.isCompact_closure.prod isCompact_Icc
    obtain ⟨C, hC⟩ := (hcompact.image hsource.abs).isBounded.bddAbove
    refine ⟨C, (ae_restrict_iff' hQmeas).2 (Filter.Eventually.of_forall fun z hz => ?_)⟩
    exact hC ⟨z, ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩

end Wiener.Resolutivity.Data
