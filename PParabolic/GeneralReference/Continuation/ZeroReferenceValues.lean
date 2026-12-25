/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews

import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Zero-trace profiles, initial averages, and energy bounds on continuations. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open ContinuousLinearMap
open scoped ENNReal Topology

namespace PParabolic.GeneralReference
/-- The initial averaged zero trace is unchanged by replacing the profile
strictly after (T>b). (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem tendsto_initial_average_paste {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T : ℝ}
    (hbT : b < T)
    (v V : PParabolic.Space n × ℝ → ℝ)
    (hzero : PParabolic.GeneralReference.HasZeroReferenceValues p D b v) :
    Tendsto
      (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((if T < t then V (x, t) else v (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  rcases hzero with ⟨_, _, hzeroLimit⟩
  let A (u : PParabolic.Space n × ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier, ENNReal.ofReal ((u (x, t)) ^ 2)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < T - b := by
    exact eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hbT))
  have hEq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      A (fun z => if T < z.2 then V z else v z) δ = A v δ := by
    filter_upwards [hsmall] with δ hδ
    have hbδT : b + δ < T := by linarith
    have htime : ∀ᵐ t ∂volume.restrict (Set.Ioo b (b + δ)), t < T := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ht.2.trans hbδT
    have hinner : ∀ᵐ t ∂volume.restrict (Set.Ioo b (b + δ)),
        (∫⁻ x in D.carrier,
          ENNReal.ofReal (((if T < t then V (x, t) else v (x, t))) ^ 2)) =
          ∫⁻ x in D.carrier, ENNReal.ofReal ((v (x, t)) ^ 2) := by
      filter_upwards [htime] with t ht
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      simp [not_lt_of_ge ht.le]
    have houter :
        (∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((if T < t then V (x, t) else v (x, t)) ^ 2)) =
        ∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((v (x, t)) ^ 2) := by
      apply lintegral_congr_ae
      exact hinner
    simp only [A]
    rw [houter]
  have hlimit := hzeroLimit.congr' (hEq.mono fun _ h => h.symm)
  simpa only [A] using hlimit

/-- Zero-reference values persist under a paste when the future already has
one global zero-trace Bochner profile. (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem HasZeroReferenceValues.paste_at_time {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T : ℝ}
    (hbT : b < T)
    (v V : PParabolic.Space n × ℝ → ℝ)
    (hzero : PParabolic.GeneralReference.HasZeroReferenceValues p D b v)
    (Qtail : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hQtail : MemLp Qtail p.q (volume.restrict (Set.Ioi T)))
    (hQtailV : ∀ᵐ t ∂volume.restrict (Set.Ioi T),
      ((Qtail t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => V (x, t))
    (hWmeas : AEStronglyMeasurable
      (fun z => if T < z.2 then V z else v z)
      (volume.restrict (PParabolic.GeneralReference.continuation D b))) :
    PParabolic.GeneralReference.HasZeroReferenceValues p D b
      (fun z => if T < z.2 then V z else v z) := by
  classical
  have hlimit := tendsto_initial_average_paste p D hbT v V hzero
  rcases hzero with ⟨_, ⟨Qold, hQold, hQoldValue⟩, hzeroLimit⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioi b)
  let A : Set ℝ := Set.Ioi T
  let Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
    A.piecewise Qtail Qold
  have hA : MeasurableSet A := measurableSet_Ioi
  have hμA : μ.restrict A = volume.restrict (Set.Ioi T) := by
    rw [Measure.restrict_restrict hA]
    congr 1
    ext t
    simp only [A, Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hTt, hbt⟩
      exact hTt
    · intro hTt
      exact ⟨hTt, hbT.trans hTt⟩
  have hQtailRest : MemLp Qtail p.q (μ.restrict A) := by
    rw [hμA]
    exact hQtail
  have hQoldRest : MemLp Qold p.q (μ.restrict Aᶜ) := hQold.restrict Aᶜ
  have hQmem : MemLp Q p.q μ := by
    exact MemLp.piecewise (μ := μ) hA.nullMeasurableSet hQtailRest hQoldRest
  have hQtailOn : ∀ᵐ t ∂μ, t ∈ A →
      ((Qtail t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => V (x, t) :=
    (ae_restrict_iff' hA).mp (by rw [hμA]; exact hQtailV)
  have hQvalue : ∀ᵐ t ∂μ,
      ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => (if T < t then V (x, t) else v (x, t)) := by
    filter_upwards [hQoldValue, hQtailOn] with t hOld hTail
    by_cases ht : T < t
    · simpa [Q, A, ht] using hTail (by simpa [A] using ht)
    · simpa [Q, A, ht] using hOld
  exact ⟨hWmeas, ⟨Q, hQmem, hQvalue⟩, hlimit⟩

/-- Transfers zero-reference values across almost-everywhere equality on the continuation. -/
theorem HasZeroReferenceValues.congr_ae {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.GeneralReference.HasZeroReferenceValues p D b u)
    (huv : u =ᵐ[volume.restrict (PParabolic.GeneralReference.continuation D b)] v) :
    PParabolic.GeneralReference.HasZeroReferenceValues p D b v := by
  classical
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν : Measure ℝ := volume.restrict (Set.Ioi b)
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioi b
  have hprod : μ.prod ν = volume.restrict Ω := by
    change (volume.restrict D.carrier).prod (volume.restrict (Set.Ioi b)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rcases hu with ⟨huMeas, ⟨Q, hQmem, hQsec⟩, hQlim⟩
  have huvProd : u =ᵐ[μ.prod ν] v := by
    simpa only [Ω, PParabolic.GeneralReference.continuation] using
      (hprod.symm ▸ huv)
  have hsec :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      huvProd
  refine ⟨huMeas.congr huv, ⟨Q, hQmem, ?_⟩, ?_⟩
  · filter_upwards [hQsec, hsec] with t hQt hEqT
    filter_upwards [hQt, hEqT] with x hQx hEqx
    exact hQx.trans hEqx
  · let avg (w : PParabolic.Space n × ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
      (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((w (x,t))^2)
    have havg (δ : ℝ) (hδ : 0 < δ) : avg v δ = avg u δ := by
      let C : Set (PParabolic.Space n × ℝ) :=
        D.carrier ×ˢ Set.Ioo b (b + δ)
      have hCΩ : C ⊆ Ω := by
        rintro ⟨x,t⟩ ⟨hx, hbt, ht⟩
        exact ⟨hx, hbt⟩
      have huvC : u =ᵐ[volume.restrict C] v :=
        ae_mono (Measure.restrict_mono hCΩ le_rfl) huv
      let νδ : Measure ℝ := volume.restrict (Set.Ioo b (b + δ))
      have hprodδ : μ.prod νδ = volume.restrict C := by
        change (volume.restrict D.carrier).prod
          (volume.restrict (Set.Ioo b (b + δ))) = _
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have huvProdδ : u =ᵐ[μ.prod νδ] v := by
        exact hprodδ.symm ▸ huvC
      have hsecδ :=
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
          huvProdδ
      have hinner : ∀ᵐ t ∂νδ,
          (∫⁻ x, ENNReal.ofReal ((v (x,t))^2) ∂μ) =
            ∫⁻ x, ENNReal.ofReal ((u (x,t))^2) ∂μ := by
        filter_upwards [hsecδ] with t hEqT
        apply lintegral_congr_ae
        filter_upwards [hEqT] with x hEqx
        rw [hEqx]
      have houter :
          (∫⁻ t in Set.Ioo b (b + δ),
            ∫⁻ x in D.carrier, ENNReal.ofReal ((v (x,t))^2)) =
          ∫⁻ t in Set.Ioo b (b + δ),
            ∫⁻ x in D.carrier, ENNReal.ofReal ((u (x,t))^2) := by
        exact lintegral_congr_ae hinner
      dsimp [avg]
      rw [houter]
    have havgEq : avg v =ᶠ[𝓝[>] (0 : ℝ)] avg u := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact havg δ hδ
    simpa only [avg] using Filter.Tendsto.congr' havgEq.symm hQlim

/-- The physical cylinder measure is restricted space-time volume. -/
theorem cylinderMeasure_eq_volume_restrict {n : ℕ} (D : Set (PParabolic.Space n))
    (b c : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo b c) := by
  change (volume.restrict D).prod (volume.restrict (Ioo b c)) = _
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- One global time profile carrying
`HasZeroReferenceValues` can be viewed as a time-`L^p` profile in the actual
general-domain `DirichletSpace`, without changing its zero-trace Sobolev class
or its represented value slices. -/
theorem HasZeroReferenceValues.exists_dirichlet_profile {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ)
    (hzero : GeneralReference.HasZeroReferenceValues p D b u) :
    ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ∃ f : ℝ → FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        MemLp w p.q (volume.restrict (Ioi b)) ∧
        MemLp f p.q (volume.restrict (Ioi b)) ∧
        (∀ t, (f t).toClass = w t) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b),
          ((f t).scalarLp : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t)) := by
  rcases hzero with ⟨_hmeas, ⟨w, hw, hval⟩, _hinitial⟩
  let E := FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
  let f : ℝ → FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => E.symm (w t)
  have hf : MemLp f p.q (volume.restrict (Ioi b)) :=
    E.symm.toContinuousLinearMap.comp_memLp' hw
  refine ⟨w, f, hw, hf, ?_, ?_⟩
  · intro t
    simp [f, E]
  · filter_upwards [hval] with t ht
    simpa [f, E, FunctionSpaces.DirichletSpace.scalarLp] using ht

/-- Zero-reference values and a weak
supersolution determine one global Dirichlet profile and its actual raw
gradient, with finite p-energy on the whole continuation. -/
theorem HasZeroReferenceValues.exists_global_dirichlet_profile {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (u : Space n × ℝ → ℝ)
    (hweak : IsWeakSupersolution p (GeneralReference.continuation D b) u)
    (hzero : GeneralReference.HasZeroReferenceValues p D b u) :
    ∃ H : Space n × ℝ → HilbertVec n,
      IsWeakSupersolutionWith p (GeneralReference.continuation D b) u H ∧
      Integrable (fun z => ‖H z‖ ^ p.val)
        (volume.restrict (GeneralReference.continuation D b)) ∧
      ∃ f : ℝ → FunctionSpaces.DirichletSpace hn p D.geometry.1
          D.geometry.2.2.1,
        MemLp f p.q volume ∧
        (∀ᵐ t ∂volume.restrict (Ioi b),
          (((f t).scalarLp : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t)) ∧
          ((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
            FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t)) := by
  classical
  let U := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    have hDopen : IsOpen D.carrier := D.geometry.1
    exact hDopen.prod isOpen_Ioi
  obtain ⟨H, hH⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hU u).mp hweak
  rcases HasZeroReferenceValues.exists_dirichlet_profile hn p D b u hzero with
    ⟨w, fFuture, hw, hfFuture, hclass, hvalue⟩
  let I : ℕ → Set ℝ := fun j => Ioo b (b + (j : ℝ) + 1)
  have hcover : (⋃ j, I j) = Ioi b := by
    ext t
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact hj.1
    · intro ht
      obtain ⟨j, hj⟩ := exists_nat_gt (t - b)
      apply mem_iUnion.mpr
      refine ⟨j, ht, ?_⟩
      have hj' : (j : ℝ) > t - b := by exact_mod_cast hj
      linarith
  have hgradient : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((fFuture t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t) := by
    rw [← hcover, ae_restrict_iUnion_iff]
    intro j
    have hbT : b < b + (j : ℝ) + 1 := by
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hI : I j ⊆ Ioi b := fun _ ht => ht.1
    have hraw :
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
          (D.carrier ×ˢ I j) u H := by
      refine ⟨hH.1.1.mono_measure
          (Measure.restrict_mono_set volume (by
            intro z hz
            exact ⟨hz.1, hz.2.1⟩)),
        hH.1.2.1.mono_measure
          (Measure.restrict_mono_set volume (by
            intro z hz
            exact ⟨hz.1, hz.2.1⟩)), ?_⟩
      intro V hV hVc a c hac hsub
      exact hH.1.2.2 V hV hVc a c hac
        (hsub.trans (by
          intro z hz
          exact ⟨hz.1, hz.2.1⟩))
    have hwj : MemLp w p.q (volume.restrict (I j)) :=
      hw.mono_measure (Measure.restrict_mono_set volume hI)
    have hvaluej : ∀ᵐ t ∂volume.restrict (I j),
        ((w t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t) := by
      filter_upwards [hvalue.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hI))] with t ht
      simpa [FunctionSpaces.DirichletSpace.scalarLp, hclass t] using ht
    have hmatch :=
      PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
        p D.geometry.1 D.geometry.2.2.1 u H hraw w hwj hvaluej
    have hgradientj : ∀ᵐ t ∂volume.restrict (I j),
        ((fFuture t).gradientLp : Space n → HilbertVec n) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t) := by
      filter_upwards [hmatch.2] with t ht
      simpa [FunctionSpaces.DirichletSpace.gradientLp, hclass t] using ht
    filter_upwards [hgradientj] with t ht
    exact ht
  let f : ℝ → FunctionSpaces.DirichletSpace hn p D.geometry.1
      D.geometry.2.2.1 := (Ioi b).indicator fFuture
  have hf : MemLp f p.q volume := by
    change MemLp ((Ioi b).indicator fFuture) p.q volume
    rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
    exact hfFuture
  let μ := FunctionSpaces.spatialMeasure D.carrier
  let ν := volume.restrict (Ioi b)
  let W : ℝ → Lp (HilbertVec n) p.q μ := fun t => (fFuture t).gradientLp
  have hW : MemLp W p.q ν :=
    FunctionSpaces.DirichletSpace.gradientContinuousLinearMap.comp_memLp' hfFuture
  have hprod : μ.prod ν = volume.restrict U := by
    change (volume.restrict D.carrier).prod (volume.restrict (Ioi b)) =
      volume.restrict (D.carrier ×ˢ Ioi b)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hHmeas : AEStronglyMeasurable H (μ.prod ν) := by
    rw [hprod]
    exact hH.1.2.1
  have hHsections : ∀ᵐ t ∂ν, (W t : Space n → HilbertVec n) =ᵐ[μ]
      fun x => H (x,t) := by
    filter_upwards [hgradient] with t ht
    exact ht
  have hHnorm : eLpNorm H p.q (μ.prod ν) = eLpNorm W p.q ν :=
    PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hHmeas W hHsections
  have hHmem : MemLp H p.q (volume.restrict U) := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [← hprod, hHnorm]
    exact hW.eLpNorm_lt_top
  have hEnergy : Integrable (fun z => ‖H z‖ ^ p.val)
      (volume.restrict U) := by
    simpa only [p.q_toReal] using
      (integrable_norm_rpow_iff hHmem.aestronglyMeasurable
        p.q_ne_zero p.q_lt_top.ne).mpr hHmem
  have hvalueFull : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((f t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t) := by
    filter_upwards [hvalue, ae_restrict_mem measurableSet_Ioi] with t ht htI
    simpa [f, htI] using ht
  have hgradientFull : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => H (x,t) := by
    filter_upwards [hgradient, ae_restrict_mem measurableSet_Ioi] with t ht htI
    simpa [f, htI] using ht
  refine ⟨H, hH, ?_, f, hf, ?_⟩
  · simpa [U] using hEnergy
  · filter_upwards [hvalueFull, hgradientFull] with t ht hg
    exact ⟨ht, hg⟩

/-- Uniform finite-horizon bounds give integrability and the same bound on the whole continuation. -/
theorem integral_gradient_le_of_horizon_bounds {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b C : ℝ)
    (hC : 0 ≤ C) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hGmeas : AEStronglyMeasurable G (volume.restrict (D ×ˢ Ioi b)))
    (hfinite : ∀ T, b < T →
      Integrable (fun y => ‖G y‖ ^ p.val)
        (volume.restrict (D ×ˢ Ioo b T)) ∧
      (∫ y in D ×ˢ Ioo b T, ‖G y‖ ^ p.val) ≤ C) :
    Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict (D ×ˢ Ioi b)) ∧
    (∫ y in D ×ˢ Ioi b, ‖G y‖ ^ p.val) ≤ C := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi b
  let Q : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun k => D ×ˢ Ioo b (b + (k : ℝ) + 1)
  let f : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (‖G y‖ ^ p.val)
  have hQΩ (k : ℕ) : Q k ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQm (k : ℕ) : MeasurableSet (Q k) := (hD.prod isOpen_Ioo).measurableSet
  have hΩm : MeasurableSet Ω := (hD.prod isOpen_Ioi).measurableSet
  have hQmono : Monotone Q := by
    intro i j hij z hz
    refine ⟨hz.1, hz.2.1, ?_⟩
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith [hz.2.2]
  have hcover : ∀ᵐ y ∂volume.restrict Ω, ∃ k, y ∈ Q k := by
    filter_upwards [ae_restrict_mem hΩm] with y hy
    obtain ⟨k, hk⟩ := exists_nat_gt (y.2 - b)
    refine ⟨k, hy.1, hy.2, ?_⟩
    linarith
  have hf : AEMeasurable f (volume.restrict Ω) := by
    have hpow : AEMeasurable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) :=
      ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hGmeas.norm).aemeasurable
    exact hpow.ennreal_ofReal
  have hfiniteLin (k : ℕ) :
      (∫⁻ y, f y ∂volume.restrict (Q k)) ≤ ENNReal.ofReal C := by
    have hk : b < b + (k : ℝ) + 1 := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    obtain ⟨hInt, hBound⟩ := hfinite (b + (k : ℝ) + 1) hk
    have hnonneg : ∀ᵐ y ∂volume.restrict (Q k), 0 ≤ ‖G y‖ ^ p.val :=
      Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _
    have hlin : (∫⁻ y, f y ∂volume.restrict (Q k)) =
        ENNReal.ofReal (∫ y in Q k, ‖G y‖ ^ p.val) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
    rw [hlin]
    exact ENNReal.ofReal_le_ofReal hBound
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun k => (Q k).indicator f
  have hqm (k : ℕ) : AEMeasurable (q k) (volume.restrict Ω) := hf.indicator (hQm k)
  have hqmono : ∀ y, Monotone (fun k => q k y) := by
    intro y i j hij
    by_cases hi : y ∈ Q i
    · have hj := hQmono hij hi
      simp [q, hi, hj]
    · simp only [q, Set.indicator_of_notMem hi]
      exact bot_le
  have hqeq : (fun y => ⨆ k, q k y) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [hcover] with y hy
    obtain ⟨k, hk⟩ := hy
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases hi : y ∈ Q i <;> simp [q, hi]
    · exact le_iSup_of_le k (by simp [q, hk])
  have hglobal : (∫⁻ y, f y ∂volume.restrict Ω) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ y, ⨆ k, q k y ∂volume.restrict Ω := lintegral_congr_ae hqeq.symm
      _ = ⨆ k, ∫⁻ y, q k y ∂volume.restrict Ω :=
        lintegral_iSup' hqm (Eventually.of_forall hqmono)
      _ = ⨆ k, ∫⁻ y, f y ∂volume.restrict (Q k) := by
        congr 1
        funext k
        rw [lintegral_indicator (hQm k), Measure.restrict_restrict_of_subset (hQΩ k)]
      _ ≤ ENNReal.ofReal C := iSup_le hfiniteLin
  have hnotTop : (∫⁻ y, f y ∂volume.restrict Ω) ≠ ⊤ :=
    ne_of_lt (hglobal.trans_lt ENNReal.ofReal_lt_top)
  have hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ ‖G y‖ ^ p.val :=
    Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hpowMeas : AEStronglyMeasurable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) :=
    (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hGmeas.norm
  have hInt := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top
    hpowMeas hnonneg hnotTop
  have hBound : (∫ y in Ω, ‖G y‖ ^ p.val) ≤ C := by
    have hlin := ofReal_integral_eq_lintegral_ofReal hInt hnonneg
    rw [← hlin] at hglobal
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hglobal
  exact ⟨hInt, hBound⟩

/-- The initial squared average tends to zero when the path vanishes almost everywhere on an initial strip. -/
theorem tendsto_initial_average_of_zero_initial_path {n : ℕ} (D : Set (PParabolic.Space n))
    (b b₀ : ℝ) (hb₀ : b < b₀) (u : PParabolic.Space n × ℝ → ℝ)
    (hstrip : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b b₀), u y = 0) :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ b + δ < b₀ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < b₀ - b by linarith)] with δ hδ
    rcases hδ with ⟨hδpos, hδtop⟩
    exact ⟨hδpos, by linarith⟩
  have heq : (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2)) =ᶠ[
        𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [hsmall] with δ hδ
    have hprodSubset : D ×ˢ Ioo b (b + δ) ⊆ D ×ˢ Ioo b b₀ := by
      rintro ⟨x,t⟩ ⟨hx, ht, htδ⟩
      exact ⟨hx, ht, lt_trans htδ hδ.2⟩
    let μ : Measure (PParabolic.Space n) := volume.restrict D
    let ν : Measure ℝ := volume.restrict (Ioo b (b + δ))
    have hμν : μ.prod ν = volume.restrict (D ×ˢ Ioo b (b + δ)) := by
      dsimp [μ, ν]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hzeroProd : ∀ᵐ z ∂μ.prod ν, u z = 0 := by
      rw [hμν]
      exact hstrip.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hprodSubset))
    have hzeroSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u (x,t) = 0 :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hzeroProd)
    have houter : ∫⁻ t in Ioo b (b + δ),
        ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hzeroSections] with t ht
      change (∫⁻ x, ENNReal.ofReal ((u (x,t))^2) ∂μ) = 0
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ht] with x hx
      simp [hx]
    simp [houter]
  exact (tendsto_congr' heq).2 tendsto_const_nhds

end PParabolic.GeneralReference

end
