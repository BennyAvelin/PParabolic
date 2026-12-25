/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Testing.CappedComparison
public import PParabolic.Existence.Evolution.HomogeneousSemigroup

import PParabolic.Equation.Weak.Testing.Range
import PParabolic.Supersolutions.Continuation.GoodSlices
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral

/-! # Homogeneous continuation trace comparison

A homogeneous continuation starting from the source trace is bounded above by
the source on almost every later slice, with the corresponding endpoint order
at actual good slices.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

private theorem posPart_eq_zero_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℝ 2 μ) : Lp.posPart f = 0 ↔ f ≤ 0 := by
  constructor
  · intro h
    have hzero : ∀ᵐ x ∂μ, (Lp.posPart f) x = 0 := by
      rw [h]
      exact Lp.coeFn_zero ℝ 2 μ
    have hle : ∀ᵐ x ∂μ, f x ≤ 0 := by
      filter_upwards [hzero, Lp.coeFn_posPart f] with x hz hp
      change (Lp.posPart f) x = 0 at hz
      change (Lp.posPart f) x = max (f x) 0 at hp
      rw [hp] at hz
      have hz' : max (f x) (0 : ℝ) = 0 := by simpa using hz
      exact max_eq_right_iff.mp hz'
    have hle' : (f : α → ℝ) ≤ᵐ[μ] (0 : Lp ℝ 2 μ) := by
      filter_upwards [hle, Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [hz]
      exact hx
    exact (Lp.coeFn_le f 0).mp hle'
  · intro h
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart f, (Lp.coeFn_le f 0).mpr h,
      Lp.coeFn_zero ℝ 2 μ] with x hp hle hz
    rw [hp, hz]
    rw [hz] at hle
    exact max_eq_right hle

private theorem nonposCone_convex {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : Convex ℝ {f : Lp ℝ 2 μ | f ≤ 0} := by
  letI : IsOrderedModule ℝ (Lp ℝ 2 μ) := Wiener.LocalEnergy.Weak.Testing.lp_isOrderedModule 2 μ
  intro f hf g hg a b ha hb hab
  calc
    a • f + b • g ≤ a • (0 : Lp ℝ 2 μ) + b • (0 : Lp ℝ 2 μ) :=
      add_le_add (smul_le_smul_of_nonneg_left hf ha) (smul_le_smul_of_nonneg_left hg hb)
    _ = 0 := by simp

private theorem nonposCone_closed {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : IsClosed {f : Lp ℝ 2 μ | f ≤ 0} := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hset : {f : Lp ℝ 2 μ | f ≤ 0} = {f | Lp.posPart f = 0} := by
    ext f
    exact (posPart_eq_zero_iff μ f).symm
  rw [hset]
  exact isClosed_singleton.preimage Lp.continuous_posPart

private def averageMeasure (h : ℝ) : Measure ℝ :=
  (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)

private theorem averageMeasure_probability {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (averageMeasure h) := by
  constructor
  simp only [averageMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hh)) ENNReal.ofReal_ne_top

private theorem integral_averageMeasure {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {h : ℝ} (hh : 0 < h) (f : ℝ → X) :
    (∫ s, f s ∂averageMeasure h) = h⁻¹ • ∫ s in Ioc 0 h, f s := by
  rw [averageMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hh.le]

private theorem tendsto_moving_average_continuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : ℝ → X) (hf : Continuous f) (t : ℝ) :
    Tendsto (fun h : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨d, hdpos, hclose⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (x := t)) η hη
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < d :=
    (eventually_lt_nhds hdpos).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [hsmall, hpos] with h hhd hh
  let μh := averageMeasure h
  haveI : IsProbabilityMeasure μh := averageMeasure_probability hh
  have hcontShift : Continuous (fun s : ℝ => f (t + s)) :=
    hf.comp (continuous_const.add continuous_id)
  have hcontDiff : Continuous (fun s : ℝ => f (t + s) - f t) :=
    hcontShift.sub continuous_const
  have hInt : Integrable (fun s => f (t + s)) μh := by
    have hIoc : IntegrableOn (fun s => f (t + s)) (Ioc 0 h) volume := by
      exact (hcontShift.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    change Integrable (fun s => f (t + s))
      ((ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h))
    exact hIoc.smul_measure (c := (ENNReal.ofReal h)⁻¹)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hh)))
  have hDiffInt : Integrable (fun s => f (t + s) - f t) μh :=
    hInt.sub (integrable_const (f t))
  have hNormInt : Integrable (fun s => ‖f (t + s) - f t‖) μh := hDiffInt.norm
  have hpoint : ∀ᵐ s ∂μh, ‖f (t + s) - f t‖ ≤ η := by
    have hIoc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) h),
        ‖f (t + s) - f t‖ ≤ η := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsclose : dist (t + s) t < d := by
        have hts : 0 < t + s - t := by linarith [hs.1]
        rw [Real.dist_eq, abs_of_pos hts]
        linarith [hs.2, hhd]
      have := hclose hsclose
      have : dist (f (t+s)) (f t) < η := by simpa using this
      exact le_of_lt (by simpa [dist_eq_norm] using this)
    change ∀ᵐ s ∂((ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)),
      ‖f (t + s) - f t‖ ≤ η
    exact Measure.ae_smul_measure hIoc ((ENNReal.ofReal h)⁻¹)
  have havgEq : PParabolic.Analysis.Internal.movingTimeAverage h f t =
      ∫ s, f (t + s) ∂μh := by
    rw [PParabolic.Analysis.Internal.movingTimeAverage,
      integral_averageMeasure hh]
  have hconst : (∫ _s, f t ∂μh) = f t := by
    rw [integral_const, measureReal_def]
    have hmu : μh Set.univ = 1 := measure_univ
    rw [hmu]
    simp
  have hdiffEq : PParabolic.Analysis.Internal.movingTimeAverage h f t - f t =
      ∫ s, f (t + s) - f t ∂μh := by
    calc
      _ = (∫ s, f (t + s) ∂μh) - ∫ _s, f t ∂μh := by rw [havgEq, hconst]
      _ = ∫ s, f (t + s) - f t ∂μh := (integral_sub hInt (integrable_const (f t))).symm
  have hnorm : ‖PParabolic.Analysis.Internal.movingTimeAverage h f t - f t‖ ≤ η := by
    rw [hdiffEq]
    calc
      ‖∫ s, f (t + s) - f t ∂μh‖ ≤ ∫ s, ‖f (t + s) - f t‖ ∂μh :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _s, η ∂μh := integral_mono_ae hNormInt (integrable_const η) hpoint
      _ = η := by
        rw [integral_const, measureReal_def]
        have hmu : μh Set.univ = 1 := measure_univ
        rw [hmu]
        simp
  have hdist : dist (PParabolic.Analysis.Internal.movingTimeAverage h f t) (f t) ≤ η := by
    simpa [dist_eq_norm] using hnorm
  exact lt_of_le_of_lt hdist (by dsimp [η]; linarith)

private theorem integral_sq_value {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    (∫ x, (f x) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [real_inner_self_eq_norm_sq]
      simp [Real.norm_eq_abs]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

private theorem integrable_sq_value {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    Integrable (fun x => (f x) ^ 2)
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  have hEq : (fun x => (f x) ^ 2) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      fun x => inner ℝ (f x) (f x) := by
    filter_upwards [] with x
    rw [real_inner_self_eq_norm_sq]
    simp [Real.norm_eq_abs]
  exact (integrable_congr hEq).2 (L2.integrable_inner f f)

private theorem trace_comparison_value_norm_bound {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (M : ℝ) (hM : 0 ≤ M)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      |f x| ≤ M) :
    ‖f‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure D.carrier).real Set.univ * M ^ 2 + 1 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hμtop : μ Set.univ < ∞ := by
    change (volume.restrict D.carrier) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact D.geometry.2.2.1.measure_lt_top
  letI : IsFiniteMeasure μ := ⟨hμtop⟩
  have hInt := integrable_sq_value D f
  have hsq : (fun x => (f x) ^ 2) ≤ᵐ[μ] fun _ => M ^ 2 := by
    filter_upwards [hf] with x hx
    calc
      (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx)
          (add_nonneg hM (abs_nonneg (f x)))]
  have hmono := integral_mono_ae hInt (integrable_const (M ^ 2)) hsq
  have hnormSq : ‖f‖ ^ 2 ≤ μ.real Set.univ * M ^ 2 := by
    rw [← integral_sq_value D f]
    simpa [μ, PParabolic.FunctionSpaces.spatialMeasure,
      MeasureTheory.integral_const, smul_eq_mul] using hmono
  have hK : 0 ≤ μ.real Set.univ * M ^ 2 := by positivity
  nlinarith [sq_nonneg (‖f‖ - (μ.real Set.univ * M ^ 2 + 1))]

private theorem source_sq_integrable {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ T M : ℝ} (hbτ : b < τ) (hτT : τ < T)
    (hM : 0 ≤ M) (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t))
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hgw : ((w τ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,τ))
    (hgu : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,τ)) :
    Integrable (fun t => ∫ x, (u (x,t) - u (x,τ)) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
      (volume.restrict (Ioo τ T)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo τ T),
      Integrable (fun x => (u (x,t) - u (x,τ)) ^ 2)
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.isEnergyExponent_iff n p).1
      (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
  let J : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D.carrier :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpLow).comp
      (ContinuousLinearEquiv.toContinuousLinearMap
        ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
          (hn := hn) (p := p) (ho := D.geometry.1)
          (hb := D.geometry.2.2.1)).symm))
  have hclassValue (z : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) :
      (J z : PParabolic.Space n → ℝ) =ᵐ[μ] (z.val.fst : PParabolic.Space n → ℝ) := by
    have h := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpLow
      ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := D.geometry.1)
        (hb := D.geometry.2.2.1)).symm z)
    simpa [J,
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass] using h
  let wExt : ℝ → PParabolic.SobolevZero p D.geometry.1 :=
    Set.indicator (Ioo b T) w
  have hwExt : MemLp wExt p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hw
  let a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t => J (wExt t)
  have ha : MemLp a p.q volume := by
    simpa only [a, Function.comp_def] using J.comp_memLp' hwExt
  have hprofile : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (a t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => u (x,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwvalue] with t htI hvalue
    have h := (hclassValue (w t)).trans hvalue
    simpa [a, wExt, Set.indicator_of_mem htI] using h
  have hcenter : (a τ : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => u (x,τ) := by
    have h := (hclassValue (w τ)).trans hgw
    have hτmem : τ ∈ Ioo b T := ⟨hbτ, hτT⟩
    simpa [a, wExt, Set.indicator_of_mem hτmem] using h
  have hboundSlices :=
    PParabolic.Supersolutions.Internal.Continuation.ae_timeSlices_mem_Icc_of_ae D b T M u hbound
  let C : ℝ := μ.real Set.univ * M ^ 2 + 1
  have hC : 0 ≤ C := by positivity
  have hprofileNorm : ∀ᵐ t ∂volume.restrict (Ioo b T), ‖a t‖ ≤ C := by
    filter_upwards [hboundSlices, hprofile] with t ht hval
    apply trace_comparison_value_norm_bound D M hM (a t)
    filter_upwards [ht, hval] with x hx heq
    rw [heq]
    exact abs_le.mpr ⟨(neg_nonpos.mpr hM).trans hx.1, hx.2⟩
  have hcenterG : (a τ : PParabolic.Space n → ℝ) =ᵐ[μ] g := hcenter.trans hgu.symm
  have hcenterNorm : ‖a τ‖ ≤ C := by
    apply trace_comparison_value_norm_bound D M hM (a τ)
    filter_upwards [hcenterG, hgbound] with x hx hg
    rw [hx]
    exact abs_le.mpr ⟨(neg_nonpos.mpr hM).trans hg.1, hg.2⟩
  let F : ℝ → ℝ := fun t => ∫ x, (u (x,t) - u (x,τ)) ^ 2 ∂μ
  let N : ℝ → ℝ := fun t => ‖a t - a τ‖ ^ 2
  have hprofileτ : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      (a t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => u (x,t) := by
    have hsubset : Ioo τ T ⊆ Ioo b T := fun t ht =>
      ⟨lt_trans hbτ ht.1, ht.2⟩
    exact hprofile.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsubset))
  have hFN : F =ᵐ[volume.restrict (Ioo τ T)] N := by
    filter_upwards [hprofileτ] with t ht
    have hspace : (fun x => u (x,t) - u (x,τ)) =ᵐ[μ]
        fun x => (a t - a τ) x := by
      filter_upwards [ht, hcenter, Lp.coeFn_sub (a t) (a τ)] with x hxt hxτ hsub
      calc
        u (x,t) - u (x,τ) = (a t) x - (a τ) x := by rw [← hxt, ← hxτ]
        _ = (a t - a τ) x := hsub.symm
    have hsq : (fun x => (u (x,t) - u (x,τ)) ^ 2) =ᵐ[μ]
        fun x => ((a t - a τ) x) ^ 2 := by
      filter_upwards [hspace] with x hx
      rw [hx]
    calc
      F t = ∫ x, ((a t - a τ) x) ^ 2 ∂μ := integral_congr_ae hsq
      _ = ‖a t - a τ‖ ^ 2 := integral_sq_value D (a t - a τ)
  have haI : AEStronglyMeasurable a (volume.restrict (Ioo τ T)) :=
    (ha.restrict (Ioo τ T)).aestronglyMeasurable
  have hdiff : AEStronglyMeasurable (fun t => a t - a τ)
      (volume.restrict (Ioo τ T)) := haI.sub (by fun_prop)
  have hNmeas : AEStronglyMeasurable N (volume.restrict (Ioo τ T)) := by
    simpa [N] using (continuous_norm.pow 2).comp_aestronglyMeasurable hdiff
  have hNbound : ∀ᵐ t ∂volume.restrict (Ioo τ T), ‖N t‖ ≤ (2 * C) ^ 2 := by
    have hprofileNormτ : ∀ᵐ t ∂volume.restrict (Ioo τ T), ‖a t‖ ≤ C := by
      have hsubset : Ioo τ T ⊆ Ioo b T := fun t ht =>
        ⟨lt_trans hbτ ht.1, ht.2⟩
      exact hprofileNorm.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hsubset))
    filter_upwards [hprofileNormτ] with t ht
    have hdiffNorm : ‖a t - a τ‖ ≤ 2 * C := by
      calc
        ‖a t - a τ‖ ≤ ‖a t‖ + ‖a τ‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add ht hcenterNorm
        _ = 2 * C := by ring
    have hsq : ‖a t - a τ‖ ^ 2 ≤ (2 * C) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hdiffNorm
    change |‖a t - a τ‖ ^ 2| ≤ (2 * C) ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq
  have hNint : Integrable N (volume.restrict (Ioo τ T)) :=
    (integrable_const ((2 * C) ^ 2)).mono' hNmeas hNbound
  have hFint : Integrable F (volume.restrict (Ioo τ T)) :=
    (integrable_congr hFN).2 hNint
  have hFsec : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      Integrable (fun x => (u (x,t) - u (x,τ)) ^ 2) μ := by
    filter_upwards [hprofileτ] with t ht
    have hspace : (fun x => u (x,t) - u (x,τ)) =ᵐ[μ]
        fun x => (a t - a τ) x := by
      filter_upwards [ht, hcenter, Lp.coeFn_sub (a t) (a τ)] with x hxt hxτ hsub
      calc
        u (x,t) - u (x,τ) = (a t) x - (a τ) x := by rw [← hxt, ← hxτ]
        _ = (a t - a τ) x := hsub.symm
    have hsq : (fun x => (u (x,t) - u (x,τ)) ^ 2) =ᵐ[μ]
        fun x => ((a t - a τ) x) ^ 2 := by
      filter_upwards [hspace] with x hx
      rw [hx]
    exact (integrable_congr hsq).2 (integrable_sq_value D (a t - a τ))
  exact ⟨hFint, hFsec⟩

private theorem cap_energy_le_two_squares {a b : ℝ} :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (a - b)
      ≤ a ^ 2 + b ^ 2 := by
  have hc := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic
    (show 0 ≤ (1 : ℝ) by norm_num) (a - b)
  have hmax : max (a - b) 0 ≤ |a| + |b| := by
    apply max_le
    · linarith [le_abs_self a, neg_le_abs b]
    · positivity
  have hsq : (max (a - b) 0) ^ 2 ≤ (|a| + |b|) ^ 2 :=
    (sq_le_sq₀ (le_max_right _ _) (by positivity)).2 hmax
  have hsum : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith

private theorem bottom_cap_average_of_data
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ T : ℝ} (hbτ : b < τ) (hτT : τ < T)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgu : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,τ))
    (F : ℝ → ℝ)
    (hFdef : ∀ t, F t = ∫ x, (u (x,t) - u (x,τ)) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
    (hFint : Integrable F (volume.restrict (Ioo τ T)))
    (hFsec : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      Integrable (fun x => (u (x,t) - u (x,τ)) ^ 2)
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
    (hMS : Tendsto (fun δ : ℝ => δ⁻¹ *
      ∫ t in Ioo τ (τ + δ), F t ∂volume.restrict (Ioo b T))
      (𝓝[>] 0) (𝓝 0))
    (V : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hVτ : V τ = g) (hVcont : Continuous V)
    (hvV : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      (V t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => v (x,t))
    (Kdiff Fdiff : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hdist : PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier τ T 1
      (fun y => v y - u y) Kdiff Fdiff R) :
    PParabolic.Equation.LocalEnergy.Weak.BottomCapAverage D.carrier τ T 1
      (fun y => v y - u y) := by
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := volume.restrict (Ioo τ T)
  let cap : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v y - u y)
  let E : ℝ → ℝ := fun t => ∫ x, cap (x,t) ∂μD
  have hEi : Integrable cap
      ((volume.restrict D.carrier).prod (volume.restrict (Ioo τ T))) := by
    change Integrable cap
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ T)
    exact hdist.1
  have hEint : Integrable E μT := by
    dsimp [E, cap]
    exact hEi.integral_prod_right
  have hcapSlices : ∀ᵐ t ∂μT, Integrable (fun x => cap (x,t)) μD :=
    hEi.prod_left_ae
  let J : ℝ → Set ℝ := fun δ => Ioo τ (τ + δ)
  change Tendsto (fun δ : ℝ => δ⁻¹ *
    (∫ t in J δ, E t ∂volume.restrict (Ioo τ T)))
    (𝓝[>] 0) (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hVcontAt := hVcont.continuousAt (x := τ)
  obtain ⟨d, hdpos, hclose⟩ := Metric.continuousAt_iff.mp hVcontAt
    (Real.sqrt η) (Real.sqrt_pos.mpr hη)
  have hsourceEvent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      δ⁻¹ * (∫ t in J δ, F t ∂volume.restrict (Ioo b T)) < η :=
    hMS.eventually (Iio_mem_nhds hη)
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      δ < min d (T - τ) :=
    (eventually_lt_nhds (lt_min hdpos (sub_pos.mpr hτT))).filter_mono
      nhdsWithin_le_nhds
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hsourceEvent, hδsmall, hδpos] with δ hsource hsmall hδ
  have hδd : δ < d := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hδT : δ < T - τ := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hJsubsetτ : J δ ⊆ Ioo τ T := by
    intro t ht
    exact ⟨ht.1, by dsimp [J] at ht; linarith [ht.2, hδT]⟩
  have hJsubsetb : J δ ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_trans hbτ (by dsimp [J] at ht; exact ht.1),
      by dsimp [J] at ht; linarith [ht.2, hδT]⟩
  let μJ := volume.restrict (J δ)
  have hcapJ : Integrable E μJ :=
    hEint.mono_measure (Measure.restrict_mono_set volume hJsubsetτ)
  have hFJ : Integrable F μJ :=
    hFint.mono_measure (Measure.restrict_mono_set volume hJsubsetτ)
  have hcapBound : ∀ᵐ t ∂μJ, E t ≤ F t + η := by
    have hcapSecJ := hcapSlices.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hJsubsetτ))
    have hFsecJ := hFsec.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hJsubsetτ))
    have hvVJ := hvV.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hJsubsetτ))
    filter_upwards [hcapSecJ, hFsecJ, hvVJ, ae_restrict_mem measurableSet_Ioo]
      with t hcapIt hFIt hv htime
    have htJ : t ∈ J δ := by simpa [μJ] using htime
    have hVclose : dist t τ < d := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htJ.1.le)]
      dsimp [J] at htJ
      linarith [htJ.2, hδd]
    have hclose' := hclose hVclose
    rw [hVτ, dist_eq_norm] at hclose'
    have hVsmall : ‖V t - g‖ ^ 2 < η := by
      have hnorm : ‖V t - g‖ < Real.sqrt η := by simpa [dist_eq_norm] using hclose'
      nlinarith [Real.sq_sqrt hη.le, norm_nonneg (V t - g), Real.sqrt_nonneg η]
    have hVint : Integrable (fun x => ((V t - g) x) ^ 2) μD :=
      integrable_sq_value D (V t - g)
    have hvspace : (fun x => v (x,t) - g x) =ᵐ[μD]
        fun x => ((V t - g) x) := by
      filter_upwards [hv, Lp.coeFn_sub (V t) g] with x hvx hsub
      calc
        v (x,t) - g x = (V t) x - g x := by rw [← hvx]
        _ = ((V t - g) x) := hsub.symm
    have hvSqInt : Integrable (fun x => (v (x,t) - g x) ^ 2) μD :=
      (integrable_congr (by
        filter_upwards [hvspace] with x hx
        rw [hx])).2 hVint
    have huSpace : (fun x => u (x,t) - g x) =ᵐ[μD]
        fun x => u (x,t) - u (x,τ) := by
      filter_upwards [hgu] with x hx
      rw [hx]
    have huSqInt : Integrable (fun x => (u (x,t) - g x) ^ 2) μD :=
      (integrable_congr (by
        filter_upwards [huSpace] with x hx
        rw [hx])).2 hFIt
    have hpoint : ∀ᵐ x ∂μD, cap (x,t) ≤
        (v (x,t) - g x) ^ 2 + (u (x,t) - g x) ^ 2 := by
      filter_upwards [] with x
      simpa [cap] using cap_energy_le_two_squares
        (a := v (x,t) - g x) (b := u (x,t) - g x)
    have hmono := integral_mono_ae hcapIt (hvSqInt.add huSqInt) hpoint
    have hvIntEq : (∫ x, (v (x,t) - g x) ^ 2 ∂μD) = ‖V t - g‖ ^ 2 := by
      calc
        _ = ∫ x, ((V t - g) x) ^ 2 ∂μD :=
          integral_congr_ae (by
            filter_upwards [hvspace] with x hx
            rw [hx])
        _ = ‖V t - g‖ ^ 2 := integral_sq_value D (V t - g)
    have huIntEq : (∫ x, (u (x,t) - g x) ^ 2 ∂μD) = F t := by
      rw [hFdef]
      exact integral_congr_ae (by
        filter_upwards [huSpace] with x hx
        rw [hx])
    dsimp [E] at hmono
    rw [integral_add hvSqInt huSqInt, hvIntEq, huIntEq] at hmono
    linarith
  have hRhsJ : Integrable (fun t => F t + η) μJ :=
    hFJ.add (integrable_const η)
  have hmono := integral_mono_ae hcapJ hRhsJ hcapBound
  have hcapSet : (∫ t in J δ, E t ∂volume.restrict (Ioo τ T)) =
      ∫ t, E t ∂μJ := by
    have hrestrict : (volume.restrict (Ioo τ T)).restrict (J δ) =
        volume.restrict (J δ) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hJsubsetτ]
    change ∫ t, E t ∂(volume.restrict (Ioo τ T)).restrict (J δ) = _
    rw [hrestrict]
  have hFSet : (∫ t in J δ, F t ∂volume.restrict (Ioo b T)) =
      ∫ t, F t ∂μJ := by
    have hrestrict : (volume.restrict (Ioo b T)).restrict (J δ) =
        volume.restrict (J δ) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hJsubsetb]
    change ∫ t, F t ∂(volume.restrict (Ioo b T)).restrict (J δ) = _
    rw [hrestrict]
  have hmeasureJ : (μJ Set.univ).toReal = δ := by
    simp [μJ, J, hδ.le]
  have hsum := calc
      (∫ t, E t ∂μJ) ≤ ∫ t, (F t + η) ∂μJ := hmono
      _ = (∫ t, F t ∂μJ) + η * δ := by
        rw [integral_add hFJ (integrable_const η), integral_const,
          measureReal_def, hmeasureJ, smul_eq_mul]
        ring
  have hcapavg : δ⁻¹ *
      (∫ t in J δ, E t ∂volume.restrict (Ioo τ T)) ≤
        δ⁻¹ * (∫ t in J δ, F t ∂volume.restrict (Ioo b T)) + η := by
    have hsum' := hsum
    rw [← hcapSet, ← hFSet] at hsum'
    have hmul := mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr hδ.le)
    calc
      _ ≤ δ⁻¹ * ((∫ t in J δ, F t ∂volume.restrict (Ioo b T)) + η * δ) := hmul
      _ = δ⁻¹ * (∫ t, F t ∂μJ) + η := by
        rw [hFSet]
        field_simp [ne_of_gt hδ]
      _ = δ⁻¹ * (∫ t in J δ, F t ∂volume.restrict (Ioo b T)) + η := by rw [← hFSet]
  have hcapnonneg : 0 ≤ δ⁻¹ *
      (∫ t in J δ, E t ∂volume.restrict (Ioo τ T)) := by
    apply mul_nonneg (inv_nonneg.mpr hδ.le)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [E]
    exact integral_nonneg fun x =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg
        (by norm_num) _
  have hsmallavg : δ⁻¹ *
      (∫ t in J δ, F t ∂volume.restrict (Ioo b T)) + η < ε := by
    dsimp [η] at hsource ⊢
    linarith
  have hlt : δ⁻¹ *
      (∫ t in J δ, E t ∂volume.restrict (Ioo τ T)) < ε := by
    exact hcapavg.trans_lt hsmallavg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hcapnonneg]
  exact hlt

private theorem forward_average_preserves_nonpos
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : ℝ → Lp ℝ 2 μ} {h t : ℝ} (hh : 0 < h)
    (horder : ∀ᵐ s ∂averageMeasure h, f (t + s) ≤ 0)
    (hfi : Integrable (fun s => f (t + s)) (averageMeasure h)) :
    PParabolic.Analysis.Internal.movingTimeAverage h f t ≤ 0 := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : IsProbabilityMeasure (averageMeasure h) :=
    averageMeasure_probability hh
  let S : Set (Lp ℝ 2 μ) := {z | z ≤ 0}
  have hmem : (∫ s, f (t + s) ∂averageMeasure h) ∈ S := by
    apply (nonposCone_convex μ).integral_mem (nonposCone_closed μ)
    · exact horder
    · exact hfi
  change h⁻¹ • ∫ s in Ioc 0 h, f (t + s) ≤ 0
  rw [← integral_averageMeasure hh (fun s => f (t + s))]
  simpa [S] using hmem

private theorem endpoint_order_of_averages
    {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ T : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (J : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hJclass : ∀ z : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
      (J z : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (z.val.fst : PParabolic.Space n → ℝ))
    (V : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hVcont : Continuous V)
    (horder : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      V t ≤ J ((Set.indicator (Ioo b T) w) t))
    (σ : ℝ) (hτσ : τ < σ) (hσT : σ < T)
    (hactual : ((w σ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      fun x => u (x,σ))
    (havg : Tendsto
      (fun δ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage δ
        (Set.indicator (Ioo b T) w) σ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (w σ))) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      V σ x ≤ u (x,σ) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let wExt : ℝ → PParabolic.SobolevZero p D.geometry.1 :=
    Set.indicator (Ioo b T) w
  let a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t => J (wExt t)
  let f : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t => V t - a t
  have hwExt : MemLp wExt p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hw
  have hJactual : (J (w σ) : PParabolic.Space n → ℝ) =ᵐ[μ]
      fun x => u (x,σ) := (hJclass (w σ)).trans hactual
  have ha : MemLp a p.q volume := by
    simpa only [a, Function.comp_def] using J.comp_memLp' hwExt
  have hDiffOrder : ∀ᵐ t ∂volume.restrict (Ioo τ T), f t ≤ 0 := by
    filter_upwards [horder] with t ht
    exact sub_nonpos.mpr ht
  have hglobal : ∀ᵐ t ∂volume, t ∈ Ioo τ T → f t ≤ 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp hDiffOrder
  have htranslated : ∀ᵐ s ∂volume, σ + s ∈ Ioo τ T → f (σ + s) ≤ 0 :=
    (measurePreserving_add_left volume σ).quasiMeasurePreserving.ae hglobal
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  haveI : IsOrderedModule ℝ (PParabolic.FunctionSpaces.ValueLp D.carrier) :=
    Wiener.LocalEnergy.Weak.Testing.lp_isOrderedModule 2 μ
  have hlimV := tendsto_moving_average_continuous V hVcont σ
  have hlimW : Tendsto
      (fun δ : ℝ => J (PParabolic.Analysis.Internal.movingTimeAverage δ wExt σ))
      (𝓝[>] (0 : ℝ)) (𝓝 (J (w σ))) := by
    convert J.continuous.continuousAt.tendsto.comp havg using 1
    ext δ
    rfl
  have hlim : Tendsto (fun δ : ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage δ f σ)
      (𝓝[>] (0 : ℝ)) (𝓝 (V σ - J (w σ))) := by
    have hlim' := hlimV.sub hlimW
    apply hlim'.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hVshift : Continuous (fun s : ℝ => V (σ + s)) :=
      hVcont.comp (continuous_const.add continuous_id)
    have hVint : IntegrableOn (fun s : ℝ => V (σ + s)) (Ioc 0 δ) volume :=
      (hVshift.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have haint : IntegrableOn (fun s : ℝ => a (σ + s)) (Ioc 0 δ) volume :=
      PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p ha δ σ
    have hsubavg : PParabolic.Analysis.Internal.movingTimeAverage δ f σ =
        PParabolic.Analysis.Internal.movingTimeAverage δ V σ -
          PParabolic.Analysis.Internal.movingTimeAverage δ a σ := by
      rw [PParabolic.Analysis.Internal.movingTimeAverage,
        PParabolic.Analysis.Internal.movingTimeAverage,
        PParabolic.Analysis.Internal.movingTimeAverage]
      simp only [f, integral_sub hVint haint, smul_sub]
    have hmap := @PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage
      (PParabolic.SobolevZero p D.geometry.1)
      (PParabolic.FunctionSpaces.ValueLp D.carrier)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      p wExt hwExt J δ σ
    have hmap' : J (PParabolic.Analysis.Internal.movingTimeAverage δ wExt σ) =
        PParabolic.Analysis.Internal.movingTimeAverage δ a σ := by
      simpa [a, wExt, Function.comp_def] using hmap
    rw [hsubavg, ← hmap']
  let S : Set (PParabolic.FunctionSpaces.ValueLp D.carrier) := {z | z ≤ 0}
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      PParabolic.Analysis.Internal.movingTimeAverage δ f σ ∈ S := by
    have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < T - σ :=
      (eventually_lt_nhds (sub_pos.mpr hσT)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hδpos, hδsmall] with δ hδ hsmall
    have htranslatedIoc : ∀ᵐ s ∂volume.restrict (Ioc 0 δ),
        σ + s ∈ Ioo τ T → f (σ + s) ≤ 0 := by
      apply (ae_restrict_iff' measurableSet_Ioc).2
      filter_upwards [htranslated] with s hs
      intro _
      exact hs
    have hlocal : ∀ᵐ s ∂volume.restrict (Ioc 0 δ), f (σ + s) ≤ 0 := by
      filter_upwards [htranslatedIoc, ae_restrict_mem measurableSet_Ioc] with s hs hsI
      apply hs
      constructor
      · linarith [hsI.1, hτσ]
      · linarith [hsI.2, hsmall]
    have hlocal' : ∀ᵐ s ∂averageMeasure δ, f (σ + s) ≤ 0 := by
      change ∀ᵐ s ∂((ENNReal.ofReal δ)⁻¹ • volume.restrict (Ioc 0 δ)),
        f (σ + s) ≤ 0
      exact Measure.ae_smul_measure hlocal ((ENNReal.ofReal δ)⁻¹)
    have hVshift : Continuous (fun s : ℝ => V (σ + s)) :=
      hVcont.comp (continuous_const.add continuous_id)
    have hVint : IntegrableOn (fun s : ℝ => V (σ + s)) (Ioc 0 δ) volume :=
      (hVshift.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have haint : IntegrableOn (fun s : ℝ => a (σ + s)) (Ioc 0 δ) volume :=
      PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p ha δ σ
    have hfi0 : IntegrableOn (fun s : ℝ => f (σ + s)) (Ioc 0 δ) volume := by
      change IntegrableOn (fun s : ℝ => V (σ + s) - a (σ + s)) (Ioc 0 δ) volume
      exact hVint.sub haint
    have hfi : Integrable (fun s : ℝ => f (σ + s)) (averageMeasure δ) := by
      change Integrable (fun s : ℝ => f (σ + s))
        ((ENNReal.ofReal δ)⁻¹ • volume.restrict (Ioc 0 δ))
      exact hfi0.smul_measure (c := (ENNReal.ofReal δ)⁻¹)
        (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)))
    have hnonpos := forward_average_preserves_nonpos μ hδ hlocal' hfi
    simpa [S, f] using hnonpos
  have hclosed := nonposCone_closed μ
  have hlimitMem := hclosed.mem_of_tendsto hlim hnear
  have hlimit : V σ - J (w σ) ≤ 0 := by simpa [S] using hlimitMem
  have hLpAE : ∀ᵐ x ∂μ, (V σ - J (w σ)) x ≤ 0 := by
    have h := (Lp.coeFn_le (V σ - J (w σ)) 0).mpr hlimit
    filter_upwards [h, Lp.coeFn_zero ℝ 2 μ] with x hx hz
    rw [hz] at hx
    exact hx
  have hlimitAE : ∀ᵐ x ∂μ, V σ x - J (w σ) x ≤ 0 := by
    filter_upwards [hLpAE, Lp.coeFn_sub (V σ) (J (w σ))] with x hx hsub
    rw [hsub] at hx
    exact hx
  filter_upwards [hlimitAE, hJactual] with x hx hJx
  linarith

/-- The fixed homogeneous continuation is below the source for almost every time and
space point, and at each later actual good slice.
-/
theorem homogeneous_ray_le_supersolution_on_good_slice
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ T M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => u (x,t))
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hgw : ((w τ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,τ))
    (hgu : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,τ))
    (hMS : Tendsto (fun δ : ℝ => δ⁻¹ *
      ∫ t in Ioo τ (τ + δ),
        (∫ x, (u (x,t) - u (x,τ)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
        ∂volume.restrict (Ioo b T)) (𝓝[>] 0) (𝓝 0))
    (V : Set.Ici τ → PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hVτ : V ⟨τ, Set.mem_Ici.mpr le_rfl⟩ = g) (hVcont : Continuous V)
    (v : PParabolic.Space n × ℝ → ℝ)
    (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfinite : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      (fun x => v (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g T hτT
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hVpath : ∀ t : PParabolic.FunctionSpaces.Evolution.Time τ T,
      V ⟨t.val, le_of_lt t.property.1⟩ =
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g T hτT
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hdist : PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier τ T 1
      (fun y => v y - u y) (fun y => K y - G y)
      (fun y => PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y))
      (fun _ => 0)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g T hτT
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x ≤ u (x,t.val)) ∧
    (∀ (σ : ℝ) (_hτσ : τ < σ) (_hσT : σ < T)
      (_hactual : ((w σ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,σ))
      (_havg : Tendsto (fun δ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage δ
        (Set.indicator (Ioo b T) w) σ) (𝓝[>] 0)
        (𝓝 (w σ))),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        V ⟨σ, le_of_lt _hτσ⟩ x ≤ u (x,σ)) := by
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := volume.restrict (Ioo τ T)
  let Vray : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier :=
    fun t => V ⟨max τ t, le_max_left τ t⟩
  have hVraycont : Continuous Vray := by
    apply hVcont.comp
    exact Continuous.subtype_mk (continuous_const.max continuous_id)
      (fun t => le_max_left τ t)
  have hVrayτ : Vray τ = g := by simp [Vray, hVτ]
  have hVpathRaw (t : PParabolic.FunctionSpaces.Evolution.Time τ T) :
      Vray t.val =
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g T hτT
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    have ht : τ ≤ t.val := le_of_lt t.property.1
    have heq : (⟨max τ t.val, le_max_left τ t.val⟩ : Set.Ici τ) =
        ⟨t.val, ht⟩ := by
      apply Subtype.ext
      exact max_eq_right ht
    change V ⟨max τ t.val, le_max_left τ t.val⟩ = _
    rw [heq]
    exact hVpath t
  have hVsourceTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      (Vray t.val : PParabolic.Space n → ℝ) =ᵐ[μD] fun x => v (x,t.val) := by
    filter_upwards [hfinite] with t hfinite_t
    exact (Lp.ext_iff.mp (hVpathRaw t)).trans hfinite_t.symm
  have hVsource : ∀ᵐ t ∂μT,
      (Vray t : PParabolic.Space n → ℝ) =ᵐ[μD] fun x => v (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hVsourceTime
  let F : ℝ → ℝ := fun t =>
    ∫ x, (u (x,t) - u (x,τ)) ^ 2 ∂μD
  have hsourceSq := source_sq_integrable hn p hp D hbτ hτT hM u hbound
    w hw hwvalue g hgbound hgw hgu
  have hbottom := bottom_cap_average_of_data D hbτ hτT u v g hgu F
    (fun _ => rfl) hsourceSq.1 hsourceSq.2 hMS Vray hVrayτ hVraycont hVsource
    (fun y => K y - G y)
    (fun y => PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y))
    (fun _ => 0) hdist
  have hflux : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier τ T,
      0 ≤ inner ℝ
        (PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y))
        (if 0 < v y - u y ∧ v y - u y < 1 then K y - G y else 0) := by
    filter_upwards [] with y
    by_cases hq : u y < v y ∧ v y - u y < 1
    · simpa [hq] using PParabolic.Equation.Internal.pFlux_monotone p (K y) (G y)
    · simp [hq]
  have hresidual : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier τ T, (0 : ℝ) ≤ 0 := Filter.Eventually.of_forall fun _ => le_rfl
  have hcompare := PParabolic.Equation.LocalEnergy.Weak.ae_nonpos_of_signedCapDistribution
    D.carrier hτT (by norm_num : (0 : ℝ) < 1)
    (fun y => v y - u y) (fun y => K y - G y)
    (fun y => PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y))
    (fun _ => 0) hdist hbottom hresidual hflux
  have hcompareSwap : ∀ᵐ z ∂μT.prod μD,
      v (z.2,z.1) - u (z.2,z.1) ≤ 0 := by
    have hcompareProd : ∀ᵐ z ∂μD.prod μT, v z - u z ≤ 0 := hcompare
    have hswap := Measure.measurePreserving_swap (μ := μT) (ν := μD)
    exact hswap.quasiMeasurePreserving.ae hcompareProd
  have hcompareSections := Measure.ae_ae_of_ae_prod hcompareSwap
  have horderReal : ∀ᵐ t ∂μT, ∀ᵐ x ∂μD, v (x,t) ≤ u (x,t) := by
    filter_upwards [hcompareSections] with t ht
    filter_upwards [ht] with x hx
    exact sub_nonpos.mp hx
  have horderTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂μD, v (x,t.val) ≤ u (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr horderReal
  have hfirst : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂μD,
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g T hτT
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x ≤ u (x,t.val) := by
    filter_upwards [horderTime, hfinite] with t horder_t hfinite_t
    filter_upwards [horder_t, hfinite_t] with x horder_x hfinite_x
    rw [← hfinite_x]
    exact horder_x
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.isEnergyExponent_iff n p).1
      (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
  let J : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D.carrier :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpLow).comp
      (ContinuousLinearEquiv.toContinuousLinearMap
        ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
          (hn := hn) (p := p) (ho := D.geometry.1)
          (hb := D.geometry.2.2.1)).symm))
  have hJclass (z : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) :
      (J z : PParabolic.Space n → ℝ) =ᵐ[μD] (z.val.fst : PParabolic.Space n → ℝ) := by
    have h := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpLow
      ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := D.geometry.1)
        (hb := D.geometry.2.2.1)).symm z)
    simpa [J,
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass] using h
  let wExt : ℝ → PParabolic.SobolevZero p D.geometry.1 :=
    Set.indicator (Ioo b T) w
  let a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t => J (wExt t)
  have ha : MemLp a p.q volume := by
    have hwExt : MemLp wExt p.q volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hw
    simpa only [a, Function.comp_def] using J.comp_memLp' hwExt
  have hprofile : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (a t : PParabolic.Space n → ℝ) =ᵐ[μD] fun x => u (x,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwvalue] with t ht hvalue
    have h := (hJclass (w t)).trans hvalue
    simpa [a, wExt, Set.indicator_of_mem ht] using h
  have hprofileτ : ∀ᵐ t ∂μT,
      (a t : PParabolic.Space n → ℝ) =ᵐ[μD] fun x => u (x,t) := by
    have hsubset : Ioo τ T ⊆ Ioo b T := fun t ht =>
      ⟨lt_trans hbτ ht.1, ht.2⟩
    exact hprofile.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsubset))
  have horderLp : ∀ᵐ t ∂μT, Vray t ≤ a t := by
    filter_upwards [hVsource, horderReal, hprofileτ] with t hVt hot hprofilet
    have hpoint : (Vray t : PParabolic.Space n → ℝ) ≤ᵐ[μD]
        (a t : PParabolic.Space n → ℝ) := by
      filter_upwards [hVt, hprofilet, hot] with x hVx hax hox
      calc
        Vray t x = v (x,t) := hVx
        _ ≤ u (x,t) := hox
        _ = a t x := hax.symm
    exact (Lp.coeFn_le (Vray t) (a t)).mp hpoint
  refine ⟨hfirst, ?_⟩
  intro σ hτσ hσT hactual havg
  have hendpoint := endpoint_order_of_averages p D u w hw J hJclass
    Vray hVraycont horderLp σ hτσ hσT hactual havg
  have hVeq : Vray σ = V ⟨σ, le_of_lt hτσ⟩ := by
    apply congrArg V
    apply Subtype.ext
    simp [max_eq_right (le_of_lt hτσ)]
  simpa [hVeq] using hendpoint
