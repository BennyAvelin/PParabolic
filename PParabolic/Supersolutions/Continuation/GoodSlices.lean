/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Equation.Weak.Testing.Steklov
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Good slices for supersolution continuation

Select actual interior time slices with energy and trace convergence.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

/-- The source’s literal half-squared spatial value at time `t`. -/
def sliceEnergy {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) *
    ∫⁻ x, ENNReal.ofReal ((u (x, t)) ^ 2)
      ∂volume.restrict D.carrier

/-- The literal essential supremum of the source’s half-squared spatial energy on the
old time interval.
-/
def essSupSliceEnergy {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (u : PParabolic.Space n × ℝ → ℝ)
    (b T : ℝ) : ℝ≥0∞ :=
  essSup (sliceEnergy D u) (volume.restrict (Ioo b T))

private theorem integral_sq_lp {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    (∫ x, (f x) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
      ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (f x) ^ 2 = inner ℝ (f x) (f x)
        rw [real_inner_self_eq_norm_sq]
        simp [Real.norm_eq_abs]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

private theorem integrable_sq_lp {n : ℕ}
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

private theorem slice_energy_eq_value {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hfu : (f : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) :
    ENNReal.ofReal (‖f‖ ^ 2 / 2) = sliceEnergy D u t := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hEq : (fun x => (u (x, t)) ^ 2) =ᵐ[μ] fun x => (f x) ^ 2 := by
    filter_upwards [hfu] with x hx
    rw [← hx]
  have hInt : Integrable (fun x => (u (x, t)) ^ 2) μ :=
    (integrable_congr hEq).2 (integrable_sq_lp D f)
  have hIntegral : (∫ x, (u (x, t)) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    calc
      _ = ∫ x, (f x) ^ 2 ∂μ := integral_congr_ae hEq
      _ = ‖f‖ ^ 2 := integral_sq_lp D f
  have hLin : ENNReal.ofReal (∫ x, (u (x, t)) ^ 2 ∂μ) =
      ∫⁻ x, ENNReal.ofReal ((u (x, t)) ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)
  rw [sliceEnergy]
  calc
    ENNReal.ofReal (‖f‖ ^ 2 / 2) =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (∫ x, (u (x, t)) ^ 2 ∂μ) := by
      rw [hIntegral, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
      norm_num [ENNReal.div_eq_inv_mul]
    _ = (1 / 2 : ℝ≥0∞) *
        ∫⁻ x, ENNReal.ofReal ((u (x, t)) ^ 2) ∂μ := by rw [hLin]

set_option linter.style.haveILetI false in
private theorem good_slices_value_norm_bound {n : ℕ}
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
  have hInt := integrable_sq_lp D f
  have hsq : (fun x => (f x) ^ 2) ≤ᵐ[μ] fun _ => M ^ 2 := by
    filter_upwards [hf] with x hx
    calc
      (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx)
          (add_nonneg hM (abs_nonneg (f x)))]
  have hmono := integral_mono_ae hInt (integrable_const (M ^ 2)) hsq
  have hnormSq : ‖f‖ ^ 2 ≤ μ.real Set.univ * M ^ 2 := by
    rw [← integral_sq_lp D f]
    simpa [μ, PParabolic.FunctionSpaces.spatialMeasure,
      MeasureTheory.integral_const, smul_eq_mul] using hmono
  have hK : 0 ≤ μ.real Set.univ * M ^ 2 := by positivity
  nlinarith [sq_nonneg (‖f‖ - (μ.real Set.univ * M ^ 2 + 1))]

set_option linter.style.haveILetI false in
private theorem sliceOscillation_limit {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T C : ℝ)
    (hC : 0 ≤ C)
    (a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier) (q : ℝ≥0∞)
    (hq : 1 ≤ q) (u : PParabolic.Space n × ℝ → ℝ)
    (ha : MemLp a q volume)
    (hprofile : ∀ᵐ s ∂volume.restrict (Ioo b T),
      (a s : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, s))
    (hprofile_bound : ∀ᵐ s ∂volume.restrict (Ioo b T), ‖a s‖ ≤ C)
    (t : ℝ)
    (hcenter : (a t : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t))
    (hcenter_bound : ‖a t‖ ≤ C)
    (havg : Tendsto
      (fun δ : ℝ => ⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (E : ℝ → Set ℝ)
    (hEmeas : ∀ δ, MeasurableSet (E δ))
    (hEball : ∀ᶠ δ in 𝓝[>] (0 : ℝ), E δ ⊆ Metric.closedBall t δ)
    (hballI : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.closedBall t δ ⊆ Ioo b T) :
    Tendsto
      (fun δ : ℝ => δ⁻¹ * ∫ s in E δ,
        (∫ x, (u (x, s) - u (x, t)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
        ∂volume.restrict (Ioo b T))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μI := volume.restrict (Ioo b T)
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let F : ℝ → ℝ := fun s =>
    ∫ x, (u (x, s) - u (x, t)) ^ 2 ∂μD
  let N : ℝ → ℝ := fun s => ‖a s - a t‖ ^ 2
  have hIvol : volume (Ioo b T) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μI := ⟨by
    change (volume.restrict (Ioo b T)) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact hIvol⟩
  have haI : Integrable a μI := (ha.restrict (Ioo b T)).integrable hq
  have hDiffI : Integrable (fun s => a s - a t) μI :=
    haI.sub (integrable_const (a t))
  have hDiffNormI : Integrable (fun s => ‖a s - a t‖) μI := hDiffI.norm
  have hNmeas : AEStronglyMeasurable N μI := by
    simpa [N] using
      (continuous_norm.pow 2).comp_aestronglyMeasurable hDiffI.aestronglyMeasurable
  have hDiffBound : ∀ᵐ s ∂μI, ‖a s - a t‖ ≤ 2 * C := by
    filter_upwards [hprofile_bound] with s hs
    calc
      ‖a s - a t‖ ≤ ‖a s‖ + ‖a t‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add hs hcenter_bound
      _ = 2 * C := by ring
  have hNBound : ∀ᵐ s ∂μI, ‖N s‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [hDiffBound] with s hs
    have hsq : ‖a s - a t‖ ^ 2 ≤ (2 * C) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg (a s - a t)) (by positivity)).2 hs
    change |‖a s - a t‖ ^ 2| ≤ (2 * C) ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq
  have hNInt : Integrable N μI :=
    (integrable_const ((2 * C) ^ 2)).mono' hNmeas hNBound
  have hSourceEq : ∀ᵐ s ∂μI, F s = N s := by
    filter_upwards [hprofile] with s hs
    have hsub : (fun x => (a s - a t) x) =ᵐ[μD]
        fun x => (a s) x - (a t) x := MeasureTheory.Lp.coeFn_sub (a s) (a t)
    have hspace : (fun x => u (x, s) - u (x, t)) =ᵐ[μD]
        fun x => (a s - a t) x := by
      filter_upwards [hs, hcenter, hsub] with x hxs hxt hsubx
      calc
        u (x, s) - u (x, t) = (a s) x - (a t) x := by rw [← hxs, ← hxt]
        _ = (a s - a t) x := hsubx.symm
    have hsquare : (fun x => (u (x, s) - u (x, t)) ^ 2) =ᵐ[μD]
        fun x => ((a s - a t) x) ^ 2 := by
      filter_upwards [hspace] with x hx
      rw [hx]
    calc
      F s = ∫ x, ((a s - a t) x) ^ 2 ∂μD := integral_congr_ae hsquare
      _ = ‖a s - a t‖ ^ 2 := integral_sq_lp D (a s - a t)
  have hFInt : Integrable F μI := (integrable_congr hSourceEq).2 hNInt
  have hFnonneg : ∀ s, 0 ≤ F s := by
    intro s
    exact integral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
  have hFupper : ∀ᵐ s ∂μI, F s ≤ 2 * C * ‖a s - a t‖ := by
    filter_upwards [hSourceEq, hDiffBound] with s hEq hs
    rw [hEq]
    simpa [N, pow_two] using
      (mul_le_mul_of_nonneg_right hs (norm_nonneg (a s - a t)))
  have hUpperInt : Integrable (fun s => 2 * C * ‖a s - a t‖) μI :=
    hDiffNormI.const_mul (2 * C)
  have hId : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hδpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := by
    change Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)
    exact self_mem_nhdsWithin
  have hAvgFormula (δ : ℝ) (hδ : 0 < δ) :
      (⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume) =
        (2 * δ)⁻¹ * ∫ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume := by
    rw [MeasureTheory.setAverage_eq]
    have hv : volume.real (Metric.closedBall t δ) = 2 * δ := by
      rw [measureReal_def, Real.volume_closedBall]
      exact ENNReal.toReal_ofReal (by positivity)
    rw [hv, smul_eq_mul]
  have hEstimate : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 ≤ δ⁻¹ * ∫ s in E δ, F s ∂μI ∧
      δ⁻¹ * ∫ s in E δ, F s ∂μI ≤
        4 * C * ⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume := by
    filter_upwards [hδpos, hEball, hballI] with δ hδ hEball' hballI'
    have hEI : E δ ⊆ Ioo b T := hEball'.trans hballI'
    have hballLeI : volume.restrict (Metric.closedBall t δ) ≤ μI :=
      Measure.restrict_mono hballI' le_rfl
    have hFIntBall : Integrable F (volume.restrict (Metric.closedBall t δ)) :=
      hFInt.mono_measure hballLeI
    have hUpperIntBall : Integrable (fun s => 2 * C * ‖a s - a t‖)
        (volume.restrict (Metric.closedBall t δ)) := hUpperInt.mono_measure hballLeI
    have hFnonnegBall : 0 ≤ᵐ[volume.restrict (Metric.closedBall t δ)] F :=
      (ae_of_all _ hFnonneg).filter_mono (MeasureTheory.ae_mono hballLeI)
    have hFupperBall : F ≤ᵐ[volume.restrict (Metric.closedBall t δ)]
        fun s => 2 * C * ‖a s - a t‖ :=
      hFupper.filter_mono (MeasureTheory.ae_mono hballLeI)
    have hEmeasure : volume.restrict (E δ) ≤
        volume.restrict (Metric.closedBall t δ) :=
      Measure.restrict_mono hEball' le_rfl
    have hEint : (∫ s in E δ, F s ∂μI) =
        ∫ s in E δ, F s ∂volume := by
      rw [Measure.restrict_restrict (hEmeas δ), inter_eq_left.mpr hEI]
    have hsmall : (∫ s in E δ, F s ∂volume) ≤
        ∫ s in Metric.closedBall t δ, F s ∂volume :=
      integral_mono_measure hEmeasure hFnonnegBall hFIntBall
    have hball : (∫ s in Metric.closedBall t δ, F s ∂volume) ≤
        ∫ s in Metric.closedBall t δ, 2 * C * ‖a s - a t‖ ∂volume :=
      integral_mono_ae hFIntBall hUpperIntBall hFupperBall
    have hball' := hball
    rw [integral_const_mul] at hball'
    have hsmall' : (∫ s in E δ, F s ∂volume) ≤
        2 * C * ∫ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume :=
      hsmall.trans hball'
    constructor
    · apply mul_nonneg (inv_nonneg.mpr hδ.le)
      exact integral_nonneg_of_ae (ae_of_all _ fun _ => hFnonneg _)
    · rw [hEint]
      calc
        δ⁻¹ * ∫ s in E δ, F s ∂volume ≤
            δ⁻¹ * (2 * C * ∫ s in Metric.closedBall t δ,
              ‖a s - a t‖ ∂volume) := by
          exact mul_le_mul_of_nonneg_left hsmall' (inv_nonneg.mpr hδ.le)
        _ = 4 * C * ⨍ s in Metric.closedBall t δ,
            ‖a s - a t‖ ∂volume := by
          rw [hAvgFormula δ hδ]
          field_simp
          ring
  have hUpperLimit : Tendsto
      (fun δ : ℝ => 4 * C * ⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul havg)
  exact squeeze_zero'
    (hEstimate.mono fun δ hδ => hδ.1)
    (hEstimate.mono fun δ hδ => hδ.2)
    hUpperLimit

/-- Select actual good time slices with energy and trace convergence. -/
private theorem good_time_above {b T : ℝ} (hbt : b < T)
    (S : Set ℝ) (hS : ∀ᵐ t ∂volume.restrict (Ioo b T), t ∈ S)
    (x : ℝ) (hxT : x < T) : ∃ t ∈ S, x < t := by
  let a := max b x
  have haT : a < T := max_lt hbt hxT
  have hsub : Ioo a T ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_of_le_of_lt (le_max_left b x) ht.1, ht.2⟩
  have hmeasure : (volume.restrict (Ioo b T)) (Ioo a T) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
      Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr haT)).ne'
  have hS' : ∀ᵐ t ∂(volume.restrict (Ioo b T)).restrict (Ioo a T), t ∈ S :=
    hS.filter_mono (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self)
  obtain ⟨t, ht, htS⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure hS'
  exact ⟨t, htS, (le_max_right b x).trans_lt ht.1⟩

/-- Transfer a space-time almost-everywhere bound to almost every actual time slice. -/
theorem ae_timeSlices_mem_Icc_of_ae {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T M : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ u (x, t) ∧ u (x, t) ≤ M := by
  have hbound' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier b T, 0 ≤ u z ∧ u z ≤ M := by
    have heq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [heq]
    exact hbound
  have hproduct :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := T)).2 hbound'
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ u (x, t.val) ∧ u (x, t.val) ≤ M :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap
        (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D.carrier)).quasiMeasurePreserving.ae
          hproduct)
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
    (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ u (x, t) ∧ u (x, t) ≤ M)).mp htime

/-- A full selector of actual time slices with the literal half-squared slice energy
and both source mean-square Lebesgue conditions.
-/
theorem continue_good_slices {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T M : ℝ)
    (hbt : b < T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hweak : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioo b T) u G)
    (hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (_henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (fun x => u (x, t))) :
    ∃ τ : ℕ → ℝ, StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧
      ∃ g : ℕ → PParabolic.FunctionSpaces.ValueLp D.carrier,
        (∀ j, τ j ∈ Ioo b T ∧
          (g j : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (fun x => u (x, τ j)) ∧
          ((w (τ j)).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (fun x => u (x, τ j)) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
            0 ≤ g j x ∧ g j x ≤ M) ∧
          ENNReal.ofReal (‖g j‖ ^ 2 / 2) =
            sliceEnergy D u (τ j) ∧
          sliceEnergy D u (τ j) ≤
            essSupSliceEnergy D u b T) ∧
        (∀ j, Tendsto
          (fun r => PParabolic.Analysis.Internal.movingTimeAverage r
            (Set.indicator (Ioo b T) w) (τ j))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((Set.indicator (Ioo b T) w) (τ j)))) ∧
        (∀ j, Tendsto
          (fun δ : ℝ => δ⁻¹ *
            ∫ t in Ioo (τ j) (τ j + δ),
              (∫ x, (u (x, t) - u (x, τ j)) ^ 2
                ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
              ∂volume.restrict (Ioo b T))
          (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ j, Tendsto
          (fun δ : ℝ => δ⁻¹ *
            ∫ t in Ioo (τ j - δ) (τ j + δ),
              (∫ x, (u (x, t) - u (x, τ j)) ^ 2
                ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
              ∂volume.restrict (Ioo b T))
          (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ j (S : ℝ) (hτS : τ j < S),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hτS
            (g j) (fun _ _ _ => (0 : ℝ))
            (PParabolic.Equation.Evolution.homogeneousPath hn p hp D (τ j) (g j) S hτS)) := by
  let wExt : ℝ → PParabolic.SobolevZero p D.geometry.1 :=
    Set.indicator (Ioo b T) w
  have hwExt : MemLp wExt p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hw
  have hLebFull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp
      p hwExt
  have hLeb : ∀ᵐ t ∂volume.restrict (Ioo b T),
      Tendsto (fun r => PParabolic.Analysis.Internal.movingTimeAverage r wExt t)
        (𝓝[>] (0 : ℝ)) (𝓝 (wExt t)) :=
    hLebFull.filter_mono
      (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self)
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.isEnergyExponent_iff n p).1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
  let J : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D.carrier :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpLow).comp
      (ContinuousLinearEquiv.toContinuousLinearMap
        ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)).symm))
  have hclassValue (z : PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1) :
      (J z : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (z.val.fst : PParabolic.Space n → ℝ) := by
    have h := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpLow
      ((PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)).symm z)
    simpa [J,
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass]
      using h
  let a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t => J (wExt t)
  have ha : MemLp a p.q volume := by
    simpa [a, Function.comp_def] using J.comp_memLp' hwExt
  have hprofile : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (a t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => u (x, t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hvalue] with t htI htvalue
    have h := (hclassValue (w t)).trans htvalue
    simpa [a, wExt, Set.indicator_of_mem htI] using h
  have hAvgId : Tendsto (fun δ : ℝ => δ)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_id
  have hIdZero : Tendsto (fun δ : ℝ => δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hAvgId.mono_right nhdsWithin_le_nhds
  have hDiffFull := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    (ha.locallyIntegrable p.q_one_lt.le) 0
  have hAvgFull : ∀ᵐ t ∂volume,
      Tendsto (fun δ : ℝ => ⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [hDiffFull] with t ht
    have h := ht (w := fun _ : ℝ => t) (δ := fun δ : ℝ => δ) hAvgId (by
      filter_upwards [] with δ
      simp)
    simpa using h
  have hAvg : ∀ᵐ t ∂volume.restrict (Ioo b T),
      Tendsto (fun δ : ℝ => ⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hAvgFull.filter_mono
      (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self)
  have hboundSlices :=
    ae_timeSlices_mem_Icc_of_ae D b T M u hbound
  let A := essSupSliceEnergy D u b T
  have henergyAE : ∀ᵐ t ∂volume.restrict (Ioo b T),
      sliceEnergy D u t ≤ A := by
    exact ENNReal.ae_le_essSup (sliceEnergy D u)
  let C : ℝ :=
    (PParabolic.FunctionSpaces.spatialMeasure D.carrier).real Set.univ * M ^ 2 + 1
  have hC : 0 ≤ C := by positivity
  have hprofileBound : ∀ᵐ t ∂volume.restrict (Ioo b T), ‖a t‖ ≤ C := by
    filter_upwards [hboundSlices, hprofile] with t hb ht
    have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        |a t x| ≤ M := by
      filter_upwards [ht, hb] with x hx hbx
      rw [hx]
      exact abs_le.mpr ⟨by linarith [hbx.1], hbx.2⟩
    simpa [C] using good_slices_value_norm_bound D M hM (a t) hpoint
  let S : Set ℝ := {t | t ∈ Ioo b T ∧
    ((a t : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ u (x, t) ∧ u (x, t) ≤ M) ∧
    (((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
    sliceEnergy D u t ≤ A ∧
    Tendsto (fun r => PParabolic.Analysis.Internal.movingTimeAverage r wExt t)
      (𝓝[>] (0 : ℝ)) (𝓝 (wExt t)) ∧
    Tendsto (fun δ : ℝ => ⨍ s in Metric.closedBall t δ, ‖a s - a t‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ‖a t‖ ≤ C}
  have hS : ∀ᵐ t ∂volume.restrict (Ioo b T), t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hprofile, hboundSlices,
      hvalue, henergyAE, hLeb, hAvg, hprofileBound] with
      t htI htprofile htbounds htvalue hte htLeb htAvg htC
    exact ⟨htI, htprofile, htbounds, htvalue, hte, htLeb, htAvg, htC⟩
  have hSupper : ∀ t ∈ S, t ≤ T := by
    intro t ht
    exact ht.1.2.le
  have hSleast : ∀ x, (∀ t ∈ S, t ≤ x) → T ≤ x := by
    intro x hx
    by_contra hxT
    have hxT' : x < T := lt_of_not_ge hxT
    obtain ⟨t, htS, hxt⟩ := good_time_above hbt S hS x hxT'
    exact (not_lt_of_ge (hx t htS)) hxt
  have hSLub : IsLUB S T := ⟨hSupper, hSleast⟩
  have hTnot : T ∉ S := by
    rintro ⟨ht, _⟩
    exact (lt_irrefl T ht.2).elim
  have hSnonempty : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := good_time_above hbt S hS b hbt
    exact ⟨t, htS⟩
  obtain ⟨τ, hτmono, _hτlt, hτlim, hτS⟩ :=
    hSLub.exists_seq_strictMono_tendsto_of_notMem hTnot hSnonempty
  let g : ℕ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun j => a (τ j)
  refine ⟨τ, hτmono, hτlim, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases hτS j with ⟨ht, hrep, hbounds, hwrep, henergy, _hLeb, _hAvg, hCτ⟩
    have hgvalue : (g j : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, τ j) := by
      simpa [g] using hrep
    have hgbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ g j x ∧ g j x ≤ M := by
      filter_upwards [hgvalue, hbounds] with x hx hxbound
      rw [hx]
      exact hxbound
    have henergyEq := slice_energy_eq_value D u (τ j) (g j) hgvalue
    refine ⟨ht, hgvalue, hwrep, hgbound, henergyEq, ?_⟩
    simpa [A] using henergy
  · intro j
    rcases hτS j with ⟨_ht, _hrep, _hbounds, _hwrep, _henergy, hLeb, _hAvg, _hC⟩
    simpa [wExt] using hLeb
  · intro j
    rcases hτS j with ⟨ht, hrep, _hbounds, _hwrep, _henergy, _hLeb, havg, hCτ⟩
    have hballI : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        Metric.closedBall (τ j) δ ⊆ Ioo b T := by
      have hmarg : 0 < min (τ j - b) (T - τ j) :=
        lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      filter_upwards [hIdZero.eventually (Iio_mem_nhds hmarg)] with δ hδ
      have hδleft : δ < τ j - b := hδ.trans_le (min_le_left _ _)
      have hδright : δ < T - τ j := hδ.trans_le (min_le_right _ _)
      intro s hs
      rw [Real.closedBall_eq_Icc] at hs
      exact ⟨by linarith [hs.1, hδleft], by linarith [hs.2, hδright]⟩
    have hrightBall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        Ioo (τ j) (τ j + δ) ⊆ Metric.closedBall (τ j) δ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδpos : 0 < δ := hδ
      intro s hs
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hs.1, hδpos], by linarith [hs.2]⟩
    have hright := sliceOscillation_limit D b T C hC a p.q
      p.q_one_lt.le u ha hprofile hprofileBound (τ j) hrep hCτ havg
      (fun δ => Ioo (τ j) (τ j + δ)) (fun _ => measurableSet_Ioo)
      hrightBall hballI
    simpa using hright
  · intro j
    rcases hτS j with ⟨ht, hrep, _hbounds, _hwrep, _henergy, _hLeb, havg, hCτ⟩
    have hballI : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        Metric.closedBall (τ j) δ ⊆ Ioo b T := by
      have hmarg : 0 < min (τ j - b) (T - τ j) :=
        lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      filter_upwards [hIdZero.eventually (Iio_mem_nhds hmarg)] with δ hδ
      have hδleft : δ < τ j - b := hδ.trans_le (min_le_left _ _)
      have hδright : δ < T - τ j := hδ.trans_le (min_le_right _ _)
      intro s hs
      rw [Real.closedBall_eq_Icc] at hs
      exact ⟨by linarith [hs.1, hδleft], by linarith [hs.2, hδright]⟩
    have hsymBall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        Ioo (τ j - δ) (τ j + δ) ⊆ Metric.closedBall (τ j) δ := by
      filter_upwards [] with δ
      intro s hs
      rw [Real.closedBall_eq_Icc]
      exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hsym := sliceOscillation_limit D b T C hC a p.q
      p.q_one_lt.le u ha hprofile hprofileBound (τ j) hrep hCτ havg
      (fun δ => Ioo (τ j - δ) (τ j + δ)) (fun _ => measurableSet_Ioo)
      hsymBall hballI
    simpa using hsym
  · intro j S hτS'
    exact (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D (τ j) (g j) S hτS').1

end PParabolic.Supersolutions.Internal.Continuation
