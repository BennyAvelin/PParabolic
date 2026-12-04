/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit

import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import Mathlib.Analysis.InnerProductSpace.Dual
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Analysis.FiniteLpConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.TimeDependent.TimeMeasureLemmas

/-! Proof-specific affine Euler pairing and initial trace identification. -/

public section
noncomputable section

namespace PParabolic.Internal.TierA

section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
  {b T : ℝ}

/-- (manuscript, `supp:sec:discrete`): step convergence and the affine-to-step gap give
affine-to-limit `L¹(time; H)` convergence, and the actual affine boundary identity passes to
every global smooth test vanishing at the terminal endpoint. -/
theorem InitialTraceAndBoundaryIdentityOfEulerLimits.initial_endpoint_pairing_of_affine_euler_sequence
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (q0 : PParabolic.FunctionSpaces.ValueLp D)
    (d : MeasureTheory.Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinitial : Tendsto (fun j => a j 0) atTop (𝓝 q0))
    (hstep : Tendsto (fun j => MeasureTheory.eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
        (fun k => a j k.succ) t - PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hgap : Tendsto (fun j => MeasureTheory.eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)) t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
          (fun k => a j k.succ) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hdual : ∀ L : StrongDual ℝ
      (MeasureTheory.Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
        hp hbt (hK j) (a j))) atTop (𝓝 (L d))) :
    Tendsto (fun j => MeasureTheory.eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)) t -
        PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
    ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → φ T = 0 →
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        inner ℝ q0 (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * φ b +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let step (j : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
      (fun k => a j k.succ)
  let affine (j : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Evolution.HPath.interior
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j))
  let limit : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Evolution.HPath.interior u
  have hstepMem (j : ℕ) (r : ℝ≥0∞) : MeasureTheory.MemLp (step j) r μ := by
    exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt
      (hK j) (fun k => a j k.succ) r
  have hlimitMem (r : ℝ≥0∞) : MeasureTheory.MemLp limit r μ :=
    PParabolic.FunctionSpaces.Evolution.HPath.memLp_interior u r
  have hstepL1 : Tendsto (fun j => MeasureTheory.eLpNorm (step j - limit) 1 μ)
      atTop (𝓝 0) := by
    exact PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent
      μ p step limit (fun j => hstepMem j p.q) (hlimitMem p.q) hstep
  have haffineMem (j : ℕ) (r : ℝ≥0∞) : MeasureTheory.MemLp (affine j) r μ :=
    PParabolic.FunctionSpaces.Evolution.HPath.memLp_interior
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)) r
  have hfactor_nonneg : 0 ≤ 1 - 1 / (2 : ℝ) := by norm_num
  have hfactor_ne_top : μ Set.univ ^ (1 - 1 / (2 : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hfactor_nonneg (measure_ne_top μ Set.univ)
  have hgap_q : Tendsto (fun j => MeasureTheory.eLpNorm (affine j - step j) 2 μ)
      atTop (𝓝 0) := by
    change Tendsto (fun j => MeasureTheory.eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)) t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
          (fun k => a j k.succ) t) 2 μ) atTop (𝓝 0)
    exact hgap
  have hgapUpper := ENNReal.Tendsto.mul_const hgap_q (Or.inr hfactor_ne_top)
  simp only [zero_mul] at hgapUpper
  have hgapL1 : Tendsto (fun j => MeasureTheory.eLpNorm (affine j - step j) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgapUpper
      (fun _ => zero_le)
    intro j
    change MeasureTheory.eLpNorm (affine j - step j) 1 μ ≤
      MeasureTheory.eLpNorm (affine j - step j) 2 μ * μ Set.univ ^ (1 - 1 / (2 : ℝ))
    simpa only [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofNat] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (((haffineMem j 2).sub (hstepMem j 2)).1)
  have haffineL1 : Tendsto (fun j => MeasureTheory.eLpNorm (affine j - limit) 1 μ)
      atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun j => MeasureTheory.eLpNorm (affine j - step j) 1 μ +
          MeasureTheory.eLpNorm (step j - limit) 1 μ) atTop (𝓝 0) := by
      simpa only [zero_add] using hgapL1.add hstepL1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hsum (fun _ => zero_le)
    intro j
    have htri := MeasureTheory.eLpNorm_add_le
      (((haffineMem j 1).sub (hstepMem j 1)).1)
      (((hstepMem j 1).sub (hlimitMem 1)).1) (by norm_num : 1 ≤ (1 : ℝ≥0∞))
    calc
      MeasureTheory.eLpNorm (affine j - limit) 1 μ =
          MeasureTheory.eLpNorm ((affine j - step j) + (step j - limit)) 1 μ := by
            congr 1
            funext t
            simp only [Pi.add_apply, Pi.sub_apply]
            abel
      _ ≤ MeasureTheory.eLpNorm (affine j - step j) 1 μ +
          MeasureTheory.eLpNorm (step j - limit) 1 μ := htri
  refine ⟨?_, ?_⟩
  · change Tendsto (fun j => MeasureTheory.eLpNorm (affine j - limit) 1 μ)
      atTop (𝓝 0)
    exact haffineL1
  · intro v φ hφ hφT
    let value := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v
    let derivφ := deriv φ
    let A (j : ℕ) : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      inner ℝ (affine j t) value * derivφ t.val ∂μ
    let Alimit : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      inner ℝ (limit t) value * derivφ t.val ∂μ
    let B (j : ℕ) : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt
        (hK j) (a j) t v * φ t.val ∂μ
    let Blimit : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      d t v * φ t.val ∂μ
    let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip value
    let Obs := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation
      (b := b) (T := T) p.dual (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous
    have hB (j : ℕ) : Obs
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
          hp hbt (hK j) (a j)) = B j := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
      apply integral_congr_ae
      filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
        hp hbt (hK j) (a j)] with t ht
      change (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
          hp hbt (hK j) (a j) t) v * φ t.val = _
      rw [ht]
    have hBlimit : Obs d = Blimit := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
      rfl
    have hBlim : Tendsto B atTop (𝓝 Blimit) := by
      have h := hdual Obs
      simpa only [hB, hBlimit] using h
    have hAintegrable (j : ℕ) : Integrable
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          inner ℝ (affine j t) value * derivφ t.val) μ := by
      exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed
        _ (((PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)).continuous.inner
          continuous_const).mul
            ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
    have hAlimitIntegrable : Integrable
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          inner ℝ (limit t) value * derivφ t.val) μ :=
      PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed
        _ ((u.continuous.inner continuous_const).mul
          ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuous_deriv (by simp)).continuousOn
    have hCnonneg : 0 ≤ C := le_trans (abs_nonneg (derivφ b))
      (hC b ⟨le_rfl, hbt.le⟩)
    have hA_diff_bound (j : ℕ) : ‖A j - Alimit‖ ≤
        C * ‖value‖ * (MeasureTheory.eLpNorm (affine j - limit) 1 μ).toReal := by
      have hdiffInt : Integrable
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
            inner ℝ (affine j t - limit t) value * derivφ t.val) μ := by
        have hsub := (hAintegrable j).sub hAlimitIntegrable
        refine hsub.congr ?_
        filter_upwards [] with t
        simp only [Pi.sub_apply, inner_sub_left, sub_mul]
      have hdiffMem : MeasureTheory.MemLp (affine j - limit) 1 μ :=
        (haffineMem j 1).sub (hlimitMem 1)
      have hdiffMemInt : Integrable (affine j - limit) μ :=
        memLp_one_iff_integrable.mp hdiffMem
      have hdiffNormInt : Integrable (fun t => ‖affine j t - limit t‖) μ :=
        hdiffMemInt.norm
      have hboundInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
          C * ‖value‖ * ‖affine j t - limit t‖) μ := by
        simpa only [Pi.mul_apply, mul_assoc] using hdiffNormInt.const_mul (C * ‖value‖)
      calc
        ‖A j - Alimit‖ = ‖∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
            inner ℝ (affine j t - limit t) value * derivφ t.val ∂μ‖ := by
              dsimp only [A, Alimit]
              rw [← integral_sub (hAintegrable j) hAlimitIntegrable]
              congr 1
              apply integral_congr_ae
              filter_upwards [] with t
              simp only [inner_sub_left, sub_mul]
        _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
            ‖inner ℝ (affine j t - limit t) value * derivφ t.val‖ ∂μ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
            C * ‖value‖ * ‖affine j t - limit t‖ ∂μ := by
              apply integral_mono_ae hdiffInt.norm hboundInt
              filter_upwards [] with t
              rw [Real.norm_eq_abs, abs_mul]
              calc
                |inner ℝ (affine j t - limit t) value| * |derivφ t.val| ≤
                    (‖affine j t - limit t‖ * ‖value‖) * C := by
                      exact mul_le_mul (abs_real_inner_le_norm _ _)
                        (hC t.val ⟨t.property.1.le, t.property.2.le⟩)
                        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ = C * ‖value‖ * ‖affine j t - limit t‖ := by ring
        _ = C * ‖value‖ * ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
            ‖affine j t - limit t‖ ∂μ := by
              rw [integral_const_mul]
        _ = C * ‖value‖ * (MeasureTheory.eLpNorm (affine j - limit) 1 μ).toReal := by
              congr 2
              rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
              exact MeasureTheory.integral_norm_eq_lintegral_enorm hdiffMem.aestronglyMeasurable
    have hnormA : Tendsto (fun j => ‖A j - Alimit‖) atTop (𝓝 0) := by
      have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp haffineL1
      apply squeeze_zero (fun j => norm_nonneg _) _
        (by simpa only [ENNReal.toReal_zero, mul_zero] using hreal.const_mul (C * ‖value‖))
      intro j
      exact hA_diff_bound j
    have hAlim : Tendsto A atTop (𝓝 Alimit) := by
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [norm_sub_rev] using hnormA)
    let init (j : ℕ) : ℝ := inner ℝ (a j 0) value * φ b
    let initLimit : ℝ := inner ℝ q0 value * φ b
    have hinit : Tendsto init atTop (𝓝 initLimit) := by
      have h := (L.continuous.tendsto q0).comp hinitial
      have hL (x : PParabolic.FunctionSpaces.ValueLp D) : L x = inner ℝ x value := rfl
      have h' : Tendsto (fun j => inner ℝ (a j 0) value) atTop
          (𝓝 (inner ℝ q0 value)) := by
        change Tendsto (fun j => L (a j 0)) atTop (𝓝 (L q0)) at h
        simpa only [hL] using h
      simpa only [init, initLimit, mul_comm] using h'.const_mul (φ b)
    have hfinite (j : ℕ) : -A j = init j + B j := by
      have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_affinePath_mul_deriv_boundary
        hn p ho hb hp hbt (hK j) (a j) v φ hφ
      have h' : A j = -init j - B j := by
        simpa [A, B, init, hφT] using h
      linarith
    have hnegA : Tendsto (fun j => -A j) atTop (𝓝 (-Alimit)) := hAlim.neg
    have hsum : Tendsto (fun j => init j + B j) atTop (𝓝 (initLimit + Blimit)) := hinit.add hBlim
    have heq : -Alimit = initLimit + Blimit := tendsto_nhds_unique
      (hnegA.congr (fun j => hfinite j)) hsum
    simpa only [Alimit, Blimit, initLimit, limit, value, derivφ] using heq

end

section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

/-- (manuscript, `supp:sec:discrete`): identify the continuous path's initial value with `q0` by
comparing the affine and C¹ boundary identities, then substitute that trace into the
vanishing-terminal C¹ formula. -/
theorem InitialTraceAndBoundaryIdentityOfEulerLimits.initial_trace_eq_of_endpoint_pairings
    {n : ℕ} {D : Set (PParabolic.Space n)}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (ho : IsOpen D)
    (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (q0 : PParabolic.FunctionSpaces.ValueLp D)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinitial : Tendsto (fun j => a j 0) atTop (𝓝 q0))
    (hstep : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
        (fun k => a j k.succ) t - u.interior t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (a j)) t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
          (fun k => a j k.succ) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hdual : ∀ L : StrongDual ℝ
      (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
        hp hbt (hK j) (a j))) atTop (𝓝 (L d)))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp u (fun t => d t)) :
    u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q0 ∧
    ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (eta : ℝ → ℝ), ContDiffOn ℝ 1 eta (Icc b T) →
      (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ t ∈ Icc (T - epsilon) T, eta t = 0) →
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
        derivWithin eta (Icc b T) t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ q0
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * eta b +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * eta t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let phi : ℝ → ℝ := fun x => (T - x) / (T - b)
  have hphi : ContDiff ℝ (⊤ : ℕ∞) phi := by
    dsimp [phi]
    fun_prop
  have hphiC1 : ContDiff ℝ 1 phi := hphi.of_le (by simp)
  have hphiOn : ContDiffOn ℝ 1 phi (Icc b T) :=
    hphiC1.contDiffOn.mono (Set.subset_univ _)
  have hphi_b : phi b = 1 := by
    dsimp [phi]
    have hden : T - b ≠ 0 := ne_of_gt (sub_pos.mpr hbt)
    field_simp
  have hphi_T : phi T = 0 := by
    simp [phi]

  have hpair (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) =
        inner ℝ q0
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) := by
    have hAffine :=
      (PParabolic.Internal.TierA.InitialTraceAndBoundaryIdentityOfEulerLimits.initial_endpoint_pairing_of_affine_euler_sequence hp hbt K hK a u q0 d
        hinitial hstep hgap hdual).2 v phi hphi hphi_T
    have hC1 :=
      PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_mul_deriv_eq_boundary_sub hp hbt u d hweak v phi hphiOn
    have hleftIntegral :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          derivWithin phi (Icc b T) t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [derivWithin_of_mem_nhds
        (Icc_mem_nhds t.property.1 t.property.2)]
    have hleft :
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          derivWithin phi (Icc b T) t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      congrArg Neg.neg hleftIntegral
    rw [hphi_b, mul_one, hphi_T, mul_zero, sub_zero, hleft] at hC1
    rw [hphi_b, mul_one] at hAffine
    linarith

  have htrace : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q0 := by
    let hp' : PParabolic.IsEnergyExponent n p := hp
    let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
        PParabolic.FunctionSpaces.ValueLp D :=
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp'
    have hJ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
        J v = PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v := by
      change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v =
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v
      rfl
    have hdense : DenseRange J :=
      PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap hp'
    have hdualFun :
        ⇑(innerSL ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) =
          ⇑(innerSL ℝ q0) :=
      hdense.equalizer
        (innerSL ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).continuous
        (innerSL ℝ q0).continuous
        (funext fun v => by
          change inner ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (J v) =
            inner ℝ q0 (J v)
          rw [hJ]
          exact hpair v)
    have hdual :
        innerSL ℝ (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = innerSL ℝ q0 := by
      apply ContinuousLinearMap.ext
      intro w
      exact congrFun hdualFun w
    exact (innerSL_inj (𝕜 := ℝ)).mp hdual

  refine ⟨htrace, ?_⟩
  intro v eta heta hvanish
  have hboundary :=
    PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_mul_deriv_of_vanish_near_terminal
      hp hbt u d hweak v eta heta hvanish
  simpa only [htrace] using hboundary

end

end PParabolic.Internal.TierA
end
