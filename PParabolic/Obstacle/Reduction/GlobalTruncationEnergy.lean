/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation

import PParabolic.Obstacle.Reduction.TruncatedEnergy
import PParabolic.Regularity.Moser.Cutoff.Measures

import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import PParabolic.Equation.Weak.WeakMinLimit
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Analysis.LpSections
import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.FunctionSpaces.ParabolicSobolev.ZeroTraceLimits
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability

/-! Global energy bounds and finite-horizon zero-trace profiles obtained from positive truncations. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

private theorem active_truncation_finite_horizon_bound {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b A ε T : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hε : 0 < ε) (hT : b < T)
    (hterminal : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ R ∂volume.restrict (Ioi b),
        PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε R u G ≤ A)
    (hactive : ∀ R : ℝ, b < R →
      Integrable (fun z : Space n × ℝ =>
        if ε < u z then ‖G z‖ ^ p.val else 0)
        (volume.restrict (D.carrier ×ˢ Ioo b R))) :
    ∫ z in D.carrier ×ˢ Ioo b T,
      (if ε < u z then ‖G z‖ ^ p.val else 0) ∂volume ≤ A := by
  have hinterval : 0 < volume (Ioo T (T + 1)) :=
    (Measure.measure_Ioo_pos volume).2 (by linarith)
  have hintervalSub : Ioo T (T + 1) ⊆ Ioi b := by
    intro R hR
    exact lt_trans hT hR.1
  have hgood : ∀ᵐ R ∂volume.restrict (Ioo T (T + 1)),
      PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε R u G ≤ A := by
    exact (hterminal ε hε).filter_mono
      (ae_mono (Measure.restrict_mono hintervalSub le_rfl))
  obtain ⟨R, hRT, hRgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hinterval) hgood
  have hbR : b < R := lt_trans hT hRT.1
  have hRint := hactive R hbR
  have hflux : ∫ z in D.carrier ×ˢ Ioo b R,
      (if ε < u z then ‖G z‖ ^ p.val else 0) ∂volume ≤ A := by
    have hterm := hRgood
    dsimp [PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy] at hterm
    have hfirst : 0 ≤ (1 / 2 : ℝ) *
        (∫ x, (max (u (x, R) - ε) 0) ^ 2
          ∂FunctionSpaces.spatialMeasure D.carrier) := by
      apply mul_nonneg (by norm_num)
      exact integral_nonneg (fun x => sq_nonneg _)
    linarith
  have hsubset : D.carrier ×ˢ Ioo b T ⊆ D.carrier ×ˢ Ioo b R := by
    rintro ⟨x, t⟩ ⟨hx, hbt, htT⟩
    exact ⟨hx, hbt, lt_trans htT hRT.1⟩
  have hmono := setIntegral_mono_set hRint
    (Eventually.of_forall fun z => by
      by_cases h : ε < u z
      · simp only [if_pos h]
        positivity
      · simp only [if_neg h]
        exact le_rfl)
    (Eventually.of_forall hsubset)
  exact hmono.trans hflux

private def activeTruncation {n : ℕ} (p : Exponent)
    (ε : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    Space n × ℝ → ℝ := fun z =>
  if ε < u z then ‖G z‖ ^ p.val else 0

private def activeTruncationGradient {n : ℕ} (ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    Space n × ℝ → HilbertVec n := fun z => if ε < u z then G z else 0

private def zeroTraceLevel (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private theorem zero_trace_level_pos (k : ℕ) : 0 < zeroTraceLevel k := by
  simp only [zeroTraceLevel]
  positivity

private theorem zero_trace_level_tendsto :
    Tendsto zeroTraceLevel atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall fun k : ℕ => le_add_of_nonneg_right (by norm_num))
    exact tendsto_natCast_atTop_atTop
  change Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp hden

set_option maxHeartbeats 400000 in
private theorem active_truncation_gradient_memLp {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hsmu : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b)))
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation D b) u G)
    (hactive : Integrable (activeTruncation p ε u G)
      (volume.restrict (D.carrier ×ˢ Ioo b T))) :
    MemLp (activeTruncationGradient ε u G) p.q
      (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) := by
  classical
  let S : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b T
  let μ := Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T
  have hμ : μ = volume.restrict S := by
    simpa [S, spaceTimeCylinder] using PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D.carrier b T
  have hlevel : NullMeasurableSet {z : Space n × ℝ | ε < u z}
      (volume.restrict (GeneralReference.continuation D b)) :=
    hsmu.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hmaskMeas : AEStronglyMeasurable (activeTruncationGradient ε u G)
      (volume.restrict (GeneralReference.continuation D b)) := by
    change AEStronglyMeasurable
      ({z | ε < u z}.indicator G) _
    exact (aestronglyMeasurable_indicator_iff₀ hlevel).2 hcoh.1.restrict
  have hmaskS : AEStronglyMeasurable (activeTruncationGradient ε u G) μ := by
    rw [hμ]
    exact hmaskMeas.mono_measure (Measure.restrict_mono
      (by
        intro z hz
        exact ⟨hz.1, hz.2.1⟩) le_rfl)
  have hpow : Integrable (fun z => ‖activeTruncationGradient ε u G z‖ ^ p.val) μ := by
    rw [hμ]
    exact hactive.congr (Eventually.of_forall fun z => by
      by_cases hz : ε < u z
      · simp [activeTruncation, activeTruncationGradient, hz]
      · simp [activeTruncation, activeTruncationGradient, hz,
          Real.zero_rpow (ne_of_gt p.pos)])
  have hpowMem : MemLp
      (fun z => ‖activeTruncationGradient ε u G z‖ ^ p.q.toReal) 1 μ :=
    memLp_one_iff_integrable.mpr (by simpa only [p.q_toReal] using hpow)
  have hpowMem' : MemLp
      (fun z => ‖activeTruncationGradient ε u G z‖ ^ p.q.toReal)
      (p.q / p.q) μ := by
    simpa only [ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top] using hpowMem
  exact (memLp_norm_rpow_iff hmaskS p.q_ne_zero ENNReal.ofReal_ne_top).mp hpowMem'

private theorem truncated_profile_gradient_sections {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        fun x => max (u (x, t) - ε) 0)
    (hwgradient : ∀ᵐ t ∂volume.restrict (Ioo b T),
      FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => max (u (x, t) - ε) 0)
        (fun x i => if ε < u (x, t) then G (x, t) i else 0))
    (hmask : MemLp (activeTruncationGradient ε u G) p.q
      (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier]
        fun x => activeTruncationGradient ε u G (x, t) := by
  classical
  let μ := FunctionSpaces.spatialMeasure D.carrier
  let τ := volume.restrict (Ioo b T)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let S : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b T
  have hprod : μ.prod τ = volume.restrict S := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmaskProd : MemLp (activeTruncationGradient ε u G) p.q (μ.prod τ) := by
    rw [hprod]
    exact (PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D.carrier b T).symm ▸ hmask
  have hmaskSections := Analysis.Internal.ae_memLp_sections p hmaskProd
  filter_upwards [hwvalue, hwgradient, hmaskSections] with t hval hgrad hmem
  let wval : Space n → ℝ := fun x => ((w t).val.fst : Space n → ℝ) x
  let wgrad : Space n → Space n := fun x => fun i => ((w t).val.snd x) i
  let trunc : Space n → ℝ := fun x => max (u (x, t) - ε) 0
  let mask : Space n → Space n := fun x => fun i =>
    activeTruncationGradient ε u G (x, t) i
  have hprofileWeak : FunctionSpaces.HasWeakGradientOn D.carrier wval wgrad := by
    exact FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p D.geometry.1
      (w t).property
  have htruncWeak : FunctionSpaces.HasWeakGradientOn D.carrier wval mask :=
    FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      hval.symm (fun i => by
        change (fun x => if ε < u (x, t) then (G (x, t)).ofLp i else 0) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier] fun x => mask x i
        filter_upwards with x
        by_cases hx : ε < u (x, t)
        · simp [mask, activeTruncationGradient, hx]
        · simp [mask, activeTruncationGradient, hx]) hgrad
  have hwmem : ∀ i, MemLp (fun x => wgrad x i) p.q μ := by
    intro i
    exact (Lp.memLp (w t).val.snd).eval_piLp i
  have hmaskmem : ∀ i, MemLp (fun x => mask x i) p.q μ := by
    intro i
    exact hmem.eval_piLp i
  have hcoords := FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp
    p D.geometry.1 hwmem hmaskmem hprofileWeak htruncWeak
  filter_upwards [ae_all_iff.mpr hcoords] with x hx
  ext i
  exact hx i

private theorem truncated_profile_eLpNorm_bound {n : ℕ} [NeZero n]
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T A Cgraph : ℝ)
    (hGraph : ∀ z : FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ‖z‖ ≤ Cgraph * ‖z.val.snd‖)
    (ε : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hwmeas : AEStronglyMeasurable w (volume.restrict (Ioo b T)))
    (hwgradient : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier]
        fun x => activeTruncationGradient ε u G (x, t))
    (hmask : MemLp (activeTruncationGradient ε u G) p.q
      (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T))
    (henergy : Integrable
        (fun z : Space n × ℝ =>
          ‖activeTruncationGradient ε u G z‖ ^ p.val)
        (volume.restrict (D.carrier ×ˢ Ioo b T)))
    (hbound : (∫ z in D.carrier ×ˢ Ioo b T,
      ‖activeTruncationGradient ε u G z‖ ^ p.val ∂volume) ≤ A) :
    eLpNorm w p.q (volume.restrict (Ioo b T)) ≤
      ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val) := by
  classical
  let μ := FunctionSpaces.spatialMeasure D.carrier
  let τ := volume.restrict (Ioo b T)
  let S : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hprod : μ.prod τ = volume.restrict S := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmaskProd : MemLp (activeTruncationGradient ε u G) p.q (μ.prod τ) := by
    rw [hprod]
    exact (PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D.carrier b T).symm ▸ hmask
  have hmaskEnergy : Integrable
      (fun z : Space n × ℝ =>
        ‖activeTruncationGradient ε u G z‖ ^ p.val) (μ.prod τ) := by
    rw [hprod]
    exact henergy
  have hmaskBound : (∫ z in S,
      ‖activeTruncationGradient ε u G z‖ ^ p.val ∂volume) ≤ A := by
    simpa only [S] using hbound
  have hmaskLin : ∫⁻ z,
      ‖activeTruncationGradient ε u G z‖ₑ ^ p.val ∂(μ.prod τ) ≤
        ENNReal.ofReal A := by
    have hnonneg : ∀ᵐ z ∂(μ.prod τ),
        0 ≤ ‖activeTruncationGradient ε u G z‖ ^ p.val :=
      Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hconvert : (∫⁻ z,
        ‖activeTruncationGradient ε u G z‖ₑ ^ p.val ∂(μ.prod τ)) =
        ENNReal.ofReal (∫ z,
          ‖activeTruncationGradient ε u G z‖ ^ p.val ∂(μ.prod τ)) := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal
            (‖activeTruncationGradient ε u G z‖ ^ p.val) ∂(μ.prod τ) := by
          apply lintegral_congr_ae
          filter_upwards with z
          have hnorm : ‖activeTruncationGradient ε u G z‖ₑ =
              ENNReal.ofReal (‖activeTruncationGradient ε u G z‖) := by
            rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
            exact congrArg ENNReal.ofReal (coe_nnnorm _)
          rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
        _ = ENNReal.ofReal (∫ z,
            ‖activeTruncationGradient ε u G z‖ ^ p.val ∂(μ.prod τ)) :=
          (ofReal_integral_eq_lintegral_ofReal hmaskEnergy hnonneg).symm
    rw [hconvert]
    rw [← hprod] at hmaskBound
    exact ENNReal.ofReal_le_ofReal hmaskBound
  let Wgrad : ℝ → Lp (HilbertVec n) p.q μ := fun t => (w t).val.snd
  have hwgradSections : ∀ᵐ t ∂τ,
      (Wgrad t : Space n → HilbertVec n) =ᵐ[μ]
        fun x => activeTruncationGradient ε u G (x, t) := hwgradient
  have hmeas : AEStronglyMeasurable (activeTruncationGradient ε u G)
      (μ.prod τ) := hmaskProd.aestronglyMeasurable
  have heLp : eLpNorm (activeTruncationGradient ε u G) p.q (μ.prod τ) =
      eLpNorm Wgrad p.q τ :=
    Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
      hmeas Wgrad hwgradSections
  have hgradNorm : eLpNorm Wgrad p.q τ ≤ (ENNReal.ofReal A) ^ (1 / p.val) := by
    rw [← heLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      p.q_ne_zero p.q_lt_top.ne hmeas, p.q_toReal, one_div]
    exact ENNReal.rpow_le_rpow hmaskLin (inv_nonneg.mpr p.pos.le)
  have hwNorm : eLpNorm w p.q τ ≤
      ENNReal.ofReal Cgraph * eLpNorm Wgrad p.q τ := by
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwmeas
      (Eventually.of_forall fun t => hGraph (w t)) p.q
  calc
    eLpNorm w p.q τ ≤ ENNReal.ofReal Cgraph * eLpNorm Wgrad p.q τ := hwNorm
    _ ≤ ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val) :=
      mul_le_mul_right hgradNorm (ENNReal.ofReal Cgraph)
    _ = ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val) := by
      rfl

private theorem uniform_zeroTrace_truncation_profiles {n : ℕ} [NeZero n]
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T A Cgraph : ℝ)
    (hGraph : ∀ z : FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ‖z‖ ≤ Cgraph * ‖z.val.snd‖)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hprofiles : ∀ k : ℕ, ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u (x, t) - zeroTraceLevel k) 0)
    (hgradient : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => max (u (x, t) - zeroTraceLevel k) 0)
        (fun x i => if zeroTraceLevel k < u (x, t) then G (x, t) i else 0))
    (hmask : ∀ k : ℕ,
      MemLp (activeTruncationGradient (zeroTraceLevel k) u G) p.q
        (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T))
    (henergy : ∀ k : ℕ, Integrable
      (fun z : Space n × ℝ =>
        ‖activeTruncationGradient (zeroTraceLevel k) u G z‖ ^ p.val)
      (volume.restrict (D.carrier ×ˢ Ioo b T)))
    (hbound : ∀ k : ℕ,
      (∫ z in D.carrier ×ˢ Ioo b T,
        ‖activeTruncationGradient (zeroTraceLevel k) u G z‖ ^ p.val
        ∂volume) ≤ A) :
    ∃ w : ℕ → ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      (∀ k, MemLp (w k) p.q (volume.restrict (Ioo b T))) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w k t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u (x, t) - zeroTraceLevel k) 0) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w k t).val.snd : Space n → HilbertVec n) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier]
          fun x => activeTruncationGradient
            (zeroTraceLevel k) u G (x, t)) ∧
      (∀ k, eLpNorm (w k) p.q (volume.restrict (Ioo b T)) ≤
        ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val)) := by
  classical
  let w : ℕ → ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
    fun k => Classical.choose (hprofiles k)
  have hw k := Classical.choose_spec (hprofiles k)
  have hwgradient k := truncated_profile_gradient_sections p D b T
    (zeroTraceLevel k) u G (w k) (hw k).2 (hgradient k) (hmask k)
  have hnorm k := truncated_profile_eLpNorm_bound p D b T A Cgraph
    hGraph (zeroTraceLevel k) u G (w k) (hw k).1.aestronglyMeasurable (hwgradient k) (hmask k)
    (henergy k) (hbound k)
  exact ⟨w, fun k => (hw k).1, fun k => (hw k).2, hwgradient,
    fun k => hnorm k⟩

private theorem exists_common_good_terminal {b T : ℝ} (hT : b < T)
    (P : ℕ → ℝ → Prop)
    (hP : ∀ k, ∀ᵐ R ∂volume.restrict (Ioi b), P k R) :
    ∃ R : ℝ, T < R ∧ ∀ k, P k R := by
  have hinterval : 0 < volume (Ioo T (T + 1)) :=
    (Measure.measure_Ioo_pos volume).2 (by linarith)
  have hsub : Ioo T (T + 1) ⊆ Ioi b := by
    intro R hR
    exact lt_trans hT hR.1
  have hgood (k : ℕ) : ∀ᵐ R ∂volume.restrict (Ioo T (T + 1)), P k R :=
    (hP k).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hall : ∀ᵐ R ∂volume.restrict (Ioo T (T + 1)), ∀ k, P k R :=
    ae_all_iff.mpr hgood
  obtain ⟨R, hR, hRgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hinterval) hall
  exact ⟨R, hR.1, hRgood⟩

private theorem active_truncation_finite_horizon_integrable {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hε : 0 < ε)
    (hstripData : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0)
    (hcollarData : ∃ N : Set (Space n), IsOpen N ∧
      frontier D.carrier ⊆ N ∧
      ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
        max (u (x, t) - ε) 0 = 0)
    (hsmu : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b)))
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation D b) u G) :
    Integrable (activeTruncation p ε u G)
      (volume.restrict (D.carrier ×ˢ Ioo b T)) := by
  classical
  obtain ⟨δ, hδ, hstrip⟩ := hstripData
  obtain ⟨N, hNopen, hfront, hcollar⟩ := hcollarData
  let S : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b T
  let Kx : Set (Space n) := closure (D.carrier \ N)
  let K : Set (Space n × ℝ) := Kx ×ˢ Icc (b + δ) T
  have hzeroShort (z : Space n × ℝ) (hz : z ∈ S) (hT : T ≤ b + δ) :
      activeTruncation p ε u G z = 0 := by
    rcases z with ⟨x, t⟩
    rcases hz with ⟨hx, hbt', htT⟩
    have htstrip : t ∈ Ioo b (b + δ) := ⟨hbt', lt_of_lt_of_le htT hT⟩
    have hu0 := hstrip x hx t htstrip
    have hnot : ¬ ε < (0 : ℝ) := not_lt_of_ge hε.le
    simp [activeTruncation, hu0, hnot]
  by_cases hT : T ≤ b + δ
  · have hz : activeTruncation p ε u G =ᵐ[volume.restrict S]
        fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem (D.geometry.1.measurableSet.prod measurableSet_Ioo)]
        with z hz
      exact hzeroShort z hz hT
    exact (integrable_zero (Space n × ℝ) ℝ (volume.restrict S)).congr hz.symm
  · have hδT : b + δ < T := lt_of_not_ge hT
    have hKxCompact : IsCompact Kx := by
      apply Metric.isCompact_iff_isClosed_bounded.mpr
      constructor
      · exact isClosed_closure
      · exact (D.geometry.2.2.1.subset sdiff_subset).closure
    have hKxSubset : Kx ⊆ D.carrier := by
      intro x hx
      have hxclD : x ∈ closure D.carrier := closure_mono sdiff_subset hx
      have hxNotN : x ∉ N := by
        have hclN : closure (D.carrier \ N) ⊆ Nᶜ :=
          closure_minimal (fun _ hy => hy.2) hNopen.isClosed_compl
        exact hclN hx
      by_cases hxD : x ∈ D.carrier
      · exact hxD
      · have hxfront : x ∈ frontier D.carrier := by
          rw [frontier, D.geometry.1.interior_eq]
          exact ⟨hxclD, hxD⟩
        exact (hxNotN (hfront hxfront)).elim
    have hKcompact : IsCompact K := hKxCompact.prod isCompact_Icc
    have hKsubsetU : K ⊆ GeneralReference.continuation D b := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine ⟨hKxSubset hx, ?_⟩
      exact lt_of_lt_of_le (lt_add_of_pos_right b hδ) ht.1
    have hUopen : IsOpen (GeneralReference.continuation D b) :=
      D.geometry.1.prod isOpen_Ioi
    have hraw := Equation.Internal.Comparison.coherentGradient_hasRawEnergy hsmu hcoh
    have hGmem := hraw.memLp_compact hUopen hKcompact hKsubsetU |>.2
    have hGpow : Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
        (volume.restrict K) := by
      have hpow := hGmem.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
      exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hpow)
    have hlevel : NullMeasurableSet {z : Space n × ℝ | ε < u z}
        (volume.restrict (GeneralReference.continuation D b)) :=
      hsmu.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
    have hnormMeas : AEStronglyMeasurable (fun z => ‖G z‖)
        (volume.restrict (GeneralReference.continuation D b)) :=
      continuous_norm.comp_aestronglyMeasurable hcoh.1
    have hactiveU : AEStronglyMeasurable (activeTruncation p ε u G)
        (volume.restrict (GeneralReference.continuation D b)) := by
      change AEStronglyMeasurable
        ({z | ε < u z}.indicator (fun z => ‖G z‖ ^ p.val)) _
      exact (aestronglyMeasurable_indicator_iff₀ hlevel).2
        ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hnormMeas).restrict
    have hactiveK : AEStronglyMeasurable (activeTruncation p ε u G)
        (volume.restrict K) :=
      hactiveU.mono_measure (Measure.restrict_mono hKsubsetU le_rfl)
    have hactiveBound : ∀ᵐ z ∂volume.restrict K,
        ‖activeTruncation p ε u G z‖ ≤ ‖G z‖ ^ p.val :=
      Eventually.of_forall fun z => by
        have hpow : 0 ≤ ‖G z‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
        simp only [activeTruncation]
        split_ifs with h
        · simp [Real.norm_of_nonneg hpow]
        · simp
          exact hpow
    have hactiveK := hGpow.mono' hactiveK hactiveBound
    have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
    have hindicator : Integrable (K.indicator (activeTruncation p ε u G)) volume :=
      (integrable_indicator_iff hKmeas).2 hactiveK
    have hindicatorS := hindicator.mono_measure (Measure.restrict_le_self (s := S))
    have hSmeas : MeasurableSet S := D.geometry.1.measurableSet.prod measurableSet_Ioo
    have hactiveEq : activeTruncation p ε u G =ᵐ[volume.restrict S]
        K.indicator (activeTruncation p ε u G) := by
      filter_upwards [ae_restrict_mem hSmeas] with z hzS
      rcases z with ⟨x, t⟩
      rcases hzS with ⟨hx, hbt', htT⟩
      by_cases hact : ε < u (x, t)
      · have hxN : x ∉ N := by
          intro hxN
          have hcollar0 := hcollar x hx hxN t hbt'
          have hle : u (x, t) - ε ≤ max (u (x, t) - ε) 0 := le_max_left _ _
          linarith
        have htLower : b + δ ≤ t := by
          by_contra hnot
          have htstrip : t ∈ Ioo b (b + δ) := ⟨hbt', lt_of_not_ge hnot⟩
          have hu0 := hstrip x hx t htstrip
          linarith
        have hzK : (x, t) ∈ K :=
          ⟨subset_closure ⟨hx, hxN⟩, ⟨htLower, htT.le⟩⟩
        simp [activeTruncation, hact, hzK]
      · by_cases hzK : (x, t) ∈ K
        · simp [activeTruncation, hact, hzK]
        · simp [activeTruncation, hact, hzK]
    exact hindicatorS.congr hactiveEq.symm

private theorem active_truncation_global_lintegral_bound {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b A ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hε : 0 < ε)
    (hterminal : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ R ∂volume.restrict (Ioi b),
        PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε R u G ≤ A)
    (hactive : ∀ R : ℝ, b < R →
      Integrable (activeTruncation p ε u G)
        (volume.restrict (D.carrier ×ˢ Ioo b R))) :
    ∫⁻ z, ENNReal.ofReal (activeTruncation p ε u G z)
      ∂volume.restrict (GeneralReference.continuation D b) ≤ ENNReal.ofReal A := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let μ : Measure (Space n × ℝ) := volume.restrict U
  let S : ℝ → Set (Space n × ℝ) := fun R => D.carrier ×ˢ Ioo b R
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.measurableSet.prod measurableSet_Ioi
  let F : ℕ → Space n × ℝ → ℝ≥0∞ := fun k =>
    (S (b + (k : ℝ) + 1)).indicator
      (fun z => ENNReal.ofReal (activeTruncation p ε u G z))
  have hRn (k : ℕ) : b < b + (k : ℝ) + 1 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hSsub (R : ℝ) (hR : b < R) : S R ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, hbt, _htR⟩
    exact ⟨hx, hbt⟩
  have hSmeas (R : ℝ) : MeasurableSet (S R) := by
    exact D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hmeasure (R : ℝ) (hR : b < R) : μ.restrict (S R) = volume.restrict (S R) := by
    dsimp [μ]
    rw [Measure.restrict_restrict_of_subset (hSsub R hR)]
  have hFnMeas (k : ℕ) : AEMeasurable (F k) μ := by
    have hInt := hactive (b + (k : ℝ) + 1) (hRn k)
    have hH : AEStronglyMeasurable (activeTruncation p ε u G)
        (μ.restrict (S (b + (k : ℝ) + 1))) := by
      rw [hmeasure _ (hRn k)]
      exact hInt.aestronglyMeasurable
    have hENN : AEStronglyMeasurable
        (fun z => ENNReal.ofReal (activeTruncation p ε u G z))
        (μ.restrict (S (b + (k : ℝ) + 1))) :=
      ENNReal.continuous_ofReal.comp_aestronglyMeasurable hH
    exact ((aestronglyMeasurable_indicator_iff (hSmeas _)).2 hENN).aemeasurable
  have hFnMono : Monotone F := by
    intro i j hij z
    by_cases hz : z ∈ S (b + (i : ℝ) + 1)
    · have hzj : z ∈ S (b + (j : ℝ) + 1) := by
        rcases hz with ⟨hx, ht₁, ht₂⟩
        refine ⟨hx, ht₁, ?_⟩
        have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith
      simp [F, hz, hzj]
    · simp [F, hz]
  have hFnBound (k : ℕ) : ∫⁻ z, F k z ∂μ ≤ ENNReal.ofReal A := by
    have hreal := active_truncation_finite_horizon_bound p D b A ε
      (b + (k : ℝ) + 1) u G hε (hRn k) hterminal hactive
    have hInt := hactive (b + (k : ℝ) + 1) (hRn k)
    have hnn : 0 ≤ᵐ[volume.restrict (S (b + (k : ℝ) + 1))]
        activeTruncation p ε u G :=
      Eventually.of_forall fun z => by
        simp only [activeTruncation]
        split_ifs <;> positivity
    have hEq : ∫⁻ z, F k z ∂μ =
        ENNReal.ofReal (∫ z in S (b + (k : ℝ) + 1),
          activeTruncation p ε u G z ∂volume) := by
      change ∫⁻ z, (S (b + (k : ℝ) + 1)).indicator
        (fun z => ENNReal.ofReal (activeTruncation p ε u G z)) z ∂μ = _
      rw [lintegral_indicator (hSmeas _)]
      rw [hmeasure _ (hRn k)]
      symm
      exact ofReal_integral_eq_lintegral_ofReal hInt hnn
    rw [hEq]
    exact ENNReal.ofReal_le_ofReal hreal
  have hFsup : ∫⁻ z, (⨆ k, F k z) ∂μ ≤ ENNReal.ofReal A := by
    rw [lintegral_iSup' hFnMeas (Eventually.of_forall fun z i j hij => hFnMono hij z)]
    exact iSup_le hFnBound
  have hcover (z : Space n × ℝ) :
      (⨆ k, F k z) = if z ∈ U then
        ENNReal.ofReal (activeTruncation p ε u G z) else 0 := by
    by_cases hzU : z ∈ U
    · have htime : ∃ k : ℕ, z.2 < b + (k : ℝ) + 1 := by
        obtain ⟨k, hk⟩ := exists_nat_gt (z.2 - b)
        refine ⟨k, ?_⟩
        have hk' : z.2 - b < (k : ℝ) := by exact_mod_cast hk
        linarith
      obtain ⟨k, hk⟩ := htime
      have hzk : z ∈ S (b + (k : ℝ) + 1) := by
        rcases hzU with ⟨hzD, hbt⟩
        exact ⟨hzD, hbt, hk⟩
      apply le_antisymm
      · refine iSup_le fun j => ?_
        by_cases h : z ∈ S (b + (j : ℝ) + 1)
        · simp [F, h, hzU]
        · simp [F, h, hzU]
      · rw [if_pos hzU]
        exact le_iSup_of_le k (by simp [F, hzk])
    · apply le_antisymm
      · refine iSup_le fun k => ?_
        have hzS : z ∉ S (b + (k : ℝ) + 1) := fun hz => hzU (hSsub _ (hRn k) hz)
        simp [F, hzS]
      · simp [hzU]
  have hlimitAE : (fun z => ⨆ k, F k z) =ᵐ[μ]
      fun z => ENNReal.ofReal (activeTruncation p ε u G z) := by
    filter_upwards [ae_restrict_mem hUmeas] with z hzU
    rw [hcover z]
    simp [hzU]
  have hfinal : ∫⁻ z, ENNReal.ofReal (activeTruncation p ε u G z)
      ∂μ ≤ ENNReal.ofReal A := by
    rw [← lintegral_congr_ae hlimitAE]
    exact hFsup
  simpa [μ] using hfinal

private theorem global_energy_of_active_truncations {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b A : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hA : 0 ≤ A)
    (hnonneg : ∀ z : GeneralReference.continuation D b, 0 ≤ u z.val)
    (hsmu : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b)))
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation D b) u G)
    (hterminal : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ T ∂volume.restrict (Ioi b),
        PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G ≤ A)
    (hactive : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, b < T →
      Integrable (activeTruncation p ε u G)
        (volume.restrict (D.carrier ×ˢ Ioo b T))) :
    Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
        (volume.restrict (GeneralReference.continuation D b)) ∧
      (∫ z in GeneralReference.continuation D b, ‖G z‖ ^ p.val
        ∂volume) ≤ A ∧
      (∀ᵐ z ∂volume.restrict (GeneralReference.continuation D b),
        u z = 0 → G z = 0) := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let μ : Measure (Space n × ℝ) := volume.restrict U
  let gpow : Space n × ℝ → ℝ := fun z => ‖G z‖ ^ p.val
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.measurableSet.prod measurableSet_Ioi
  have hpowMeas : AEStronglyMeasurable gpow μ := by
    exact (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
      hcoh.1.norm
  have hlevelMeas (ε : ℝ) : NullMeasurableSet {z | ε < u z} μ := by
    change NullMeasurableSet ((fun z => u z) ⁻¹' Ioi ε) μ
    exact hsmu.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hactiveMeas (ε : ℝ) :
      AEStronglyMeasurable (activeTruncation p ε u G) μ := by
    change AEStronglyMeasurable
      ({z | ε < u z}.indicator gpow) μ
    exact (aestronglyMeasurable_indicator_iff₀ (hlevelMeas ε)).2 hpowMeas.restrict
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let F : ℕ → Space n × ℝ → ℝ≥0∞ := fun k z =>
    ENNReal.ofReal (activeTruncation p (e k) u G z)
  have hepos (k : ℕ) : 0 < e k := by
    dsimp [e]
    positivity
  have hemono (i j : ℕ) (hij : i ≤ j) : e j ≤ e i := by
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast (Nat.add_le_add_right hij 1)
    dsimp [e]
    exact one_div_le_one_div_of_le hi hij'
  have hFmeas (k : ℕ) : AEMeasurable (F k) μ := by
    exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      (hactiveMeas (e k))).aemeasurable
  have hFmono : Monotone F := by
    intro i j hij z
    have hval : activeTruncation p (e i) u G z ≤
        activeTruncation p (e j) u G z := by
      dsimp [activeTruncation]
      by_cases hi : e i < u z
      · have hj : e j < u z := lt_of_le_of_lt (hemono i j hij) hi
        simp [hi, hj]
      · by_cases hj : e j < u z
        · simp [hi, hj]
          positivity
        · simp [hi, hj]
    exact ENNReal.ofReal_le_ofReal hval
  have hFbound (k : ℕ) : ∫⁻ z, F k z ∂μ ≤ ENNReal.ofReal A := by
    have h := active_truncation_global_lintegral_bound p D b A (e k) u G
      (hepos k) (hterminal) (fun R hR => hactive (e k) (hepos k) R hR)
    exact h
  have hlimBound : ∫⁻ z, (⨆ k, F k z) ∂μ ≤ ENNReal.ofReal A := by
    rw [lintegral_iSup' hFmeas
      (Eventually.of_forall fun z i j hij => hFmono hij z)]
    exact iSup_le hFbound
  have hpoint (z : Space n × ℝ) (hzU : z ∈ U) :
      (⨆ k, F k z) = if 0 < u z then ENNReal.ofReal (gpow z) else 0 := by
    by_cases hpz : 0 < u z
    · have hthreshold : ∃ k : ℕ, e k < u z := by
        obtain ⟨k, hk⟩ := exists_nat_gt ((u z)⁻¹)
        have hInv : (u z)⁻¹ < (k : ℝ) := by exact_mod_cast hk
        have hden : (u z)⁻¹ < (k : ℝ) + 1 := by linarith
        have hprod : 1 < ((k : ℝ) + 1) * u z := by
          calc
            1 = (u z)⁻¹ * u z := by rw [inv_mul_cancel₀ hpz.ne']
            _ < ((k : ℝ) + 1) * u z := mul_lt_mul_of_pos_right hden hpz
        have hkpos : 0 < (k : ℝ) + 1 := by positivity
        refine ⟨k, ?_⟩
        dsimp [e]
        exact (div_lt_iff₀ hkpos).2 (by nlinarith [hprod])
      obtain ⟨k, hk⟩ := hthreshold
      apply le_antisymm
      · refine iSup_le fun j => ?_
        by_cases hj : e j < u z
        · simp [F, activeTruncation, hj, gpow, hpz]
        · simp [F, activeTruncation, hj, gpow, hpz]
      · rw [if_pos hpz]
        exact le_iSup_of_le k (by simp [F, activeTruncation, hk, gpow])
    · have hz0 : u z = 0 := by
        apply le_antisymm
        · exact le_of_not_gt hpz
        · exact hnonneg ⟨z, by simpa [U] using hzU⟩
      refine le_antisymm ?_ ?_
      · refine iSup_le fun k => ?_
        have he : ¬ e k < u z := by rw [hz0]; exact not_lt_of_ge (hepos k).le
        simp [F, activeTruncation, he]
      · simp [hz0]
  have hlimitAE : (fun z => ⨆ k, F k z) =ᵐ[μ]
      fun z => if 0 < u z then ENNReal.ofReal (gpow z) else 0 := by
    filter_upwards [ae_restrict_mem hUmeas] with z hzU
    exact hpoint z hzU
  have hzero := PParabolic.Equation.LocalEnergy.Weak.ae_coherent_gradient_eq_zero_on_level
    (p := p) (hU := (D.geometry.1.prod isOpen_Ioi)) hcoh 0
  have hpositiveAE : (fun z => if 0 < u z then ENNReal.ofReal (gpow z) else 0) =ᵐ[μ]
      fun z => ENNReal.ofReal (gpow z) := by
    filter_upwards [hzero, ae_restrict_mem hUmeas] with z hzeroz hzU
    by_cases hpz : 0 < u z
    · simp [hpz]
    · have huz : u z = 0 := by
        apply le_antisymm
        · exact le_of_not_gt hpz
        · exact hnonneg ⟨z, by simpa [U] using hzU⟩
      have hgzero := hzeroz huz
      simp [huz, hgzero, gpow]
      exact (Real.zero_rpow (ne_of_gt p.pos)).le
  have hlinG : ∫⁻ z, ENNReal.ofReal (gpow z) ∂μ ≤ ENNReal.ofReal A := by
    calc
      _ = ∫⁻ z, (if 0 < u z then ENNReal.ofReal (gpow z) else 0) ∂μ :=
        lintegral_congr_ae hpositiveAE.symm
      _ = ∫⁻ z, (⨆ k, F k z) ∂μ := lintegral_congr_ae hlimitAE.symm
      _ ≤ ENNReal.ofReal A := hlimBound
  have hpowNonneg : ∀ᵐ z ∂μ, 0 ≤ gpow z :=
    Eventually.of_forall fun _ => by positivity
  have hfinite : HasFiniteIntegral gpow μ := by
    change (∫⁻ z, ‖gpow z‖ₑ ∂μ) < ⊤
    have hnorm : (fun z => ‖gpow z‖ₑ) =ᵐ[μ]
        fun z => ENNReal.ofReal (gpow z) := by
      filter_upwards [hpowNonneg] with z hz
      simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg hz]
    rw [lintegral_congr_ae hnorm]
    exact lt_of_le_of_lt hlinG ENNReal.ofReal_lt_top
  have hInt : Integrable gpow μ := ⟨hpowMeas, hfinite⟩
  have hreal : (∫ z, gpow z ∂μ) ≤ A := by
    have hrealEq := integral_eq_lintegral_of_nonneg_ae hpowNonneg hpowMeas
    calc
      (∫ z, gpow z ∂μ) =
          (∫⁻ z, ENNReal.ofReal (gpow z) ∂μ).toReal := hrealEq
      _ ≤ (ENNReal.ofReal A).toReal :=
        ENNReal.toReal_mono (ne_of_lt ENNReal.ofReal_lt_top) hlinG
      _ = A := ENNReal.toReal_ofReal hA
  exact ⟨hInt, by simpa [μ, U] using hreal, hzero⟩

/-- For a nonnegative almost-everywhere strongly measurable value with a coherent gradient, an
initial zero strip, and an open spatial collar for each positive truncation, a common bound for
each positive truncation at almost every terminal time controls the total gradient energy. The
gradient vanishes almost everywhere on the zero level. -/
theorem obstacle_zero_trace_global_energy {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b A : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hA : 0 ≤ A)
    (hnonneg : ∀ z : GeneralReference.continuation D b, 0 ≤ u z.val)
    (hinitial : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0)
    (hcollar : ∀ ε : ℝ, 0 < ε →
      ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
        ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
          max (u (x, t) - ε) 0 = 0)
    (hsmu : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b)))
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation D b) u G)
    (hterminal : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ T ∂volume.restrict (Ioi b),
        PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G ≤ A) :
    Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
        (volume.restrict (GeneralReference.continuation D b)) ∧
      (∫ z in GeneralReference.continuation D b, ‖G z‖ ^ p.val
        ∂volume) ≤ A ∧
      (∀ᵐ z ∂volume.restrict (GeneralReference.continuation D b),
        u z = 0 → G z = 0) := by
  have hactive : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, b < T →
      Integrable (activeTruncation p ε u G)
        (volume.restrict (D.carrier ×ˢ Ioo b T)) := by
    intro ε hε T hT
    obtain ⟨N, hN, hfront, hcollarε⟩ := hcollar ε hε
    exact active_truncation_finite_horizon_integrable p D b T ε u G hε
      hinitial ⟨N, hN, hfront, hcollarε⟩ hsmu hcoh
  exact global_energy_of_active_truncations p D b A u G hA hnonneg
    hsmu hcoh hterminal hactive

private theorem truncation_mask_energy_bound {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T A ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hglobal : Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation D b)))
    (hglobalBound : (∫ z in GeneralReference.continuation D b,
      ‖G z‖ ^ p.val ∂volume) ≤ A)
    (hmask : MemLp (activeTruncationGradient ε u G) p.q
      (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T)) :
    Integrable (fun z : Space n × ℝ =>
      ‖activeTruncationGradient ε u G z‖ ^ p.val)
        (volume.restrict (D.carrier ×ˢ Ioo b T)) ∧
      (∫ z in D.carrier ×ˢ Ioo b T,
        ‖activeTruncationGradient ε u G z‖ ^ p.val ∂volume) ≤ A := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let S : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b T
  have hSsub : S ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, hbt, _⟩
    exact ⟨hx, hbt⟩
  have hSmeas : MeasurableSet S :=
    D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hGlocal : Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
      (volume.restrict S) :=
    hglobal.mono_measure (Measure.restrict_mono hSsub le_rfl)
  have hmaskLocal : Integrable
      (fun z : Space n × ℝ =>
        ‖activeTruncationGradient ε u G z‖ ^ p.val)
        (volume.restrict S) := by
    have hm := hmask.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict] at hm
    simpa [spaceTimeCylinder, S, p.q_toReal] using hm
  have hpoint (z : Space n × ℝ) :
      ‖activeTruncationGradient ε u G z‖ ^ p.val ≤ ‖G z‖ ^ p.val := by
    by_cases hz : ε < u z
    · simp [activeTruncationGradient, hz]
    · simp [activeTruncationGradient, hz,
        Real.zero_rpow (ne_of_gt p.pos)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hlocalBound : (∫ z in S, ‖G z‖ ^ p.val ∂volume) ≤ A := by
    calc
      _ ≤ ∫ z in U, ‖G z‖ ^ p.val ∂volume :=
        setIntegral_mono_set hglobal
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall hSsub)
      _ ≤ A := by simpa [U] using hglobalBound
  have hmaskBound : (∫ z in S,
      ‖activeTruncationGradient ε u G z‖ ^ p.val ∂volume) ≤ A := by
    calc
      _ = ∫ z, ‖activeTruncationGradient ε u G z‖ ^ p.val
          ∂volume.restrict S := rfl
      _ ≤ ∫ z, ‖G z‖ ^ p.val ∂volume.restrict S :=
        integral_mono_ae hmaskLocal hGlocal (Eventually.of_forall hpoint)
      _ = ∫ z in S, ‖G z‖ ^ p.val ∂volume := rfl
      _ ≤ A := hlocalBound
  exact ⟨by simpa only [S] using hmaskLocal, by simpa only [S] using hmaskBound⟩

private theorem source_truncations_uniform_profiles {n : ℕ} [NeZero n]
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T A Cgraph : ℝ)
    (hT : b < T)
    (hGraph : ∀ z : FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ‖z‖ ≤ Cgraph * ‖z.val.snd‖)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hprofiles : ∀ k : ℕ, ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : Space n → ℝ) =ᵐ[
          FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u (x, t) - zeroTraceLevel k) 0)
    (hcollars : ∀ k : ℕ, ∃ N : Set (Space n), IsOpen N ∧
      frontier D.carrier ⊆ N ∧
      ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
        max (u (x, t) - zeroTraceLevel k) 0 = 0)
    (hinitial : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0)
    (hsmu : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b)))
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation D b) u G)
    (hglobal : Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation D b)))
    (hglobalBound : (∫ z in GeneralReference.continuation D b,
      ‖G z‖ ^ p.val ∂volume) ≤ A)
    (hgradientAe : ∀ k : ℕ, ∀ᵐ R ∂volume.restrict (Ioi b),
      ∀ᵐ t ∂volume.restrict (Ioo b R),
        FunctionSpaces.HasWeakGradientOn D.carrier
          (fun x => max (u (x, t) - zeroTraceLevel k) 0)
          (fun x i => if zeroTraceLevel k < u (x, t) then G (x, t) i else 0)) :
    ∃ R : ℝ, T < R ∧
      ∃ w : ℕ → ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
        (∀ k, MemLp (w k) p.q (volume.restrict (Ioo b T))) ∧
        (∀ k, ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w k t).val.fst : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure D.carrier]
            fun x => max (u (x, t) - zeroTraceLevel k) 0) ∧
        (∀ k, ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w k t).val.snd : Space n → HilbertVec n) =ᵐ[
            FunctionSpaces.spatialMeasure D.carrier]
            fun x => activeTruncationGradient
              (zeroTraceLevel k) u G (x, t)) ∧
        (∀ k, eLpNorm (w k) p.q (volume.restrict (Ioo b T)) ≤
          ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val)) := by
  classical
  let P (k : ℕ) (R : ℝ) : Prop :=
    ∀ᵐ t ∂volume.restrict (Ioo b R),
      FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => max (u (x, t) - zeroTraceLevel k) 0)
        (fun x i => if zeroTraceLevel k < u (x, t) then G (x, t) i else 0)
  have hP (k : ℕ) : ∀ᵐ R ∂volume.restrict (Ioi b), P k R := hgradientAe k
  obtain ⟨R, hTR, hRgood⟩ := exists_common_good_terminal hT P hP
  have hprofilesR (k : ℕ) := hprofiles k
  have hgradientT (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => max (u (x, t) - zeroTraceLevel k) 0)
        (fun x i => if zeroTraceLevel k < u (x, t) then G (x, t) i else 0) := by
    have hBT : Ioo b T ⊆ Ioo b R := fun t ht => ⟨ht.1, lt_trans ht.2 hTR⟩
    exact (hRgood k).filter_mono
      (ae_mono (Measure.restrict_mono hBT le_rfl))
  have hmask (k : ℕ) : MemLp
      (activeTruncationGradient (zeroTraceLevel k) u G) p.q
      (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) := by
    have hactive := active_truncation_finite_horizon_integrable p D b T
      (zeroTraceLevel k) u G (zero_trace_level_pos k) hinitial
      (hcollars k) hsmu hcoh
    exact active_truncation_gradient_memLp p D b T
      (zeroTraceLevel k) u G hsmu hcoh hactive
  have henergy (k : ℕ) : Integrable
      (fun z : Space n × ℝ =>
        ‖activeTruncationGradient (zeroTraceLevel k) u G z‖ ^ p.val)
      (volume.restrict (D.carrier ×ˢ Ioo b T)) ∧
      (∫ z in D.carrier ×ˢ Ioo b T,
        ‖activeTruncationGradient (zeroTraceLevel k) u G z‖ ^ p.val
        ∂volume) ≤ A :=
    truncation_mask_energy_bound p D b T A (zeroTraceLevel k) u G
      hglobal hglobalBound (hmask k)
  obtain ⟨w, hw, hwvalue, hwgradient, hwnorm⟩ :=
    uniform_zeroTrace_truncation_profiles p D b T A Cgraph hGraph u G
      hprofiles hgradientT hmask (fun k => (henergy k).1)
      (fun k => (henergy k).2)
  exact ⟨R, hTR, w, hw, hwvalue, hwgradient, hwnorm⟩

/-- In dimension at least two and the Wiener exponent range, choose a canonical balayage
representative with its weak supersolution gradient and Riesz measure. The total gradient energy
is at most the obstacle bound times the Riesz mass of its support. On each finite horizon one
zero-trace Sobolev profile represents the value and the gradient almost everywhere in space at
almost every time. -/
theorem obstacle_zero_trace_limit
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U := GeneralReference.continuation D b
    let K := tsupport ψ.function
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    ∃ a : ℝ, 0 ≤ a ∧ (∀ y, ψ.function y ≤ a) ∧
      ∃ u : Space n × ℝ → ℝ, ∃ G : Space n × ℝ → HilbertVec n,
        (∀ z : U, (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
        IsWeakSupersolution p U u ∧
        (∀ z : U, 0 ≤ u z.val ∧ u z.val ≤ a) ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0) ∧
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : Analysis.smoothTestSubmodule U,
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
            (volume.restrict U) ∧
          (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : U | z.val ∈ K} ∧
        μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
        μ (Subtype.val ⁻¹' K) < ⊤ ∧
        Integrable (fun z : Space n × ℝ => ‖G z‖ ^ p.val)
          (volume.restrict U) ∧
        (∫ z in U, ‖G z‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal ∧
        (∀ᵐ z ∂volume.restrict U, u z = 0 → G z = 0) ∧
        (∀ T : ℝ, b < T →
          ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
            MemLp w p.q (volume.restrict (Ioo b T)) ∧
            (∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.fst : Space n → ℝ) =ᵐ[
                FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
            (∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
                FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t))) := by
  classical
  dsimp only
  let U := GeneralReference.continuation D b
  let K := tsupport ψ.function
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
  obtain ⟨a, ha, hψa, u, G, hucoe, hweak, hbound, hinitial, htrunc,
    hcoh, hidentity, hsupport, hmass, hfinite, hregularization, hterminal⟩ :=
      PParabolic.GeneralReference.obstacle_truncated_energy hn p hp D b ψ
  let A := a * (μ (Subtype.val ⁻¹' K)).toReal
  have hA : 0 ≤ A := mul_nonneg ha ENNReal.toReal_nonneg
  have hsmu : AEStronglyMeasurable u (volume.restrict U) := hweak.1.1
  have hcollar : ∀ ε : ℝ, 0 < ε →
      ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
        ∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
          max (u (x, t) - ε) 0 = 0 := by
    intro ε hε
    obtain ⟨N, hN, hfront, hcol, _hprof⟩ := htrunc ε hε
    exact ⟨N, hN, hfront, hcol⟩
  obtain ⟨hglobal, hglobalBound, hzero⟩ :=
    obstacle_zero_trace_global_energy p D b A u G hA
      (fun z => (hbound z).1) hinitial hcollar hsmu hcoh hterminal
  refine ⟨a, ha, hψa, u, G, hucoe, hweak, hbound, hinitial, hcoh,
    hidentity, hsupport, hmass, hfinite, hglobal, hglobalBound, hzero, ?_⟩
  intro T hT
  let : NeZero n := ⟨by omega⟩
  let ν := FunctionSpaces.spatialMeasure D.carrier
  let τ := (volume : Measure ℝ).restrict (Ioo b T)
  let S := D.carrier ×ˢ Ioo b T
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hprod : ν.prod τ = volume.restrict S := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hS : S ⊆ U := fun z hz => ⟨hz.1, hz.2.1⟩
  have hmeas := Measure.restrict_mono hS
    (le_rfl : (volume : Measure (Space n × ℝ)) ≤ volume)
  have huS : MemLp u p.q (ν.prod τ) := by
    have : IsFiniteMeasure (ν.prod τ) := inferInstance
    rw [hprod] at this ⊢
    apply MemLp.of_bound (hsmu.mono_measure hmeas) a
    filter_upwards [ae_restrict_mem
      (D.geometry.1.measurableSet.prod measurableSet_Ioo)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ⟨z, hS hz⟩).1]
    exact (hbound ⟨z, hS hz⟩).2
  have hGS : MemLp G p.q (ν.prod τ) := by
    have hsmG := hcoh.1.mono_measure hmeas
    have hpow : MemLp (fun z => ‖G z‖ ^ p.q.toReal) 1
        (volume.restrict S) :=
      memLp_one_iff_integrable.mpr
        (by simpa only [p.q_toReal] using hglobal.mono_measure hmeas)
    have hpow' : MemLp (fun z => ‖G z‖ ^ p.q.toReal)
        (p.q / p.q) (volume.restrict S) := by
      simpa only [ENNReal.div_self p.q_ne_zero p.q_lt_top.ne] using hpow
    rw [hprod]
    exact (memLp_norm_rpow_iff hsmG p.q_ne_zero p.q_lt_top.ne).mp hpow'
  have hposS : ∀ᵐ z ∂(ν.prod τ),
      0 ≤ u z ∧ (u z = 0 → G z = 0) := by
    rw [hprod]
    filter_upwards [hzero.filter_mono (ae_mono hmeas),
      ae_restrict_mem (D.geometry.1.measurableSet.prod measurableSet_Ioo)]
      with z hz hzS
    exact ⟨(hbound ⟨z, hS hzS⟩).1, hz⟩
  obtain ⟨Cgraph, hCgraph, hGraph⟩ :=
    FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound
      p D.geometry.1 D.geometry.2.2.1
  have hprofiles (k : ℕ) :=
    (htrunc (zeroTraceLevel k) (zero_trace_level_pos k)).choose_spec.2.2.2
      T hT
  have hcollars (k : ℕ) :=
    hcollar (zeroTraceLevel k) (zero_trace_level_pos k)
  have hgradientAe (k : ℕ) : ∀ᵐ R ∂volume.restrict (Ioi b),
      ∀ᵐ t ∂volume.restrict (Ioo b R),
        FunctionSpaces.HasWeakGradientOn D.carrier
          (fun x => max (u (x, t) - zeroTraceLevel k) 0)
          (fun x i => if zeroTraceLevel k < u (x, t) then G (x, t) i else 0) := by
    filter_upwards [hregularization (zeroTraceLevel k)
      (zero_trace_level_pos k)] with R hR
    obtain ⟨C, φ, hC, hCU, hφsupp, hφrange, hφmass, hgrad, _⟩ := hR
    exact hgrad
  obtain ⟨R, hTR, s, hs, hsv, hsg, hbounds⟩ :=
    source_truncations_uniform_profiles p D b T A Cgraph hT hGraph u G
      hprofiles hcollars hinitial hsmu hcoh hglobal hglobalBound hgradientAe
  have hCfinite : ENNReal.ofReal Cgraph *
      (ENNReal.ofReal A) ^ (1 / p.val) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr p.pos.le)
        ENNReal.ofReal_ne_top)
  have hfiniteProfile : ∀ᵐ t ∂τ,
      ∃ z : FunctionSpaces.ZeroTraceClass p D.geometry.1,
        ((z.val.fst : Space n → ℝ) =ᵐ[ν] fun x => u (x, t)) ∧
        ((z.val.snd : Space n → HilbertVec n) =ᵐ[ν]
          fun x => G (x, t)) ∧ Tendsto (fun k => s k t) atTop (𝓝 z) := by
    obtain ⟨Uval, _hUval, hUv⟩ := Analysis.Internal.exists_lp_sections p u huS
    obtain ⟨H, _hH, hHg⟩ := Analysis.Internal.exists_lp_sections p G hGS
    have hpossec := Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hposS
    filter_upwards [hUv, hHg, hpossec, ae_all_iff.mpr hsv,
      ae_all_iff.mpr hsg] with t hUt hHt hpost hst hgt
    have hdata : ∀ᵐ x ∂ν,
        (Uval t : Space n → ℝ) x = u (x, t) ∧
        (H t : Space n → HilbertVec n) x = G (x, t) ∧
        0 ≤ u (x, t) ∧ (u (x, t) = 0 → G (x, t) = 0) ∧
        (∀ k, ((s k t).val.fst : Space n → ℝ) x =
          max (u (x, t) - zeroTraceLevel k) 0) ∧
        (∀ k, ((s k t).val.snd : Space n → HilbertVec n) x =
          if zeroTraceLevel k < u (x, t) then G (x, t) else 0) := by
      filter_upwards [hUt, hHt, hpost, ae_all_iff.mpr hst,
        ae_all_iff.mpr hgt] with x hx hxg hp hv hg
      exact ⟨hx, hxg, hp.1, hp.2, hv, hg⟩
    have hvlim : Tendsto (fun k => (s k t).val.fst) atTop (𝓝 (Uval t)) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne (fun k => Lp.aestronglyMeasurable _)
        (Lp.memLp (Uval t)) (Lp.memLp (Uval t))
      · intro k
        filter_upwards [hdata] with x hx
        rw [hx.2.2.2.2.1 k, hx.1]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
          Real.norm_eq_abs, abs_of_nonneg hx.2.2.1]
        exact max_le (sub_le_self _ (zero_trace_level_pos k).le)
          hx.2.2.1
      · filter_upwards [hdata] with x hx
        simp_rw [hx.2.2.2.2.1]
        rw [hx.1]
        have h := ((tendsto_const_nhds (x := u (x, t))).sub
          zero_trace_level_tendsto).max
          (tendsto_const_nhds (x := (0 : ℝ)))
        simpa only [sub_zero, max_eq_left hx.2.2.1] using h
    have hglim : Tendsto (fun k => (s k t).val.snd) atTop (𝓝 (H t)) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne (fun k => Lp.aestronglyMeasurable _)
        (Lp.memLp (H t)) (Lp.memLp (H t))
      · intro k
        filter_upwards [hdata] with x hx
        rw [hx.2.2.2.2.2 k, hx.2.1]
        split_ifs <;> simp
      · filter_upwards [hdata] with x hx
        simp_rw [hx.2.2.2.2.2]
        rw [hx.2.1]
        by_cases hp : 0 < u (x, t)
        · have hlt : ∀ᶠ k in atTop,
              zeroTraceLevel k < u (x, t) :=
            zero_trace_level_tendsto.eventually (gt_mem_nhds hp)
          exact tendsto_const_nhds.congr' (hlt.mono fun k hk => (if_pos hk).symm)
        · have hz : G (x, t) = 0 :=
            hx.2.2.2.1 (le_antisymm (not_lt.mp hp) hx.2.2.1)
          simp [hz]
    let y : FunctionSpaces.SobolevLpPair p D.carrier :=
      WithLp.toLp p.q (Uval t, H t)
    have hylim : Tendsto (fun k => (s k t).val) atTop (𝓝 y) :=
      ((WithLp.prodContinuousLinearEquiv p.q ℝ _ _).symm.continuous.tendsto _).comp
        (hvlim.prodMk_nhds hglim)
    have hymem : y ∈ FunctionSpaces.zeroTraceGraph p D.geometry.1 :=
      (FunctionSpaces.Internal.isClosed_zeroTraceGraph p D.geometry.1).mem_of_tendsto
        hylim (Eventually.of_forall fun k => (s k t).property)
    refine ⟨⟨y, hymem⟩, hUt, hHt, ?_⟩
    exact (tendsto_subtype_rng).2 hylim
  let w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1 := fun t =>
    if h : ∃ z : FunctionSpaces.ZeroTraceClass p D.geometry.1,
        ((z.val.fst : Space n → ℝ) =ᵐ[ν] fun x => u (x, t)) ∧
        ((z.val.snd : Space n → HilbertVec n) =ᵐ[ν]
          fun x => G (x, t)) ∧ Tendsto (fun k => s k t) atTop (𝓝 z)
    then h.choose else 0
  have hw : ∀ᵐ t ∂τ,
      (((w t).val.fst : Space n → ℝ) =ᵐ[ν] (fun x => u (x, t))) ∧
      (((w t).val.snd : Space n → HilbertVec n) =ᵐ[ν] (fun x => G (x, t))) ∧
      Tendsto (fun k => s k t) atTop (𝓝 (w t)) := by
    filter_upwards [hfiniteProfile] with t ht
    simpa only [w, dif_pos ht] using ht.choose_spec
  have hwlim : ∀ᵐ t ∂τ, Tendsto (fun k => s k t) atTop (𝓝 (w t)) :=
    hw.mono fun t ht => ht.2.2
  have hwsm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hs k).aestronglyMeasurable) hwlim
  have hwnorm : eLpNorm w p.q τ ≤
      ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val) :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbounds)
      (fun k => (hs k).aestronglyMeasurable) hwsm hwlim
  have hwmem : MemLp w p.q τ :=
    (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).mpr (hwnorm.trans_lt hCfinite)
  have hwvalue : ∀ᵐ t ∂τ,
      ((w t).val.fst : Space n → ℝ) =ᵐ[ν] fun x => u (x, t) :=
    hw.mono fun t ht => ht.1
  have hwgradient : ∀ᵐ t ∂τ,
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[ν]
        fun x => G (x, t) := hw.mono fun t ht => ht.2.1
  exact ⟨w, hwmem, hwvalue, hwgradient⟩

end PParabolic.GeneralReference
