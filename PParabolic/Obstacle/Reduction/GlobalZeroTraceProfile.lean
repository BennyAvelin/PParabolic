/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.GeneralReference.ObstacleDatum

import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.Obstacle.Reduction.GlobalTruncationEnergy
import PParabolic.Obstacle.Reduction.InitialZeroStrip

/-! The global zero-trace profile for a canonical obstacle balayage. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

private theorem zeroTrace_profile_norm_bound {n : ℕ} [NeZero n]
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T A Cgraph : ℝ)
    (hGraph : ∀ z : FunctionSpaces.ZeroTraceClass p D.geometry.1,
      ‖z‖ ≤ Cgraph * ‖z.val.snd‖)
    (G : Space n × ℝ → HilbertVec n)
    (hGsm : AEStronglyMeasurable G
      (volume.restrict (GeneralReference.continuation D b)))
    (hEnergy : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation D b)))
    (hEnergyBound : (∫ z in GeneralReference.continuation D b,
      ‖G z‖ ^ p.val) ≤ A)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hwmeas : AEStronglyMeasurable w (volume.restrict (Ioo b T)))
    (hwgradient : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t)) :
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
  have hSsub : S ⊆ GeneralReference.continuation D b := by
    intro z hz
    change z.1 ∈ D.carrier ∧ b < z.2
    exact ⟨hz.1, hz.2.1⟩
  have hSmeasure : volume.restrict S ≤
      volume.restrict (GeneralReference.continuation D b) :=
    Measure.restrict_mono hSsub le_rfl
  have hEnergyS : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict S) := hEnergy.mono_measure hSmeasure
  have hSbound : (∫ z in S, ‖G z‖ ^ p.val) ≤ A := by
    apply (setIntegral_mono_set hEnergy
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall fun z hz => hSsub hz)).trans
    exact hEnergyBound
  have hprodEnergy : Integrable (fun z => ‖G z‖ ^ p.val) (μ.prod τ) := by
    rw [hprod]
    exact hEnergyS
  have hprodBound : (∫ z in S, ‖G z‖ ^ p.val ∂volume) ≤ A := hSbound
  have hprodLin : (∫⁻ z, ‖G z‖ₑ ^ p.val ∂(μ.prod τ)) ≤ ENNReal.ofReal A := by
    have hnonneg : ∀ᵐ z ∂(μ.prod τ), 0 ≤ ‖G z‖ ^ p.val :=
      Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
    have hconvert : (∫⁻ z, ‖G z‖ₑ ^ p.val ∂(μ.prod τ)) =
        ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂(μ.prod τ)) := by
      calc
        _ = ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂(μ.prod τ) := by
          apply lintegral_congr_ae
          filter_upwards with z
          have hnorm : ‖G z‖ₑ = ENNReal.ofReal (‖G z‖) := by
            rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
            exact congrArg ENNReal.ofReal (coe_nnnorm _)
          rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
        _ = ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂(μ.prod τ)) :=
          (ofReal_integral_eq_lintegral_ofReal hprodEnergy hnonneg).symm
    rw [hconvert]
    rw [← hprod] at hprodBound
    exact ENNReal.ofReal_le_ofReal hprodBound
  have hGprod : AEStronglyMeasurable G (μ.prod τ) := by
    rw [hprod]
    exact hGsm.mono_measure hSmeasure
  let Wgrad : ℝ → Lp (HilbertVec n) p.q μ := fun t => (w t).val.snd
  have hwgradSections : ∀ᵐ t ∂τ,
      (Wgrad t : Space n → HilbertVec n) =ᵐ[μ] fun x => G (x, t) := hwgradient
  have heLp : eLpNorm G p.q (μ.prod τ) = eLpNorm Wgrad p.q τ :=
    Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
      hGprod Wgrad hwgradSections
  have hgradNorm : eLpNorm Wgrad p.q τ ≤ (ENNReal.ofReal A) ^ (1 / p.val) := by
    rw [← heLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      p.q_ne_zero p.q_lt_top.ne hGprod, p.q_toReal, one_div]
    exact ENNReal.rpow_le_rpow hprodLin (inv_nonneg.mpr p.pos.le)
  have hwNorm : eLpNorm w p.q τ ≤
      ENNReal.ofReal Cgraph * eLpNorm Wgrad p.q τ := by
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwmeas
      (Eventually.of_forall fun t => hGraph (w t)) p.q
  calc
    eLpNorm w p.q τ ≤ ENNReal.ofReal Cgraph * eLpNorm Wgrad p.q τ := hwNorm
    _ ≤ ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val) :=
      mul_le_mul_right hgradNorm (ENNReal.ofReal Cgraph)

/-- (manuscript, `subsec:capacity-foundations`): the canonical obstacle balayage has one global
zero-trace profile and the prescribed ENNReal averaged initial value. -/
theorem obstacle_global_zero_profile {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      GeneralReference.HasZeroReferenceValues p D b u := by
  classical
  let U := GeneralReference.continuation D b
  obtain ⟨u₀, hu₀, _, hweak₀, _, _⟩ :=
    exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  obtain ⟨u₁, hu₁, _, _, _, _, ⟨δ₀, _, _, hδ₀, _, _, _, _, hstrip⟩⟩ :=
    obstacle_initial_strip hn p hp D b ψ
  obtain ⟨a, ha, _, u₂, G, hu₂, hweak₂, _, hinitial₂, hcoh₂,
    _, _, _, _, hEnergy, hEnergyBound, _, hprofiles⟩ :=
      obstacle_zero_trace_limit hn p hp D b ψ
  have hEq₀₁ (z : U) : u₀ z.val = u₁ z.val := by
    apply EReal.coe_injective
    exact (hu₀ z).trans (hu₁ z).symm
  have hEq₀₂ (z : U) : u₀ z.val = u₂ z.val := by
    apply EReal.coe_injective
    exact (hu₀ z).trans (hu₂ z).symm
  let : NeZero n := ⟨by omega⟩
  obtain ⟨Cgraph, hCgraph, hGraph⟩ :=
    FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound
      p D.geometry.1 D.geometry.2.2.1
  let A := a * ((GeneralReference.obstacleMeasure hn p hp D b ψ)
    (Subtype.val ⁻¹' tsupport ψ.function)).toReal
  have hCfinite : ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^
      (1 / p.val) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr p.pos.le)
        ENNReal.ofReal_ne_top)
  have hprofiles' : ∀ T : ℝ, b < T →
      ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        eLpNorm w p.q (volume.restrict (Ioo b T)) ≤
          ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : Space n → ℝ) =ᵐ[
            volume.restrict D.carrier] fun x => u₀ (x, t) := by
    intro T hT
    obtain ⟨w, hw, hwvalue, hwgradient⟩ := hprofiles T hT
    refine ⟨w, hw, ?_, ?_⟩
    · exact zeroTrace_profile_norm_bound p D b T A Cgraph hGraph G
        hcoh₂.1 hEnergy hEnergyBound w hw.aestronglyMeasurable hwgradient
    · filter_upwards [hwvalue, ae_restrict_mem measurableSet_Ioo] with t hvalue ht
      apply hvalue.trans
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      have hz : (x, t) ∈ U := by
        change x ∈ D.carrier ∧ b < t
        exact ⟨hx, ht.1⟩
      exact (hEq₀₂ ⟨(x, t), hz⟩).symm
  obtain ⟨w, hw, hwvalue⟩ :=
    PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
      p D.carrier D.geometry.1 b u₀
      (ENNReal.ofReal Cgraph * (ENNReal.ofReal A) ^ (1 / p.val))
      hCfinite hprofiles'
  have hsm : AEStronglyMeasurable u₀ (volume.restrict U) := hweak₀.1.1
  have haverage : Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
        ENNReal.ofReal ((u₀ (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    have hsmall : ∀ δ : ℝ, δ ∈ Ioo 0 δ₀ →
        (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
            ENNReal.ofReal ((u₀ (x, t)) ^ 2) = 0 := by
      intro δ hδ
      have hinner (t : ℝ) (ht : t ∈ Ioo b (b + δ)) :
          ∫⁻ x in D.carrier, ENNReal.ofReal ((u₀ (x, t)) ^ 2) = 0 := by
        calc
          _ = ∫⁻ x in D.carrier, (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
            have hz : (x, t) ∈ U := by
              change x ∈ D.carrier ∧ b < t
              exact ⟨hx, ht.1⟩
            have htu : u₀ (x, t) = u₁ (x, t) := hEq₀₁ ⟨(x, t), hz⟩
            have ht₀ : t < b + δ₀ := by linarith [hδ.2, ht.2]
            have hstrip' : u₁ (x, t) = 0 :=
              hstrip (x, t) ⟨hx, ht.1, ht₀⟩
            simp [htu, hstrip']
          _ = 0 := by simp
      have houter : ∫⁻ t in Ioo b (b + δ),
          ∫⁻ x in D.carrier,
            ENNReal.ofReal ((u₀ (x, t)) ^ 2) = 0 := by
        calc
          _ = ∫⁻ t in Ioo b (b + δ), (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hinner t ht
          _ = 0 := by simp
      simp [houter]
    have hevent : (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((u₀ (x, t)) ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      exact hsmall δ hδ
    exact tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)
  refine ⟨u₀, hu₀, ?_⟩
  change AEStronglyMeasurable u₀ (volume.restrict U) ∧
    (∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
      MemLp w p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
          fun x => u₀ (x, t)) ∧
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
        ENNReal.ofReal ((u₀ (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞))
  exact ⟨hsm, ⟨w, hw, hwvalue⟩, haverage⟩


end PParabolic.GeneralReference
