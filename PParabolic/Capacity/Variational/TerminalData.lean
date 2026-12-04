/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.EnergyCompetitors
public import PParabolic.Existence.HomogeneousReplacement.Terminal.UniformEnergy
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.Continuation.BoundedExtension
import PParabolic.Supersolutions.Continuation.GoodSlices
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Equation.Weak.Testing.GradientProductDuality

/-! Bounded terminal trace selection for finite energy competitors. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Capacity.Internal.Variational

/-- The clipped literal competitor supplies the exact weak and profile inputs
needed for this construction. -/
private theorem backward_energy_order_competitor_inputs {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.GeneralReference.IsEnergyCompetitor p d u G) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.GeneralReference.IsEnergyCompetitor p d (fun y => min (u y) 1) H ∧
      PParabolic.GeneralReference.energyCost p d (fun y => min (u y) 1) H ≤ PParabolic.GeneralReference.energyCost p d u G ∧
      PParabolic.IsWeakSupersolutionWith p
        (d.domain.carrier ×ˢ Ioo d.bottom d.top) (fun y => min (u y) 1) H ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
        d.bottom d.top (fun y => min (u y) 1) H ∧
      (∀ᵐ y ∂volume.restrict (d.domain.carrier ×ˢ Ioo d.bottom d.top),
        0 ≤ min (u y) 1 ∧ min (u y) 1 ≤ 1) ∧
      ∃ w : ℝ → PParabolic.SobolevZero p d.domain.geometry.1,
        MemLp w p.q (volume.restrict (Ioo d.bottom d.top)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom d.top),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            volume.restrict d.domain.carrier]
              (fun x => min (u (x,t)) 1) := by
  obtain ⟨H, hc, hcost⟩ := PParabolic.GeneralReference.exists_energyCompetitor_min_one p d u G h
  refine ⟨H, hc, hcost, ?_⟩
  let U : PParabolic.Space n × ℝ → ℝ := fun y => min (u y) 1
  let Q : Set (PParabolic.Space n × ℝ) :=
    d.domain.carrier ×ˢ Ioo d.bottom d.top
  have hQ : IsOpen Q := d.domain.geometry.1.prod isOpen_Ioo
  have hpoint (y : PParabolic.Space n × ℝ) (hy : y ∈ Q) :
      0 ≤ U y ∧ U y ≤ 1 := by
    exact ⟨hc.2.2.2.1 ⟨y, hy⟩, min_le_right _ _⟩
  have hbound : ∀ᵐ y ∂volume.restrict Q, 0 ≤ U y ∧ U y ≤ 1 :=
    (ae_restrict_mem hQ.measurableSet).mono (fun y hy => hpoint y hy)
  have hweak : PParabolic.IsWeakSupersolution p Q U := by
    apply PParabolic.IsSuperparabolic.isWeakSupersolution hn p (Or.inr hp2)
      Q hQ U hc.1
    intro y hy
    refine ⟨Set.univ, Filter.univ_mem, 1, ?_⟩
    intro x hx
    rw [abs_of_nonneg (hpoint x hx.2).1]
    exact (hpoint x hx.2).2
  obtain ⟨J, hcohJ, hsign⟩ := hweak.2
  obtain ⟨_, _, _, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hQ U hweak.1
  have hcohH := hc.2.2.1
  have hHJ : H =ᵐ[volume.restrict Q] J :=
    (huniq H hcohH.1 hcohH.2).1.symm.trans
      (huniq J hcohJ.1 hcohJ.2).1
  have hraw : PParabolic.IsWeakSupersolutionWith p Q U H := by
    refine ⟨PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
      hc.2.1.1 hcohH, ?_⟩
    intro φ hφ
    have heq : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
        p U H φ y) =ᵐ[volume.restrict Q]
        fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U J φ y := by
      filter_upwards [hHJ] with y he
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, he]
    exact (integral_congr_ae heq).trans_ge (hsign φ hφ)
  obtain ⟨_, ⟨w, hw, hwt, hwval⟩, _⟩ := hc.2.1
  classical
  let w₀ : ℝ → PParabolic.SobolevZero p d.domain.geometry.1 := fun t =>
    if ht : w t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace
        p d.domain.geometry.1
    then ⟨(w t).val, ht⟩ else 0
  have heq : (fun t => PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev
      p d.domain.geometry.1 (w₀ t)) =ᵐ[volume.restrict (Ioo d.bottom d.top)] w := by
    filter_upwards [hwt] with t ht
    simp [w₀, ht]
    rfl
  let embedding :=
    (PParabolic.FunctionSpaces.Internal.sobolevGraph p d.domain.geometry.1).subtypeL
  have hpair : MemLp (fun t => (w t).val) p.q
      (volume.restrict (Ioo d.bottom d.top)) := embedding.comp_memLp' hw
  have hcoe : (fun t => (w₀ t).val) =ᵐ[volume.restrict (Ioo d.bottom d.top)]
      fun t => (w t).val := by
    filter_upwards [heq] with t ht
    exact congrArg Subtype.val ht
  have hmeas : AEStronglyMeasurable w₀
      (volume.restrict (Ioo d.bottom d.top)) :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
      (hpair.aestronglyMeasurable.congr hcoe.symm)
  have hwm : MemLp w₀ p.q (volume.restrict (Ioo d.bottom d.top)) :=
    hpair.congr_norm hmeas (hcoe.symm.fun_comp norm)
  have hval : ∀ᵐ t ∂volume.restrict (Ioo d.bottom d.top),
      ((w₀ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict d.domain.carrier] fun x => U (x,t) := by
    filter_upwards [heq, hwval] with t ht hval
    change (((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev
      p d.domain.geometry.1 (w₀ t)).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict d.domain.carrier] fun x => U (x,t))
    rw [ht]
    exact hval
  have henergy :=
    (PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
      p d.domain.geometry.1 d.domain.geometry.2.2.1 U H hraw.1 w₀ hwm hval).1
  exact ⟨hraw, henergy, hbound, w₀, hwm, hval⟩

/-- Selects a good time of the continued source strictly after the original
terminal time and records its actual `MemLp.toLp` slice. -/
private theorem backward_energy_order_select_terminal {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (hbT : b < T)
    (U : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {M : ℝ} (hM : 0 ≤ M)
    (hU : PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b) U G)
    (hbound : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ U y ∧ U y ≤ M)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioi b)))
    (hwv : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict D.carrier] fun x => U (x,t)) :
    ∃ τ : ℝ, T < τ ∧ τ < T + 1 ∧
      ∃ huτ : MemLp (fun x : PParabolic.Space n => U (x, τ)) 2
          (PParabolic.FunctionSpaces.spatialMeasure D.carrier),
        ENNReal.ofReal
            (‖huτ.toLp (fun x => U (x,τ))‖ ^ 2 / 2) ≤
          essSup (PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D U)
            (volume.restrict (Ioi b)) ∧
        (∃ g : PParabolic.FunctionSpaces.ValueLp D.carrier,
          g = huτ.toLp (fun x => U (x,τ)) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
            0 ≤ g x ∧ g x ≤ M)) ∧
        (((w τ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (fun x => U (x,τ))) ∧
        Tendsto (fun δ : ℝ => δ⁻¹ *
          ∫ t in Ioo (τ - δ) (τ + δ),
            (∫ x, (U (x,t) - U (x,τ)) ^ 2
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
            ∂volume.restrict (Ioo b (T+1)))
          (𝓝[>] 0) (𝓝 0) := by
  let S := T + 1
  have hTS : T < S := by dsimp [S]; linarith
  have hbS : b < S := hbT.trans hTS
  have hQsub : D.carrier ×ˢ Ioo b S ⊆ D.carrier ×ˢ Ioi b :=
    Set.prod_mono Subset.rfl (fun _ ht => ht.1)
  have hR : volume.restrict (Ioo b S) ≤ volume.restrict (Ioi b) :=
    Measure.restrict_mono_set volume (fun _ ht => ht.1)
  have hUS := hU.restrict_open hQsub (D.geometry.1.prod isOpen_Ioo)
  have hwS := hw.mono_measure hR
  have hwvS := hwv.filter_mono (ae_mono hR)
  have hES :=
    (PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
      p D.geometry.1 D.geometry.2.2.1 U G hUS.1 w hwS hwvS).1
  obtain ⟨τs, _, hlim, g, hgood, _, _, hMS, _⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.continue_good_slices hn p (Or.inr hp2) D b S M hbS U G hUS hM
      (hbound.filter_mono (ae_mono (Measure.restrict_mono_set volume hQsub)))
      hES w hwS hwvS
  obtain ⟨j, hj⟩ := (hlim.eventually (Ioi_mem_nhds hTS)).exists
  have hj' : T < τs j := hj
  have hg := (hgood j).2.1
  have huτ := (memLp_congr_ae hg).mp (Lp.memLp (g j))
  have heq : huτ.toLp (fun x => U (x,τs j)) = g j :=
    Lp.ext (huτ.coeFn_toLp.trans hg.symm)
  refine ⟨τs j, hj', (hgood j).1.2, huτ, ?_, ⟨g j, heq.symm,
    (hgood j).2.2.2.1⟩, (hgood j).2.2.1, hMS j⟩
  rw [heq, (hgood j).2.2.2.2.1]
  exact ((hgood j).2.2.2.2.2).trans
    (essSup_mono_measure (Measure.absolutelyContinuous_of_le hR))

/-- A symmetric mean-square limit of a nonnegative integrable function gives
the corresponding left mean-square limit. -/
private theorem backward_energy_order_left_mean_of_symmetric_mean
    {b τ S : ℝ} (hbτ : b < τ) (hτS : τ < S)
    (F : ℝ → ℝ) (hF : Integrable F (volume.restrict (Ioo b S)))
    (hF0 : ∀ t, 0 ≤ F t)
    (hSym : Tendsto (fun δ : ℝ => δ⁻¹ *
      ∫ t in Ioo (τ - δ) (τ + δ), F t ∂volume.restrict (Ioo b S))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ => δ⁻¹ *
      ∫ t in Ioo (τ - δ) τ, F t ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hmargin : 0 < min (τ-b) (S-τ) :=
    lt_min (sub_pos.mpr hbτ) (sub_pos.mpr hτS)
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      δ < min (τ-b) (S-τ) :=
    (eventually_lt_nhds hmargin).filter_mono nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hSym
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (integral_nonneg hF0)
  · filter_upwards [self_mem_nhdsWithin, hδsmall] with δ hδ hsmall
    have hδpos : 0 < δ := hδ
    have hsub : Ioo (τ-δ) τ ⊆ Ioo (τ-δ) (τ+δ) :=
      fun t ht => ⟨ht.1, ht.2.trans (by linarith)⟩
    have hsubS : Ioo (τ-δ) τ ⊆ Ioo b S := by
      intro t ht
      have hleft := hsmall.trans_le (min_le_left (τ-b) (S-τ))
      exact ⟨by linarith [ht.1], ht.2.trans hτS⟩
    have hEq : (∫ t in Ioo (τ-δ) τ, F t
        ∂volume.restrict (Ioo b S)) =
        ∫ t in Ioo (τ-δ) τ, F t ∂volume := by
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsubS]
    rw [← hEq]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hδ.le)
    exact setIntegral_mono_set hF.integrableOn
      (Eventually.of_forall hF0) (Eventually.of_forall hsub)

private theorem backward_energy_order_integral_square_lp {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    (∫ x, (f x) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [real_inner_self_eq_norm_sq]
      simp [Real.norm_eq_abs]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

set_option linter.style.haveILetI false in
private theorem backward_energy_order_value_norm_bound {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (M : ℝ) (hM : 0 ≤ M)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      |f x| ≤ M) :
    ‖f‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure D.carrier).real
      Set.univ * M ^ 2 + 1 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hμtop : μ Set.univ < ∞ := by
    change (volume.restrict D.carrier) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact D.geometry.2.2.1.measure_lt_top
  letI c10gBackwardEnergyOrderFiniteMeasure : IsFiniteMeasure μ := ⟨hμtop⟩
  have hInt : Integrable (fun x => (f x) ^ 2) μ := by
    have hEq : (fun x => (f x) ^ 2) =ᵐ[μ]
        fun x => inner ℝ (f x) (f x) := by
      filter_upwards [] with x
      rw [real_inner_self_eq_norm_sq]
      simp [Real.norm_eq_abs]
    exact (integrable_congr hEq).2 (L2.integrable_inner f f)
  have hsq : (fun x => (f x) ^ 2) ≤ᵐ[μ] fun _ => M ^ 2 := by
    filter_upwards [hf] with x hx
    calc
      (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx)
          (add_nonneg hM (abs_nonneg (f x)))]
  have hmono := integral_mono_ae hInt (integrable_const (M ^ 2)) hsq
  have hnormSq : ‖f‖ ^ 2 ≤ μ.real Set.univ * M ^ 2 := by
    rw [← backward_energy_order_integral_square_lp D f]
    simpa [μ, PParabolic.FunctionSpaces.spatialMeasure,
      MeasureTheory.integral_const, smul_eq_mul] using hmono
  have hK : 0 ≤ μ.real Set.univ * M ^ 2 := by positivity
  nlinarith [sq_nonneg (‖f‖ - (μ.real Set.univ * M ^ 2 + 1))]

/-- Bounded good slices make the squared-distance slice integrable for the
left-mean squeeze. -/
private theorem backward_energy_order_square_slice_integrable {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (q : ℝ≥0∞)
    (b S : ℝ) (U : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier)
    (ha : MemLp a q (volume.restrict (Ioo b S)))
    (hprofile : ∀ᵐ t ∂volume.restrict (Ioo b S),
      (a t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t))
    (τ C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo b S), ‖a t‖ ≤ C)
    (hcenter : (a τ : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,τ))
    (hcenterBound : ‖a τ‖ ≤ C) :
    Integrable (fun t => ∫ x, (U (x,t) - U (x,τ)) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
      (volume.restrict (Ioo b S)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := volume.restrict (Ioo b S)
  let F : ℝ → ℝ := fun t => ∫ x, (U (x,t) - U (x,τ)) ^ 2 ∂μ
  let N : ℝ → ℝ := fun t => ‖a t - a τ‖ ^ 2
  have hEq : F =ᵐ[ν] N := by
    filter_upwards [hprofile] with t ht
    have hdiff : (fun x => U (x,t) - U (x,τ)) =ᵐ[μ]
        fun x => (a t - a τ) x := by
      filter_upwards [ht, hcenter, Lp.coeFn_sub (a t) (a τ)] with x hx hc hsub
      calc
        U (x,t) - U (x,τ) = a t x - a τ x := by rw [hx, hc]
        _ = (a t - a τ) x := hsub.symm
    have hsquare : (fun x => (U (x,t) - U (x,τ)) ^ 2) =ᵐ[μ]
        fun x => ((a t - a τ) x) ^ 2 := by
      filter_upwards [hdiff] with x hx
      rw [hx]
    change (∫ x, (U (x,t) - U (x,τ)) ^ 2 ∂μ) =
      ‖a t - a τ‖ ^ 2
    calc
      _ = ∫ x, ((a t - a τ) x) ^ 2 ∂μ := integral_congr_ae hsquare
      _ = ‖a t - a τ‖ ^ 2 := backward_energy_order_integral_square_lp D (a t - a τ)
  have hNmeas : AEStronglyMeasurable N ν := by
    change AEStronglyMeasurable (fun t => ‖a t - a τ‖ ^ 2) ν
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable
      ((ha.aestronglyMeasurable.sub aestronglyMeasurable_const))
  have hNbound : ∀ᵐ t ∂ν, ‖N t‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [hbound] with t ht
    have hdiff : ‖a t - a τ‖ ≤ 2 * C := by
      calc
        ‖a t - a τ‖ ≤ ‖a t‖ + ‖a τ‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add ht hcenterBound
        _ = 2 * C := by ring
    change |‖a t - a τ‖ ^ 2| ≤ (2 * C) ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hdiff
  have hNint : Integrable N ν :=
    (integrable_const ((2 * C) ^ 2)).mono' hNmeas hNbound
  have hFint : Integrable F ν := (integrable_congr hEq).2 hNint
  simpa only [F, μ, ν] using hFint

private theorem backward_energy_order_cost_slice_eq {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ) :
    (∫⁻ x in D.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2) ∂volume) =
    PParabolic.Supersolutions.Internal.Continuation.sliceEnergy D u t := by
  rw [PParabolic.Supersolutions.Internal.Continuation.sliceEnergy]
  change (∫⁻ x in D.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2) ∂volume) =
    (1 / 2 : ℝ≥0∞) *
      ∫⁻ x, ENNReal.ofReal (u (x,t) ^ 2)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hpoint : ∀ x : PParabolic.Space n,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2) =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (u (x,t) ^ 2) := by
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
      norm_num
    intro x
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [hhalf]
  rw [show (∫⁻ x in D.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x,t) ^ 2) ∂volume) =
        ∫⁻ x in D.carrier,
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (u (x,t) ^ 2) ∂volume by
    apply lintegral_congr_ae
    exact ae_of_all _ hpoint]
  rw [lintegral_const_mul' (1 / 2 : ℝ≥0∞)
    (fun x => ENNReal.ofReal (u (x,t) ^ 2)) (by norm_num)]

/-- Clips the literal finite energy competitor, continues that same pair once,
and selects a compatible actual late slice with its zero-trace profile and
energy control. -/
theorem backward_energy_order_terminal_data {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (u₀ : PParabolic.Space n × ℝ → ℝ)
    (G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hcompetitor : PParabolic.GeneralReference.IsEnergyCompetitor p d u₀ G₀) :
    ∃ Gc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.GeneralReference.IsEnergyCompetitor p d (fun y => min (u₀ y) 1) Gc ∧
      PParabolic.GeneralReference.energyCost p d (fun y => min (u₀ y) 1) Gc ≤
        PParabolic.GeneralReference.energyCost p d u₀ G₀ ∧
      ∃ (U : PParabolic.Space n × ℝ → ℝ)
        (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (w : ℝ → PParabolic.SobolevZero p d.domain.geometry.1),
        (∀ y ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top,
          U y = min (u₀ y) 1) ∧
        PParabolic.IsWeakSupersolutionWith p
          (d.domain.carrier ×ˢ Ioi d.bottom) U HU ∧
        (∀ᵐ y ∂volume.restrict
          (d.domain.carrier ×ˢ Ioo d.bottom d.top), HU y = Gc y) ∧
        MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            volume.restrict d.domain.carrier] fun x => U (x,t)) ∧
        (∀ᵐ y ∂volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom),
          0 ≤ U y ∧ U y ≤ 1) ∧
        MemLp HU p.q
          (volume.restrict (d.domain.carrier ×ˢ Ioi d.bottom)) ∧
        ∃ τ : ℝ, d.top < τ ∧ τ < d.top + 1 ∧
          ∃ huτ : MemLp (fun x : PParabolic.Space n => U (x,τ)) 2
              (PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier),
            Tendsto (fun δ : ℝ => δ⁻¹ *
              ∫ t in Ioo (τ - δ) τ,
                (∫ x, (U (x,t) - U (x,τ)) ^ 2
                  ∂PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier)
                ∂volume)
              (𝓝[>] 0) (𝓝 0) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
              d.domain.carrier d.bottom τ U HU ∧
            (∀ᵐ t ∂volume.restrict (Ioo d.bottom τ),
              ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
                volume.restrict d.domain.carrier] fun x => HU (x,t)) ∧
            MemLp
              (fun q : PParabolic.Space n ×
                PParabolic.FunctionSpaces.Evolution.Time d.bottom τ =>
                  HU (q.1,q.2.val)) p.q
              (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                d.domain.carrier d.bottom τ) ∧
            PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p d.domain
              (b := d.bottom) (τ := τ)
              (huτ.toLp (fun x => U (x,τ)))
              (fun q : PParabolic.Space n ×
                PParabolic.FunctionSpaces.Evolution.Time d.bottom τ =>
                  HU (q.1,q.2.val)) ≤
              3 * (PParabolic.GeneralReference.energyCost p d u₀ G₀).toReal := by
  classical
  let b := d.bottom
  let T := d.top
  let D := d.domain
  have hbt : b < T := d.bottom_lt_top
  rcases backward_energy_order_competitor_inputs hn p hp2 d u₀ G₀ hcompetitor with
    ⟨Gc,hclip,hclipCost,hweakClip,henergyClip,hboundClip,wclip,
      hwclip,hwclipValue⟩
  obtain ⟨c,hc,hcontinue⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.exists_bounded_supersolution_continuation hn p (Or.inr hp2)
  rcases hcontinue D b T hbt (fun y => min (u₀ y) 1) Gc hweakClip 1
      (by norm_num) hboundClip henergyClip ⟨wclip,hwclip,hwclipValue⟩ with
    ⟨U,HU,hagree,hweak,hgradientOld,hwdata,hbound,hHmem,
      hSliceSup,hGradientBudget,_,_⟩
  rcases hwdata with ⟨w,hw,hwvalue⟩
  obtain ⟨τ,hTτ,hτT1,huτ,hTerminalHalf,
      ⟨gsel,hgselEq,hgselBound⟩,hwAtτ,hSymmetric⟩ :=
    backward_energy_order_select_terminal hn p hp2 D hbt U HU
      (M := 1) (by norm_num) hweak hbound w hw hwvalue
  have hτpositive : b < τ := hbt.trans hTτ
  have hτwindow : Ioo b τ ⊆ Ioi b := fun _ ht => ht.1
  have hQwindow : D.carrier ×ˢ Ioo b τ ⊆ D.carrier ×ˢ Ioi b :=
    Set.prod_mono Subset.rfl (fun _ ht => ht.1)
  have hTimeWindow : volume.restrict (Ioo b τ) ≤ volume.restrict (Ioi b) :=
    Measure.restrict_mono_set volume hτwindow
  have hValueMemWindow := hw.mono_measure hTimeWindow
  have hValueWindow := hwvalue.filter_mono (ae_mono hTimeWindow)
  have hRawWindow :
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        (D.carrier ×ˢ Ioo b τ) U HU := by
    refine ⟨(hweak.1).1.mono_measure
        (Measure.restrict_mono_set volume hQwindow),
      (hweak.1).2.1.mono_measure
        (Measure.restrict_mono_set volume hQwindow), ?_⟩
    intro E hEopen hEcompact a c hac hclosure
    exact (hweak.1).2.2 E hEopen hEcompact a c hac
      (hclosure.trans hQwindow)
  obtain ⟨hEnergyWindow,hGradientProfile⟩ :=
    PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
      p D.geometry.1 D.geometry.2.2.1 U HU hRawWindow w hValueMemWindow
      hValueWindow
  have hHwindowAmbient : MemLp HU p.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)) :=
    hHmem.mono_measure (Measure.restrict_mono_set volume hQwindow)
  have hHwindow : MemLp
      (fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ => HU (q.1,q.2.val))
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
    change MemLp (HU ∘ PParabolic.Equation.Internal.cylinderProductToSpaceTime)
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)
    exact hHwindowAmbient.comp_measurePreserving
      (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime
        D.carrier b τ)
  have hpEnergy : PParabolic.IsEnergyExponent n p :=
    PParabolic.IsWienerExponent.isEnergyExponent hn p (Or.inr hp2)
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.isEnergyExponent_iff n p).1 hpEnergy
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
      PParabolic.FunctionSpaces.DirichletSpace.fromClass] using h
  let a : ℝ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t => J (w t)
  have hTimeS : volume.restrict (Ioo b (T + 1)) ≤ volume.restrict (Ioi b) :=
    Measure.restrict_mono_set volume (fun _ ht => ht.1)
  have hwS : MemLp w p.q (volume.restrict (Ioo b (T + 1))) :=
    hw.mono_measure hTimeS
  have ha : MemLp a p.q (volume.restrict (Ioo b (T + 1))) := by
    simpa only [a, Function.comp_def] using J.comp_memLp' hwS
  have hprofile : ∀ᵐ t ∂volume.restrict (Ioo b (T + 1)),
      (a t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => U (x,t) := by
    filter_upwards [hwvalue.filter_mono (ae_mono hTimeS)] with t ht
    exact (hclassValue (w t)).trans ht
  have hBoundS : ∀ᵐ z ∂volume.restrict
      (D.carrier ×ˢ Ioo b (T + 1)), 0 ≤ U z ∧ U z ≤ 1 := by
    exact hbound.filter_mono (ae_mono
      (Measure.restrict_mono_set volume (Set.prod_mono Subset.rfl
        (fun _ ht => ht.1))))
  have hBoundSlices :=
    PParabolic.Supersolutions.Internal.Continuation.ae_timeSlices_mem_Icc_of_ae D b (T + 1) 1 U hBoundS
  let C : ℝ :=
    (PParabolic.FunctionSpaces.spatialMeasure D.carrier).real Set.univ * 1 ^ 2 + 1
  have hC : 0 ≤ C := by positivity
  have hProfileBound : ∀ᵐ t ∂volume.restrict (Ioo b (T + 1)),
      ‖a t‖ ≤ C := by
    filter_upwards [hBoundSlices,hprofile] with t hbx hval
    have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        |a t x| ≤ 1 := by
      filter_upwards [hbx,hval] with x hx hvalx
      rw [hvalx]
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    simpa [C] using backward_energy_order_value_norm_bound D 1
      (by norm_num) (a t) hpoint
  have hcenter : (a τ : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => U (x,τ) := (hclassValue (w τ)).trans hwAtτ
  have hGselEq : a τ = gsel := by
    apply Lp.ext
    filter_upwards [hcenter,huτ.coeFn_toLp] with x hcx htx
    calc
      a τ x = U (x,τ) := hcx
      _ = huτ.toLp (fun x => U (x,τ)) x := htx.symm
      _ = gsel x := by rw [hgselEq]
  have hGselPoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      |gsel x| ≤ 1 := by
    filter_upwards [hgselBound] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hcenterBound : ‖a τ‖ ≤ C := by
    rw [hGselEq]
    simpa [C] using backward_energy_order_value_norm_bound D 1
      (by norm_num) gsel hGselPoint
  have hSquareIntegrable := backward_energy_order_square_slice_integrable
    D p.q b (T + 1) U a ha hprofile τ C hC hProfileBound hcenter hcenterBound
  have hLeftMean := backward_energy_order_left_mean_of_symmetric_mean
    hτpositive (by linarith : τ < T + 1)
    (fun t => ∫ x, (U (x,t) - U (x,τ)) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
    hSquareIntegrable
    (fun t => integral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _))
    hSymmetric
  let A : ℝ≥0∞ := PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy D
    (fun y => min (u₀ y) 1) b T
  let B : ℝ≥0∞ := ∫⁻ y in D.carrier ×ˢ Ioo b T,
    ENNReal.ofReal (‖Gc y‖ ^ p.val) ∂volume
  have hAeq : A = essSup (fun t => ∫⁻ x in D.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * (min (u₀ (x,t)) 1) ^ 2)
        ∂volume) (volume.restrict (Ioo b T)) := by
    unfold A PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy
    apply essSup_congr_ae
    filter_upwards [] with t
    exact (backward_energy_order_cost_slice_eq D
      (fun y => min (u₀ y) 1) t).symm
  have hCostSplit : PParabolic.GeneralReference.energyCost p d
      (fun y => min (u₀ y) 1) Gc = A + B := by
    unfold PParabolic.GeneralReference.energyCost
    rw [hAeq]
  have hOriginalFinite : PParabolic.GeneralReference.energyCost p d u₀ G₀ < ⊤ :=
    hcompetitor.2.2.2.2.2
  have hABle : A + B ≤ PParabolic.GeneralReference.energyCost p d u₀ G₀ := by
    rw [← hCostSplit]
    exact hclipCost
  have hABfinite : A + B < ⊤ := lt_of_le_of_lt hABle hOriginalFinite
  have hAfin : A < ⊤ := lt_of_le_of_lt
    (le_add_of_nonneg_right (show 0 ≤ B from bot_le)) hABfinite
  have hBfin : B < ⊤ := lt_of_le_of_lt
    (le_add_of_nonneg_left (show 0 ≤ A from bot_le)) hABfinite
  have hHalfA : ENNReal.ofReal
      (‖huτ.toLp (fun x => U (x,τ))‖ ^ 2 / 2) ≤ A := by
    simpa [A, PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy]
      using hTerminalHalf.trans hSliceSup
  have hRayGradientBudget :
      (∫⁻ y, ENNReal.ofReal (‖HU y‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ B + A := by
    simpa [A,B, PParabolic.Supersolutions.Internal.Continuation.essSupSliceEnergy]
      using hGradientBudget
  have hGradientIntegrableAmbient : Integrable
      (fun y => ‖HU y‖ ^ p.val)
      (volume.restrict (D.carrier ×ˢ Ioo b τ)) := by
    have hpq0 : p.q ≠ 0 := by simp [PParabolic.Exponent.q, p.pos]
    have hpqtop : p.q ≠ ⊤ := by simp [PParabolic.Exponent.q]
    have h := hHwindowAmbient.integrable_norm_rpow hpq0 hpqtop
    simpa only [PParabolic.Exponent.q_toReal] using h
  have hGradientIntegrableSubtype : Integrable
      (fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          ‖HU (q.1,q.2.val)‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
    have hpq0 : p.q ≠ 0 := by simp [PParabolic.Exponent.q, p.pos]
    have hpqtop : p.q ≠ ⊤ := by simp [PParabolic.Exponent.q]
    have h := hHwindow.integrable_norm_rpow hpq0 hpqtop
    simpa only [PParabolic.Exponent.q_toReal] using h
  have hAmbientLintegralBound :
      (∫⁻ y, ENNReal.ofReal (‖HU y‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioo b τ)) ≤ B + A := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (‖HU y‖ ^ p.val)
          ∂volume.restrict (D.carrier ×ˢ Ioi b) := by
        apply lintegral_mono' (Measure.restrict_mono_set volume hQwindow)
        intro y
        exact le_rfl
      _ ≤ B + A := hRayGradientBudget
  have hAmbientRealEq :
      (∫ y, ‖HU y‖ ^ p.val
        ∂volume.restrict (D.carrier ×ˢ Ioo b τ)) =
      (∫⁻ y, ENNReal.ofReal (‖HU y‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioo b τ)).toReal := by
    have hnonneg : 0 ≤ ∫ y, ‖HU y‖ ^ p.val
        ∂volume.restrict (D.carrier ×ˢ Ioo b τ) :=
      integral_nonneg_of_ae (ae_of_all _ fun _ => by positivity)
    calc
      _ = (ENNReal.ofReal
          (∫ y, ‖HU y‖ ^ p.val
            ∂volume.restrict (D.carrier ×ˢ Ioo b τ))).toReal :=
        (ENNReal.toReal_ofReal hnonneg).symm
      _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hGradientIntegrableAmbient
          (ae_of_all _ fun _ => by positivity)]
  have hSubtypeRealEq :
      (∫ q, ‖HU (q.1,q.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
      (∫ y, ‖HU y‖ ^ p.val
        ∂volume.restrict (D.carrier ×ˢ Ioo b τ)) := by
    exact PParabolic.Equation.Internal.integral_comp_cylinderProductToSpaceTime
      D.carrier b τ (fun y => ‖HU y‖ ^ p.val)
  have hGradientRealBound :
      (∫ q, ‖HU (q.1,q.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤
        (B + A).toReal := by
    rw [hSubtypeRealEq, hAmbientRealEq]
    have hBAfinite : B + A < ⊤ := by simpa [add_comm] using hABfinite
    exact ENNReal.toReal_mono hBAfinite.ne hAmbientLintegralBound
  have hTerminalRealBound : ‖huτ.toLp (fun x => U (x,τ))‖ ^ 2 ≤
      2 * A.toReal := by
    have h := (ENNReal.ofReal_le_iff_le_toReal hAfin.ne).mp hHalfA
    nlinarith
  have hEnergyBound :
      PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p D (b := b) (τ := τ)
        (huτ.toLp (fun x => U (x,τ)))
        (fun q : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b τ => HU (q.1,q.2.val)) ≤
          3 * (PParabolic.GeneralReference.energyCost p d u₀ G₀).toReal := by
    unfold PParabolic.Existence.Internal.Replacement.terminalFluxEnergy
    calc
      _ ≤ 2 * A.toReal + (B + A).toReal :=
        add_le_add hTerminalRealBound hGradientRealBound
      _ ≤ 3 * (A + B).toReal := by
        rw [ENNReal.toReal_add hBfin.ne hAfin.ne,
          ENNReal.toReal_add hAfin.ne hBfin.ne]
        have hBnonneg : 0 ≤ B.toReal := ENNReal.toReal_nonneg
        nlinarith
      _ ≤ 3 * (PParabolic.GeneralReference.energyCost p d u₀ G₀).toReal := by
        have hcostReal := ENNReal.toReal_mono hOriginalFinite.ne hABle
        exact mul_le_mul_of_nonneg_left hcostReal (by norm_num)
  refine ⟨Gc,hclip,hclipCost,U,HU,w,?_,hweak,hgradientOld,hw,hwvalue,
    hbound,hHmem,τ,hTτ,hτT1,huτ,?_,hEnergyWindow,hGradientProfile,
    hHwindow,hEnergyBound⟩
  · intro y hy
    exact hagree y hy
  · exact hLeftMean

end PParabolic.Capacity.Internal.Variational
