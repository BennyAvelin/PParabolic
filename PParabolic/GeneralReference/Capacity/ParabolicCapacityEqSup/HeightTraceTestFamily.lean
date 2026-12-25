/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.IsPotentialRieszMeasure

import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.SmoothApproximation.TransitionPrimitive
import PParabolic.Comparison.TimeOrder.InitialDistributionOrder
import PParabolic.Equation.Weak.Testing.SignedEnergyDistribution
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightTraceAdmissibility
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightAlignedHorizon

/-! # Height trace test family

Proof-specific assembly of the exact regularized zero-trace test-family data
for the fixed-height parabolic-capacity comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

private theorem height_mass_zero_trace_order_on_horizon
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d)
    (ψ : GeneralReference.ObstacleDatum d.domain d.bottom)
    (v : Space n × ℝ → ℝ)
    (_hv : ∀ z : GeneralReference.continuation d.domain d.bottom,
      (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom ψ z)
    (_hVweak : IsWeakSupersolution p
      (GeneralReference.continuation d.domain d.bottom) v)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    (hVRiesz : IsRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom) v μ)
    (hvzero : GeneralReference.HasZeroReferenceValues p d.domain d.bottom v)
    (hKplateau : d.compactSet ⊆ interior {z | ψ.function z = d.height})
    (hvplateau : ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ interior {y | ψ.function y = d.height} → v z.val = d.height)
    (hvbound : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ v z.val ∧ v z.val ≤ d.height)
    {T : ℝ} (hT : d.bottom < T)
    (Gsrc Gobs : Space n × ℝ → HilbertVec n)
    (hsrcEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T u Gsrc)
    (hobsEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T v Gobs) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder
      d.domain.carrier d.bottom T), u z ≤ v z := by
  classical
  let D := d.domain.carrier
  let Q := PParabolic.spaceTimeCylinder D d.bottom T
  let w : Space n × ℝ → ℝ := fun z => u z - v z
  let g : Space n × ℝ → HilbertVec n := fun z => Gsrc z - Gobs z
  let A : Space n × ℝ → HilbertVec n := fun z =>
    Equation.pFlux p (Gsrc z) - Equation.pFlux p (Gobs z)
  have hAorig := hA
  have hVRieszOrig := hVRiesz
  rcases hA with
    ⟨hνlocal, hνregular, hνsupport, hsourceBound, _hUlocal,
      ⟨_G, _hG, _htests, htrace, _hprofiles⟩⟩
  rcases hVRiesz with ⟨hμlocal, hμregular, _GRiesz, _hGRiesz, _hμtests⟩
  letI : IsLocallyFiniteMeasure ν := hνlocal
  letI : Measure.Regular ν := hνregular
  letI : IsLocallyFiniteMeasure μ := hμlocal
  letI : Measure.Regular μ := hμregular
  let ν' : Measure (D ×ˢ Ioi d.bottom) := ν
  let μ' : Measure (D ×ˢ Ioi d.bottom) := μ
  letI : IsLocallyFiniteMeasure ν' := hνlocal
  letI : Measure.Regular ν' := hνregular
  letI : IsLocallyFiniteMeasure μ' := hμlocal
  letI : Measure.Regular μ' := hμregular
  have hAligned := height_mass_aligned_horizon p d ν u v hAorig μ
    hVRieszOrig hvzero hT Gsrc Gobs hsrcEnergy hobsEnergy
  rcases hAligned with ⟨hZT, hAmem, hidentity⟩
  have hQmeasure : Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T =
      volume.restrict Q := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hQmeas : MeasurableSet Q :=
    d.domain.geometry.1.measurableSet.prod measurableSet_Ioo
  have huLp : MemLp u p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hsrcEnergy.value_memLp
  have hvLp : MemLp v p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hobsEnergy.value_memLp
  have hgsrcLp : MemLp Gsrc p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hsrcEnergy.gradient_memLp
  have hgobsLp : MemLp Gobs p.q (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hobsEnergy.gradient_memLp
  have hwLp : MemLp w p.q (volume.restrict Q) := by
    dsimp [w]
    exact huLp.sub hvLp
  have hgLp : MemLp g p.q (volume.restrict Q) := by
    dsimp [g]
    exact hgsrcLp.sub hgobsLp
  have hAmemQ : MemLp A p.dual.q (volume.restrict Q) := by
    simpa only [D, Q, A, PParabolic.spaceTimeCylinder] using hAmem
  have hZTQ : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => w (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D] s.toFun ∧
        (fun x => g (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.grad x) := by
    simpa only [D, Q, w, g, PParabolic.spaceTimeCylinder] using hZT
  have huMeas : AEStronglyMeasurable u (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hsrcEnergy.value_memLp.aestronglyMeasurable
  have hvMeas : AEStronglyMeasurable v (volume.restrict Q) := by
    rw [← hQmeasure]
    exact hobsEnergy.value_memLp.aestronglyMeasurable
  have huTop : MemLp u ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound huMeas d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have huz := hsourceBound ⟨z, hz.1, hz.2.1⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [huz.1], huz.2⟩
  have hvTop : MemLp v ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound hvMeas d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hvz := hvbound ⟨z, hz.1, hz.2.1⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hvz.1], hvz.2⟩
  have hwTop : MemLp w ⊤ (volume.restrict Q) := by
    apply memLp_top_of_bound (huMeas.sub hvMeas) d.height
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have huz := hsourceBound ⟨z, hz.1, hz.2.1⟩
    have hvz := hvbound ⟨z, hz.1, hz.2.1⟩
    rw [Real.norm_eq_abs]
    dsimp [w]
    exact abs_le.mpr ⟨by linarith [huz.1, hvz.2], by linarith [huz.2, hvz.1]⟩
  have huNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact (hsourceBound ⟨z, hz.1, hz.2.1⟩).1
  have hvNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact (hvbound ⟨z, hz.1, hz.2.1⟩).1
  let O : Set (Space n × ℝ) := interior {z | ψ.function z = d.height}
  have hOopen : IsOpen O := isOpen_interior
  have hKO : d.compactSet ⊆ O := hKplateau
  have hOU : O ⊆ D ×ˢ Ioi d.bottom := by
    intro z hz
    change z ∈ interior {y | ψ.function y = d.height} at hz
    have hψmem : z ∈ {y : Space n × ℝ | ψ.function y = d.height} :=
      interior_subset hz
    have hψz : ψ.function z = d.height := hψmem
    have hψnz : ψ.function z ≠ 0 := by
      rw [hψz]
      exact d.height_pos.ne'
    have hzsupport : z ∈ tsupport ψ.function :=
      (subset_tsupport (f := ψ.function)) (Function.mem_support.mpr hψnz)
    exact ψ.support_subset hzsupport
  have hwO : ∀ z, z ∈ O ∩ Q → w z ≤ 0 := by
    intro z hz
    have hzO : z ∈ interior {y | ψ.function y = d.height} := by
      simpa only [O] using hz.1
    have hvz := hvplateau ⟨z, hOU hz.1⟩ hzO
    have huz := (hsourceBound ⟨z, ⟨hz.2.1, hz.2.2.1⟩⟩).2
    dsimp [w]
    linarith
  have hidentity' := hidentity
  have hνsupport' : ν'.support ⊆ Subtype.val ⁻¹' d.compactSet := hνsupport
  have hdist := PParabolic.Equation.LocalEnergy.Weak.height_mass_energy_distribution p D
    d.domain.geometry.1 d.domain.geometry.2.2.1 d.bottom T hT
    w hwLp hwTop g hgLp hZTQ A hAmemQ d.compactSet d.isCompact ν' μ' hνsupport'
    (by
      convert hidentity' using 1
      all_goals rfl)
    O hOopen hKO hOU hwO
  have hmonoFlux : ∀ z : Space n × ℝ,
      0 ≤ inner ℝ (A z) (deriv Real.smoothTransition (w z) • g z) := by
    intro z
    have hN : 0 ≤ deriv Real.smoothTransition (w z) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hP := Equation.Internal.pFlux_monotone p (Gsrc z) (Gobs z)
    change 0 ≤ inner ℝ
      (Equation.pFlux p (Gsrc z) - Equation.pFlux p (Gobs z))
      (deriv Real.smoothTransition (w z) • (Gsrc z - Gobs z))
    rw [real_inner_smul_right]
    exact mul_nonneg hN hP
  have hweak : ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo d.bottom T → (∀ t, 0 ≤ θ t) →
      (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (u z - v z) * deriv θ z.2) ≤ 0 := by
    intro θ hθsmooth hθcompact hθsupport hθnonneg
    have hdistθ := hdist θ hθsmooth hθcompact hθsupport hθnonneg
    have hfluxNonneg :
        0 ≤ ∫ z in Q, θ z.2 * inner ℝ (A z)
          (deriv Real.smoothTransition (w z) • g z) := by
      apply integral_nonneg_of_ae
      filter_upwards with z
      exact mul_nonneg (hθnonneg z.2) (hmonoFlux z)
    have hsum :
        (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * deriv θ z.2) +
          ∫ z in Q, θ z.2 * inner ℝ (A z)
            (deriv Real.smoothTransition (w z) • g z) ≤ 0 := by
      simpa only [D, Q, PParabolic.spaceTimeCylinder] using hdistθ
    have hfirst : (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * deriv θ z.2) ≤ 0 := by
      linarith
    simpa only [w] using hfirst
  have horder := PParabolic.Comparison.ae_le_of_zero_initial_trace_of_distribution_inequality p D d.domain.geometry.1
    d.domain.geometry.2.2.1 (b := d.bottom) (T := T) (c₀ := d.top)
    hT d.bottom_lt_top
    u v huLp hvLp huTop hvTop huNonneg hvNonneg htrace hweak
  simpa only [D, Q, PParabolic.spaceTimeCylinder] using horder

/-- Output predicate for the exact regularized zero-trace test-family producer
for one member of the fixed outer family. -/
abbrev height_mass_zero_trace_admissibility_test_family_target
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ)
    (v : Space n × ℝ → ℝ)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    {T : ℝ} (Gsrc Gobs : Space n × ℝ → HilbertVec n) : Prop :=
    let Q := PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T
    let q : Space n × ℝ → ℝ := fun z => max (u z - v z) 0
    let qGrad : Space n × ℝ → HilbertVec n := fun z =>
      FunctionSpaces.SobolevTruncation.levelGradient 0 (u - v)
        (Gsrc - Gobs) z
    ∃ (F H : ℕ → Space n × ℝ → ℝ)
      (G : ℕ → Space n × ℝ → HilbertVec n)
      (φ : ℕ → ℕ → Analysis.smoothTestSubmodule
        (GeneralReference.continuation d.domain d.bottom)),
      (∀ m, MemLp (F m) p.q (volume.restrict Q) ∧
        MemLp (G m) p.q (volume.restrict Q) ∧
        Integrable (H m) (volume.restrict Q)) ∧
      (Tendsto (fun m => eLpNorm (F m - q)
        p.q (volume.restrict Q)) atTop (𝓝 0)) ∧
      (Tendsto (fun m => eLpNorm (G m - qGrad)
        p.q (volume.restrict Q)) atTop (𝓝 0)) ∧
      (∀ m, (∀ z, 0 ≤ F m z) ∧
        (∀ᵐ z ∂volume.restrict Q, ‖F m z‖ ≤ d.height) ∧
        (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          ∃ w : FunctionSpaces.W10pFunction d.domain.carrier p.q,
            (fun x => F m (x,t)) =ᵐ[
              FunctionSpaces.spatialMeasure d.domain.carrier] w.toFun ∧
            (fun x => G m (x,t)) =ᵐ[
              FunctionSpaces.spatialMeasure d.domain.carrier]
              fun x => HilbertVec.ofVec (w.grad x)) ∧
        (∃ a c : ℝ, d.bottom < a ∧ a < c ∧ c < T ∧
          ∀ k, tsupport (φ m k).val ⊆
            d.domain.carrier ×ˢ Icc a c) ∧
        (∀ η : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
          HasCompactSupport η → tsupport η ⊆ Q →
          (∫ z in Q, F m z * fderiv ℝ η z (0,1)) =
            -(∫ z in Q, H m z * η z)) ∧
        Tendsto (fun k => eLpNorm ((φ m k).val - F m)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testSpatialGradient
            (φ m k).val z - G m z)
          p.q (volume.restrict Q)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testTimeDerivative
            (φ m k).val z - H m z)
          1 (volume.restrict Q)) atTop (𝓝 0) ∧
        (∀ k, tsupport (φ m k).val ⊆ Q ∧
          tsupport (φ m k).val ∩ d.compactSet = ∅)) ∧
      (∀ m, TendstoUniformlyOn
        (fun k (z : GeneralReference.continuation d.domain d.bottom) =>
          (φ m k).val z.val)
        (fun z => F m z.val) atTop μ.support)

/-- The exact regularized zero-trace test-family producer for one member of
the fixed outer family, with uniform convergence on the full actual Riesz
support. -/
theorem height_mass_zero_trace_admissibility_regularized_test_family
    {n : ℕ} (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ)
    (hA : (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d)
    (ψ : GeneralReference.ObstacleDatum d.domain d.bottom)
    (v : Space n × ℝ → ℝ)
    (hv : ∀ z : GeneralReference.continuation d.domain d.bottom,
      (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom ψ z)
    (hKplateau : d.compactSet ⊆ interior {z | ψ.function z = d.height})
    (hvplateau : ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ interior {y | ψ.function y = d.height} → v z.val = d.height)
    (hVweak : IsWeakSupersolution p
      (GeneralReference.continuation d.domain d.bottom) v)
    (μ : Measure (GeneralReference.continuation d.domain d.bottom))
    (hVRiesz : IsRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom) v μ)
    (hvzero : GeneralReference.HasZeroReferenceValues p d.domain d.bottom v)
    (hvnonneg : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ v z.val)
    (hvbound : ∀ z : GeneralReference.continuation d.domain d.bottom,
      v z.val ≤ d.height)
    {T : ℝ} (hT : d.bottom < T)
    (Gsrc Gobs : Space n × ℝ → HilbertVec n)
    (hsrcEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T u Gsrc)
    (hobsEnergy : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
      d.bottom T v Gobs) :
    height_mass_zero_trace_admissibility_test_family_target
      p d u v μ (T := T) Gsrc Gobs := by
  classical
  let Q := PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T
  let q : Space n × ℝ → ℝ := fun z => max (u z - v z) 0
  let qGrad : Space n × ℝ → HilbertVec n := fun z =>
    FunctionSpaces.SobolevTruncation.levelGradient 0 (u - v)
      (Gsrc - Gobs) z
  have horder := height_mass_zero_trace_order_on_horizon p d ν u hA ψ v hv
    hVweak μ hVRiesz hvzero hKplateau hvplateau
    (fun z => ⟨hvnonneg z, hvbound z⟩) hT Gsrc Gobs hsrcEnergy hobsEnergy
  have hqzero : q =ᵐ[volume.restrict Q] 0 := by
    filter_upwards [horder] with z hz
    have hle : u z - v z ≤ 0 := by linarith
    simp [q, max_eq_right hle]
  have hqGradZero : qGrad =ᵐ[volume.restrict Q] 0 := by
    filter_upwards [horder] with z hz
    have hnot : ¬ v z < u z := by linarith
    simp [qGrad, FunctionSpaces.SobolevTruncation.levelGradient, hnot]
  let F : ℕ → Space n × ℝ → ℝ := fun _ _ => 0
  let H : ℕ → Space n × ℝ → ℝ := fun _ _ => 0
  let G : ℕ → Space n × ℝ → HilbertVec n := fun _ _ => 0
  let φ : ℕ → ℕ → Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom) := fun _ _ => 0
  refine ⟨F, H, G, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    simp [F, H, G]
  · have hnorm : ∀ m : ℕ,
      eLpNorm (F m - q) p.q (volume.restrict Q) = 0 := by
      intro m
      have heq : F m - q =ᵐ[volume.restrict Q] 0 := by
        filter_upwards [hqzero] with z hz
        simp [F, hz]
      rw [eLpNorm_congr_ae heq]
      simp
    have hseq : (fun m : ℕ => eLpNorm (F m - q) p.q
        (volume.restrict Q)) = fun _ => (0 : ℝ≥0∞) := funext hnorm
    rw [hseq]
    exact tendsto_const_nhds
  · have hnorm : ∀ m : ℕ,
      eLpNorm (G m - qGrad) p.q (volume.restrict Q) = 0 := by
      intro m
      have heq : G m - qGrad =ᵐ[volume.restrict Q] 0 := by
        filter_upwards [hqGradZero] with z hz
        simp [G, hz]
      rw [eLpNorm_congr_ae heq]
      simp
    have hseq : (fun m : ℕ => eLpNorm (G m - qGrad) p.q
        (volume.restrict Q)) = fun _ => (0 : ℝ≥0∞) := funext hnorm
    rw [hseq]
    exact tendsto_const_nhds
  · intro m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      simp [F]
    · filter_upwards with z
      simp [F, d.height_pos.le]
    · obtain ⟨w₀, hw₀val, hw₀grad⟩ :=
        FunctionSpaces.Internal.exists_w10p_zero d.domain.carrier p
      filter_upwards with t
      refine ⟨w₀, ?_, ?_⟩
      · filter_upwards with x
        simpa [F] using (congrFun hw₀val x).symm
      · filter_upwards with x
        have hx := congrFun hw₀grad x
        simp [G, HilbertVec.ofVec, WithLp.toLp_zero, hx]
    · refine ⟨(2 * d.bottom + T) / 3, (d.bottom + 2 * T) / 3, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · intro k
        simp [φ]
    · intro η hηsmooth hηcompact hηsupport
      simp [F, H]
    · have hnorm : ∀ k : ℕ,
        eLpNorm ((φ m k).val - F m) p.q (volume.restrict Q) = 0 := by
        intro k
        simp [φ, F]
      have hseq : (fun k : ℕ => eLpNorm ((φ m k).val - F m) p.q
          (volume.restrict Q)) = fun _ => (0 : ℝ≥0∞) := funext hnorm
      rw [hseq]
      exact tendsto_const_nhds
    · have hnorm : ∀ k : ℕ,
        eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testSpatialGradient
            (φ m k).val z - G m z)
          p.q (volume.restrict Q) = 0 := by
        intro k
        simp [φ, G, Equation.LocalEnergy.Weak.testSpatialGradient,
          HilbertVec.ofVec, PParabolic.HilbertVec.ofVec_zero]
      have hseq : (fun k : ℕ => eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testSpatialGradient
            (φ m k).val z - G m z)
          p.q (volume.restrict Q)) = fun _ => (0 : ℝ≥0∞) := funext hnorm
      rw [hseq]
      exact tendsto_const_nhds
    · have hnorm : ∀ k : ℕ,
        eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testTimeDerivative
            (φ m k).val z - H m z)
          1 (volume.restrict Q) = 0 := by
        intro k
        simp [φ, H, Equation.LocalEnergy.Weak.testTimeDerivative]
      have hseq : (fun k : ℕ => eLpNorm
          (fun z => Equation.LocalEnergy.Weak.testTimeDerivative
            (φ m k).val z - H m z)
          1 (volume.restrict Q)) = fun _ => (0 : ℝ≥0∞) := funext hnorm
      rw [hseq]
      exact tendsto_const_nhds
    · intro k
      simp [φ]
  · intro m
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards with k
    intro z hz
    simpa [φ, F] using hε

/-- Exact fixed-family output returned by the writer's horizon package. -/
abbrev height_mass_zero_trace_fixed_family_horizon_package
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (N : Set (Space n × ℝ)) (T₀ : ℝ) : Prop :=
    IsCompact N ∧
    N ⊆ GeneralReference.continuation d.domain d.bottom ∧
    N ⊆ d.domain.carrier ×ˢ Ioo d.bottom T₀ ∧
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j).function ∧
      HasCompactSupport (ψ j).function ∧ tsupport (ψ j).function ⊆ N ∧
      d.compactSet ⊆ interior {z | (ψ j).function z = d.height} ∧
      ∀ z, 0 ≤ (ψ j).function z ∧ (ψ j).function z ≤ d.height) ∧
    (∀ j, d.compactSet ⊆ tsupport (ψ j).function) ∧
    (∀ z, Antitone (fun j => (ψ j).function z)) ∧
    (∀ j, tsupport (ψ (j + 1)).function ⊆ tsupport (ψ j).function) ∧
    (∀ O : Set (Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
      ∀ᶠ j in Filter.atTop, tsupport (ψ j).function ⊆ O) ∧
    (∀ z, Filter.Tendsto (fun j => (ψ j).function z) Filter.atTop
      (𝓝 (d.height * Set.indicator d.compactSet (fun _ => (1 : ℝ)) z))) ∧
    ∀ j, ∃ v : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
          (ψ j) z) ∧
      IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) v ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        z.val ∈ interior {y | (ψ j).function y = d.height} →
          v z.val = d.height) ∧
      GeneralReference.HasZeroReferenceValues p d.domain d.bottom v ∧
      GeneralReference.IsPotentialRieszMeasure p
        (GeneralReference.continuation d.domain d.bottom)
        (GeneralReference.balayage p d.domain d.bottom (ψ j))
        (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) ∧
      IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) v
        (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j))

/-- One fixed outer-family member, its plateau, and its actual potential/Riesz
witnesses. This data is reused for every source and horizon. -/
abbrev height_mass_zero_trace_member_package
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (j : ℕ) (v : Space n × ℝ → ℝ) : Prop :=
    d.compactSet ⊆ interior {z | (ψ j).function z = d.height} ∧
    (∀ z : GeneralReference.continuation d.domain d.bottom,
      (v z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
        (ψ j) z) ∧
    IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) v ∧
    (∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
    (∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ interior {y | (ψ j).function y = d.height} →
        v z.val = d.height) ∧
    GeneralReference.HasZeroReferenceValues p d.domain d.bottom v ∧
    GeneralReference.IsPotentialRieszMeasure p
      (GeneralReference.continuation d.domain d.bottom)
      (GeneralReference.balayage p d.domain d.bottom (ψ j))
      (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j)) ∧
    IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) v
      (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j))

/-- The output package: one fixed smooth outer-obstacle family, one
actual potential/Riesz witness per member, and admissible test families for
every source pair and finite horizon using the given coherent gradients. -/
theorem height_mass_zero_trace_admissibility
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) :
    ∃ (ψ : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
      (N : Set (Space n × ℝ)) (T₀ : ℝ),
      height_mass_zero_trace_fixed_family_horizon_package
        hn p hp d ψ N T₀ ∧
      (∀ j, ∃ v : Space n × ℝ → ℝ,
        height_mass_zero_trace_member_package hn p hp d ψ j v ∧
        ∀ _hMember : height_mass_zero_trace_member_package
            hn p hp d ψ j v,
          ∀ (ν : Measure (GeneralReference.continuation d.domain d.bottom))
            (u : Space n × ℝ → ℝ)
            (_hA : (ν, u) ∈ PParabolic.Internal.TierC.ParabolicCapacityEqSup.sourceFiniteProfileClass p d)
            {T : ℝ} (_hT : d.bottom < T)
            (Gsrc Gobs : Space n × ℝ → HilbertVec n),
            Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
              d.bottom T u Gsrc →
            Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier
              d.bottom T v Gobs →
            height_mass_zero_trace_admissibility_test_family_target
              p d u v
              (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j))
              (T := T) Gsrc Gobs) := by
  classical
  obtain ⟨ψ, N, T₀, hFamily⟩ :=
    height_mass_zero_trace_admissibility_fixed_outer_family_horizon
      hn p hp d
  rcases hFamily with ⟨hN, hNU, hNT, hobs, hcarrier, hanti, hnested,
    hnear, hlimit, hrealizes⟩
  refine ⟨ψ, N, T₀, ?_, ?_⟩
  · exact ⟨hN, hNU, hNT, hobs, hcarrier, hanti, hnested, hnear, hlimit,
      hrealizes⟩
  · intro j
    obtain ⟨v, hv, hVweak, hvbounds, hvplateau, hvzero, hpotential,
      hVRiesz⟩ := hrealizes j
    obtain ⟨_, _, _, hKplateau, _⟩ := hobs j
    have hMember : height_mass_zero_trace_member_package
        hn p hp d ψ j v :=
      ⟨hKplateau, hv, hVweak, hvbounds, hvplateau, hvzero,
        hpotential, hVRiesz⟩
    refine ⟨v, hMember, ?_⟩
    intro _hMember ν u _hA T _hT Gsrc Gobs hsrcEnergy hobsEnergy
    rcases hMember with ⟨hKplateau, hv, hVweak, hvbounds, hvplateau,
      hvzero, _hpotential, hVRiesz⟩
    have hvnonneg : ∀ z : GeneralReference.continuation d.domain d.bottom,
        0 ≤ v z.val := fun z => (hvbounds z).1
    have hvbound : ∀ z : GeneralReference.continuation d.domain d.bottom,
        v z.val ≤ d.height := fun z => (hvbounds z).2
    exact height_mass_zero_trace_admissibility_regularized_test_family
      p d ν u _hA (ψ j) v hv hKplateau hvplateau hVweak
      (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (ψ j))
      hVRiesz hvzero hvnonneg hvbound _hT
      Gsrc Gobs hsrcEnergy hobsEnergy

end PParabolic.Internal.TierC.ParabolicCapacityEqSup
