/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Equation.Weak.LocalSobolevCoherence
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero

import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Capacity.Evolution.SourceGlobalProfile
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! # Height source profiles

Proof-specific source-profile data and the homogeneous initial path used in the
fixed-height parabolic-capacity comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup
open Wiener.Evolution

/-- The all-height comparison class `A_D` consists of compactly supported Radon sources and their fixed real profiles, with the expanded finite-horizon source premises on a general reference domain. -/
def sourceFiniteProfileClass {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) :
    Set (Measure (GeneralReference.continuation d.domain d.bottom) ×
      (Space n × ℝ → ℝ)) :=
  {q |
    IsLocallyFiniteMeasure q.1 ∧
    Measure.Regular q.1 ∧
    q.1.support ⊆
      Subtype.val ⁻¹' d.compactSet ∧
    (∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ q.2 z.val ∧ q.2 z.val ≤ d.height) ∧
    Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (GeneralReference.continuation d.domain d.bottom) q.2 ∧
    ∃ G : Space n × ℝ → HilbertVec n,
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (GeneralReference.continuation d.domain d.bottom) q.2 G ∧
      (∀ φ : Analysis.smoothTestSubmodule
          (GeneralReference.continuation d.domain d.bottom),
        Integrable
          (Equation.LocalEnergy.Weak.weakIntegrand p q.2 G φ.val)
          (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
        Integrable (fun z : GeneralReference.continuation d.domain d.bottom =>
          φ.val z.val) q.1 ∧
        (∫ z in GeneralReference.continuation d.domain d.bottom,
          Equation.LocalEnergy.Weak.weakIntegrand p q.2 G φ.val z) =
          ∫ z : GeneralReference.continuation d.domain d.bottom,
            φ.val z.val ∂q.1) ∧
    Tendsto
      (fun t : ℝ => eLpNorm (fun x => q.2 (x, t)) 2
        (FunctionSpaces.spatialMeasure d.domain.carrier))
      (Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
    (∀ T : ℝ, ∀ _hbt : d.bottom < T,
      ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
        MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          ((w t).val.fst : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure d.domain.carrier]
            fun x => q.2 (x, t))}

/-- Membership in `A_D` expands to exactly the
all-height source premises on the same measure and profile, with no solver,
uniqueness, maximality, or averaged-initial-value field. -/
theorem source_finite_profile_class {n : ℕ}
    (_hn : 2 ≤ n) (p : Exponent) (_hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (u : Space n × ℝ → ℝ) :
    (ν, u) ∈ sourceFiniteProfileClass p d ↔
      IsLocallyFiniteMeasure ν ∧
      Measure.Regular ν ∧
      ν.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      (∀ z : GeneralReference.continuation d.domain d.bottom,
        0 ≤ u z.val ∧ u z.val ≤ d.height) ∧
      Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (GeneralReference.continuation d.domain d.bottom) u ∧
      ∃ G : Space n × ℝ → HilbertVec n,
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (GeneralReference.continuation d.domain d.bottom) u G ∧
        (∀ φ : Analysis.smoothTestSubmodule
            (GeneralReference.continuation d.domain d.bottom),
          Integrable
            (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
            (volume.restrict (GeneralReference.continuation d.domain d.bottom)) ∧
          Integrable (fun z : GeneralReference.continuation d.domain d.bottom =>
            φ.val z.val) ν ∧
          (∫ z in GeneralReference.continuation d.domain d.bottom,
            Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
            ∫ z : GeneralReference.continuation d.domain d.bottom,
              φ.val z.val ∂ν) ∧
      Tendsto
        (fun t : ℝ => eLpNorm (fun x => u (x, t)) 2
          (FunctionSpaces.spatialMeasure d.domain.carrier))
        (Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
      (∀ T : ℝ, ∀ _hbt : d.bottom < T,
        ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : Space n → ℝ) =ᵐ[
              FunctionSpaces.spatialMeasure d.domain.carrier]
              fun x => u (x, t)) := by
  rfl


private theorem exists_initial_source_gap {n : ℕ}
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (hsupp : ν.support ⊆ Subtype.val ⁻¹' d.compactSet) :
    ∃ ε : ℝ, 0 < ε ∧ d.bottom + ε < d.top ∧
      ν (Subtype.val ⁻¹' (d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + ε))) = 0 := by
  classical
  have hbt : d.bottom < d.top := d.bottom_lt_top
  by_cases hK : d.compactSet.Nonempty
  · let S := Prod.snd '' d.compactSet
    have hScompact : IsCompact S := d.isCompact.image continuous_snd
    have hSnonempty : S.Nonempty := hK.image Prod.snd
    obtain ⟨t₀, ht₀S, ht₀min⟩ := hScompact.exists_isMinOn hSnonempty continuousOn_id
    have hbt₀ : d.bottom < t₀ := by
      rcases ht₀S with ⟨z, hz, rfl⟩
      have hzQ := d.subset hz
      change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
      exact hzQ.2.1
    let ε := min ((t₀ - d.bottom) / 2) ((d.top - d.bottom) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith [hbt])
    have hεtop : d.bottom + ε < d.top := by
      dsimp [ε]
      have hhalf : (d.top - d.bottom) / 2 < d.top - d.bottom := by linarith [hbt]
      have hmin := min_le_right ((t₀ - d.bottom) / 2) ((d.top - d.bottom) / 2)
      linarith
    have hKtime : ∀ z ∈ d.compactSet, d.bottom + ε < z.2 := by
      intro z hz
      have hzS : z.2 ∈ S := ⟨z, hz, rfl⟩
      have hmin := ht₀min hzS
      change t₀ ≤ z.2 at hmin
      have hεmin : ε ≤ (t₀ - d.bottom) / 2 := min_le_left _ _
      have hεsmall : ε < t₀ - d.bottom := by linarith
      linarith
    have hstrip :
        Subtype.val ⁻¹' (d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + ε)) ⊆ ν.supportᶜ := by
      intro z hz hs
      have hzK : z.val ∈ d.compactSet := hsupp hs
      rcases hz with ⟨_, ht⟩
      exact (not_lt_of_ge (le_of_lt (hKtime z.val hzK))) ht.2
    refine ⟨ε, hε, hεtop, ?_⟩
    exact measure_mono_null hstrip ν.measure_compl_support
  · let ε := (d.top - d.bottom) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [hbt]
    have hεtop : d.bottom + ε < d.top := by dsimp [ε]; linarith [hbt]
    have hstrip :
        Subtype.val ⁻¹' (d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + ε)) ⊆ ν.supportᶜ := by
      intro z hz hs
      have : d.compactSet.Nonempty := ⟨z.val, hsupp hs⟩
      exact hK this
    exact ⟨ε, hε, hεtop, measure_mono_null hstrip ν.measure_compl_support⟩

private theorem source_test_integral_zero {n : ℕ}
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    {ε : ℝ} (hgap : ν (Subtype.val ⁻¹'
      (d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + ε))) = 0)
    (φ : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom))
    (hφ : tsupport φ.val ⊆
      d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + ε)) :
    (∫ z : GeneralReference.continuation d.domain d.bottom,
      φ.val z.val ∂ν) = 0 := by
  have hae : ∀ᵐ z ∂ν, φ.val z.val = 0 := by
    apply ae_iff.mpr
    apply measure_mono_null ?_ hgap
    intro z hz
    have hts : z.val ∈ tsupport φ.val := subset_closure hz
    exact hφ hts
  exact integral_eq_zero_of_ae hae

private theorem hpath_initial_eq_zero_of_square_average {n : ℕ}
    {D : Set (Space n)} {b T : ℝ} (hbt : b < T)
    (u : Space n × ℝ → ℝ)
    (P : FunctionSpaces.Evolution.HPath D b T)
    (hraw : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => u (x, t.val))
    (hsquare : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ *
      ∫⁻ t in Ioo b (b + h), ∫⁻ x in D,
        ENNReal.ofReal ((u (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞))) :
    P (FunctionSpaces.Evolution.initialTime hbt) = 0 := by
  let F : ℝ → FunctionSpaces.ValueLp D := fun t =>
    P (projIcc b T hbt.le t)
  have hF : Continuous F := P.continuous.comp continuous_projIcc
  have hFb : F b = P (FunctionSpaces.Evolution.initialTime hbt) := by
    dsimp [F]
    rw [projIcc_left]
    rfl
  by_contra hne
  let c : ℝ := ‖P (FunctionSpaces.Evolution.initialTime hbt)‖
  have hc : 0 < c := by
    dsimp [c]
    exact norm_pos_iff.mpr hne
  have hnear : ∀ᶠ t in 𝓝 b, c / 2 < ‖F t‖ := by
    have hbase : c / 2 < ‖F b‖ := by
      rw [hFb]
      dsimp [c]
      linarith
    exact (hF.continuousAt.norm).eventually (Ioi_mem_nhds hbase)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      0 < h ∧ h < min δ (T - b) := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        (gt_mem_nhds (lt_min hδ (sub_pos.mpr hbt)))] with h hh hlt
    exact ⟨hh, hlt⟩
  have hlarge : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      (ENNReal.ofReal h)⁻¹ *
        ∫⁻ t in Ioo b (b + h), ∫⁻ x in D,
          ENNReal.ofReal ((u (x, t)) ^ 2) < ENNReal.ofReal ((c / 2) ^ 2) := by
    have hC : 0 < ENNReal.ofReal ((c / 2) ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos (half_pos hc))
    have hhalfReal : 0 < ((c / 2) ^ 2) / 2 := by positivity
    have hhalfReal_lt : ((c / 2) ^ 2) / 2 < (c / 2) ^ 2 :=
      div_lt_self (sq_pos_of_pos (half_pos hc)) (by norm_num)
    have hhalf : ENNReal.ofReal (((c / 2) ^ 2) / 2) <
        ENNReal.ofReal ((c / 2) ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (half_pos hc))).2 hhalfReal_lt
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hsquare
      (ENNReal.ofReal (((c / 2) ^ 2) / 2)) (ENNReal.ofReal_pos.mpr hhalfReal)] with h hh
    exact hh.trans_lt hhalf
  obtain ⟨h, hh⟩ := (hsmall.and hlarge).exists
  rcases hh with ⟨hh, hlt⟩
  have htime : Ioo b (b + h) ⊆ Ioo b T := by
    intro t ht
    have hhT : b + h < T := by linarith [(lt_min_iff.mp hh.2).2]
    exact ⟨ht.1, ht.2.trans hhT⟩
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (∫⁻ x in D, ENNReal.ofReal ((u (x, t)) ^ 2)) =
          ‖P.interior ⟨t, ht.1, ht.2⟩‖ₑ ^ (2 : ℝ) := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [hraw] with τ hτ hτmem
    have hnorm : eLpNorm (fun x => u (x, τ.val)) 2 μ =
        ‖P.interior τ‖ₑ := by
      calc
        eLpNorm (fun x => u (x, τ.val)) 2 μ =
            eLpNorm (P.interior τ) 2 μ := eLpNorm_congr_ae hτ.symm
        _ = ‖P.interior τ‖ₑ := (Lp.enorm_def _).symm
    calc
      (∫⁻ x in D, ENNReal.ofReal ((u (x, τ.val)) ^ 2)) =
          ∫⁻ x, ‖u (x, τ.val)‖ₑ ^ (2 : ℝ) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [] with x
        have hx : ENNReal.ofReal ((u (x, τ.val)) ^ 2) =
            ‖u (x, τ.val)‖ₑ ^ (2 : ℝ) := by
          rw [Real.enorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
          change ENNReal.ofReal ((u (x, τ.val)) ^ 2) =
            ENNReal.ofReal (|u (x, τ.val)| ^ ((2 : ℕ) : ℝ))
          rw [Real.rpow_natCast]
          exact congrArg ENNReal.ofReal (sq_abs _).symm
        exact hx
      _ = eLpNorm (fun x => u (x, τ.val)) 2 μ ^ (2 : ℝ) :=
        by
          simpa using (eLpNorm_nnreal_pow_eq_lintegral
            (f := fun x => u (x, τ.val)) (p := (2 : NNReal)) (by norm_num)
            ((Lp.aestronglyMeasurable (P.interior τ)).congr hτ)).symm
      _ = ‖P.interior τ‖ₑ ^ (2 : ℝ) := by rw [hnorm]
  have hlower : ENNReal.ofReal ((c / 2) ^ 2) ≤
      (ENNReal.ofReal h)⁻¹ *
        ∫⁻ t in Ioo b (b + h), ∫⁻ x in D,
          ENNReal.ofReal ((u (x, t)) ^ 2) := by
    have hlow : ∀ᵐ t ∂volume.restrict (Ioo b (b + h)),
        ENNReal.ofReal ((c / 2) ^ 2) ≤
          ∫⁻ x in D, ENNReal.ofReal ((u (x, t)) ^ 2) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset htime hsections,
        ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht (htime hmem)]
      have hdist : dist t b < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmem.1)]
        linarith only [hmem.2, (lt_min_iff.mp hh.2).1]
      have hFt : F t = P
          ⟨t, (htime hmem).1.le, (htime hmem).2.le⟩ := by
        dsimp [F]
        rw [projIcc_of_mem hbt.le
          ⟨(htime hmem).1.le, (htime hmem).2.le⟩]
      have hnorm : c / 2 < ‖P.interior
          ⟨t, (htime hmem).1, (htime hmem).2⟩‖ := by
        have hball' := hball hdist
        rw [hFt] at hball'
        change c / 2 < ‖P (FunctionSpaces.Evolution.Time.toClosed
          ⟨t, (htime hmem).1, (htime hmem).2⟩)‖
        exact hball'
      have hnorm' : ENNReal.ofReal (c / 2) ≤
          ‖P.interior ⟨t, (htime hmem).1, (htime hmem).2⟩‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hnorm.le
      have hpow : ENNReal.ofReal ((c / 2) ^ 2) ≤
          ‖P.interior ⟨t, (htime hmem).1, (htime hmem).2⟩‖ₑ ^ (2 : ℝ) := by
        calc
          ENNReal.ofReal ((c / 2) ^ 2) =
              ENNReal.ofReal ((c / 2) ^ (2 : ℝ)) := by
            change ENNReal.ofReal ((c / 2) ^ (2 : ℕ)) =
              ENNReal.ofReal ((c / 2) ^ ((2 : ℕ) : ℝ))
            rw [Real.rpow_natCast]
          _ = ENNReal.ofReal (c / 2) ^ (2 : ℝ) :=
            (ENNReal.ofReal_rpow_of_nonneg (x := c / 2) (p := (2 : ℝ))
              (by positivity) (by norm_num)).symm
          _ ≤ _ := ENNReal.rpow_le_rpow hnorm' (by norm_num)
      exact hpow
    have hlin := lintegral_mono_ae hlow
    rw [lintegral_const, Measure.restrict_apply_univ] at hlin
    have hmass : ENNReal.ofReal h⁻¹ * volume (Ioo b (b + h)) = 1 := by
      rw [Real.volume_Ioo, add_sub_cancel_left,
        ← ENNReal.ofReal_mul (inv_pos.mpr hh.1).le,
        inv_mul_cancel₀ hh.1.ne', ENNReal.ofReal_one]
    have hscale : ENNReal.ofReal h⁻¹ *
        (ENNReal.ofReal ((c / 2) ^ 2) * volume (Ioo b (b + h))) ≤
          (ENNReal.ofReal h)⁻¹ *
            (∫⁻ t in Ioo b (b + h), ∫⁻ x in D,
              ENNReal.ofReal ((u (x, t)) ^ 2)) := by
      calc
        ENNReal.ofReal h⁻¹ *
            (ENNReal.ofReal ((c / 2) ^ 2) * volume (Ioo b (b + h))) ≤
              ENNReal.ofReal h⁻¹ *
                (∫⁻ t in Ioo b (b + h), ∫⁻ x in D,
                  ENNReal.ofReal ((u (x, t)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = _ := by rw [ENNReal.ofReal_inv_of_pos hh.1]
    have hmass' : ENNReal.ofReal ((c / 2) ^ 2) =
        ENNReal.ofReal h⁻¹ *
          (ENNReal.ofReal ((c / 2) ^ 2) * volume (Ioo b (b + h))) := by
      calc
        ENNReal.ofReal ((c / 2) ^ 2) =
            ENNReal.ofReal ((c / 2) ^ 2) *
              (ENNReal.ofReal h⁻¹ * volume (Ioo b (b + h))) := by
          rw [hmass, mul_one]
        _ = ENNReal.ofReal h⁻¹ *
            (ENNReal.ofReal ((c / 2) ^ 2) * volume (Ioo b (b + h))) := by ac_rfl
    exact hmass'.trans_le hscale
  exact (not_lt_of_ge hlower) hlt


private theorem zeroTrace_solution_energy_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ} (hbt : b < T)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T u g) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho) (hQ : MemLp Q p.q (volume.restrict (Ioo b T)))
    (hQu : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t))
    (hQg : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |u y| ≤ M) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp P d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖P t‖^2 - (1/2 : ℝ) * ‖P s‖^2 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => E.symm (Q t.val)
  have hwLp : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    E.symm.toContinuousLinearMap.comp_memLp' (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hQ)
  have hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) := by
    have hu' := (ae_restrict_iff_subtype measurableSet_Ioo).mp hQu
    filter_upwards [hu'] with t ht
    simpa only [w, E, PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp, PParabolic.FunctionSpaces.DirichletSpace.fromClass] using ht
  have hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val) := by
    have hg' := (ae_restrict_iff_subtype measurableSet_Ioo).mp hQg
    filter_upwards [hg'] with t ht
    simpa only [w, E, PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.gradientLp, PParabolic.FunctionSpaces.DirichletSpace.fromClass] using ht
  have hrawbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |u (x,t.val)| ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound)
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hm := ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).comp_memLp' hwLp).aestronglyMeasurable
    apply MemLp.of_bound hm (measureUnivNNReal (PParabolic.FunctionSpaces.spatialMeasure D) ^ (2 : ℝ≥0∞).toReal⁻¹ * M)
    filter_upwards [hu, hrawbound] with t ht hMt
    apply Lp.norm_le_of_ae_bound hM
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t), ht, hMt] with x hx hu0 hMx
    change ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) x‖ ≤ M
    rw [hx, hu0]
    simpa only [Real.norm_eq_abs] using hMx
  have hflux : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (g (y.1,y.2.val)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.memLp_pFlux p (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp)
  obtain ⟨F,hF,hFsec⟩ := PParabolic.Analysis.Internal.exists_lp_sections p.dual _ hflux
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun t => -PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (F t)
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb)).comp_memLp' hF).neg
  have hdphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hFsec] with t ht
    intro v
    change -(PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (F t) v) = _
    rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp hH hd
    intro psi hpsi hcpsi hspsi phi hphi hcphi hsphi
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth psi hpsi hcpsi hspsi
    have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] psi :=
      (v.toValueLp_ae hp).trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae psi hpsi hcpsi hspsi)
    have hvg : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient psi :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae psi hpsi hcpsi hspsi
    have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, u (x,t)*psi x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv phi t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
      apply integral_congr_ae
      filter_upwards [hu] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t), ht, hv] with x hx hy hz
      rw [hx,hy,hz]
      simp only [Real.inner_apply,mul_comm]
    have hright : -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v*phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient psi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D)*phi t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp,← integral_neg]
      apply integral_congr_ae
      filter_upwards [hdphys] with t ht
      rw [ht v]
      simp only [neg_mul,neg_neg]
      congr 1
      apply integral_congr_ae
      filter_upwards [hvg] with x hx
      rw [hx]
    exact hleft.trans ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_identity hb hw hE psi hpsi hcpsi hspsi
      phi hphi hcphi hsphi).trans hright.symm)
  obtain ⟨P, ⟨hP, _hpair, hder, henergy⟩, _huniq⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hwLp hd hH hweak
  refine ⟨P, w, d, hwLp, hd, hder, ?_, hg, hdphys, henergy⟩
  filter_upwards [hP, hu] with t ht hu0
  filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t), hu0] with x hx hu1
  rw [← ht, hx, hu1]

/-- Every admissible source profile belongs to the expanded finite-profile class with the same source measure and strong zero initial trace. -/
theorem mem_sourceFiniteProfileClass_of_admissible_source {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (ν : Measure (GeneralReference.continuation d.domain d.bottom))
    (hν : ν ∈ GeneralReference.admissibleSources p d) :
    ∀ u : Space n × ℝ → ℝ,
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
        0 ≤ u z ∧ u z ≤ d.height) →
      IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) u →
      IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) u ν →
      GeneralReference.HasZeroReferenceValues p d.domain d.bottom u →
      (ν, u) ∈ sourceFiniteProfileClass p d := by
  intro u hbound hweak hriesz hzero
  have hfinite := PParabolic.Capacity.Internal.source_profiles_of_global_memLp hn p hp d ν hν u hbound hweak hriesz hzero
  rcases hfinite with
    ⟨hνloc, hνreg, hsupp, hbound', hlocal, ⟨G, hGcoh, htests⟩,
      ⟨wglobal, hwglobal, hwvalue, hwfinite⟩⟩
  obtain ⟨ε, hε, hεtop, hgap⟩ := exists_initial_source_gap d ν hsupp
  let D := d.domain.carrier
  let b := d.bottom
  let T := d.bottom + ε
  have hbt : b < T := by dsimp [T, b]; linarith
  have hTtop : T < d.top := by dsimp [T]; exact hεtop
  have hgeometry := d.domain.geometry
  rcases hgeometry with ⟨hDopen, _hDconnected, hDbounded, _hLipschitz⟩
  rcases hzero with ⟨_hmeas, ⟨Q, hQglobal, hQvalue⟩, hsquare⟩
  have hQmem : MemLp Q p.q (volume.restrict (Ioo b T)) :=
    hQglobal.mono_measure (Measure.restrict_mono (by intro t ht; exact ht.1) le_rfl)
  have hQvalueStrip : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Q t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => u (x, t) :=
    ae_restrict_of_ae_restrict_of_subset
      (by intro t ht; exact ht.1) hQvalue
  let z : ℝ → Sobolev p hDopen := fun t =>
    FunctionSpaces.ZeroTraceClass.toSobolev p hDopen (Q t)
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D
  let τ : Measure ℝ := volume.restrict (Ioo b T)
  let Ω := spaceTimeCylinder D b T
  have hΩopen : IsOpen Ω := hDopen.prod isOpen_Ioo
  have hΩcont : Ω ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hzmem : MemLp z p.q τ :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hDopen).toContinuousLinearMap.comp_memLp' hQmem
  have hgradLp : MemLp (fun t => (z t).val.snd) p.q τ :=
    (Sobolev.gradientContinuousLinearMap (p := p) (ho := hDopen)).comp_memLp' hzmem
  obtain ⟨e, _heNorm, he⟩ :=
    FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := τ) (E := HilbertVec n) p
  let gLp : Lp (HilbertVec n) p.q (μ.prod τ) := e.symm (hgradLp.toLp _)
  let g : Space n × ℝ → HilbertVec n := gLp
  have hgmeas : AEStronglyMeasurable g (Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    Lp.aestronglyMeasurable gLp
  have hgshare : ∀ᵐ t ∂τ,
      ((z t).val.snd : Space n → HilbertVec n) =ᵐ[μ] fun x => g (x, t) := by
    filter_upwards [he (hgradLp.toLp _), hgradLp.coeFn_toLp] with t ht hgt
    rw [hgt] at ht
    exact ht
  have huvshare : ∀ᵐ t ∂τ,
      ((z t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => u (x, t) := by
    filter_upwards [hQvalueStrip] with t ht
    change ((Q t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => u (x, t)
    exact ht
  have hshare : ∀ᵐ t ∂τ,
      (((z t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => u (x, t)) ∧
      (((z t).val.snd : Space n → HilbertVec n) =ᵐ[μ] fun x => g (x, t)) := by
    filter_upwards [huvshare, hgshare] with t hv hg
    exact ⟨hv, hg⟩
  have huStrip : AEStronglyMeasurable u (Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hlocal.1.mono_measure (Measure.restrict_mono hΩcont le_rfl)
  have hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g :=
    Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile hDopen hDbounded z hzmem
      huStrip hgmeas hshare
  have hlocalΩ : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u := by
    refine ⟨hlocal.1.mono_measure (Measure.restrict_mono hΩcont le_rfl), ?_⟩
    intro U hU a c hac hcompact hs
    exact hlocal.2 U hU a c hac hcompact (hs.trans hΩcont)
  obtain ⟨Gcan, hGcanMeas, hGcanEnergy, hGcanPair, hGunique⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hΩopen u hlocalΩ
  have hGsourceMeas : AEStronglyMeasurable G (volume.restrict Ω) :=
    hGcoh.1.mono_measure (Measure.restrict_mono hΩcont le_rfl)
  have hGsourceEnergy : ∀ (U : Set (Space n)), IsOpen U →
      ∀ a c : ℝ, a < c → IsCompact (closure (spaceTimeCylinder U a c)) →
        closure (spaceTimeCylinder U a c) ⊆ Ω →
          Equation.LocalEnergy.Weak.HasEnergyOn p U a c u G := by
    intro U hU a c hac hcompact hs
    exact hGcoh.2 U hU a c hac hcompact (hs.trans hΩcont)
  have hGprofileMeas : AEStronglyMeasurable g (volume.restrict Ω) := by
    rw [← PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hE.gradient_memLp.aestronglyMeasurable
  have hGprofileEnergy : ∀ (U : Set (Space n)), IsOpen U →
      ∀ a c : ℝ, a < c → IsCompact (closure (spaceTimeCylinder U a c)) →
        closure (spaceTimeCylinder U a c) ⊆ Ω →
          Equation.LocalEnergy.Weak.HasEnergyOn p U a c u g := by
    intro U hU a c hac hcompact hs
    by_cases hUn : U.Nonempty
    · have hUD : U ⊆ D := by
        intro x hx
        let t₀ := (a + c) / 2
        have ht₀ : t₀ ∈ Ioo a c := by
          dsimp [t₀]
          constructor <;> linarith
        have hy : (x, t₀) ∈ closure (spaceTimeCylinder U a c) :=
          subset_closure ⟨hx, ht₀⟩
        exact (hs hy).1
      have htime : Ioo a c ⊆ Ioo b T := by
        intro t ht
        obtain ⟨x, hx⟩ := hUn
        have hy : (x, t) ∈ closure (spaceTimeCylinder U a c) :=
          subset_closure ⟨hx, ht⟩
        exact (hs hy).2
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hE hUD htime
    · have hUeq : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUn
      rw [hUeq]
      have hμ : Equation.LocalEnergy.Weak.cylinderMeasure
          (∅ : Set (Space n)) a c = 0 := by
        simp only [Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.restrict_empty, Measure.zero_prod]
      refine ⟨by rw [hμ]; exact memLp_measure_zero,
        by rw [hμ]; exact memLp_measure_zero, ?_⟩
      filter_upwards with t
      intro i φ _ _ _
      simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]
  have hGprofileEqSource : g =ᵐ[volume.restrict Ω] G :=
    (hGunique g hGprofileMeas hGprofileEnergy).1.symm.trans
      (hGunique G hGsourceMeas hGsourceEnergy).1
  have hweak : Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T u g := by
    refine ⟨Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy hE, ?_⟩
    intro φ
    have hφstrip : tsupport φ.val ⊆ Ω := φ.property.2.2
    have hφcont : tsupport φ.val ⊆ GeneralReference.continuation d.domain d.bottom :=
      hφstrip.trans hΩcont
    let ψ : Analysis.smoothTestSubmodule
        (GeneralReference.continuation d.domain d.bottom) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφcont⟩
    have hsource0 :
        (∫ y in GeneralReference.continuation d.domain d.bottom,
          Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y) = 0 := by
      have hνtest := source_test_integral_zero d ν hgap ψ hφstrip
      exact ((htests ψ).2.2).trans hνtest
    have hcontTotal :
        (∫ y in GeneralReference.continuation d.domain d.bottom,
          Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y
          ∂(volume.prod volume) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hmem => hy (hφcont hmem))
    have htotalSource :
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y
          ∂(volume.prod volume)) = 0 := by
      simpa [ψ] using hcontTotal.symm.trans hsource0
    have hstripTotal (H : Space n × ℝ → HilbertVec n) :
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y
          ∂(volume.prod volume)) =
        ∫ y in Ω, Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y := by
      have hEq := Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral
        p u H hφstrip
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict] at hEq
      exact hEq.symm
    have hweakAE :
        Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val =ᵐ[volume.restrict Ω]
          Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val := by
      filter_upwards [hGprofileEqSource] with y hy
      simp [Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have htotalEq :
        (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val y
          ∂(volume.prod volume)) =
        ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y
          ∂(volume.prod volume) := by
      calc
        _ = ∫ y in Ω, Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val y :=
          hstripTotal g
        _ = ∫ y in Ω, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y :=
          integral_congr_ae hweakAE
        _ = _ := (hstripTotal G).symm
    calc
      _ = ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val y
          ∂(volume.prod volume) :=
        Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral
          p u g φ.property.2.2
      _ = _ := htotalEq
      _ = 0 := htotalSource
  have hrawbound : ∀ᵐ y ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      |u y| ≤ d.height := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    filter_upwards [ae_restrict_mem
      (measurableSet_prod.mpr
        (Or.inl ⟨hDopen.measurableSet, measurableSet_Ioo⟩))] with y hy
    have hby := hbound' ⟨y, hΩcont hy⟩
    exact abs_le.mpr ⟨by linarith [hby.1], hby.2⟩
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    rcases (PParabolic.isWienerExponent_iff n p).1 hp with ⟨hlo, _⟩ | hhi
    · have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
          2 * (n : ℝ) / ((n : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        nlinarith
      exact hfrac.trans hlo
    · exact PParabolic.old_energy_exponent_bridge hn hhi
  obtain ⟨P, _pathProfile, _timeDerivative, hpathData⟩ :=
    zeroTrace_solution_energy_path hn p hDopen hDbounded hpLower hbt u g hweak hE
      Q hQmem hQvalueStrip hgshare d.height d.height_pos.le hrawbound
  rcases hpathData with ⟨_hwLp, _hdLp, _hderivative, hraw, _hgradient, _hdual, _henergy⟩
  have hraw : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => u (x, t.val) := hraw
  have hPzero : P (FunctionSpaces.Evolution.initialTime hbt) = 0 :=
    hpath_initial_eq_zero_of_square_average hbt u P hraw hsquare
  have htrace : Tendsto
      (fun t : ℝ => eLpNorm (fun x => u (x, t)) 2
        (FunctionSpaces.spatialMeasure D))
      (Equation.LocalEnergy.Weak.initialTraceFilter b d.top) (𝓝 0) := by
    -- The strip path is continuous at `b`; its raw sections agree almost everywhere.
    let F : ℝ → FunctionSpaces.ValueLp D := fun t => P (projIcc b T hbt.le t)
    have hF : Continuous F := P.continuous.comp continuous_projIcc
    have hFb : F b = P (FunctionSpaces.Evolution.initialTime hbt) := by
      dsimp [F]
      rw [projIcc_left]
      rfl
    have hFcontAt : ContinuousAt (fun t : ℝ => ‖F t‖ₑ) b := hF.enorm.continuousAt
    have hnorm : Tendsto (fun t : ℝ => ‖F t‖ₑ) (𝓝 b) (𝓝 0) := by
      simpa [hFb, hPzero] using hFcontAt.tendsto
    have hnear : ∀ᶠ t in Equation.LocalEnergy.Weak.initialTraceFilter b d.top,
        t ∈ Ioo b T := by
      apply (Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin b d.top)
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (lt_add_of_pos_right b hε))] with t ht hte
      exact ⟨ht.1, by simpa [T] using hte⟩
    have hrawnorm : ∀ᵐ t ∂volume.restrict (Ioo b T),
        eLpNorm (fun x => u (x, t)) 2 (FunctionSpaces.spatialMeasure D) =
          ‖F t‖ₑ := by
      apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
      filter_upwards [hraw] with τ hτ
      have hpath : F τ.val = P.interior τ := by
        dsimp [F]
        rw [projIcc_of_mem hbt.le ⟨τ.property.1.le, τ.property.2.le⟩]
        rfl
      calc
        _ = eLpNorm (P.interior τ) 2 (FunctionSpaces.spatialMeasure D) :=
          eLpNorm_congr_ae hτ.symm
        _ = ‖P.interior τ‖ₑ := (Lp.enorm_def _).symm
        _ = ‖F τ.val‖ₑ := by rw [hpath]
        _ = ‖P (projIcc b T hbt.le τ.val)‖ₑ := rfl
    have hrawnormImp : ∀ᵐ t ∂volume,
        t ∈ Ioo b T →
          eLpNorm (fun x => u (x, t)) 2 (FunctionSpaces.spatialMeasure D) =
          ‖F t‖ₑ :=
      (ae_restrict_iff' measurableSet_Ioo).mp hrawnorm
    have hrawnormFilter : ∀ᶠ t in Equation.LocalEnergy.Weak.initialTraceFilter b d.top,
        t ∈ Ioo b T →
          eLpNorm (fun x => u (x, t)) 2 (FunctionSpaces.spatialMeasure D) =
          ‖F t‖ₑ :=
      (Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae b d.top) hrawnormImp
    have hEq : (fun t : ℝ => eLpNorm (fun x => u (x, t)) 2
        (FunctionSpaces.spatialMeasure D)) =ᶠ[
          Equation.LocalEnergy.Weak.initialTraceFilter b d.top]
        (fun t => ‖F t‖ₑ) := by
      filter_upwards [hnear, hrawnormFilter] with t ht heq
      exact heq ht
    exact (hnorm.mono_left
      ((Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin b d.top).trans
        nhdsWithin_le_nhds)).congr' hEq.symm
  refine ⟨hνloc, hνreg, hsupp, hbound', hlocal, ?_⟩
  refine ⟨G, hGcoh, htests, htrace, ?_⟩
  intro S hS
  obtain ⟨hMem, hVal⟩ := hwfinite S hS
  exact ⟨wglobal, hMem, hVal⟩

end PParabolic.Internal.TierC.ParabolicCapacityEqSup
end
