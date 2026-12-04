/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.VariationalCapacity

import PParabolic.Analysis.Euclidean
import PParabolic.Capacity.Compact.PotentialEnergy
import PParabolic.Capacity.Compact.PotentialEnergyProfile
import PParabolic.Capacity.Variational.SmoothActionProfile
import PParabolic.Equation.Weak.Renormalized.Distribution
import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Regularity.Continuity.Argument.LocalIdentifyEquation
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation

/-! At unit height, compact parabolic capacity is bounded by a constant times the smooth ray variational capacity. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

private theorem unit_capacityDatum_eq {n : ℕ}
    (d : GeneralReference.CapacityDatum n) (hd : d.height = 1) :
    ({ d with height := 1, height_pos := by norm_num } :
      GeneralReference.CapacityDatum n) = d := by
  cases d with
  | mk rc height K hpos hcompact hsubset =>
      simp_all

private theorem exists_compact_time_cutoff {n : ℕ}
    (d : GeneralReference.CapacityDatum n)
    (hK : d.compactSet.Nonempty) (δ T : ℝ) (hδ : 0 < δ)
    (hKT : ∀ z ∈ d.compactSet, z.2 < T) :
    ∃ a c : ℝ, ∃ η : ℝ → ℝ,
      d.bottom < a ∧ a < c ∧ c < T ∧ c < d.bottom + δ ∧
      ContDiff ℝ (∞ : ℕ∞ω) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioi a ∧ (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ d.compactSet, η z.2 = 1) ∧
      ∀ t ∈ Icc c T, ∀ᶠ s in 𝓝 t, η s = 1 := by
  let S : Set ℝ := Prod.snd '' d.compactSet
  have hScompact : IsCompact S := by
    exact d.isCompact.image continuous_snd
  have hSne : S.Nonempty := by
    rcases hK with ⟨z, hz⟩
    exact ⟨z.2, ⟨z, hz, rfl⟩⟩
  have hSb : S ⊆ Ioi d.bottom := by
    rintro t ⟨z, hz, rfl⟩
    have hzU := d.subset hz
    change z ∈ GeneralReference.cylinder d.toReferenceCylinder at hzU
    simp only [GeneralReference.cylinder, PParabolic.spaceTimeCylinder,
      Set.mem_prod, Set.mem_Ioo] at hzU
    exact hzU.2.1
  obtain ⟨t₀, ht₀S, hmin⟩ :=
    hScompact.exists_isMinOn hSne continuousOn_id
  have hbt₀ : d.bottom < t₀ := hSb ht₀S
  rcases hK with ⟨z₀, hz₀⟩
  have ht₀T : t₀ < T := by
    exact lt_of_le_of_lt (hmin ⟨z₀, hz₀, rfl⟩) (hKT z₀ hz₀)
  let gap := min (t₀ - d.bottom) δ
  have hgap : 0 < gap := lt_min (by linarith) hδ
  let a := d.bottom + gap / 3
  let c := d.bottom + 2 * gap / 3
  have hat : d.bottom < a := by dsimp [a]; linarith
  have hac : a < c := by dsimp [a, c]; linarith
  have hcstrip : c < d.bottom + δ := by
    dsimp [c, gap]
    have hmin : min (t₀ - d.bottom) δ ≤ δ := min_le_right _ _
    linarith
  have hct₀ : c < t₀ := by
    dsimp [c, gap]
    have hmin : min (t₀ - d.bottom) δ ≤ t₀ - d.bottom := min_le_left _ _
    linarith
  have hct : c < T := lt_trans hct₀ ht₀T
  have hT0 : 0 < T - c := by linarith
  have hIccCompact : IsCompact (Icc c T) := isCompact_Icc
  have hIccOpen : Icc c T ⊆ Ioi a := by
    intro t ht
    exact lt_of_lt_of_le hac ht.1
  obtain ⟨η, hηsmooth, hηcompact, hηsupport, hηrange, hηone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      hIccCompact isOpen_Ioi hIccOpen
  have hηone' : ∀ t ∈ Icc c T, η t = 1 := by
    intro t ht
    have hevent := (eventually_nhdsSet_iff_forall.mp hηone) t ht
    have hmem : {y : ℝ | η y = 1} ∈ 𝓝 t := hevent
    have hpoint : t ∈ {y : ℝ | η y = 1} :=
      mem_of_mem_nhds (x := t) (s := {y : ℝ | η y = 1}) hmem
    exact hpoint
  refine ⟨a, c, η, hat, hac, hct, hcstrip, hηsmooth, hηcompact, hηsupport,
    hηrange, ?_, ?_⟩
  · intro z hz
    have hminz : t₀ ≤ z.2 := hmin ⟨z, hz, rfl⟩
    apply hηone'
    constructor
    · exact le_of_lt (lt_of_lt_of_le hct₀ hminz)
    · exact le_of_lt (hKT z hz)
  · intro t ht
    exact (eventually_nhdsSet_iff_forall.mp hηone) t ht

private theorem exists_time_upper_bound {n : ℕ}
    (f : Space n × ℝ → ℝ) (hcf : HasCompactSupport f) :
    ∃ T : ℝ, ∀ z ∈ tsupport f, z.2 < T := by
  let S : Set ℝ := Prod.snd '' tsupport f
  have hScompact : IsCompact S := hcf.image continuous_snd
  by_cases hSne : S.Nonempty
  · obtain ⟨t₁, ht₁S, hmax⟩ :=
      hScompact.exists_isMaxOn hSne continuousOn_id
    refine ⟨t₁ + 1, ?_⟩
    intro z hz
    have hle : z.2 ≤ t₁ := hmax ⟨z, hz, rfl⟩
    linarith
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    refine ⟨0, ?_⟩
    intro z hz
    have hzS : z.2 ∈ S := ⟨z, hz, rfl⟩
    simp [hSempty] at hzS

private theorem cutoff_variational_competitor {n : ℕ}
    (d : GeneralReference.CapacityDatum n) (δ : ℝ) (hδ : 0 < δ)
    (f : Space n × ℝ → ℝ)
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hcf : HasCompactSupport f)
    (hsf : tsupport f ⊆ d.domain.carrier ×ˢ (Set.univ : Set ℝ))
    (hadm : ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
      d.compactSet.indicator (fun _ => (1 : ℝ)) z ≤ f z)
    (hK : d.compactSet.Nonempty) :
    ∃ T a c : ℝ, ∃ η : ℝ → ℝ,
      d.bottom < a ∧ a < c ∧ c < T ∧ c < d.bottom + δ ∧
      ContDiff ℝ (∞ : ℕ∞ω) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioi a ∧ (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ d.compactSet, η z.2 = 1) ∧
      (∀ t ∈ Icc c T, ∀ᶠ s in 𝓝 t, η s = 1) ∧
      (∀ z ∈ tsupport f, z.2 < T) ∧
      ∃ F : Analysis.smoothTestSubmodule
          (GeneralReference.continuation d.domain d.bottom),
        F.val = (fun z => η z.2 * f z) ∧
        ∀ z ∈ d.compactSet, 1 ≤ F.val z := by
  classical
  obtain ⟨T, hT⟩ := exists_time_upper_bound f hcf
  obtain ⟨a, c, η, hba, hac, hct, hcstrip, hηsmooth, hηcompact,
      hηsupport, hηrange, hηK, hηlocal⟩ :=
    exists_compact_time_cutoff d hK δ T hδ (by
      intro z hz
      have hzsupport : z ∈ tsupport f := by
        have hle : 1 ≤ f z := by
          have hzU : z ∈ GeneralReference.continuation d.domain d.bottom := by
            have hzC := d.subset hz
            simp only [GeneralReference.cylinder, PParabolic.spaceTimeCylinder,
              Set.mem_prod, Set.mem_Ioo] at hzC
            exact ⟨hzC.1, hzC.2.1⟩
          simpa [Set.indicator, hz] using hadm z hzU
        exact subset_tsupport f (Function.mem_support.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hle)))
      exact hT z hzsupport)
  let ηlift : Space n × ℝ → ℝ := fun z => η z.2
  let Ffun : Space n × ℝ → ℝ := fun z => ηlift z * f z
  have hηlift : ContDiff ℝ (∞ : ℕ∞ω) ηlift := by
    exact hηsmooth.comp contDiff_snd
  have hFfun : ContDiff ℝ (∞ : ℕ∞ω) Ffun := hηlift.mul hf
  have hcFfun : HasCompactSupport Ffun := by
    exact hcf.mul_left
  have hηlift_support : tsupport ηlift ⊆ Prod.snd ⁻¹' tsupport η := by
    change closure (Function.support ηlift) ⊆ Prod.snd ⁻¹' tsupport η
    apply closure_minimal
    · intro z hz
      have hzη : η z.2 ≠ 0 := by simpa [ηlift] using hz
      exact subset_tsupport η (Function.mem_support.mpr hzη)
    · exact (isClosed_tsupport η).preimage continuous_snd
  have hFf : tsupport Ffun ⊆ tsupport f := tsupport_mul_subset_right
  have hFη : tsupport Ffun ⊆ Prod.snd ⁻¹' tsupport η :=
    (tsupport_mul_subset_left (f := ηlift) (g := f)).trans hηlift_support
  have hFsupport :
      tsupport Ffun ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    have hzD : z.1 ∈ d.domain.carrier := (hsf (hFf hz)).1
    have hzη : z ∈ Prod.snd ⁻¹' tsupport η := hFη hz
    have hzt : z.2 ∈ Ioi a := hηsupport hzη
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hzD, lt_trans hba hzt⟩
  let F : Analysis.smoothTestSubmodule
      (GeneralReference.continuation d.domain d.bottom) :=
    ⟨Ffun, hFfun, hcFfun, hFsupport⟩
  refine ⟨T, a, c, η, hba, hac, hct, hcstrip, hηsmooth, hηcompact, hηsupport,
    hηrange, hηK, hηlocal, hT, F, ?_, ?_⟩
  · rfl
  intro z hz
  have hle : 1 ≤ f z := by
    have hzU : z ∈ GeneralReference.continuation d.domain d.bottom := by
      have hzC := d.subset hz
      simp only [GeneralReference.cylinder, PParabolic.spaceTimeCylinder,
        Set.mem_prod, Set.mem_Ioo] at hzC
      exact ⟨hzC.1, hzC.2.1⟩
    simpa [Set.indicator, hz] using hadm z hzU
  have hηz : η z.2 = 1 := hηK z hz
  simpa [F, Ffun, ηlift, hηz] using hle

private theorem measure_testTimeDerivative_time_mul {n : ℕ}
    (η : ℝ → ℝ) (f : Space n × ℝ → ℝ)
    (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (z : Space n × ℝ) :
    Equation.LocalEnergy.Weak.testTimeDerivative
        (fun y => η y.2 * f y) z =
      η z.2 * Equation.LocalEnergy.Weak.testTimeDerivative f z +
        f z * deriv η z.2 := by
  have hηd : DifferentiableAt ℝ (fun y : Space n × ℝ => η y.2) z :=
    (hη.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hfd : DifferentiableAt ℝ f z := (hf.differentiable (by simp)).differentiableAt
  have hdf : fderiv ℝ (fun y : Space n × ℝ => η y.2) z =
      (fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ (Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hη.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : Space n × ℝ => η y.2) * f) z) (0, 1) = _
  rw [fderiv_mul hηd hfd, hdf]
  change η z.2 * (fderiv ℝ f z) (0, 1) +
      f z * (fderiv ℝ η z.2) 1 = _
  rw [fderiv_apply_one_eq_deriv]
  change η z.2 * Equation.LocalEnergy.Weak.testTimeDerivative f z +
      f z * deriv η z.2 = _
  rfl

private theorem measure_testSpatialGradient_time_mul {n : ℕ}
    (η : ℝ → ℝ) (f : Space n × ℝ → ℝ)
    (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (z : Space n × ℝ) :
    Equation.LocalEnergy.Weak.testSpatialGradient
        (fun y => η y.2 * f y) z =
      η z.2 • Equation.LocalEnergy.Weak.testSpatialGradient f z := by
  apply PiLp.ext
  intro i
  have hηd : DifferentiableAt ℝ (fun y : Space n × ℝ => η y.2) z :=
    (hη.differentiable (by simp)).differentiableAt.comp z differentiableAt_snd
  have hfd : DifferentiableAt ℝ f z := (hf.differentiable (by simp)).differentiableAt
  have hdf : fderiv ℝ (fun y : Space n × ℝ => η y.2) z =
      (fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ (Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hη.differentiable (by simp)).differentiableAt differentiableAt_snd)
  change (fderiv ℝ ((fun y : Space n × ℝ => η y.2) * f) z)
      (FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul hηd hfd, hdf]
  change η z.2 * (fderiv ℝ f z) (FunctionSpaces.Internal.basisVec i, 0) +
      f z * (fderiv ℝ η z.2) 0 = _
  rw [map_zero, mul_zero, add_zero]
  rfl

private theorem measure_deriv_eq_zero_of_eventually_const
    (η : ℝ → ℝ) (t : ℝ)
    (hη : ∀ᶠ s in 𝓝 t, η s = 1) : deriv η t = 0 := by
  have hderiv : HasDerivAt η 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hη
  exact hderiv.deriv

private theorem cutoff_weakIntegrand_eq_ae {n : ℕ}
    (p : Exponent) (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (δ c T : ℝ)
    (hcstrip : c < d.bottom + δ)
    (hstrip : ∀ z ∈ d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + δ), u z = 0)
    (hGstrip : ∀ᵐ z ∂volume.restrict
      (d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + δ)), G z = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    (hηlocal : ∀ t ∈ Icc c T, ∀ᶠ s in 𝓝 t, η s = 1)
    (f : Space n × ℝ → ℝ) (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hT : ∀ z ∈ tsupport f, z.2 < T) :
    Equation.LocalEnergy.Weak.weakIntegrand p u G
        (fun z => η z.2 * f z) =ᵐ[volume.restrict
          (GeneralReference.continuation d.domain d.bottom)]
      Equation.LocalEnergy.Weak.weakIntegrand p u G f := by
  let U := GeneralReference.continuation d.domain d.bottom
  let A := d.domain.carrier ×ˢ Ioo d.bottom (d.bottom + δ)
  have hAmeas : MeasurableSet A :=
    d.domain.geometry.1.measurableSet.prod measurableSet_Ioo
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  have hGambient : ∀ᵐ z ∂volume, z ∈ A → G z = 0 :=
    (ae_restrict_iff' hAmeas).mp hGstrip
  apply (ae_restrict_iff' hUmeas).2
  filter_upwards [hGambient] with z hzG
  intro hzU
  change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2 at hzU
  by_cases htc : z.2 < c
  · have hzA : z ∈ A := by
      exact ⟨hzU.1, hzU.2, lt_trans htc hcstrip⟩
    have hu0 : u z = 0 := hstrip z hzA
    have hG0 : G z = 0 := hzG hzA
    simp [Equation.LocalEnergy.Weak.weakIntegrand, hu0, hG0]
  · have hct : c ≤ z.2 := le_of_not_gt htc
    by_cases htop : z.2 ≤ T
    · have hzIcc : z.2 ∈ Icc c T := ⟨hct, htop⟩
      have hηev : ∀ᶠ s in 𝓝 z.2, η s = 1 := hηlocal z.2 hzIcc
      have hηmem : {s : ℝ | η s = 1} ∈ 𝓝 z.2 := hηev
      have hηpoint : z.2 ∈ {s : ℝ | η s = 1} :=
        mem_of_mem_nhds (x := z.2) (s := {s : ℝ | η s = 1}) hηmem
      have hηat : η z.2 = 1 := hηpoint
      have hηderiv : deriv η z.2 = 0 :=
        measure_deriv_eq_zero_of_eventually_const η z.2 hηev
      unfold Equation.LocalEnergy.Weak.weakIntegrand
      rw [measure_testTimeDerivative_time_mul η f hη hf z,
        measure_testSpatialGradient_time_mul η f hη hf z]
      simp [hηat, hηderiv]
    · have hTlt : T < z.2 := lt_of_not_ge htop
      have hznot : z ∉ tsupport f := by
        intro hz
        exact (not_lt_of_ge (le_of_lt hTlt)) (hT z hz)
      have hfd0 : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hznot
      have hf0 : f z = 0 := by
        by_contra hne
        exact hznot (subset_tsupport f (Function.mem_support.mpr hne))
      have htimef : Equation.LocalEnergy.Weak.testTimeDerivative f z = 0 := by
        simp [Equation.LocalEnergy.Weak.testTimeDerivative, hfd0]
      have hspacef : Equation.LocalEnergy.Weak.testSpatialGradient f z = 0 := by
        rw [Equation.LocalEnergy.Weak.testSpatialGradient]
        simp [hfd0, PParabolic.HilbertVec.ofVec_zero]
      have htimeF :
          Equation.LocalEnergy.Weak.testTimeDerivative
              (fun y => η y.2 * f y) z = 0 := by
        rw [measure_testTimeDerivative_time_mul η f hη hf z]
        simp [htimef, hf0]
      have hspaceF :
          Equation.LocalEnergy.Weak.testSpatialGradient
              (fun y => η y.2 * f y) z = 0 := by
        rw [measure_testSpatialGradient_time_mul η f hη hf z]
        simp [hspacef]
      simp [Equation.LocalEnergy.Weak.weakIntegrand,
        htimef, hspacef, htimeF, hspaceF]

private theorem test_mass_le_weak_pairing {n : ℕ}
    (p : Exponent) (U : Set (Space n × ℝ)) (μ : Measure U)
    (hμfinite : μ Set.univ < ⊤)
    (K : Set (Space n × ℝ))
    (hμsupport : μ.support ⊆ {z : U | z.val ∈ K})
    (hμsupportAE : ∀ᵐ z ∂μ, z ∈ μ.support)
    (F : Analysis.smoothTestSubmodule U)
    (hF : ∀ z : U, z.val ∈ K → 1 ≤ F.val z.val)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hidentity : ∀ φ : Analysis.smoothTestSubmodule U,
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (volume.restrict U) ∧
      (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z : U, φ.val z.val ∂μ)
    (f : Space n × ℝ → ℝ)
    (hweakAE : Equation.LocalEnergy.Weak.weakIntegrand p u G F.val =ᵐ[
      volume.restrict U] Equation.LocalEnergy.Weak.weakIntegrand p u G f) :
    (μ Set.univ).toReal ≤
      ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G f z := by
  let c10gFiniteMeasureRiesz : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hFcont : Continuous F.val := F.property.1.continuous
  have hFboundedSet : IsCompact ((fun z => ‖F.val z‖) '' tsupport F.val) := by
    exact F.property.2.1.image (hFcont.norm)
  obtain ⟨C, hC⟩ := hFboundedSet.bddAbove
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hFbound (z : U) : ‖F.val z.val‖ ≤ C₀ := by
    by_cases hz : z.val ∈ tsupport F.val
    · exact le_trans (hC ⟨z.val, hz, rfl⟩) (le_max_left _ _)
    · have hzero : F.val z.val = 0 := by
        by_contra hne
        exact hz (subset_tsupport F.val (Function.mem_support.mpr hne))
      rw [hzero]
      simpa using hC₀
  have hFsubAEStronglyMeasurable :
      AEStronglyMeasurable (fun z : U => F.val z.val) μ :=
    (hFcont.comp continuous_subtype_val).aestronglyMeasurable
  have hFsubIntegrable : Integrable (fun z : U => F.val z.val) μ :=
    Integrable.of_bound hFsubAEStronglyMeasurable C₀
      (Filter.Eventually.of_forall hFbound)
  have hμae : ∀ᵐ z ∂μ, z.val ∈ K := hμsupportAE.mono hμsupport
  have hFge : (fun _ : U => (1 : ℝ)) ≤ᵐ[μ] fun z => F.val z.val := by
    filter_upwards [hμae] with z hz
    exact hF z hz
  have hmono :
      ∫ z : U, (1 : ℝ) ∂μ ≤ ∫ z : U, F.val z.val ∂μ :=
    integral_mono_ae (integrable_const 1) hFsubIntegrable hFge
  have hconst : ∫ z : U, (1 : ℝ) ∂μ = (μ Set.univ).toReal := by
    rw [integral_const]
    simp [Measure.real]
  calc
    (μ Set.univ).toReal ≤ ∫ z : U, F.val z.val ∂μ := by
      rw [← hconst]
      exact hmono
    _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G F.val z :=
      (hidentity F).2.symm
    _ = ∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G f z :=
      integral_congr_ae hweakAE

private theorem restrict_global_dirichlet_profile {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b T : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (profile : ℝ → FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hprofile : MemLp profile p.q volume)
    (hsections : ∀ᵐ t ∂volume.restrict (Ioi b),
      (((profile t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
      (((profile t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t))) :
    MemLp (fun t : FunctionSpaces.Evolution.Time b T => profile t.val)
      p.q (FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      (((profile t.val).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t.val)) ∧
      (((profile t.val).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t.val)) := by
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let emb := MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo
  have hmap : ν.map (Subtype.val : FunctionSpaces.Evolution.Time b T → ℝ) =
      volume.restrict (Ioo b T) :=
    Equation.Internal.LocalEnergy.Weak.map_timeMeasure b T
  have hprofileIoo : MemLp profile p.q (volume.restrict (Ioo b T)) :=
    hprofile.restrict (Ioo b T)
  have hprofileMap : MemLp profile p.q (ν.map (Subtype.val)) := by
    simpa [hmap] using hprofileIoo
  have hprofileSub : MemLp (fun t : FunctionSpaces.Evolution.Time b T => profile t.val)
      p.q ν := by
    exact emb.memLp_map_measure_iff.mp hprofileMap
  have hsectionsIoo : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (((profile t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
      (((profile t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t)) := by
    apply ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    exact hsections
  have hsectionsMap : ∀ᵐ t ∂ν.map (Subtype.val),
      (((profile t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
      (((profile t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t)) := by
    simpa [hmap] using hsectionsIoo
  have hsectionsSub : ∀ᵐ t ∂ν,
      (((profile t.val).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t.val)) ∧
      (((profile t.val).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t.val)) :=
    emb.ae_map_iff.mp hsectionsMap
  exact ⟨hprofileSub, hsectionsSub⟩

private theorem finite_pairing_eq_ray_pairing {n : ℕ}
    (D : GeneralReference.ReferenceDomain n)
    (b₀ a T : ℝ) (hba : b₀ < a)
    (φ ψ : Space n × ℝ → ℝ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Ioo a T) :
    (∫ z, φ (z.1, z.2.val) *
      Equation.LocalEnergy.Weak.testTimeDerivative ψ (z.1, z.2.val)
      ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T) =
    ∫ z in GeneralReference.continuation D b₀,
      φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ z := by
  let A := D.carrier ×ˢ Ioo a T
  let U := GeneralReference.continuation D b₀
  let H : Space n × ℝ → ℝ := fun z =>
    φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ z
  have hAmeas : MeasurableSet A := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (D.carrier ×ˢ Ioi b₀)
    exact D.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  have hAU : A ⊆ U := by
    rintro z ⟨hzD, haz, _⟩
    exact ⟨hzD, lt_trans hba haz⟩
  have hHzero (z : Space n × ℝ) (hz : z ∉ A) : H z = 0 := by
    have hψnot : z ∉ tsupport ψ := fun hm => hz (hψsupport hm)
    simp [H,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport
        (q := ψ) (y := z) hψnot]
  have hindicator : U.indicator H = A.indicator H := by
    funext z
    by_cases hz : z ∈ A
    · simp [hz, hAU hz]
    · simp [hz, hHzero z hz]
  calc
    _ = ∫ z, H z ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T := by
      simpa [H] using
        Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D.carrier a T H
    _ = ∫ z, A.indicator H z ∂volume := by
      rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
      rw [← integral_indicator hAmeas]
    _ = ∫ z, U.indicator H z ∂volume := by rw [← hindicator]
    _ = ∫ z in U, H z := integral_indicator hUmeas

private theorem finite_test_sup_le_ray_test_sup {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b₀ a T : ℝ) (hba : b₀ < a)
    (φ : Space n × ℝ → ℝ) :
    (⨆ ψ : {f : Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Ioo a T ∧
          (∫⁻ z, ENNReal.ofReal
            ‖Equation.LocalEnergy.Weak.testSpatialGradient f (z.1, z.2.val)‖ ^ p.val
            ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T) ≤ 1},
      ENNReal.ofReal |∫ z,
        φ (z.1, z.2.val) *
          Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (z.1, z.2.val)
        ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T|) ≤
    (⨆ ψ : {f : Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ GeneralReference.continuation D b₀ ∧
          (∫⁻ z in GeneralReference.continuation D b₀,
            ENNReal.ofReal
              ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in GeneralReference.continuation D b₀,
        φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) := by
  let A := D.carrier ×ˢ Ioo a T
  let U := GeneralReference.continuation D b₀
  have hAmeas : MeasurableSet A := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (D.carrier ×ˢ Ioi b₀)
    exact D.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  have hAU : A ⊆ U := by
    rintro z ⟨hzD, haz, _⟩
    exact ⟨hzD, lt_trans hba haz⟩
  refine iSup_le fun ψ => ?_
  have hgradZero (z : Space n × ℝ) (hz : z ∉ A) :
        Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z = 0 :=
      Wiener.Resolutivity.Argument.testSpatialGradient_eq_zero_of_notMem_tsupport
        ψ.val (z := z) (fun hz' => hz (ψ.property.2.2.1 hz'))
  have henergy :
        (∫⁻ z in U,
          ENNReal.ofReal
            ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val) =
        ∫⁻ z in A,
          ENNReal.ofReal
            ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val := by
      have hzero (z : Space n × ℝ) (hz : z ∉ A) :
          ENNReal.ofReal
            ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val = 0 := by
        rw [hgradZero z hz]
        simp [p.pos]
      calc
        _ = ∫⁻ z, U.indicator
              (fun z => ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val) z
              ∂volume := (lintegral_indicator hUmeas _).symm
        _ = ∫⁻ z, A.indicator
              (fun z => ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val) z
              ∂volume := by
          apply lintegral_congr_ae
          filter_upwards with z
          by_cases hz : z ∈ A
          · simp [hz, hAU hz]
          · by_cases hU : z ∈ U
            · simp [hz, hU, hgradZero z hz, p.pos]
            · simp [hz, hU]
        _ = ∫⁻ z in A,
              ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val
              := lintegral_indicator hAmeas _
  have henergyMap :
        (∫⁻ z,
          ENNReal.ofReal
            ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
              (z.1, z.2.val)‖ ^ p.val
          ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T) =
        ∫⁻ z in A,
          ENNReal.ofReal
            ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val := by
      let g : Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
        ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val
      calc
        _ = ∫⁻ z, g z ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T := by
          rw [← Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D.carrier a T]
          exact (Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
            (n := n) a T).lintegral_map g |>.symm
        _ = ∫⁻ z in A, g z := by rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
  have henergyBound :
      (∫⁻ z in U,
        ENNReal.ofReal
          ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val) ≤ 1 := by
    calc
      _ = ∫⁻ z in A,
            ENNReal.ofReal
              ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val := henergy
      _ = ∫⁻ z,
            ENNReal.ofReal
              ‖Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
                (z.1, z.2.val)‖ ^ p.val
            ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T := henergyMap.symm
      _ ≤ 1 := ψ.property.2.2.2
  let ψRay : {f : Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ U ∧
        (∫⁻ z in U,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1} :=
    ⟨ψ.val, ψ.property.1, ψ.property.2.1,
      ψ.property.2.2.1.trans hAU, henergyBound⟩
  have hpair := finite_pairing_eq_ray_pairing D b₀ a T hba
    φ ψ.val ψ.property.2.2.1
  exact le_iSup_of_le ψRay ((congrArg
    (fun x : ℝ => ENNReal.ofReal |x|) hpair).le)

set_option linter.style.haveILetI false in
private theorem finite_canonical_fields_memLp {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b₀ a T : ℝ) (hba : b₀ < a)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (humeas : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b₀)))
    (hGmeas : AEStronglyMeasurable G
      (volume.restrict (GeneralReference.continuation D b₀)))
    (hbound : ∀ z ∈ GeneralReference.continuation D b₀, ‖u z‖ ≤ 1)
    (hGpower : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation D b₀))) :
    MemLp u p.q (volume.restrict (D.carrier ×ˢ Ioo a T)) ∧
    MemLp G p.q (volume.restrict (D.carrier ×ˢ Ioo a T)) := by
  let A := D.carrier ×ˢ Ioo a T
  let U := GeneralReference.continuation D b₀
  let μ := Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T
  have hAmeas : MeasurableSet A := D.geometry.1.measurableSet.prod measurableSet_Ioo
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (D.carrier ×ˢ Ioi b₀)
    exact D.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  have hAU : A ⊆ U := by
    rintro z ⟨hzD, haz, _⟩
    exact ⟨hzD, lt_trans hba haz⟩
  haveI c10gFiniteMeasureSpatialCarrier : IsFiniteMeasure (volume.restrict D.carrier) := by
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  haveI c10gFiniteMeasureTimeInterval : IsFiniteMeasure (volume.restrict (Ioo a T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  haveI c10gFiniteMeasureSpacetimeCylinder : IsFiniteMeasure μ := by
    dsimp [μ, Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have humeasBox : AEStronglyMeasurable u μ := by
    change AEStronglyMeasurable u (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T)
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact humeas.mono_measure (Measure.restrict_mono hAU le_rfl)
  have hGmeasBox : AEStronglyMeasurable G μ := by
    change AEStronglyMeasurable G (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T)
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact hGmeas.mono_measure (Measure.restrict_mono hAU le_rfl)
  have hboundBox : ∀ᵐ z ∂μ, ‖u z‖ ≤ 1 := by
    change ∀ᵐ z ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T, ‖u z‖ ≤ 1
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    filter_upwards [ae_restrict_mem hAmeas] with z hzA
    exact hbound z (hAU hzA)
  have huBox : MemLp u p.q μ :=
    MemLp.of_bound humeasBox 1 hboundBox
  have hGpowerBox : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    change Integrable (fun z => ‖G z‖ ^ p.val)
      (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier a T)
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact hGpower.mono_measure (Measure.restrict_mono hAU le_rfl)
  have hGBox : MemLp G p.q μ := by
    apply (integrable_norm_rpow_iff hGmeasBox p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hGpowerBox
  exact ⟨by simpa [μ, PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict] using huBox,
    by simpa [μ, PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict] using hGBox⟩

private theorem canonical_action_le_ray_sup {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b₀ a T : ℝ) (hba : b₀ < a) (hat : a < T)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (profile : ℝ → FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hprofile : MemLp profile p.q volume)
    (hsections : ∀ᵐ t ∂volume.restrict (Ioi a),
      (((profile t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t)) ∧
      (((profile t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => G (x, t)))
    (humeas : AEStronglyMeasurable u
      (volume.restrict (GeneralReference.continuation D b₀)))
    (hGmeas : AEStronglyMeasurable G
      (volume.restrict (GeneralReference.continuation D b₀)))
    (hbound : ∀ z ∈ GeneralReference.continuation D b₀, ‖u z‖ ≤ 1)
    (hGpower : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation D b₀)))
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ)
    (hSfinite :
      (⨆ ψ : {f : Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ GeneralReference.continuation D b₀ ∧
            (∫⁻ z in GeneralReference.continuation D b₀,
              ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in GeneralReference.continuation D b₀,
          φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) < ⊤) :
    |∫ z in D.carrier ×ˢ Ioo a T,
      -Equation.LocalEnergy.Weak.testTimeDerivative φ z * u z| ≤
      (⨆ ψ : {f : Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ GeneralReference.continuation D b₀ ∧
            (∫⁻ z in GeneralReference.continuation D b₀,
              ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in GeneralReference.continuation D b₀,
          φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|).toReal *
        ‖(restrict_global_dirichlet_profile hn p D a T u G profile
          hprofile hsections).1.toLp
          (fun t : FunctionSpaces.Evolution.Time a T => profile t.val)‖ := by
  let A := D.carrier ×ˢ Ioo a T
  let U := GeneralReference.continuation D b₀
  let hfiniteProfile := restrict_global_dirichlet_profile
    hn p D a T u G profile hprofile hsections
  have hfiniteFields := finite_canonical_fields_memLp
    p D b₀ a T hba u G humeas hGmeas hbound hGpower
  let Z := hfiniteProfile.1.toLp
    (fun t : FunctionSpaces.Evolution.Time a T => profile t.val)
  let L := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction (n := n) (hn := hn)
    (p := p) (D := D.carrier) (ho := D.geometry.1)
    (hb := D.geometry.2.2.1) a T φ hφ hcφ
  have hcanonical := PParabolic.GeneralReference.canonical_smooth_action_profile
    hn p D a T u G hfiniteFields.1 hfiniteFields.2
    (fun t : FunctionSpaces.Evolution.Time a T => profile t.val)
    hfiniteProfile.1 hfiniteProfile.2 φ hφ hcφ
  change L Z = (∫ z in A,
      -Equation.LocalEnergy.Weak.testTimeDerivative φ z * u z) ∧
    ENNReal.ofReal ‖Z‖ ^ p.val =
      ∫⁻ z in A, ENNReal.ofReal ‖G z‖ ^ p.val at hcanonical
  let S := (⨆ ψ : {f : Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ U ∧
        (∫⁻ z in U,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
    ENNReal.ofReal |∫ z in U,
      φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|)
  have hnorm : ‖L‖ ≤ S.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hSfinite.ne).mp
    calc
      ENNReal.ofReal ‖L‖ ≤
          ⨆ ψ : {f : Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
              tsupport f ⊆ D.carrier ×ˢ Ioo a T ∧
              (∫⁻ z, ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient f
                  (z.1, z.2.val)‖ ^ p.val
                ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T) ≤ 1},
            ENNReal.ofReal |∫ z,
              φ (z.1, z.2.val) *
                Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (z.1, z.2.val)
              ∂FunctionSpaces.Evolution.spaceTimeMeasure D.carrier a T| :=
        PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_norm_le_iSup_tests
          (n := n) (hn := hn) (p := p) (D := D.carrier)
          (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          a T hat φ hφ hcφ
      _ ≤ S := finite_test_sup_le_ray_test_sup p D b₀ a T hba φ
  calc
    |∫ z in A, -Equation.LocalEnergy.Weak.testTimeDerivative φ z * u z| =
        |L Z| := by rw [hcanonical.1]
    _ = ‖L Z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖Z‖ := L.le_opNorm Z
    _ ≤ S.toReal * ‖Z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

private theorem flux_pairing_bound {n : ℕ} (p : Exponent)
    (U : Set (Space n × ℝ)) (G : Space n × ℝ → HilbertVec n)
    (φ : Space n × ℝ → ℝ)
    (hGmeas : AEStronglyMeasurable G (volume.restrict U))
    (hGpower : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict U))
    (hφgrad : MemLp (Equation.LocalEnergy.Weak.testSpatialGradient φ)
      p.q (volume.restrict U)) :
    Integrable (fun z => inner ℝ (Equation.pFlux p (G z))
      (Equation.LocalEnergy.Weak.testSpatialGradient φ z)) (volume.restrict U) ∧
    |∫ z in U, inner ℝ (Equation.pFlux p (G z))
      (Equation.LocalEnergy.Weak.testSpatialGradient φ z)| ≤
      (∫ z in U, ‖G z‖ ^ p.val) ^ (1 / p.conjugate) *
        (∫ z in U, ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) ^
          (1 / p.val) := by
  let μ := volume.restrict U
  let F : Space n × ℝ → HilbertVec n := fun z => Equation.pFlux p (G z)
  let H : Space n × ℝ → HilbertVec n :=
    Equation.LocalEnergy.Weak.testSpatialGradient φ
  have hFmeas : AEStronglyMeasurable F μ := by
    exact (Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hGmeas
  have hFpower : Integrable (fun z => ‖F z‖ ^ p.conjugate) μ := by
    simpa only [F, Equation.Internal.norm_pFlux_rpow_conjugate] using hGpower
  have hFmem : MemLp F p.dual.q μ :=
    (integrable_norm_rpow_iff hFmeas p.dual.q_ne_zero p.dual.q_lt_top.ne).mp
      (by simpa only [Exponent.q_toReal, Exponent.dual_val] using hFpower)
  have htriple : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hprod : Integrable (fun z => ‖F z‖ * ‖H z‖) μ := by
    exact @MemLp.integrable_mul _ _ _ _ _ p.dual.q p.q _ _
      hFmem.norm hφgrad.norm htriple
  have hinnerMeas : AEStronglyMeasurable (fun z => inner ℝ (F z) (H z)) μ :=
    hFmem.aestronglyMeasurable.inner hφgrad.aestronglyMeasurable
  have hinner : Integrable (fun z => inner ℝ (F z) (H z)) μ := by
    apply hprod.mono' hinnerMeas
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) p.real_holder_conjugate.symm
    (f := fun z => ‖F z‖) (g := fun z => ‖H z‖)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Exponent.q, Exponent.dual_val] using hFmem.norm)
    (by simpa only [Exponent.q] using hφgrad.norm)
  have habs : |∫ z, inner ℝ (F z) (H z) ∂μ| ≤
      ∫ z, ‖F z‖ * ‖H z‖ ∂μ := by
    calc
      |∫ z, inner ℝ (F z) (H z) ∂μ| ≤
          ∫ z, |inner ℝ (F z) (H z)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, ‖F z‖ * ‖H z‖ ∂μ := by
        apply integral_mono hinner.abs hprod
        intro z
        exact abs_real_inner_le_norm _ _
  refine ⟨hinner, ?_⟩
  change |∫ z, inner ℝ (F z) (H z) ∂μ| ≤ _
  calc
    |∫ z, inner ℝ (F z) (H z) ∂μ| ≤
        ∫ z, ‖F z‖ * ‖H z‖ ∂μ := habs
    _ ≤ (∫ z, ‖F z‖ ^ p.conjugate ∂μ) ^ (1 / p.conjugate) *
          (∫ z, ‖H z‖ ^ p.val ∂μ) ^ (1 / p.val) := hholder
    _ = (∫ z in U, ‖G z‖ ^ p.val) ^ (1 / p.conjugate) *
          (∫ z in U, ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) ^
            (1 / p.val) := by
      congr 2
      · simp only [F, μ, Equation.Internal.norm_pFlux_rpow_conjugate]

private theorem variational_young_absorption (p : Exponent)
    (hp2 : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧ ∀ (m a s g : ℝ),
      0 ≤ m → 0 ≤ a → 0 ≤ s → 0 ≤ g → a ^ p.val ≤ m →
      m ≤ a * s + a ^ (p.val - 1) * g →
      m ≤ C * (s ^ p.dual.val + g ^ p.val) := by
  let q := p.conjugate
  let c₁ := ((p.val * (1 / 4 : ℝ)) ^ (-q / p.val)) / q
  let c₂ := ((q * (1 / 4 : ℝ)) ^ (-p.val / q)) / p.val
  let C := max (2 * max c₁ c₂) 2
  have hqpos : 0 < q := p.dual.pos
  have hc₁ : 0 ≤ c₁ := by
    dsimp [c₁]
    positivity
  have hc₂ : 0 ≤ c₂ := by
    dsimp [c₂]
    positivity
  have hC : 1 < C := by
    dsimp [C]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro m a s g hm ha hs hg haPow hpair
  have hYoung₁ := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
    p.val q (1 / 4 : ℝ) a s p.real_holder_conjugate (by norm_num) ha hs
  have hYoung₂ := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
    q p.val (1 / 4 : ℝ) (a ^ (p.val - 1)) g
    p.real_holder_conjugate.symm (by norm_num)
    (Real.rpow_nonneg ha _) hg
  have hpow : (a ^ (p.val - 1)) ^ q = a ^ p.val := by
    rw [← Real.rpow_mul ha]
    rw [p.sub_one_mul_conjugate]
  have hcoeff₁ :
      ((p.val * (1 / 4 : ℝ)) ^ (-q / p.val) / q) = c₁ := rfl
  have hcoeff₂ :
      ((q * (1 / 4 : ℝ)) ^ (-p.val / q) / p.val) = c₂ := rfl
  have hupper :
      a * s + a ^ (p.val - 1) * g ≤
        (1 / 4 : ℝ) * a ^ p.val + c₁ * s ^ q +
          (1 / 4 : ℝ) * a ^ p.val + c₂ * g ^ p.val := by
    calc
      _ = a * s + (a ^ (p.val - 1)) * g := by ring
      _ ≤ ((p.val * (1 / 4 : ℝ)) ^ (-q / p.val) / q) * s ^ q +
            (1 / 4 : ℝ) * a ^ p.val + (1 / 4 : ℝ) * a ^ p.val +
          ((q * (1 / 4 : ℝ)) ^ (-p.val / q) / p.val) * g ^ p.val := by
        have h1 := hYoung₁
        have h2 := hYoung₂
        rw [hcoeff₁] at h1
        rw [hcoeff₂, hpow] at h2
        calc
          a * s + (a ^ (p.val - 1)) * g ≤
              ((1 / 4 : ℝ) * a ^ p.val + c₁ * s ^ q) +
                ((1 / 4 : ℝ) * a ^ p.val + c₂ * g ^ p.val) :=
            add_le_add h1 h2
          _ = (1 / 4 : ℝ) * a ^ p.val + c₁ * s ^ q +
                (1 / 4 : ℝ) * a ^ p.val + c₂ * g ^ p.val := by ring
          _ = ((p.val * (1 / 4 : ℝ)) ^ (-q / p.val) / q) * s ^ q +
                (1 / 4 : ℝ) * a ^ p.val + (1 / 4 : ℝ) * a ^ p.val +
                ((q * (1 / 4 : ℝ)) ^ (-p.val / q) / p.val) * g ^ p.val := by
            ring
      _ = _ := by rw [hcoeff₁, hcoeff₂]; ring
  have hmid : m ≤ (1 / 2 : ℝ) * m + c₁ * s ^ q + c₂ * g ^ p.val := by
    calc
      m ≤ a * s + a ^ (p.val - 1) * g := hpair
      _ ≤ _ := hupper
      _ ≤ (1 / 2 : ℝ) * m + c₁ * s ^ q + c₂ * g ^ p.val := by
        nlinarith only [haPow, hc₁, hc₂]
  have hsplit :
      c₁ * s ^ q + c₂ * g ^ p.val ≤
        max c₁ c₂ * (s ^ q + g ^ p.val) := by
    have hsPow : 0 ≤ s ^ q := Real.rpow_nonneg hs _
    have hgPow : 0 ≤ g ^ p.val := Real.rpow_nonneg hg _
    have hc₁max : c₁ ≤ max c₁ c₂ := le_max_left _ _
    have hc₂max : c₂ ≤ max c₁ c₂ := le_max_right _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hc₁max) hsPow,
      mul_nonneg (sub_nonneg.mpr hc₂max) hgPow]
  have hfinal : m ≤ 2 * max c₁ c₂ * (s ^ q + g ^ p.val) := by
    nlinarith only [hmid, hsplit]
  have hCcoef : 2 * max c₁ c₂ ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  calc
    m ≤ 2 * max c₁ c₂ * (s ^ q + g ^ p.val) := hfinal
    _ ≤ C * (s ^ q + g ^ p.val) :=
      mul_le_mul_of_nonneg_right hCcoef (by positivity)

/-- If the compact set
is empty, the fixed continuation measure has empty support and the
parabolic capacity is zero. -/
theorem parabolicCapacity_eq_zero_of_empty {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (hK : d.compactSet = ∅) :
    GeneralReference.parabolicCapacity hn p (Or.inr hp) d = 0 := by
  let μ := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  have hdata := capacitaryMeasure_continuation hn p (Or.inr hp) d
  have hsupport : μ.support ⊆ Subtype.val ⁻¹' d.compactSet := by
    simpa [μ] using hdata.2.1
  have hsupportEmpty : μ.support = ∅ := by
    apply Set.Subset.antisymm
    · intro z hz
      have hzK : z.val ∈ d.compactSet := hsupport hz
      simp [hK] at hzK
    · exact Set.empty_subset _
  have hμzero : μ = 0 := Measure.support_eq_empty_iff.mp hsupportEmpty
  have hcapacity := hdata.2.2.2.1
  rw [hcapacity]
  simp [μ, hμzero]

/-- For fixed dimension and exponent `p` with `2 < p.val`, there is a constant
`C > 1` such that the compact parabolic capacity of every unit-height datum
is at most `C` times its smooth ray variational capacity. -/
theorem exists_parabolicCapacity_le_mul_variationalCapacity_unitHeight {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧ ∀ (d : GeneralReference.CapacityDatum n), d.height = 1 →
      let V := GeneralReference.variationalCapacity p hp d.domain d.bottom d.compactSet
        d.isCompact (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)
      GeneralReference.parabolicCapacity hn p (Or.inr hp) d ≤ ENNReal.ofReal C * V := by
  obtain ⟨C, hC, hYoung⟩ := variational_young_absorption p hp
  refine ⟨C, hC, ?_⟩
  intro d hd
  dsimp only
  let d₁ : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  have hd₁ : d₁ = d := unit_capacityDatum_eq d hd
  rw [← hd₁]
  let hpW : IsWienerExponent n p := Or.inr hp
  let U : Set (Space n × ℝ) := GeneralReference.continuation d₁.domain d₁.bottom
  let μ : Measure U := GeneralReference.continuationMeasure hn p hpW d₁
  have hμdata := capacitaryMeasure_continuation hn p hpW d₁
  have hμsupport : μ.support ⊆ {z : U | z.val ∈ d₁.compactSet} := by
    change μ.support ⊆ Subtype.val ⁻¹' d₁.compactSet
    exact hμdata.2.1
  have hμsupportAE : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae
  have hmassIdentity : μ Set.univ = GeneralReference.parabolicCapacity hn p hpW d₁ := by
    have hsetAE : (Set.univ : Set U) =ᵐ[μ] (Subtype.val ⁻¹' d₁.compactSet) := by
      filter_upwards [hμsupportAE] with z hz
      apply propext
      constructor
      · intro _
        exact hμsupport hz
      · intro _
        trivial
    calc
      μ Set.univ = μ (Subtype.val ⁻¹' d₁.compactSet) := measure_congr hsetAE
      _ = GeneralReference.parabolicCapacity hn p hpW d₁ :=
        hμdata.2.2.2.1.symm
  have hμfinite : μ Set.univ < ⊤ := by
    rw [hmassIdentity]
    exact hμdata.2.2.2.2
  let m : ℝ := (μ Set.univ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hmassToReal : GeneralReference.parabolicCapacity hn p hpW d₁ = ENNReal.ofReal m := by
    rw [← hmassIdentity]
    simp [m, hμfinite.ne]
  obtain ⟨u, G, _hCylinder, hContinuation, hWeak, hCoherent, hIdentity,
    _hPotentialSupport, _hSelfTest, hGradientEnergy, hGradientBound,
    _hGlobalEnergy, _hFiniteWindow, hMass⟩ :=
      PParabolic.GeneralReference.continuationPotential_energy_le_mul_mass_unitHeight hn p hpW d
  have hGpower : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict U) := by
    simpa only [U, d₁] using hGradientEnergy
  have hGbound : ∫ z in U, ‖G z‖ ^ p.val ≤ m := by
    simpa only [m, μ, U, d₁] using hGradientBound
  obtain ⟨u₀, hu₀, _hZero, hBounds₀, _hPoutside, _hPtop⟩ :=
    (PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation
      hn p hpW d₁).2
  have hbounded : ∀ z : U, 0 ≤ u z.val ∧ u z.val ≤ 1 := by
    intro z
    have hz₀ : z.val ∈ GeneralReference.continuation d₁.domain d₁.bottom := z.property
    have hsame : u z.val = u₀ z.val := by
      calc
        u z.val = GeneralReference.continuationPotential hn p hpW d₁ ⟨z.val, hz₀⟩ :=
          hContinuation ⟨z.val, hz₀⟩
        _ = u₀ z.val := (hu₀ ⟨z.val, hz₀⟩).symm
    have hb₀ := hBounds₀ z.val hz₀
    rw [hsame]
    simpa [d₁] using hb₀
  have hbound : ∀ z ∈ U, ‖u z‖ ≤ 1 := by
    intro z hz
    have hu := hbounded ⟨z, hz⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2
  have hContinuationProfile :
      ∀ z : GeneralReference.continuation d.domain d.bottom,
        u z.val = GeneralReference.continuationPotential hn p hpW d₁ z := by
    intro z
    simpa only [d₁] using hContinuation z
  have hGmeas : AEStronglyMeasurable G (volume.restrict U) := by
    simpa only [U, d₁] using hCoherent.1
  obtain ⟨hEmeas, ⟨δ, hδ, hstrip, hGstrip⟩,
    ⟨profile, hprofile, hsections⟩⟩ :=
      PParabolic.GeneralReference.continuationPotential_energy_profile hn p hpW d u G hContinuationProfile
        hWeak hCoherent hbounded hGpower
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (d₁.domain.carrier ×ˢ Ioi d₁.bottom)
    exact d₁.domain.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
  let E := PParabolic.GeneralReference.continuationZeroExtension d₁.domain.carrier d₁.bottom u
  have hEmeas' : Measurable E := by simpa only [E, U, d₁] using hEmeas
  have humeas : AEStronglyMeasurable u (volume.restrict U) := by
    have hEq : E =ᵐ[volume.restrict U] u := by
      filter_upwards [ae_restrict_mem hUmeas] with z hz
      change z.1 ∈ d₁.domain.carrier ∧ d₁.bottom < z.2 at hz
      simp [E, PParabolic.GeneralReference.continuationZeroExtension, hz]
    exact hEmeas'.aestronglyMeasurable.congr hEq
  let V := GeneralReference.variationalCapacity p hp d₁.domain d₁.bottom
    d₁.compactSet d₁.isCompact
    (fun _ hz => ⟨(d₁.subset hz).1, (d₁.subset hz).2.1⟩)
  change GeneralReference.parabolicCapacity hn p hpW d₁ ≤ ENNReal.ofReal C * V
  by_cases hK : d₁.compactSet.Nonempty
  · let K := d₁.compactSet
    have hK' : d.compactSet.Nonempty := by simpa only [d₁, hd₁] using hK
    have hVsimp : V = GeneralReference.variationalCapacity p hp
        d₁.domain d₁.bottom K d₁.isCompact
        (fun _ hz => ⟨(d₁.subset hz).1, (d₁.subset hz).2.1⟩) := rfl
    have hcapSet : GeneralReference.parabolicCapacity hn p hpW d₁ ≤
        ENNReal.ofReal C * V := by
      let φType := {f : Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ d₁.domain.carrier ×ˢ (Set.univ : Set ℝ) ∧
          ∀ z ∈ GeneralReference.continuation d₁.domain d₁.bottom,
            d₁.compactSet.indicator (fun _ => (1 : ℝ)) z ≤ f z}
      have hVlower : ∀ φ : φType,
          ENNReal.ofReal (m / C) ≤
            (∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
              ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
            (⨆ ψ : {g : Space n × ℝ → ℝ //
              ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
                tsupport g ⊆ GeneralReference.continuation d₁.domain d₁.bottom ∧
                (∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
                  ENNReal.ofReal
                    ‖Equation.LocalEnergy.Weak.testSpatialGradient g z‖ ^ p.val) ≤ 1},
              ENNReal.ofReal |∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                φ.val z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
                p.dual.val := by
        intro φ
        let A := d₁.domain.carrier ×ˢ Ioo 0 1
        let S := (⨆ ψ : {g : Space n × ℝ → ℝ //
              ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
                tsupport g ⊆ GeneralReference.continuation d₁.domain d₁.bottom ∧
                (∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
                  ENNReal.ofReal
                    ‖Equation.LocalEnergy.Weak.testSpatialGradient g z‖ ^ p.val) ≤ 1},
              ENNReal.ofReal |∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                φ.val z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|)
        have hgradMem : MemLp (Equation.LocalEnergy.Weak.testSpatialGradient φ.val)
            p.q (volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom)) := by
          exact Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
            φ.property.1 φ.property.2.1 p.q
            (volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom))
        have hgradPower : Integrable
            (fun z => ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val)
            (volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom)) := by
          simpa only [p.q_toReal] using
            hgradMem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
        let g := (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
          ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) ^
            (1 / p.val)
        have hg : 0 ≤ g := Real.rpow_nonneg
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
        have hI : 0 ≤ (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
            ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) :=
          integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
        have hgPow : g ^ p.val =
            ∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
              ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val := by
          dsimp [g]
          rw [one_div]
          exact Real.rpow_inv_rpow hI p.pos.ne'
        have hgradCost :
            (∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
              ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) =
            ENNReal.ofReal
              (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) := by
          calc
            _ = ∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
                ENNReal.ofReal
                  (‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) := by
              apply lintegral_congr
              intro z
              exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
            _ = _ := (ofReal_integral_eq_lintegral_ofReal hgradPower
              (Filter.Eventually.of_forall fun _ =>
                Real.rpow_nonneg (norm_nonneg _) _)).symm
        by_cases hSfinite : S < ⊤
        · obtain ⟨T, a, c, η, hba, hac, hct, hcstrip, hηsmooth,
            hηcompact, hηsupport, hηrange, hηK, hηlocal, hTsupport, F,
            hFval, hF⟩ :=
            cutoff_variational_competitor d₁ δ hδ φ.val φ.property.1
              φ.property.2.1 φ.property.2.2.1 φ.property.2.2.2 hK
          have hcutAE := cutoff_weakIntegrand_eq_ae p d₁ u G δ c T
            hcstrip hstrip hGstrip η hηsmooth hηlocal φ.val φ.property.1 hTsupport
          let W : Space n × ℝ → ℝ := fun z =>
            -Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * u z
          let J : Space n × ℝ → ℝ := fun z =>
            inner ℝ (Equation.pFlux p (G z))
              (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
          have htimeDerivInt : Integrable
              (Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
            exact ((φ.property.1.continuous_fderiv (by simp)).clm_apply
              continuous_const).integrable_of_hasCompactSupport
                (φ.property.2.1.fderiv_apply ℝ (0, 1))
          have htimeU : Integrable
              (Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
              (volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom)) :=
            htimeDerivInt.mono_measure Measure.restrict_le_self
          have huBoundAE : ∀ᵐ z ∂volume.restrict
              (GeneralReference.continuation d₁.domain d₁.bottom), ‖u z‖ ≤ 1 := by
            filter_upwards [ae_restrict_mem (by
              change MeasurableSet (d₁.domain.carrier ×ˢ Ioi d₁.bottom)
              exact d₁.domain.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet)]
              with z hz
            exact hbound z hz
          have htimeInt : Integrable W
              (volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom)) := by
            have hi := htimeU.mul_bdd humeas huBoundAE
            have hi' : Integrable
                (fun z => -(Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * u z))
                (volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom)) := hi.neg
            convert hi' using 1
            ext z
            ring
          have hfluxPair := flux_pairing_bound p
            (GeneralReference.continuation d₁.domain d₁.bottom) G φ.val
            hGmeas hGpower hgradMem
          have hsplitPoint (z : Space n × ℝ) :
              Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = W z + J z := by
            simp [Equation.LocalEnergy.Weak.weakIntegrand, W, J, mul_comm]
          have hweakIntegral :
              (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
                (∫ z in GeneralReference.continuation d₁.domain d₁.bottom, W z) +
                (∫ z in GeneralReference.continuation d₁.domain d₁.bottom, J z) := by
            calc
              _ = ∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                  W z + J z := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun z => hsplitPoint z
              _ = _ := integral_add htimeInt hfluxPair.1
          have hmassPair := test_mass_le_weak_pairing p
            (GeneralReference.continuation d₁.domain d₁.bottom) μ hμfinite
            d₁.compactSet hμsupport hμsupportAE F
            (by
              intro z hz
              exact hF z.val hz) u G hIdentity φ.val (by
                have hcutF : Equation.LocalEnergy.Weak.weakIntegrand p u G F.val =ᵐ[
                    volume.restrict (GeneralReference.continuation d₁.domain d₁.bottom)]
                    Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val := by
                  rw [hFval]
                  exact hcutAE
                exact hcutF)
          have htimeEq :
              (∫ z in GeneralReference.continuation d₁.domain d₁.bottom, W z) =
                (∫ z in d₁.domain.carrier ×ˢ Ioo a T, W z) := by
            let A' := d₁.domain.carrier ×ˢ Ioo a T
            have hA'meas : MeasurableSet A' :=
              d₁.domain.geometry.1.measurableSet.prod measurableSet_Ioo
            have hU'meas : MeasurableSet
                (GeneralReference.continuation d₁.domain d₁.bottom) := by
              change MeasurableSet (d₁.domain.carrier ×ˢ Ioi d₁.bottom)
              exact d₁.domain.geometry.1.measurableSet.prod isOpen_Ioi.measurableSet
            have hA'U' : A' ⊆ GeneralReference.continuation d₁.domain d₁.bottom := by
              rintro z ⟨hzD, hza, _⟩
              exact ⟨hzD, lt_trans hba hza⟩
            have hzero (z : Space n × ℝ)
                (hzU : z ∈ GeneralReference.continuation d₁.domain d₁.bottom)
                (hzA : z ∉ A') : W z = 0 := by
              change z.1 ∈ d₁.domain.carrier ∧ d₁.bottom < z.2 at hzU
              by_cases hta : z.2 ≤ a
              · have hzstrip : z ∈ d₁.domain.carrier ×ˢ
                    Ioo d₁.bottom (d₁.bottom + δ) := by
                  exact ⟨hzU.1, hzU.2,
                    lt_of_le_of_lt hta (lt_trans hac hcstrip)⟩
                have hu0 := hstrip z hzstrip
                simp [W, hu0]
              · have hta' : a < z.2 := lt_of_not_ge hta
                have hTle : T ≤ z.2 := by
                  by_contra hnot
                  have hzt : z.2 < T := lt_of_not_ge hnot
                  exact hzA ⟨hzU.1, hta', hzt⟩
                have hznot : z ∉ tsupport φ.val := by
                  intro hz
                  exact (not_lt_of_ge hTle) (hTsupport z hz)
                have htd0 :=
                  PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport
                    (q := φ.val) (y := z) hznot
                simp [W, htd0]
            have hindicator :
                (GeneralReference.continuation d₁.domain d₁.bottom).indicator W =
                  A'.indicator W := by
              funext z
              by_cases hzA : z ∈ A'
              · simp [hzA, hA'U' hzA]
              · by_cases hzU : z ∈ GeneralReference.continuation d₁.domain d₁.bottom
                · simp [hzA, hzU, hzero z hzU hzA]
                · simp [hzA, hzU]
            calc
              _ = ∫ z, (GeneralReference.continuation d₁.domain d₁.bottom).indicator W z :=
                (integral_indicator hU'meas).symm
              _ = ∫ z, A'.indicator W z := by rw [hindicator]
              _ = _ := integral_indicator hA'meas
          have hsectionsA : ∀ᵐ t ∂volume.restrict (Ioi a),
              (((profile t).scalarLp : Space n → ℝ) =ᵐ[
                FunctionSpaces.spatialMeasure d₁.domain.carrier]
                  fun x => u (x, t)) ∧
              (((profile t).gradientLp : Space n → HilbertVec n) =ᵐ[
                FunctionSpaces.spatialMeasure d₁.domain.carrier]
                  fun x => G (x, t)) := by
            apply ae_mono (Measure.restrict_mono
              (Ioi_subset_Ioi hba.le) le_rfl)
            exact hsections
          let finiteProfile := restrict_global_dirichlet_profile
            hn p d₁.domain a T u G profile hprofile hsectionsA
          let Z := finiteProfile.1.toLp
            (fun t : FunctionSpaces.Evolution.Time a T => profile t.val)
          have hfields := finite_canonical_fields_memLp p d₁.domain
            d₁.bottom a T hba u G humeas hGmeas hbound hGpower
          have hcanonical := PParabolic.GeneralReference.canonical_smooth_action_profile
            hn p d₁.domain a T u G hfields.1 hfields.2
            (fun t : FunctionSpaces.Evolution.Time a T => profile t.val)
            finiteProfile.1 finiteProfile.2 φ.val φ.property.1 φ.property.2.1
          have hcanonicalEnergy :
              ENNReal.ofReal ‖Z‖ ^ p.val =
                ∫⁻ z in d₁.domain.carrier ×ˢ Ioo a T,
                  ENNReal.ofReal ‖G z‖ ^ p.val := by
            simpa only [Z, finiteProfile] using hcanonical.2
          have hfiniteEnergy : Integrable (fun z => ‖G z‖ ^ p.val)
              (volume.restrict (d₁.domain.carrier ×ˢ Ioo a T)) :=
            hGpower.mono_measure (Measure.restrict_mono
              (show d₁.domain.carrier ×ˢ Ioo a T ⊆
                GeneralReference.continuation d₁.domain d₁.bottom from by
                  rintro z ⟨hzD, hza, _⟩
                  exact ⟨hzD, lt_trans hba hza⟩) le_rfl)
          have hfiniteEnergyNonneg :
              0 ≤ᵐ[volume.restrict (d₁.domain.carrier ×ˢ Ioo a T)] fun z =>
                ‖G z‖ ^ p.val :=
            Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
          have hfiniteEnergyLintegral :
              (∫⁻ z in d₁.domain.carrier ×ˢ Ioo a T,
                ENNReal.ofReal ‖G z‖ ^ p.val) =
              ENNReal.ofReal
                (∫ z in d₁.domain.carrier ×ˢ Ioo a T, ‖G z‖ ^ p.val) := by
            calc
              _ = ∫⁻ z in d₁.domain.carrier ×ˢ Ioo a T,
                  ENNReal.ofReal (‖G z‖ ^ p.val) := by
                apply lintegral_congr
                intro z
                exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
              _ = _ := (ofReal_integral_eq_lintegral_ofReal
                hfiniteEnergy hfiniteEnergyNonneg).symm
          have hZpowENN : ENNReal.ofReal (‖Z‖ ^ p.val) =
              ENNReal.ofReal
                (∫ z in d₁.domain.carrier ×ˢ Ioo a T, ‖G z‖ ^ p.val) := by
            calc
              _ = ∫⁻ z in d₁.domain.carrier ×ˢ Ioo a T,
                    ENNReal.ofReal ‖G z‖ ^ p.val := by
                rw [← ENNReal.ofReal_rpow_of_nonneg
                  (x := ‖Z‖) (p := p.val) (norm_nonneg Z) p.pos.le]
                exact hcanonicalEnergy
              _ = _ := hfiniteEnergyLintegral
          have hZpow : ‖Z‖ ^ p.val =
              ∫ z in d₁.domain.carrier ×ˢ Ioo a T, ‖G z‖ ^ p.val :=
            (ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)
              (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mp hZpowENN
          have hfiniteLEglobal :
              (∫ z in d₁.domain.carrier ×ˢ Ioo a T, ‖G z‖ ^ p.val) ≤
                ∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                  ‖G z‖ ^ p.val :=
            integral_mono_measure (Measure.restrict_mono
              (show d₁.domain.carrier ×ˢ Ioo a T ⊆
                GeneralReference.continuation d₁.domain d₁.bottom from by
                  rintro z ⟨hzD, hza, _⟩
                  exact ⟨hzD, lt_trans hba hza⟩) le_rfl)
              (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
              hGpower
          have hZpowLE : ‖Z‖ ^ p.val ≤ m := hZpow.trans_le
            (hfiniteLEglobal.trans hGbound)
          let rMass := m ^ (1 / p.val)
          have hrMass : 0 ≤ rMass := Real.rpow_nonneg hm _
          have hrMassPow : rMass ^ p.val = m := by
            dsimp [rMass]
            simpa [one_div] using Real.rpow_inv_rpow hm p.pos.ne'
          have hZnorm : ‖Z‖ ≤ rMass := by
            apply (Real.rpow_le_rpow_iff (norm_nonneg _) hrMass p.pos).mp
            simpa only [hrMassPow] using hZpowLE
          have hactionBound := canonical_action_le_ray_sup
            hn p d₁.domain d₁.bottom a T hba (lt_trans hac hct)
            u G profile hprofile hsectionsA humeas hGmeas hbound hGpower
            φ.val φ.property.1 φ.property.2.1 hSfinite
          have htimeBound :
              |∫ z in GeneralReference.continuation d₁.domain d₁.bottom, W z| ≤
                S.toReal * rMass := by
            rw [htimeEq]
            calc
              |∫ z in d₁.domain.carrier ×ˢ Ioo a T,
                  -Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * u z| ≤
                    S.toReal * ‖Z‖ := by
                simpa only [W, Z, finiteProfile] using hactionBound
              _ ≤ S.toReal * rMass :=
                mul_le_mul_of_nonneg_left hZnorm ENNReal.toReal_nonneg
          have hInvConj : 0 ≤ 1 / p.conjugate :=
            div_nonneg (by norm_num) p.dual.pos.le
          have hglobalRoot :
              (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                ‖G z‖ ^ p.val) ^ (1 / p.conjugate) ≤
                  m ^ (1 / p.conjugate) :=
            Real.rpow_le_rpow
              (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
              hGbound hInvConj
          have hexp : (1 / p.val) * (p.val - 1) = 1 / p.conjugate := by
            dsimp [Exponent.conjugate]
            field_simp
          have hrootEq : rMass ^ (p.val - 1) = m ^ (1 / p.conjugate) := by
            dsimp [rMass]
            rw [← Real.rpow_mul hm, hexp]
          have hfluxBound :
              |∫ z in GeneralReference.continuation d₁.domain d₁.bottom, J z| ≤
                rMass ^ (p.val - 1) * g := by
            calc
              |∫ z in GeneralReference.continuation d₁.domain d₁.bottom, J z| ≤
                  (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                    ‖G z‖ ^ p.val) ^ (1 / p.conjugate) * g := by
                simpa only [J, g] using hfluxPair.2
              _ ≤ m ^ (1 / p.conjugate) * g :=
                mul_le_mul_of_nonneg_right hglobalRoot hg
              _ = rMass ^ (p.val - 1) * g := by rw [hrootEq]
          have hpair : m ≤ rMass * S.toReal + rMass ^ (p.val - 1) * g := by
            calc
              m ≤ ∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                    Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := hmassPair
              _ = (∫ z in GeneralReference.continuation d₁.domain d₁.bottom, W z) +
                    (∫ z in GeneralReference.continuation d₁.domain d₁.bottom, J z) :=
                hweakIntegral
              _ ≤ |∫ z in GeneralReference.continuation d₁.domain d₁.bottom, W z| +
                    |∫ z in GeneralReference.continuation d₁.domain d₁.bottom, J z| := by
                exact add_le_add (le_abs_self _) (le_abs_self _)
              _ ≤ rMass * S.toReal + rMass ^ (p.val - 1) * g := by
                exact add_le_add (by simpa [mul_comm] using htimeBound) hfluxBound
          have hYoungBound := hYoung m rMass S.toReal g hm hrMass
            ENNReal.toReal_nonneg hg hrMassPow.le hpair
          have hSfinite' : S ≠ ⊤ := hSfinite.ne
          have hSreal : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal hSfinite'
          have hSpow : S ^ p.dual.val =
              ENNReal.ofReal (S.toReal ^ p.dual.val) := by
            calc
              S ^ p.dual.val = ENNReal.ofReal S.toReal ^ p.dual.val := by
                exact congrArg (fun x : ENNReal => x ^ p.dual.val) hSreal.symm
              _ = ENNReal.ofReal (S.toReal ^ p.dual.val) :=
                ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg p.dual.pos.le
          have hcostEq :
              (∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
                ENNReal.ofReal
                  ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
                S ^ p.dual.val =
              ENNReal.ofReal
                ((∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                    ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
                  S.toReal ^ p.dual.val) := by
            rw [hgradCost, hSpow, ← ENNReal.ofReal_add hI
              (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
          have hrealDiv : m / C ≤
              (∫ z in GeneralReference.continuation d₁.domain d₁.bottom,
                ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
                S.toReal ^ p.dual.val := by
            apply (div_le_iff₀ (by linarith : 0 < C)).2
            simpa [hgPow, add_comm, mul_comm] using hYoungBound
          rw [hcostEq]
          exact ENNReal.ofReal_le_ofReal hrealDiv
        · have hStop : S = ⊤ := le_antisymm le_top (not_lt.mp hSfinite)
          change ENNReal.ofReal (m / C) ≤
            (∫⁻ z in GeneralReference.continuation d₁.domain d₁.bottom,
              ENNReal.ofReal
                ‖Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
              S ^ p.dual.val
          rw [hStop, ENNReal.top_rpow_of_pos p.dual.pos]
          simp
      have hV := le_iInf hVlower
      calc
        GeneralReference.parabolicCapacity hn p hpW d₁ = ENNReal.ofReal m := hmassToReal
        _ = ENNReal.ofReal C * ENNReal.ofReal (m / C) := by
          rw [← ENNReal.ofReal_mul (le_trans (by norm_num) hC.le)]
          congr 1
          field_simp
        _ ≤ ENNReal.ofReal C * V :=
          mul_le_mul_of_nonneg_left hV (by positivity)
    exact hcapSet
  · have hKempty : d₁.compactSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    rw [parabolicCapacity_eq_zero_of_empty hn p hp d₁ hKempty]
    exact bot_le

end PParabolic.GeneralReference

end
