/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionAdapter
public import PParabolic.Equation.Weak.Basic.Profiles

import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Equation.Weak.Basic.Integrability

/-! Bounded source densities and restriction estimates for capacity data. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Capacity

/--  (manuscript, `subsec:penalization`): The signed
residual of the same-source comparison is nonpositive on the inner cylinder.
This is the source-order input for the capped comparison passage. -/
theorem indicator_source_residual_nonpos
    {n : ℕ} (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf0 : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ f y) :
    ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      d.compactSet.indicator f y - f y ≤ 0 := by
  have hf0U := hf0.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hf0U] with y hy
  by_cases hK : y ∈ d.compactSet
  · simp [hK]
  · simp [hK]
    exact hy

/--  (manuscript, `subsec:penalization`): Restriction of
the raw almost-everywhere height bounds to the inner reference cylinder. -/
theorem ae_height_bounds_on_subcylinder
    {n : ℕ} (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hub : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A),
      0 ≤ u y ∧ u y ≤ d.height) :
    ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      0 ≤ u y ∧ u y ≤ d.height := by
  filter_upwards [hub.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))] with y hy
  exact hy

/-- (manuscript, `s:source-restriction`): A compact smooth test supported in the inner reference
cylinder has integrable weak and source terms on both that cylinder and the
finite ambient cylinder. The ambient source equation is not used as an
integrability premise. -/
theorem integrable_weak_test_of_restrict_capacityDatum {n : ℕ} (p : Exponent)
    (A : GeneralReference.ReferenceCylinder n) (d : GeneralReference.CapacityDatum n)
    (hsub : GeneralReference.cylinder d.toReferenceCylinder ⊆ GeneralReference.cylinder A)
    (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : Equation.LocalEnergy.Weak.HasEnergyOn p A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict (GeneralReference.cylinder A)))
    (φ : Analysis.smoothTestSubmodule (GeneralReference.cylinder d.toReferenceCylinder)) :
    Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (Equation.LocalEnergy.Weak.cylinderMeasure A.domain.carrier A.bottom A.top) ∧
      Integrable (fun z => f z * φ.val z) (Equation.LocalEnergy.Weak.cylinderMeasure A.domain.carrier A.bottom A.top) ∧
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top) ∧
      Integrable (fun z => f z * φ.val z)
        (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top) := by
  have hsub' : d.domain.carrier ×ˢ Ioo d.bottom d.top ⊆
      A.domain.carrier ×ˢ Ioo A.bottom A.top := by
    simpa [GeneralReference.cylinder, PParabolic.spaceTimeCylinder] using hsub
  have hmid : (d.bottom + d.top) / 2 ∈ Ioo d.bottom d.top := by
    constructor <;> linarith [d.bottom_lt_top]
  have hUD : d.domain.carrier ⊆ A.domain.carrier := by
    intro x hx
    have hm : (x, (d.bottom + d.top) / 2) ∈
        d.domain.carrier ×ˢ Ioo d.bottom d.top := ⟨hx, hmid⟩
    exact (hsub' hm).1
  have ht : Ioo d.bottom d.top ⊆ Ioo A.bottom A.top := by
    obtain ⟨x, hx⟩ := d.domain.geometry.2.1.nonempty
    intro t ht
    have hm : (x, t) ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top := ⟨hx, ht⟩
    exact (hsub' hm).2
  have hfA : MemLp f ⊤
      (Equation.LocalEnergy.Weak.cylinderMeasure A.domain.carrier A.bottom A.top) := by
    simpa [GeneralReference.cylinder, Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod] using hf
  have hfD : MemLp f ⊤
      (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top) :=
    hfA.mono_measure (Equation.LocalEnergy.Weak.cylinderMeasure_mono hUD ht)
  have hφGlobal1 : MemLp φ.val 1 (volume.prod volume) :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  have hφA1 : MemLp φ.val 1
      (Equation.LocalEnergy.Weak.cylinderMeasure A.domain.carrier A.bottom A.top) :=
    hφGlobal1.mono_measure (by
      rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_le_self)
  have hφD1 : MemLp φ.val 1
      (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top) :=
    hφGlobal1.mono_measure (by
      rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_le_self)
  have hsourceA : Integrable (fun z => f z * φ.val z)
      (Equation.LocalEnergy.Weak.cylinderMeasure A.domain.carrier A.bottom A.top) :=
    hfA.integrable_mul hφA1
  have hsourceD : Integrable (fun z => f z * φ.val z)
      (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top) :=
    hfD.integrable_mul hφD1
  have hweakA :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := hu) A.domain.geometry.2.2.1 φ.property.1 φ.property.2.1
  have huD := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
    (h := hu) hUD ht
  have hweakD :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := huD) d.domain.geometry.2.2.1 φ.property.1 φ.property.2.1
  exact ⟨hweakA, hsourceA, hweakD, hsourceD⟩

/--  (manuscript, `s:source-restriction`): For arbitrary `K`,
the chosen ambient `MemLp` representative clipped to the interval from zero to
its essential bound and extended by zero outside `K`. Under the hypotheses of
`sourceDensityVersion_spec`, that theorem establishes measurability and almost everywhere agreement with the source restriction density. -/
def sourceDensityVersion {n : ℕ}
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (K : Set (PParabolic.Space n × ℝ))
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f ⊤ (volume.restrict (PParabolic.GeneralReference.cylinder A))) :
    PParabolic.Space n × ℝ → ℝ :=
  K.indicator (fun z => max 0 (min
    (eLpNorm f ⊤ (volume.restrict (PParabolic.GeneralReference.cylinder A))).toReal
    ((hf.aestronglyMeasurable).mk f z)))

/--  (manuscript, `s:source-restriction`): For the stated hypotheses, construct one fixed bounded nonnegative measurable source
version and its finite supported density measure. The measure mass and every
smooth-test pairing agree with the original source on the compact set, with
coefficient one. -/
theorem sourceDensityVersion_spec
    {n : ℕ} (_hn : 2 ≤ n) (_p : PParabolic.Exponent)
    (_hp : PParabolic.IsWienerExponent n _p)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (_u : PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (_G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn _p
      A.domain.carrier A.bottom A.top _u _G)
    (hf : MemLp f ⊤ (volume.restrict (PParabolic.GeneralReference.cylinder A)))
    (hf0 : ∀ᵐ z ∂volume.restrict (PParabolic.GeneralReference.cylinder A),
      0 ≤ f z)
    (_hub : ∀ᵐ z ∂volume.restrict (PParabolic.GeneralReference.cylinder A),
      0 ≤ _u z ∧ _u z ≤ d.height)
    (_heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ z in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand _p _u _G φ.val z) =
      ∫ z in PParabolic.GeneralReference.cylinder A, f z * φ.val z) :
    let K := d.compactSet
    let Ω := PParabolic.GeneralReference.continuation d.domain d.bottom
    let g := sourceDensityVersion A K f hf
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal
        (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g z)))
    Measurable g ∧
      (∀ z, 0 ≤ g z ∧ g z ≤
        (eLpNorm f ⊤ (volume.restrict
          (PParabolic.GeneralReference.cylinder A))).toReal) ∧
      tsupport g ⊆ K ∧
      g =ᵐ[volume] PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f ∧
      IntegrableOn f K volume ∧
      IntegrableOn g K volume ∧
      ν Set.univ < ⊤ ∧
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ K} ∧
      ν Set.univ = ν (Subtype.val ⁻¹' K) ∧
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        IntegrableOn (fun z => f z * φ.val z) K volume ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z : Ω, φ.val z.val ∂ν) = ∫ z in K, f z * φ.val z := by
  classical
  dsimp only
  let K := d.compactSet
  let Ω := PParabolic.GeneralReference.continuation d.domain d.bottom
  let μ := volume.restrict (PParabolic.GeneralReference.cylinder A)
  let hfm := hf.aestronglyMeasurable
  let fbar := hfm.mk f
  let M := (eLpNorm f ⊤ μ).toReal
  let g := sourceDensityVersion A K f hf
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun z => ENNReal.ofReal
      (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g z)))
  have hKmeas : MeasurableSet K := d.isCompact.isClosed.measurableSet
  have hKA : K ⊆ PParabolic.GeneralReference.cylinder A := d.subset.trans hsub
  have hKΩ : K ⊆ Ω := by
    intro z hz
    have hz' := d.subset hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2 ∧ z.2 < d.top at hz'
    exact ⟨hz'.1, hz'.2.1⟩
  have hΩ : IsOpen Ω := d.domain.geometry.1.prod isOpen_Ioi
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMtop : eLpNorm f ⊤ μ < ⊤ := hf.eLpNorm_lt_top
  have hboundA : ∀ᵐ z ∂μ, ‖f z‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with z hz
    rw [← eLpNorm_exponent_top hfm] at hz
    have hz' := ENNReal.toReal_mono hMtop.ne hz
    simpa only [M, enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] using hz'
  have hrepA : f =ᵐ[μ] fbar := hfm.ae_eq_mk
  have hrepK : f =ᵐ[volume.restrict K] fbar :=
    hrepA.filter_mono (ae_mono (Measure.restrict_mono hKA le_rfl))
  have hf0K : ∀ᵐ z ∂volume.restrict K, 0 ≤ f z :=
    hf0.filter_mono (ae_mono (Measure.restrict_mono hKA le_rfl))
  have hboundK : ∀ᵐ z ∂volume.restrict K, ‖f z‖ ≤ M :=
    hboundA.filter_mono (ae_mono (Measure.restrict_mono hKA le_rfl))
  have hfbarMeas : Measurable fbar := hfm.measurable_mk
  have hgMeas : Measurable g := by
    change Measurable (K.indicator (fun z => max 0 (min M (fbar z))))
    exact (measurable_const.max (measurable_const.min hfbarMeas)).indicator hKmeas
  have hgbound : ∀ z, 0 ≤ g z ∧ g z ≤ M := by
    intro z
    by_cases hz : z ∈ K
    · simp only [g, sourceDensityVersion, Set.indicator_of_mem hz]
      constructor
      · exact le_max_left _ _
      · exact max_le hM0 (min_le_left _ _)
    · simp [g, sourceDensityVersion, hz, hM0]
  have hgsupp : tsupport g ⊆ K := by
    change closure (Function.support g) ⊆ K
    apply closure_minimal
    · intro z hz
      by_contra hzK
      have hzero : g z = 0 := by
        simp [g, sourceDensityVersion, hzK]
      exact hz hzero
    · exact d.isCompact.isClosed
  have hfgK : f =ᵐ[volume.restrict K] g := by
    filter_upwards [ae_restrict_mem hKmeas, hrepK, hf0K, hboundK]
      with z hzK hrep hnonneg hbound
    have hfbar0 : 0 ≤ fbar z := by simpa [hrep] using hnonneg
    have hfbar_le : fbar z ≤ M := by
      have habs : |f z| ≤ M := by simpa [Real.norm_eq_abs] using hbound
      rw [hrep] at habs
      exact (abs_le.mp habs).2
    have hclip : max 0 (min M (fbar z)) = fbar z := by
      rw [min_eq_right hfbar_le, max_eq_right hfbar0]
    rw [hrep]
    simpa only [g, sourceDensityVersion, Set.indicator_of_mem hzK] using hclip.symm
  have hgDensity : g =ᵐ[volume]
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f := by
    have hfgOn : ∀ᵐ z ∂volume, z ∈ K → f z = g z :=
      (ae_restrict_iff' hKmeas).mp hfgK
    filter_upwards [hfgOn] with z hz
    by_cases hzK : z ∈ K
    · simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hzK] using
        (hz hzK).symm
    · simp [g, sourceDensityVersion,
        PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hzK]
  have hgnorm : ∀ z, ‖g z‖ ≤ M := by
    intro z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hgbound z).1], (hgbound z).2⟩
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact d.isCompact.measure_lt_top⟩
  have hgInt : Integrable g (volume.restrict K) :=
    Integrable.of_bound hgMeas.aestronglyMeasurable M (ae_of_all _ hgnorm)
  have hfInt : Integrable f (volume.restrict K) := hgInt.congr hfgK.symm
  have hgIntOn : IntegrableOn g K volume := hgInt
  have hfIntOn : IntegrableOn f K volume := hfInt
  have hg0K : ∀ᵐ z ∂volume.restrict K, 0 ≤ g z :=
    ae_of_all _ fun z => (hgbound z).1
  have hden := PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source
    Ω hΩ K d.isCompact hKΩ g hgIntOn hg0K
  rcases hden with ⟨hνfinite, hνloc, hνregular, hνsupport,
      hνunivK, hνmassK, hνpair⟩
  have hmass : ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z) := by
    calc
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, g z) := hνmassK
      _ = ENNReal.ofReal (∫ z in K, f z) := by
        rw [integral_congr_ae hfgK.symm]
  refine ⟨hgMeas, hgbound, hgsupp, hgDensity, hfIntOn, hgIntOn, hνfinite, hνloc,
    hνregular, hνsupport, hνunivK, hmass, ?_⟩
  intro φ
  have hφcontinuous : ContinuousOn φ.val K := φ.property.1.continuous.continuousOn
  have hfφInt : IntegrableOn (fun z => f z * φ.val z) K volume :=
    hfIntOn.mul_continuousOn hφcontinuous d.isCompact
  obtain ⟨hφνInt, hνφ⟩ := hνpair hgMeas φ
  have hsourcePair :
      (∫ z : Ω, φ.val z.val ∂ν) = ∫ z in K, f z * φ.val z := by
    calc
      (∫ z : Ω, φ.val z.val ∂ν) =
          ∫ z in Ω,
            PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g z * φ.val z := hνφ
      _ = ∫ z in K, g z * φ.val z := by
        have hzero : ∀ z ∉ Ω,
            PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g z * φ.val z = 0 := by
          intro z hzΩ
          have hzK : z ∉ K := fun hz => hzΩ (hKΩ hz)
          simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hzK]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        have hfun :
            (fun z => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K g z * φ.val z) =
              K.indicator (fun z => g z * φ.val z) := by
          funext z
          by_cases hz : z ∈ K <;> simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hz]
        rw [hfun, integral_indicator hKmeas]
      _ = ∫ z in K, f z * φ.val z := by
        apply integral_congr_ae
        filter_upwards [hfgK] with z hz
        simp [hz]
  exact ⟨hfφInt, hφνInt, hsourcePair⟩

end PParabolic.Capacity
