/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Equation.Weak.Basic.Definitions

import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization

/-! The zero extension and global profile for continuation potentials. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

/-- The literal zero extension
used in the symmetric time averages. -/
def continuationZeroExtension {n : ℕ} (D : Set (Space n)) (b : ℝ)
    (u : Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ := by
  classical
  exact if z.1 ∈ D ∧ b < z.2 then u z else 0

end PParabolic.GeneralReference

namespace PParabolic.GeneralReference

private theorem potential_energy_profile_hasZeroReferenceValues_congr {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (u v : Space n × ℝ → ℝ)
    (hEq : ∀ z : GeneralReference.continuation D b, v z.val = u z.val)
    (hv : GeneralReference.HasZeroReferenceValues p D b v) :
    GeneralReference.HasZeroReferenceValues p D b u := by
  classical
  let U := GeneralReference.continuation D b
  have hUopen : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  rcases hv with ⟨hvmeas, ⟨w, hw, hvalue⟩, hinitial⟩
  have hEqVU : v =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    exact hEq ⟨z, hz⟩
  have humeas : AEStronglyMeasurable u (volume.restrict U) :=
    hvmeas.congr hEqVU
  have hvalueU : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, t) := by
    filter_upwards [hvalue, ae_restrict_mem measurableSet_Ioi] with t ht htIoi
    filter_upwards [ht, ae_restrict_mem D.geometry.1.measurableSet] with x hx hxD
    exact hx.trans (hEq ⟨(x, t), ⟨hxD, htIoi⟩⟩)
  have hinitialEq (δ : ℝ) :
      (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
            ENNReal.ofReal ((u (x, t)) ^ 2) =
        (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
            ENNReal.ofReal ((v (x, t)) ^ 2) := by
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hpoint := hEq ⟨(x, t), ⟨hx, ht.1⟩⟩
    rw [hpoint]
  have hinitial' : Tendsto
      (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
        ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((u (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    apply hinitial.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hinitialEq δ).symm
  exact ⟨humeas, ⟨w, hw, hvalueU⟩, hinitial'⟩

/-- For the fixed normalized
canonical potential and its supplied coherent gradient, produce the
measurable zero extension, initial zero strip, zero gradient on that strip,
and one global Dirichlet profile representing those same fields. -/
theorem continuationPotential_energy_profile
    {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hContinuation : ∀ z : GeneralReference.continuation d.domain d.bottom,
      u z.val = GeneralReference.continuationPotential hn p hp
        ({ d with height := 1, height_pos := by norm_num }) z)
    (hWeak : IsWeakSupersolution p
      (GeneralReference.continuation d.domain d.bottom) u)
    (hCoherent : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.continuation d.domain d.bottom) u G)
    (_hbounded : ∀ z : GeneralReference.continuation d.domain d.bottom,
      0 ≤ u z.val ∧ u z.val ≤ 1)
    (_hgradientEnergy : Integrable (fun z => ‖G z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation d.domain d.bottom))) :
    let d₁ : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let D := d₁.domain.carrier
    let b := d₁.bottom
    let E := PParabolic.GeneralReference.continuationZeroExtension D b u
    Measurable E ∧
      (∃ δ : ℝ, 0 < δ ∧
        (∀ z ∈ D ×ˢ Ioo b (b + δ), u z = 0) ∧
        ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b (b + δ)), G z = 0) ∧
      (∃ f : ℝ → FunctionSpaces.DirichletSpace hn p
          d₁.domain.geometry.1 d₁.domain.geometry.2.2.1,
        MemLp f p.q volume ∧
        ∀ᵐ t ∂volume.restrict (Ioi b),
          (((f t).scalarLp : Space n → ℝ) =ᵐ[
            FunctionSpaces.spatialMeasure D] fun x => u (x, t)) ∧
          (((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
            FunctionSpaces.spatialMeasure D] fun x => G (x, t))) := by
  classical
  dsimp only
  let d₁ : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let D := d₁.domain.carrier
  let b := d₁.bottom
  let U := GeneralReference.continuation d₁.domain b
  let ψ := GeneralReference.compactObstacle d₁
  have hUopen : IsOpen U := by
    change IsOpen (D ×ˢ Ioi b)
    exact d₁.domain.geometry.1.prod isOpen_Ioi
  obtain ⟨u₀, hu₀, hsuper₀, _hweak₀, _hnonneg₀, _hbound₀,
      hzero₀, ⟨δ, hδ, hstrip₀⟩, _hoff₀⟩ :=
    PParabolic.GeneralReference.balayage_properties hn p hp
      d₁.domain b ψ
  have hrecipe₀ :
      (fun z : U => u₀ z.val) =
        GeneralReference.continuationPotential hn p hp d₁ := by
    exact (GeneralReference.continuationPotential_characterization
      hn p hp d₁ (fun z => u₀ z.val)).mp hu₀
  have huEq (z : U) : u₀ z.val = u z.val := by
    calc
      u₀ z.val = GeneralReference.continuationPotential hn p hp d₁ z :=
        congrFun hrecipe₀ z
      _ = u z.val := (hContinuation z).symm
  have huZero : GeneralReference.HasZeroReferenceValues p d₁.domain b u :=
    potential_energy_profile_hasZeroReferenceValues_congr p d₁.domain b u u₀
      huEq hzero₀
  let Ereal : Space n × ℝ → EReal := fun z =>
    if hz : z ∈ U then (u₀ z : EReal) else ⊥
  have hEreal : LowerSemicontinuousOn Ereal U := by
    intro z hz
    have hsuperz := hsuper₀.1 z hz
    have hzvalue : (u₀ z : EReal) = Ereal z := by
      simp [Ereal, hz]
    change LowerSemicontinuousWithinAt (fun y => (u₀ y : EReal)) U z at hsuperz
    change LowerSemicontinuousWithinAt Ereal U z
    rw [lowerSemicontinuousWithinAt_iff] at hsuperz ⊢
    intro a ha
    have hgt : a < (u₀ z : EReal) := by rw [hzvalue]; exact ha
    have hlocal := hsuperz a hgt
    have hmem : ∀ᶠ y in 𝓝[U] z, y ∈ U := self_mem_nhdsWithin
    filter_upwards [hlocal, hmem] with y hy hyU
    have hyvalue : (u₀ y : EReal) = Ereal y := by
      simp [Ereal, hyU]
    rw [← hyvalue]
    exact hy
  let g : U → ℝ := fun z => (Ereal z.val).toReal
  have hls : LowerSemicontinuous (fun z : U => Ereal z.val) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hEreal.comp continuous_subtype_val.continuousOn
      (fun z _ => z.property)
  have hg : Measurable g := hls.measurable.ereal_toReal
  let ext : Space n × ℝ → ℝ :=
    Function.extend (Subtype.val : U → Space n × ℝ) g (fun _ => 0)
  have hext : Measurable ext :=
    (MeasurableEmbedding.subtype_coe hUopen.measurableSet).measurable_extend
      hg measurable_const
  have hextEq : ext = PParabolic.GeneralReference.continuationZeroExtension D b u := by
    funext z
    by_cases hz : z ∈ U
    · have h := Subtype.coe_injective.extend_apply g (fun _ => 0)
        (⟨z, hz⟩ : U)
      have hz' : z.1 ∈ D ∧ b < z.2 := by
        change z.1 ∈ D ∧ b < z.2 at hz
        exact hz
      calc
        ext z = g ⟨z, hz⟩ := by simpa [ext] using h
        _ = (Ereal z).toReal := rfl
        _ = u₀ z := by simp [Ereal, hz]
        _ = u z := huEq ⟨z, hz⟩
        _ = PParabolic.GeneralReference.continuationZeroExtension D b u z := by
          simp [PParabolic.GeneralReference.continuationZeroExtension, hz']
    · have hnot : ¬ ∃ y : U, (y : Space n × ℝ) = z := by
        rintro ⟨y, hy⟩
        exact hz (hy ▸ y.property)
      have hz' : ¬ (z.1 ∈ D ∧ b < z.2) := by
        change ¬ (z.1 ∈ D ∧ b < z.2) at hz
        exact hz
      rw [show ext z =
        Function.extend (Subtype.val : U → Space n × ℝ) g (fun _ => 0) z by rfl]
      rw [Function.extend_apply' g (fun _ => 0) z hnot]
      simp [PParabolic.GeneralReference.continuationZeroExtension, hz']
  have hmeasE : Measurable (PParabolic.GeneralReference.continuationZeroExtension D b u) := by
    rw [← hextEq]
    exact hext
  have hstripU : ∀ z ∈ D ×ˢ Ioo b (b + δ), u z = 0 := by
    intro z hz
    have hz' : z.1 ∈ D ∧ z.2 ∈ Ioo b (b + δ) := by
      simpa using hz
    have hzU : z ∈ U := by
      change z.1 ∈ D ∧ b < z.2
      exact ⟨hz'.1, hz'.2.1⟩
    calc
      u z = u₀ z := (huEq ⟨z, hzU⟩).symm
      _ = 0 := hstrip₀ z (by simpa [spaceTimeCylinder] using hz)
  have hzeroLevel :=
    PParabolic.Equation.LocalEnergy.Weak.ae_coherent_gradient_eq_zero_on_level hUopen hCoherent 0
  have hGstrip : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b (b + δ)), G z = 0 := by
    have hsub : D ×ˢ Ioo b (b + δ) ⊆ U := by
      rintro z ⟨hzD, hzb, hzt⟩
      exact ⟨hzD, hzb⟩
    have hμ : volume.restrict (D ×ˢ Ioo b (b + δ)) ≤ volume.restrict U :=
      Measure.restrict_mono hsub le_rfl
    filter_upwards [hzeroLevel.filter_mono (ae_mono hμ),
      ae_restrict_mem (d₁.domain.geometry.1.measurableSet.prod measurableSet_Ioo)]
      with z hz hzS
    exact hz (hstripU z hzS)
  obtain ⟨H, hH, _henergy, f, hf, hprofile⟩ :=
    PParabolic.GeneralReference.HasZeroReferenceValues.exists_global_dirichlet_profile hn p d₁.domain b u
      hWeak huZero
  have hHG : H =ᵐ[volume.restrict U] G :=
    PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hUopen u H G hH hCoherent
  let ν := FunctionSpaces.spatialMeasure D
  let τ := volume.restrict (Ioi b)
  have hprod : ν.prod τ = volume.restrict U := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hHGsection : ∀ᵐ t ∂τ, ∀ᵐ x ∂ν, H (x, t) = G (x, t) := by
    rw [← hprod] at hHG
    exact Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hHG
  have hprofileG : ∀ᵐ t ∂τ,
      (((f t).scalarLp : Space n → ℝ) =ᵐ[ν] fun x => u (x, t)) ∧
      (((f t).gradientLp : Space n → HilbertVec n) =ᵐ[ν]
        fun x => G (x, t)) := by
    filter_upwards [hprofile, hHGsection] with t ht hHGt
    refine ⟨ht.1, ?_⟩
    filter_upwards [ht.2, hHGt] with x hx hxHG
    exact hx.trans hxHG
  exact ⟨hmeasE, ⟨δ, hδ, hstripU, hGstrip⟩, ⟨f, hf, hprofileG⟩⟩

end PParabolic.GeneralReference

end
