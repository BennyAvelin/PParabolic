/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Analysis.TestFunctions.TestCarrier
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit

/-! Total-mass convergence for the selected penalty measures with common compact support. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported

namespace PParabolic.Internal.TierC

namespace ExistsPenaltyFamilyDegenerate

/-- For the penalty measure family, a common compactly supported cutoff captures the total masses. All mass identities use the same sequence and limit measure. (manuscript, `lem:penalty`) -/
structure CommonSupportMassLimit {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)}
    (ν : ℕ → Measure U) (μ : Measure U) (S : Set U) (B : ℝ) where
  
  cutoff : PParabolic.Analysis.smoothTestSubmodule U
  /-- The cutoff is one on a neighborhood of the ambient image of the common support. (manuscript, `lem:penalty`) -/
  cutoff_near : ∀ᶠ x in 𝓝ˢ (Subtype.val '' S), cutoff.val x = 1
  
  cutoff_one : ∀ z : U, z ∈ S → cutoff.val z.val = 1
  
  cutoff_sequence_mass : ∀ j,
    ENNReal.ofReal (∫ z : U, cutoff.val z.val ∂ν j) = (ν j) Set.univ
  
  cutoff_limit_mass :
    ENNReal.ofReal (∫ z : U, cutoff.val z.val ∂μ) = μ Set.univ
  
  sequence_support : ∀ j, (ν j).support ⊆ S
  
  limit_support : μ.support ⊆ S
  
  sequence_finite : ∀ j, (ν j) Set.univ < ⊤
  
  limit_finite : μ Set.univ < ⊤
  
  sequence_isFinite : ∀ j, IsFiniteMeasure (ν j)
  
  limit_isFinite : IsFiniteMeasure μ
  
  limit_regular : Measure.Regular μ
  
  mass_tendsto : Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ))
  
  limit_mass_le_uniform_bound : μ Set.univ ≤ ENNReal.ofReal B

/-- For the fixed density measures, their common compact support and vague
convergence give one compactly supported cutoff, finite total masses, and
convergence of the full supported masses. The uniform source bound also passes
to the limit measure. (manuscript, `lem:penalty`) -/
theorem total_mass_limit {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (ν : ℕ → Measure (PParabolic.GeneralReference.continuation D b))
    (μ : Measure (PParabolic.GeneralReference.continuation D b))
    [∀ j, IsLocallyFiniteMeasure (ν j)] [IsLocallyFiniteMeasure μ]
    [∀ j, Measure.Regular (ν j)] [Measure.Regular μ]
    (M : ℕ → ℝ) (B : ℝ)
    (hνsupport : ∀ j, (ν j).support ⊆
      {z : PParabolic.GeneralReference.continuation D b |
        z.val ∈ tsupport ψ.function})
    (hMass : ∀ j, (ν j) Set.univ = ENNReal.ofReal (M j))
    (hBound : 0 ≤ B ∧ ∀ j, M j ≤ B)
    (hvague : ∀ g : C_c(PParabolic.GeneralReference.continuation D b, ℝ),
      Tendsto (fun j => ∫ z, g z ∂ν j) atTop (𝓝 (∫ z, g z ∂μ))) :
    Nonempty (CommonSupportMassLimit ν μ
      {z : PParabolic.GeneralReference.continuation D b |
        z.val ∈ tsupport ψ.function} B) := by
  classical
  let U := PParabolic.GeneralReference.continuation D b
  let K := tsupport ψ.function
  let S : Set U := {z | z.val ∈ K}
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hK : IsCompact K := ψ.compactSupport
  have hKΩ : K ⊆ U := ψ.support_subset
  have hS : IsCompact S := by
    let f : K → U := fun z => ⟨z.val, hKΩ z.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hrange : Set.range f = S := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · intro hz
        exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
    rw [← hrange]
    exact @isCompact_range K U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hK) f hf
  have hlim (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      Tendsto (fun j => ∫ z : U, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ)) := by
    simpa only [PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using
      hvague (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest φ)
  obtain ⟨hμsupport, _hμae, hνfinite, hμfinite, htotal, _⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      U hU ν μ S hS hνsupport hlim
  have hνbound : ∀ j, (ν j) Set.univ ≤ ENNReal.ofReal B := by
    intro j
    rw [hMass j]
    exact ENNReal.ofReal_le_ofReal (hBound.2 j)
  have hμbound : μ Set.univ ≤ ENNReal.ofReal B := by
    have hclosed : IsClosed (Set.Iic (ENNReal.ofReal B)) := isClosed_Iic
    have hmem : ∀ᶠ j in atTop, (ν j) Set.univ ∈ Set.Iic (ENNReal.ofReal B) :=
      Filter.Eventually.of_forall hνbound
    exact hclosed.mem_of_tendsto htotal hmem
  have hSK : Subtype.val '' S = K := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x, hKΩ hx⟩, hx, rfl⟩
  obtain ⟨χ, _, hχnear⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hU hK hKΩ
  have hone (z : U) (hz : z ∈ S) : χ.val z.val = 1 :=
    (subset_of_mem_nhdsSet hχnear) hz
  have hmass (ρ : Measure U) [Measure.Regular ρ]
      (hs : ρ.support ⊆ S) (hfinite : ρ Set.univ < ⊤) :
      ENNReal.ofReal (∫ z : U, χ.val z.val ∂ρ) = ρ Set.univ := by
    have hρ : ∀ᵐ z ∂ρ, z ∈ ρ.support := ρ.support_mem_ae_of_regular
    have hχae : (fun z : U => χ.val z.val) =ᵐ[ρ] (fun _ : U => (1 : ℝ)) :=
      hρ.mono (fun z hz => hone z (hs hz))
    rw [integral_congr_ae hχae, integral_const, smul_eq_mul, mul_one,
      measureReal_def, ENNReal.ofReal_toReal (ne_of_lt hfinite)]
  refine ⟨{
    cutoff := χ
    cutoff_near := hSK.symm ▸ hχnear
    cutoff_one := hone
    cutoff_sequence_mass := fun j => hmass (ν j) (hνsupport j) (hνfinite j)
    cutoff_limit_mass := hmass μ hμsupport hμfinite
    sequence_support := hνsupport
    limit_support := hμsupport
    sequence_finite := hνfinite
    limit_finite := hμfinite
    sequence_isFinite := fun j => ⟨hνfinite j⟩
    limit_isFinite := ⟨hμfinite⟩
    limit_regular := inferInstance
    mass_tendsto := htotal
    limit_mass_le_uniform_bound := hμbound }⟩

end ExistsPenaltyFamilyDegenerate

end PParabolic.Internal.TierC
