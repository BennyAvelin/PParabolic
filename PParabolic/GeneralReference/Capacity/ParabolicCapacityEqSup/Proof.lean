/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSources

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The fixed continuation measure attains the capacity, and every admitted source is bounded by it. Its mass is therefore the extended supremum over the admissible-source class. -/
theorem parabolicCapacity_eq_sup {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    PParabolic.GeneralReference.continuationMeasure hn p hp d ∈
        PParabolic.GeneralReference.admissibleSources p d ∧
      (∀ ν ∈ PParabolic.GeneralReference.admissibleSources p d,
        ν (Subtype.val ⁻¹' d.compactSet) ≤
          PParabolic.GeneralReference.parabolicCapacity hn p hp d) ∧
      PParabolic.GeneralReference.parabolicCapacity hn p hp d =
        sSup {m : ℝ≥0∞ | ∃ ν ∈ PParabolic.GeneralReference.admissibleSources p d,
          m = ν (Subtype.val ⁻¹' d.compactSet)} := by
  obtain ⟨hattained, hcapacity⟩ :=
    PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_potential_admission hn p hp d
  have hmax :=
    PParabolic.Internal.TierC.ParabolicCapacityEqSup.height_arbitrary_source_maximality hn p hp d
  refine ⟨hattained, hmax, ?_⟩
  apply le_antisymm
  · rw [hcapacity]
    apply le_sSup
    exact ⟨PParabolic.GeneralReference.continuationMeasure hn p hp d,
      hattained, rfl⟩
  · apply sSup_le
    rintro m ⟨ν, hν, rfl⟩
    exact hmax ν hν

end PParabolic.Internal.TierC

end
