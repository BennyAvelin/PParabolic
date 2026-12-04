/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceHorizonCompatibility
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacityHeightUse
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Capacity.CompactReductionRieszRestriction
public import PParabolic.Capacity.CapacityCrossStart
public import PParabolic.Capacity.FiniteCapacityStabilization
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.WholeSpace.WholeSpaceFamilyExistence
import PParabolic.Capacity.Infrastructure.Necessity.HorizonFamilyCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open Wiener.LocalEnergy.Degenerate
open scoped ENNReal
namespace Wiener.Necessity

/-- The global source measure has one and only one mass, independent of the
compatible finite-horizon realization of the compact potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.existsUnique_wholeSpaceCompactMass {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (K : Set (PParabolic.Space n × ℝ)) (a : ℝ)
    (hK : IsCompact K) (ha : 0 < a) :
    ∃! m : ℝ≥0∞, ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K a hK ha,
      m = F.rieszMeasure K := by
  obtain ⟨F⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn p K a hK ha
  refine ⟨F.rieszMeasure K, ?_, ?_⟩
  · intro G
    exact (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactHorizonFamily_mass_unique hn p K a hK ha F G).1
  · intro m hm
    exact hm F

end Wiener.Necessity
end
