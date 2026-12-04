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
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ObstacleDatum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

def compactObstacle {n : ℕ} (d : CapacityDatum n) : ObstacleDatum d.domain d.bottom where
  function := d.compactSet.indicator (fun _ => d.height)
  nonneg := by
    intro z
    by_cases hz : z ∈ d.compactSet <;> simp [hz, d.height_pos.le]
  bounded := by
    refine ⟨d.height, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ d.compactSet <;> simp [hz, d.height_pos.le]
  compactSupport := by
    apply HasCompactSupport.of_support_subset_isCompact d.isCompact
    intro z hz
    by_contra hnot
    exact hz (by simp [hnot])
  support_subset := by
    apply subset_trans (closure_minimal (t := d.compactSet) ?_ d.isCompact.isClosed)
    · intro z hz
      exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
    · intro z hz
      by_contra hnot
      exact hz (by simp [hnot])

end PParabolic.GeneralReference
