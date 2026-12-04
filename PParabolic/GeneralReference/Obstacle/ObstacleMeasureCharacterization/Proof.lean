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
public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.Balayage

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem _root_.PParabolic.Internal.TierC.obstacleMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) (ν : Measure (continuation D b)) :
    IsPotentialRieszMeasure p (continuation D b) (balayage p D b ψ) ν ↔
      ν = obstacleMeasure hn p hp D b ψ := by
  constructor
  · intro hν
    exact (existsUnique_obstacleMeasure hn p hp D b ψ).unique hν
      (Classical.choose_spec (existsUnique_obstacleMeasure hn p hp D b ψ).exists)
  · intro hν
    rw [hν]
    exact Classical.choose_spec (existsUnique_obstacleMeasure hn p hp D b ψ).exists

end PParabolic.GeneralReference
