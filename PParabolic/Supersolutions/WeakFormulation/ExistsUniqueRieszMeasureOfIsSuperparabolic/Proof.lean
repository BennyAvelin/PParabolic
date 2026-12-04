/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Capacity.LocalSuperparabolicWeak
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD

/-- (manuscript, `def:riesz-measure`). -/
theorem existsUnique_rieszMeasure_of_isSuperparabolic {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    ∃! μ : Measure U, IsRieszMeasure p U u μ := by
  have hweak : IsWeakSupersolution p U u :=
    PParabolic.IsSuperparabolic.isWeakSupersolution_of_locally_bounded
      hn p U hU u hu hloc
  exact PParabolic.existsUnique_rieszMeasure p U hU u hweak

end PParabolic.Internal.TierD
