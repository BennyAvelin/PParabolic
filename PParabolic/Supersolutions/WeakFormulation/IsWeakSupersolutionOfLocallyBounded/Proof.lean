/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Capacity.LocalSuperparabolicWeak
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.WeakSupersolution

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierD

/-- (manuscript, “Superparabolic functions”), (manuscript, `def:weak-solutions`). -/
theorem isWeakSupersolution_of_locally_bounded {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    IsWeakSupersolution p U u := by
  exact PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSupersolution_of_locally_bounded hn p U hU u hu hloc

end PParabolic.Internal.TierD
