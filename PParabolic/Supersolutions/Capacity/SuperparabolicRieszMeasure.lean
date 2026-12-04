/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.WeakFormulation.ExistsUniqueRieszMeasureOfIsSuperparabolic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped Topology

namespace PParabolic

noncomputable def superparabolicRieszMeasure {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) : Measure U :=
  Classical.choose (existsUnique_rieszMeasure_of_isSuperparabolic hn p U hU u hu hloc).exists

end PParabolic
