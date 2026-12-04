/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Capacity.SuperparabolicRieszMeasure

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped Topology

namespace PParabolic

theorem _root_.PParabolic.Internal.TierD.superparabolicRieszMeasure_characterization {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) (ν : Measure U) :
    IsRieszMeasure p U u ν ↔ ν = superparabolicRieszMeasure hn p U hU u hu hloc := by
  have hex := existsUnique_rieszMeasure_of_isSuperparabolic hn p U hU u hu hloc
  have hμ : IsRieszMeasure p U u (superparabolicRieszMeasure hn p U hU u hu hloc) :=
    Classical.choose_spec hex.exists
  exact ⟨fun hν => hex.unique hν hμ, fun h => h.symm ▸ hμ⟩

end PParabolic
