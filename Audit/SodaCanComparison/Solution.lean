/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Manuscript.SodaCan.Comparison
public import PParabolic.Supersolutions.Classes

/-! Comparator solution declarations for SodaCanComparison. -/

@[expose] public section

namespace PParabolic.Comparator.SodaCanComparison
end PParabolic.Comparator.SodaCanComparison

namespace PParabolic.Manuscript.SodaCan

section solution_001

open Set

open scoped Topology

open PParabolic.Manuscript.SodaCan

theorem _root_.PParabolic.Comparator.SodaCanComparison.comparison_before {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hΘopen : IsOpen Θ) (hΘnonempty : Θ.Nonempty)
    (hΘbounded : Bornology.IsBounded Θ) (T : ℝ)
    (u v : Space n × ℝ → EReal)
    (hu : IsSuperparabolic p Θ u) (hv : IsSubparabolic p Θ v)
    (hboundary : ∀ ξ ∈ frontier Θ, ξ.2 < T →
      Filter.limsup v (𝓝[Θ] ξ) ≠ ⊤ ∧
        Filter.limsup v (𝓝[Θ] ξ) ≤ Filter.liminf u (𝓝[Θ] ξ) ∧
        Filter.liminf u (𝓝[Θ] ξ) ≠ ⊥) :
    ∀ z ∈ Θ, z.2 < T → v z ≤ u z := by
  first | exact PParabolic.Manuscript.SodaCan.comparison_before | (apply PParabolic.Manuscript.SodaCan.comparison_before; all_goals assumption)

end solution_001

end PParabolic.Manuscript.SodaCan

namespace PParabolic.Comparator.SodaCanComparison

end PParabolic.Comparator.SodaCanComparison
