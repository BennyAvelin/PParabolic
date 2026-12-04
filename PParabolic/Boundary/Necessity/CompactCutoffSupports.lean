/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.DecreasingCompactCutoffs
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter Wiener
open scoped Topology ContDiff
namespace Wiener.Necessity

/-- The outer smooth obstacles give decreasing compact neighborhoods whose
intersection is the original compact set. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_decreasing_cutoff_supports {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ Ω ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ K ⊆ interior {z | ψ j z = 1} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ 1) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ j, IsCompact (tsupport (ψ j))) ∧
      Antitone (fun j => tsupport (ψ j)) ∧
      (⋂ j, tsupport (ψ j)) = K := by
  classical
  obtain ⟨ψ,S,hS,hSΩ,hψ,hanti,hnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ K hK hKΩ
  have hcompact (j : ℕ) : IsCompact (tsupport (ψ j)) := (hψ j).2.1
  have hmono : Antitone (fun j => tsupport (ψ j)) := by
    apply antitone_nat_of_succ_le
    intro j z hz
    change z ∈ closure (Function.support (ψ (j+1))) at hz
    have hsub : Function.support (ψ (j+1)) ⊆ Function.support (ψ j) := by
      intro y hy
      change ψ (j+1) y ≠ 0 at hy
      change ψ j y ≠ 0
      have hpos : 0 < ψ (j+1) y := lt_of_le_of_ne ((hψ (j+1)).2.2.2.2 y).1 (Ne.symm hy)
      exact ne_of_gt (lt_of_lt_of_le hpos (hanti y (Nat.le_succ j)))
    exact closure_mono hsub hz
  have hinter : (⋂ j, tsupport (ψ j)) = K := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzK
      have hKopen : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy
        simpa using (fun h : y = z => hzK (h ▸ hy))
      have hn := hnear ({z}ᶜ) isClosed_singleton.isOpen_compl hKopen
      obtain ⟨j,hj⟩ := hn.exists
      have hzj : z ∈ tsupport (ψ j) := Set.mem_iInter.mp hz j
      exact (hj hzj) (by simp)
    · intro z hz
      apply Set.mem_iInter.mpr
      intro j
      have hz1 : z ∈ {y | ψ j y = 1} := interior_subset ((hψ j).2.2.2.1 hz)
      change ψ j z = 1 at hz1
      have hne : ψ j z ≠ 0 := by rw [hz1]; norm_num
      exact (subset_tsupport (f := ψ j)) hne
  exact ⟨ψ,S,hS,hSΩ,hψ,hanti,hcompact,hmono,hinter⟩

end Wiener.Necessity
end
