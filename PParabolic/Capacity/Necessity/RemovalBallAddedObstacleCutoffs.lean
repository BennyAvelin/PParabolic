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

/-- Outer obstacle cutoffs for the removed compact set stay in the prescribed
ball and have last source time strictly below `tstar + eta`. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.removal_ball_added_obstacle_cutoffs {n : ℕ}
    (R b tstar eta : ℝ) (heta : 0 < eta)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ z ∈ S, z.2 < tstar + eta) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = 1} ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ 1) ∧
      (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
        ∀ᶠ j in atTop, tsupport (φ j) ⊆ O) := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let V : Set (PParabolic.Space n × ℝ) := Ω ∩ {z | z.2 < tstar + eta}
  have hV : IsOpen V := ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).inter
    (isOpen_lt continuous_snd continuous_const)
  have hFV : F ⊆ V := by
    intro z hz
    exact ⟨hFΩ hz, lt_of_le_of_lt (hFtime z hz) (by linarith)⟩
  obtain ⟨φ,S,hSc,hSV,hφ,hdec,hnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs V hV F hF hFV
  exact ⟨φ,S,hSc,fun z hz => (hSV hz).1,fun z hz => (hSV hz).2,hφ,hdec,hnear⟩
end Wiener.Necessity
end
