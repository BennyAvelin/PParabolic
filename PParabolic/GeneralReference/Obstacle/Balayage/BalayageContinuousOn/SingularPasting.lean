/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Supersolutions.Classes
import PParabolic.Analysis.Topology.LowerSemicontinuousPasting
import PParabolic.Dirichlet.Comparison.PastingTheorem
import PParabolic.Obstacle.Reduction.ContinuousEnvelope

/-! Translation pasting and envelope comparison for balayage continuity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

/-- Formula minimality applied to the admissible
literal pasted minimum yields the comparison on the insertion set. -/
theorem translation_pasted_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Ω G : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hG : IsOpen G)
    (hGΩ : G ⊆ Ω) (ψ u w : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ)
    (hformula : ∀ z ∈ Ω, (u z : EReal) =
      PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z)
    (hu : PParabolic.IsSuperparabolic p Ω (fun z => (u z : EReal)))
    (hu0 : ∀ z ∈ Ω, 0 ≤ u z)
    (hw : PParabolic.IsSuperparabolic p G (fun z => (w z : EReal)))
    (hwψ : ∀ z ∈ G, 0 ≤ w z ∧ ψ z ≤ w z)
    (hseam : ∀ z ∈ Ω, z ∉ G → ∃ O : Set (PParabolic.Space n × ℝ),
      O ∈ 𝓝 z ∧ ∀ y ∈ O ∩ Ω ∩ G, u y ≤ w y) :
    ∀ z ∈ G, u z ≤ w z := by
  classical
  obtain ⟨hψu, hleast⟩ := PParabolic.GeneralReference.obstacle_le_and_le_majorants_of_envelope_formula p Ω hΩ ψ u hψ hformula
  let F := PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G
    (fun z => (u z : EReal)) (fun z => (w z : EReal))
  have hFlsc : LowerSemicontinuousOn F Ω :=
    PParabolic.Analysis.lowerSemicontinuousOn_paste_of_seam_le Ω G hG _ _ hu.1 hw.1 (by
      intro z hz hzg
      obtain ⟨O, hO, hle⟩ := hseam z hz hzg
      exact ⟨O, hO, fun y hy => EReal.coe_le_coe_iff.mpr (hle y hy)⟩)
  have hFsuper := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_superparabolic_source
    hn p hp Ω G hΩ hG hGΩ _ _ hu hw hFlsc
  have hFmajor : F ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
    refine ⟨hFsuper, ?_⟩
    intro z hz
    by_cases hzg : z ∈ G
    · change 0 ≤ (if z ∈ G then min (u z : EReal) (w z : EReal) else (u z : EReal)) ∧
        (ψ z : EReal) ≤ (if z ∈ G then min (u z : EReal) (w z : EReal) else (u z : EReal))
      simp only [if_pos hzg]
      exact ⟨le_min (EReal.coe_nonneg.mpr (hu0 z hz))
        (EReal.coe_nonneg.mpr (hwψ z hzg).1),
        le_min (EReal.coe_le_coe_iff.mpr (hψu z hz))
          (EReal.coe_le_coe_iff.mpr (hwψ z hzg).2)⟩
    · simpa [F, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg] using
        (show (0 : EReal) ≤ (u z : EReal) ∧ (ψ z : EReal) ≤ (u z : EReal) from
          ⟨EReal.coe_nonneg.mpr (hu0 z hz), EReal.coe_le_coe_iff.mpr (hψu z hz)⟩)
  intro z hz
  apply EReal.coe_le_coe_iff.mp
  have h := hleast F hFmajor z (hGΩ hz)
  have hFw : F z ≤ (w z : EReal) := by
    simp [F, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hz]
  exact h.trans hFw

end PParabolic.Internal.TierC.BalayageContinuousOn
