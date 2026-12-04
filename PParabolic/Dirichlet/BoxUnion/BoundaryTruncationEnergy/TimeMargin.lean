/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A compact space-time cutoff supported in the open time interval has one
positive time margin, fixed before the difference step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_cutoff_time_margin {n : ℕ} {a T : ℝ} (hT : 0 < T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ univ ×ˢ Ioo a (a+T)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ T-ρ ∧ tsupport φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ) := by
  obtain ⟨d, hd, hda⟩ := hcφ.exists_forall_le'
    (continuous_snd.sub continuous_const).continuousOn
    (fun z hz => sub_pos.mpr (htφ hz).2.1)
  obtain ⟨e, he, hea⟩ := hcφ.exists_forall_le'
    (continuous_const.sub continuous_snd).continuousOn
    (fun z hz => sub_pos.mpr (htφ hz).2.2)
  let ρ : ℝ := min (min d e / 2) (T/4)
  have hde : 0 < min d e := lt_min hd he
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have hrd : ρ < d := by
    have h1 : ρ ≤ min d e / 2 := min_le_left _ _
    have h2 : min d e ≤ d := min_le_left _ _
    linarith
  have hre : ρ < e := by
    have h1 : ρ ≤ min d e / 2 := min_le_left _ _
    have h2 : min d e ≤ e := min_le_right _ _
    linarith
  have hrT : ρ ≤ T/4 := min_le_right _ _
  refine ⟨ρ, hr, by linarith, ?_⟩
  intro z hz
  have h1 := hda z hz
  have h2 := hea z hz
  change d ≤ z.2-a at h1
  change e ≤ a+T-z.2 at h2
  exact ⟨mem_univ _, by constructor <;> linarith⟩

end Wiener.Resolutivity.Dirichlet
end
