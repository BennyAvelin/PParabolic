/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.CoherentFamily
import Mathlib.Tactic.Linarith
public import PParabolic.Existence.LocalEnergy.Weak.Trace.Range
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Gluing compatible interior closed paths into their actual open-time trace. -/

public section
noncomputable section
open Set
open scoped Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- Compatible closed paths on all interior unit-time windows determine a
continuous open-time path, agreeing at every closed-window time. This is an
actual construction; there is no supplied global trace or default value. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_open_path_of_coherent_windows {E : Type*} [TopologicalSpace E]
    (F : ∀ w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1},
      C(Icc w.val.1 w.val.2, E))
    (hcompat : ∀ w₁ w₂ (ha : w₂.val.1 ≤ w₁.val.1) (hc : w₁.val.2 ≤ w₂.val.2)
      (t : Icc w₁.val.1 w₁.val.2),
      F w₂ ⟨t.val, ha.trans t.property.1, t.property.2.trans hc⟩ = F w₁ t) :
    ∃ P : C(Ioo (0 : ℝ) 1, E), ∀ w (t : Icc w.val.1 w.val.2),
      P ⟨t.val, w.property.1.trans_le t.property.1,
        t.property.2.trans_lt w.property.2.2⟩ = F w t := by
  have heq (w₁ w₂ : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1})
      (t₁ : Icc w₁.val.1 w₁.val.2) (t₂ : Icc w₂.val.1 w₂.val.2)
      (ht : t₁.val = t₂.val) : F w₁ t₁ = F w₂ t₂ := by
    let w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1} :=
      ⟨(min w₁.val.1 w₂.val.1, max w₁.val.2 w₂.val.2),
        lt_min w₁.property.1 w₂.property.1,
        (min_le_left _ _).trans_lt (w₁.property.2.1.trans_le (le_max_left _ _)),
        max_lt w₁.property.2.2 w₂.property.2.2⟩
    calc
      F w₁ t₁ = F w ⟨t₁.val, (min_le_left _ _).trans t₁.property.1,
          t₁.property.2.trans (le_max_left _ _)⟩ :=
        (hcompat w₁ w (min_le_left _ _) (le_max_left _ _) t₁).symm
      _ = F w ⟨t₂.val, (min_le_right _ _).trans t₂.property.1,
          t₂.property.2.trans (le_max_right _ _)⟩ := congrArg (F w) (Subtype.ext ht)
      _ = F w₂ t₂ := hcompat w₂ w (min_le_right _ _) (le_max_right _ _) t₂
  let win : Ioo (0 : ℝ) 1 → {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1} :=
    fun t => ⟨(t.val / 2, (t.val+1)/2), by
      have ht := t.property
      exact ⟨by linarith only [ht.1], by linarith, by linarith only [ht.2]⟩⟩
  have hcenter (t : Ioo (0 : ℝ) 1) : t.val ∈ Ioo (win t).val.1 (win t).val.2 := by
    have ht := t.property
    exact ⟨by dsimp [win]; linarith only [ht.1],
      by dsimp [win]; linarith only [ht.2]⟩
  let P : Ioo (0 : ℝ) 1 → E := fun t => F (win t)
    ⟨t.val, (hcenter t).1.le, (hcenter t).2.le⟩
  have hagree (w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1})
      (t : Icc w.val.1 w.val.2) :
      P ⟨t.val, w.property.1.trans_le t.property.1,
        t.property.2.trans_lt w.property.2.2⟩ = F w t :=
    heq _ w _ t rfl
  have hcontinuous : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro t
    let w := win t
    let S : Set (Ioo (0 : ℝ) 1) := {r | r.val ∈ Ioo w.val.1 w.val.2}
    have hopen : IsOpen S := isOpen_Ioo.preimage continuous_subtype_val
    have htS : t ∈ S := hcenter t
    have hlocal : ContinuousOn P S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (fun r : S => P r.val) = fun r : S =>
          F w ⟨r.val.val, r.property.1.le, r.property.2.le⟩ := by
        funext r
        exact hagree w ⟨r.val.val, r.property.1.le, r.property.2.le⟩
      change Continuous (fun r : S => P r.val)
      rw [hfun]
      exact (F w).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact (hlocal t htS).continuousAt (hopen.mem_nhds htS)
  exact ⟨⟨P, hcontinuous⟩, hagree⟩

end Wiener.LocalEnergy.Entropy.Estimate
