/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.SourceContracts
public import Mathlib.Topology.Semicontinuity.Basic

/-! Bounded suprema and sign symmetry for lower-semicontinuous test families. -/

public section
namespace Wiener.PotentialTheory

theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.bounded_lsc_supremum {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (u : ℕ → U → EReal) (A : ℝ)
    (hlsc : ∀ j, LowerSemicontinuous (u j))
    (hbounds : ∀ j x, (0 : EReal) ≤ u j x ∧ u j x ≤ (A : EReal)) :
    LowerSemicontinuous (fun x => ⨆ j, u j x) ∧
    ∀ x : U, (0 : EReal) ≤ (⨆ j, u j x) ∧
      (⨆ j, u j x) ≤ (A : EReal) ∧
      (⨆ j, u j x) ≠ ⊤ ∧ (⨆ j, u j x) ≠ ⊥ := by
  refine ⟨lowerSemicontinuous_iSup hlsc, fun x => ?_⟩
  have hlo : (0 : EReal) ≤ ⨆ j, u j x := (hbounds 0 x).1.trans (le_iSup (fun j => u j x) 0)
  have hhi : (⨆ j, u j x) ≤ (A : EReal) := iSup_le fun j => (hbounds j x).2
  exact ⟨hlo, hhi, (hhi.trans_lt (EReal.coe_lt_top A)).ne,
    ((EReal.bot_lt_coe 0).trans_le hlo).ne'⟩
end Wiener.PotentialTheory



namespace PParabolic.Internal.TierC

/-- AKP, Section 2.3: A symmetric real test family has the same ENNReal
supremum with signed or absolute values. The map `neg` reverses the sign of
`F`; it may depend on the application. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.iSup_ofReal_eq_iSup_ofReal_abs_of_neg {ι : Type*} (F : ι → ℝ)
    (neg : ι → ι) (hneg : ∀ i, F (neg i) = -F i) :
    (⨆ i, ENNReal.ofReal (F i)) = ⨆ i, ENNReal.ofReal |F i| := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    exact le_iSup_of_le i (ENNReal.ofReal_le_ofReal (le_abs_self (F i)))
  · refine iSup_le fun i => ?_
    by_cases hFi : 0 ≤ F i
    · rw [abs_of_nonneg hFi]
      exact le_iSup_of_le i le_rfl
    · have hFi' : F i < 0 := lt_of_not_ge hFi
      rw [abs_of_neg hFi']
      calc
        ENNReal.ofReal (-F i) = ENNReal.ofReal (F (neg i)) := by rw [hneg]
        _ ≤ ⨆ j, ENNReal.ofReal (F j) := le_iSup_of_le (neg i) le_rfl

end PParabolic.Internal.TierC
