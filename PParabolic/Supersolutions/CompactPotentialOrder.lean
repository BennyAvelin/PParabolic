/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
namespace Wiener.Comparison
/-- The decreasing-compact proof opening, on the original continuation cylinder. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.compact_potential_order {n : ℕ} (p : PParabolic.Exponent) (R b a : ℝ)
    (ha : 0 ≤ a) (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hK : Antitone Kj) :
    let K := ⋂ j, Kj j
    let Pj := fun j => PParabolic.balayage p R b ((Kj j).indicator (fun _ => a))
    let P := PParabolic.balayage p R b (K.indicator (fun _ => a))
    let W := fun z => ⨅ j, Pj j z
    (∀ j z, Pj (j+1) z ≤ Pj j z) ∧
    (∀ j z, P z ≤ Pj j z) ∧ (∀ z, P z ≤ W z) ∧ (∀ j z, W z ≤ Pj j z) := by
  classical
  have mono (ψ φ : PParabolic.Space n × ℝ → ℝ) (h : ∀ z, ψ z ≤ φ z) (z) :
      PParabolic.balayage p R b ψ z ≤ PParabolic.balayage p R b φ z := by
    have red (y) : PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) φ y := by
      apply le_iInf
      intro v
      have hv : v.val ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ := by
        refine ⟨v.property.1, ?_⟩
        intro x hx
        exact ⟨(v.property.2 x hx).1,
          (EReal.coe_le_coe_iff.mpr (h x)).trans (v.property.2 x hx).2⟩
      exact iInf_le_of_le ⟨v.val, hv⟩ le_rfl
    apply iSup_mono
    intro ρ
    exact iInf_mono fun y => red y
  have obs (S T : Set (PParabolic.Space n × ℝ)) (h : S ⊆ T) (z) :
      S.indicator (fun _ => a) z ≤ T.indicator (fun _ => a) z := by
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (h hz)]
      exact le_rfl
    · rw [Set.indicator_of_notMem hz]
      by_cases ht : z ∈ T
      · simpa only [Set.indicator_of_mem ht] using ha
      · simp only [Set.indicator_of_notMem ht, le_refl]
  dsimp only
  have hstep (j) (z) := mono _ _ (obs _ _ (hK (Nat.le_succ j))) z
  have hbase (j) (z) := mono _ _ (obs _ _ (Set.iInter_subset Kj j)) z
  exact ⟨hstep, hbase, fun z => le_iInf (fun j => hbase j z),
    fun j z => iInf_le _ j⟩
end Wiener.Comparison
