/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
open Set Wiener
namespace Wiener.Comparison
/-- A slab about the earliest bad time, avoiding F on its entire parabolic boundary. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_earliest_slice_slab {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (tstar B : ℝ) (ht : tstar < B)
    (hslice : closure D ×ˢ {tstar} ⊆ U)
    (hfirst : ∀ z ∈ F, tstar ≤ z.2)
    (hside : Disjoint F (frontier D ×ˢ {tstar})) :
    ∃ σ τ : ℝ, σ < tstar ∧ tstar < τ ∧ τ < B ∧
      IsCompact (closure D ×ˢ Icc σ τ) ∧ closure D ×ˢ Icc σ τ ⊆ U ∧
      Disjoint F (frontier D ×ˢ Icc σ τ) ∧
      Disjoint F ((closure D ×ˢ {σ}) ∪ (frontier D ×ˢ Icc σ τ)) := by
  obtain ⟨V, I, _, hI, hV, htI, hVI⟩ :=
    generalized_tube_lemma hcD isCompact_singleton hU hslice
  have hfront : IsCompact (frontier D) := by
    rw [hD.frontier_eq]
    exact hcD.diff hD
  have hside' : frontier D ×ˢ {tstar} ⊆ Fᶜ := by
    intro z hz
    exact fun hf => Set.disjoint_left.mp hside hf hz
  obtain ⟨W, J, _, hJ, hW, htJ, hWJ⟩ :=
    generalized_tube_lemma hfront isCompact_singleton hF.isClosed.isOpen_compl hside'
  have hnb : I ∩ J ∩ Iio B ∈ nhds tstar :=
    Filter.inter_mem (Filter.inter_mem (hI.mem_nhds (htI (Set.mem_singleton tstar)))
      (hJ.mem_nhds (htJ (Set.mem_singleton tstar)))) (Iio_mem_nhds ht)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hnb
  have hinterval : Icc (tstar-e/2) (tstar+e/2) ⊆ I ∩ J ∩ Iio B := by
    intro t ht'
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht'.1, ht'.2]
  have hlat : Disjoint F (frontier D ×ˢ Icc (tstar-e/2) (tstar+e/2)) := by
    apply Set.disjoint_left.mpr
    intro z hf hz
    exact hWJ ⟨hW hz.1, (hinterval hz.2).1.2⟩ hf
  refine ⟨tstar-e/2, tstar+e/2, by linarith, by linarith, ?_,
    hcD.prod isCompact_Icc, ?_, hlat, ?_⟩
  · exact (hinterval ⟨by linarith, le_rfl⟩).2
  · intro z hz
    exact hVI ⟨hV hz.1, (hinterval hz.2).1.1⟩
  · apply Set.disjoint_left.mpr
    intro z hf hz
    rcases hz with hz | hz
    · have ht' := hfirst z hf
      have heq : z.2 = tstar-e/2 := Set.mem_singleton_iff.mp hz.2
      linarith
    · exact Set.disjoint_left.mp hlat hf hz
end Wiener.Comparison
