/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.Supersolutions.Comparison.essLiminf_restrict_open {n : ℕ} (U V : Set (PParabolic.Space n × ℝ))
    (hV : IsOpen V) (hVU : V ⊆ U) (u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (hzV : z ∈ V) (hzU : z ∈ U) :
    PParabolic.essLiminf V u ⟨z, hzV⟩ =
      PParabolic.essLiminf U u ⟨z, hzU⟩ ∧
    PParabolic.pastEssLiminf V u ⟨z, hzV⟩ =
      PParabolic.pastEssLiminf U u ⟨z, hzU⟩ := by
  have hn := hV.mem_nhds hzV
  have hm (s : Set (PParabolic.Space n × ℝ)) :
      (volume.restrict V).restrict s =
        (volume.restrict U).restrict (s ∩ V) := by
    rw [Measure.restrict_restrict' hV.measurableSet,
      Measure.restrict_restrict_of_subset (inter_subset_right.trans hVU)]
  constructor
  · apply le_antisymm
    · refine iSup_le fun s => iSup_le fun hs => ?_
      rw [hm s]
      exact le_iSup_of_le (s ∩ V) (le_iSup_of_le (inter_mem hs hn) le_rfl)
    · refine iSup_le fun s => iSup_le fun hs => ?_
      exact (essInf_antitone_measure
        (Measure.restrict_mono le_rfl (Measure.restrict_mono hVU le_rfl)).absolutelyContinuous).trans
        (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
  · apply le_antisymm
    · refine iSup_le fun s => iSup_le fun hs => ?_
      rw [hm]
      have he : (s ∩ {y : PParabolic.Space n × ℝ | y.2 < z.2}) ∩ V =
          (s ∩ V) ∩ {y : PParabolic.Space n × ℝ | y.2 < z.2} := by
        ext y
        exact and_right_comm
      rw [he]
      exact le_iSup_of_le (s ∩ V) (le_iSup_of_le (inter_mem hs hn) le_rfl)
    · refine iSup_le fun s => iSup_le fun hs => ?_
      exact (essInf_antitone_measure
        (Measure.restrict_mono le_rfl (Measure.restrict_mono hVU le_rfl)).absolutelyContinuous).trans
        (le_iSup_of_le s (le_iSup_of_le hs le_rfl))

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_bounded_superparabolic_restriction {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ U, |u y| ≤ M)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ PParabolic.IsSuperparabolic p V (fun y => (u y : EReal)) ∧
      (∃ M : ℝ, ∀ y ∈ V, |u y| ≤ M) ∧
      (∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ V) ∧
      (∀ hv : z ∈ V,
        PParabolic.essLiminf V u ⟨z, hv⟩ =
          PParabolic.essLiminf U u ⟨z, hz⟩ ∧
        PParabolic.pastEssLiminf V u ⟨z, hv⟩ =
          PParabolic.pastEssLiminf U u ⟨z, hz⟩) := by
  obtain ⟨S, hS, M, hM⟩ := hloc z hz
  obtain ⟨O, hOS, hO, hzO⟩ := mem_nhds_iff.mp hS
  obtain ⟨V, hV, hzV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton (hO.inter hU)
      (singleton_subset_iff.mpr ⟨hzO, hz⟩)
  have hzV' : z ∈ V := hzV (mem_singleton z)
  have hsub : V ⊆ U := fun y hy => (hVU (subset_closure hy)).2
  refine ⟨V, hV, hzV', hVc, fun y hy => (hVU hy).2, ?_, ?_, ?_, ?_⟩
  · refine ⟨hu.1.mono hsub, fun y hy => hu.2.1 y (hsub hy), ?_, ?_⟩
    · intro y hy
      apply subset_closure
      exact ⟨hy, EReal.coe_ne_top _⟩
    · intro a b s t hab hst hbox h hh hp hb
      exact hu.2.2.2 a b s t hab hst (hbox.trans hsub) h hh hp hb
  · exact ⟨M, fun y hy => hM y ⟨hOS (hVU (subset_closure hy)).1, hsub hy⟩⟩
  · exact Metric.mem_nhds_iff.mp (hV.mem_nhds hzV')
  · intro hv
    exact PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U V hV hsub u z hv hz
end Wiener.Comparison
