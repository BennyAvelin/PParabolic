/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.GeneralReference.ObstacleDatum
import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionAdapter

/-! Compact support neighborhoods and cutoffs for obstacle data. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PParabolic.GeneralReference

/-- (manuscript, `def:reduction`; `subsec:capacity-foundations`). The support, its spatial
projection, an initial time collar, and one fixed compact neighborhood with a smooth plateau
cutoff are selected together. -/
theorem ObstacleDatum.exists_compact_obstacle_support_buffers {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (psi : PParabolic.GeneralReference.ObstacleDatum D b) :
    let K : Set (PParabolic.Space n × ℝ) := tsupport psi.function
    IsCompact K ∧
      K ⊆ PParabolic.GeneralReference.continuation D b ∧
      IsCompact (Prod.fst '' K) ∧
      Prod.fst '' K ⊆ D.carrier ∧
      ∃ ε : ℝ, 0 < ε ∧
        Disjoint K (D.carrier ×ˢ Ioo b (b + ε)) ∧
        ∃ N : Set (PParabolic.Space n × ℝ), IsCompact N ∧
          K ⊆ interior N ∧
          N ⊆ PParabolic.GeneralReference.continuation D b ∧
          ∃ χ : PParabolic.Space n × ℝ → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) χ ∧
            HasCompactSupport χ ∧
            tsupport χ ⊆ N ∧
            (∀ z, χ z ∈ Icc 0 1) ∧
            ∀ᶠ z in 𝓝ˢ K, χ z = 1 := by
  classical
  dsimp only
  let K : Set (PParabolic.Space n × ℝ) := tsupport psi.function
  have hK : IsCompact K := by
    exact psi.compactSupport.isCompact
  have hU : IsOpen (PParabolic.GeneralReference.continuation D b) := by
    simpa [PParabolic.GeneralReference.continuation] using D.geometry.1.prod isOpen_Ioi
  have hKU : K ⊆ PParabolic.GeneralReference.continuation D b :=
    psi.support_subset
  have hKspatial : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hKspatialD : Prod.fst '' K ⊆ D.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKU hz).1

  have hKtime : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨M, hM⟩ := hKtime.bddAbove
  let c : ℝ := max b M + 1
  have hbc : b < c := by
    dsimp [c]
    linarith [le_max_left b M]
  have hKtimeInterval : K ⊆ {z | b < z.2 ∧ z.2 < c} := by
    intro z hz
    have hzU := hKU hz
    refine ⟨hzU.2, ?_⟩
    have hzM : z.2 ≤ M := hM ⟨z, hz, rfl⟩
    dsimp [c]
    linarith [le_max_right b M]
  obtain ⟨bK, hbbK, _hbKc, hmargin⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_time_margin hbc K hK hKtimeInterval
  let ε : ℝ := bK - b
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hdisjoint : Disjoint K (D.carrier ×ˢ Ioo b (b + ε)) := by
    rw [Set.disjoint_left]
    intro z hzK hzStrip
    have hzmargin := hmargin z hzK
    have hzupper := hzStrip.2.2
    dsimp [ε] at hzupper
    linarith

  obtain ⟨N, hNcompact, hKN, hNU⟩ :=
    exists_compact_between hK hU hKU
  have hNopen : IsOpen (interior N) := isOpen_interior
  obtain ⟨χ, hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff
      (U := interior N) hNopen hK hKN
  have hχN : tsupport χ.val ⊆ N := χ.property.2.2.trans interior_subset
  refine ⟨hK, hKU, hKspatial, hKspatialD, ε, hε, hdisjoint,
    N, hNcompact, hKN, hNU, χ.val, χ.property.1, χ.property.2.1,
    hχN, hχ01, hχone⟩

end PParabolic.GeneralReference
