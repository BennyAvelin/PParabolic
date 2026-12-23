/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.MaxObstacle

/-! Common support horizon for the potential union estimate. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped Topology

namespace PParabolic.Internal.TierC.ExistsPotentialUnionSubLe

/--  (manuscript, `thm:removal`) (arXiv:2610.26466v1, `rem:measure-union`)

Choose one later reference cylinder containing the retained, added, and maximum
obstacle supports. The retained support is allowed to extend past `Q.top`. -/
theorem common_support_horizon {n : ℕ}
    (Q : PParabolic.GeneralReference.ReferenceCylinder n)
    (ψ φ : PParabolic.GeneralReference.ObstacleDatum Q.domain Q.bottom)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFQ : F ⊆ PParabolic.GeneralReference.cylinder Q)
    (hφF : tsupport φ.function ⊆ F) :
    ∃ Q₀ : PParabolic.GeneralReference.ReferenceCylinder n,
      Q₀.domain = Q.domain ∧ Q₀.bottom = Q.bottom ∧ Q.top < Q₀.top ∧
      tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q₀ ∧
      tsupport φ.function ⊆ PParabolic.GeneralReference.cylinder Q ∧
      tsupport φ.function ⊆ PParabolic.GeneralReference.cylinder Q₀ ∧
      tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
        PParabolic.GeneralReference.cylinder Q₀ ∧
      tsupport ψ.function ∪ tsupport φ.function ∪
        tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
          PParabolic.GeneralReference.cylinder Q₀ := by
  classical
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ.function ∪ F
  have hK : IsCompact K := ψ.compactSupport.isCompact.union hF
  have hKU : K ⊆ PParabolic.GeneralReference.continuation Q.domain Q.bottom := by
    rintro z (hzψ | hzF)
    · exact ψ.support_subset hzψ
    · have hzQ := hFQ hzF
      change z.1 ∈ Q.domain.carrier ∧ z.2 ∈ Set.Ioo Q.bottom Q.top at hzQ
      exact ⟨hzQ.1, hzQ.2.1⟩
  have hKtime : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨M, hM⟩ := hKtime.bddAbove
  let T₀ : ℝ := max Q.top M + 1
  have htop : Q.top < T₀ := by
    dsimp [T₀]
    linarith [le_max_left Q.top M]
  have hKupper : ∀ z ∈ K, z.2 < T₀ := by
    intro z hz
    have hzM : z.2 ≤ M := hM ⟨z, hz, rfl⟩
    dsimp [T₀]
    linarith [le_max_right Q.top M]
  let Q₀ : PParabolic.GeneralReference.ReferenceCylinder n :=
    { domain := Q.domain
      bottom := Q.bottom
      top := T₀
      bottom_lt_top := lt_trans Q.bottom_lt_top htop }
  have hKQ₀ : K ⊆ PParabolic.GeneralReference.cylinder Q₀ := by
    intro z hz
    rcases hKU hz with ⟨hzD, hzb⟩
    change z.1 ∈ Q.domain.carrier ∧ z.2 ∈ Set.Ioo Q.bottom T₀
    exact ⟨hzD, ⟨hzb, hKupper z hz⟩⟩
  have hψQ₀ : tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q₀ := by
    intro z hz
    exact hKQ₀ (Or.inl hz)
  have hφQ : tsupport φ.function ⊆ PParabolic.GeneralReference.cylinder Q :=
    hφF.trans hFQ
  have hφQ₀ : tsupport φ.function ⊆ PParabolic.GeneralReference.cylinder Q₀ := by
    intro z hz
    exact hKQ₀ (Or.inr (hφF hz))
  have hmaxSupport :
      tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
        tsupport ψ.function ∪ tsupport φ.function := by
    change tsupport (fun z => max (ψ.function z) (φ.function z)) ⊆ _
    exact tsupport_binop_subset max (max_self 0) ψ.function φ.function
  have hmaxQ₀ :
      tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
        PParabolic.GeneralReference.cylinder Q₀ := by
    intro z hz
    have hz' := hmaxSupport hz
    rcases hz' with hzψ | hzφ
    · exact hψQ₀ hzψ
    · exact hφQ₀ hzφ
  have hallQ₀ :
      tsupport ψ.function ∪ tsupport φ.function ∪
        tsupport (PParabolic.GeneralReference.maxObstacle ψ φ).function ⊆
          PParabolic.GeneralReference.cylinder Q₀ :=
    Set.union_subset (Set.union_subset hψQ₀ hφQ₀) hmaxQ₀
  exact ⟨Q₀, rfl, rfl, htop, hψQ₀, hφQ, hφQ₀, hmaxQ₀, hallQ₀⟩

end PParabolic.Internal.TierC.ExistsPotentialUnionSubLe
