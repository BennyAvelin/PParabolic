/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Analysis.Euclidean
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
open Set
open scoped Topology
namespace Wiener.Resolutivity

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.exists_compact_exhaustion {n : ℕ} (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ), (∀ j, IsCompact (K j)) ∧
      (∀ j, K j ⊆ Θ) ∧ Monotone K ∧
      (∀ E, IsCompact E → E ⊆ Θ → ∃ j, E ⊆ interior (K j)) := by
  let : LocallyCompactSpace Θ := hΘ.locallyCompactSpace
  let C := CompactExhaustion.choice Θ
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Subtype.val '' C j
  let V : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Subtype.val '' interior (C j)
  have hVopen (j : ℕ) : IsOpen (V j) := hΘ.isOpenMap_subtype_val _ isOpen_interior
  have hVK (j : ℕ) : V j ⊆ K j := image_mono interior_subset
  have hcover : Θ ⊆ ⋃ j, V j := by
    intro z hz
    obtain ⟨j, hj⟩ := C.exists_mem (⟨z, hz⟩ : Θ)
    exact mem_iUnion.mpr ⟨j+1, ⟨⟨z,hz⟩, C.subset_interior_succ j hj, rfl⟩⟩
  refine ⟨K, (fun j => (C.isCompact j).image continuous_subtype_val), ?_, ?_, ?_⟩
  · intro j z hz
    obtain ⟨y, _, rfl⟩ := hz
    exact y.property
  · intro i j hij
    exact image_mono (C.subset hij)
  · intro E hE hEΘ
    obtain ⟨s, hs⟩ := hE.elim_finite_subcover V hVopen (hEΘ.trans hcover)
    refine ⟨s.sup id, ?_⟩
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    have hi' : i ≤ s.sup id := Finset.le_sup (f := id) hi
    have hVi : V i ⊆ K (s.sup id) := (hVK i).trans (image_mono (C.subset hi'))
    exact mem_interior_iff_mem_nhds.mpr  (Filter.mem_of_superset ((hVopen i).mem_nhds hzi) hVi)
end Wiener.Resolutivity
