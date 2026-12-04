/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Resolutivity.Dirichlet.IntervalUnionBoundaryCaps
public section
noncomputable section
namespace Wiener.Comparison
open Set Wiener
open scoped Topology

/-- A finite union of nondegenerate open intervals has finitely many positive-length
interval components, and distinct input endpoints separate their closures. -/
private theorem finite_real_interval_union_components {N : ℕ}
    (left right : Fin N → ℝ) (hwidth : ∀ j, left j < right j)
    (hfaces : Function.Injective (fun q : Fin N × Bool =>
      if q.2 then right q.1 else left q.1)) :
    let D : Set ℝ := ⋃ j, Ioo (left j) (right j)
    let A : Set (PParabolic.Space 1) :=
      ⋃ j, PParabolic.Analysis.Comparison.spatialBox (fun _ : Fin 1 => left j) (fun _ : Fin 1 => right j)
    ∃ M : ℕ, ∃ C : Fin M → Set (PParabolic.Space 1), ∃ l r : Fin M → ℝ,
      D = (fun x : PParabolic.Space 1 => x 0) '' A ∧
      D = ⋃ k, Ioo (l k) (r k) ∧
      A = ⋃ k, C k ∧
      (∀ k, l k < r k ∧ C k = {x | x 0 ∈ Ioo (l k) (r k)}) ∧
      (∀ k, ∀ x ∈ C k, connectedComponentIn A x = C k) ∧
      Pairwise (fun k m => Disjoint (closure (C k)) (closure (C m))) ∧
      Pairwise (fun k m => Disjoint (closure (Ioo (l k) (r k)))
        (closure (Ioo (l m) (r m)))) := by
  classical
  let a : Fin N → PParabolic.Space 1 := fun j _ => left j
  let b : Fin N → PParabolic.Space 1 := fun j _ => right j
  let coordinate : PParabolic.Space 1 → ℝ := fun x => x 0
  have hab : ∀ j i, a j i < b j i := by
    intro j i
    simpa [a, b] using hwidth j
  have hfaces' : ∀ i : Fin 1, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i) := by
    intro i
    simpa [a, b] using hfaces
  obtain ⟨M, C, hA, hinterval, hcomponent, hsep, _hgeometry⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_components a b hab hfaces'
  choose l r hlr hC using hinterval
  have hmap : (⋃ j, Ioo (left j) (right j)) =
      coordinate '' (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      refine ⟨fun _ : Fin 1 => t, mem_iUnion.mpr ⟨j, ?_⟩, ?_⟩
      · intro i
        simpa [a, b] using hj
      · rfl
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨j, ?_⟩
      simpa [a, b] using hj 0
  have hD : (⋃ j, Ioo (left j) (right j)) =
      ⋃ k, Ioo (l k) (r k) := by
    rw [hmap, hA]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      rw [hC k] at hk
      exact mem_iUnion.mpr ⟨k, by simpa [coordinate] using hk⟩
    · intro ht
      obtain ⟨k, hk⟩ := mem_iUnion.mp ht
      refine ⟨fun _ : Fin 1 => t, mem_iUnion.mpr ⟨k, ?_⟩, ?_⟩
      · rw [hC k]
        simpa [coordinate] using hk
      · rfl
  have hCclosure (k : Fin M) :
      closure (C k) = {x : PParabolic.Space 1 | x 0 ∈ Icc (l k) (r k)} := by
    let e : PParabolic.Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)
    have he (x : PParabolic.Space 1) : e x = x 0 := by simp [e]
    have hpre : C k = e ⁻¹' Ioo (l k) (r k) := by
      ext x
      rw [hC k]
      simp [he]
    rw [hpre]
    calc
      closure (e ⁻¹' Ioo (l k) (r k)) = e ⁻¹' closure (Ioo (l k) (r k)) :=
        (e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous
          (Ioo (l k) (r k))).symm
      _ = {x : PParabolic.Space 1 | x 0 ∈ Icc (l k) (r k)} := by
        rw [closure_Ioo (ne_of_lt (hlr k))]
        ext x
        simp [he]
  have hrealSep : Pairwise (fun k m =>
      Disjoint (closure (Ioo (l k) (r k)))
        (closure (Ioo (l m) (r m)))) := by
    intro k m hkm
    apply Set.disjoint_left.mpr
    intro t htk htm
    rw [closure_Ioo (ne_of_lt (hlr k))] at htk
    rw [closure_Ioo (ne_of_lt (hlr m))] at htm
    have hxk : (fun _ : Fin 1 => t) ∈ closure (C k) := by
      rw [hCclosure k]
      simpa using htk
    have hxm : (fun _ : Fin 1 => t) ∈ closure (C m) := by
      rw [hCclosure m]
      simpa using htm
    exact (Set.disjoint_left.mp (hsep hkm)) hxk hxm
  dsimp only
  exact ⟨M, C, l, r, hmap, hD, hA, fun k => ⟨hlr k, hC k⟩,
    hcomponent, hsep, hrealSep⟩

end Wiener.Comparison
