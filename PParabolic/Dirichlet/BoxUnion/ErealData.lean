/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Supersolutions.CompactBounds
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
public import PParabolic.Supersolutions.Classes
import Mathlib.Data.Real.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Tactic.SetNotationForOrder
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Wiener
namespace Wiener.Resolutivity.Dirichlet

private theorem global_lower_bound_for_ereal_data {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u)
    (hUclosure : closure
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ z ∈
      ((closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let K : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let C : Set (PParabolic.Space n × ℝ) := closure K
    (D = ∅ → K = ∅ ∧ P = ∅ ∧
      ∃ v0 : PParabolic.Space n × ℝ → ℝ, v0 = (fun _ => 0) ∧ ContinuousOn v0 C) ∧
    (D.Nonempty → ∃ m : ℝ,
      (m : EReal) < sInf (u '' C) ∧ ∀ z ∈ C, (m : EReal) < u z) ∧
    (∀ z ∈ P,
      ((h z - δ / 2 : ℝ) : EReal) < u z ∧
      (z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a))) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let C : Set (PParabolic.Space n × ℝ) := closure K
  have hDopen : IsOpen D := isOpen_iUnion (fun j =>
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hclosure : C = closure D ×ˢ Icc a b := by
    dsimp [C, K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hboxcompact (j : Fin N) :
      IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)
  have hboxescompact : IsCompact
      (⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    isCompact_iUnion hboxcompact
  have hDsubset : D ⊆ ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j, subset_closure hj⟩
  have hDclosureSubset : closure D ⊆
      ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :=
    closure_minimal hDsubset hboxescompact.isClosed
  have hDcompact : IsCompact (closure D) :=
    hboxescompact.of_isClosed_subset isClosed_closure hDclosureSubset
  have hCcompact : IsCompact C := by
    rw [hclosure]
    exact hDcompact.prod isCompact_Icc
  have hempty : D = ∅ → K = ∅ ∧ P = ∅ ∧
      ∃ v0 : PParabolic.Space n × ℝ → ℝ, v0 = (fun _ => 0) ∧ ContinuousOn v0 C := by
    intro hD
    refine ⟨?_, ?_, ?_⟩
    · simp [K, hD]
    · simp [P, hD]
    · refine ⟨fun _ => 0, rfl, ?_⟩
      simp [C, K, hD]
  have hlower : D.Nonempty → ∃ m : ℝ,
      (m : EReal) < sInf (u '' C) ∧ ∀ z ∈ C, (m : EReal) < u z := by
    intro _
    have hCU : C ⊆ U := by
      simpa [C, K, D] using hUclosure
    obtain ⟨m0, hm0⟩ := PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound
      p U C u hu hCcompact hCU
    have hm0inf : (m0 : EReal) ≤ sInf (u '' C) := by
      apply le_sInf
      intro q hq
      change ∃ z ∈ C, u z = q at hq
      rcases hq with ⟨z, hzC, rfl⟩
      exact (hm0 z hzC).le
    let m : ℝ := m0 - 1
    have hreal : m < m0 := by dsimp [m]; linarith
    have hcoe : (m : EReal) < (m0 : EReal) := EReal.coe_lt_coe_iff.mpr hreal
    refine ⟨m, hcoe.trans_le hm0inf, ?_⟩
    intro z hz
    exact hcoe.trans (hm0 z hz)
  have hboundary : ∀ z ∈ P,
      ((h z - δ / 2 : ℝ) : EReal) < u z ∧
        (z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a)) := by
    intro z hz
    have hzu : (h z : EReal) ≤ u z := horder z hz
    have hreal : h z - δ / 2 < h z := by linarith
    have hstrict : ((h z - δ / 2 : ℝ) : EReal) < u z :=
      (EReal.coe_lt_coe_iff.mpr hreal).trans_le hzu
    have hclass : z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a) := by
      rcases Set.mem_or_mem_of_mem_union hz with hbottom | hlateral
      · rcases Set.mem_prod.mp hbottom with ⟨hxcl, ht⟩
        have hta : z.2 = a := by simpa using ht
        by_cases hxD : z.1 ∈ D
        · exact Or.inr ⟨hxD, hta⟩
        · have hfront : z.1 ∈ closure D \ D := ⟨hxcl, hxD⟩
          rw [← hDopen.frontier_eq] at hfront
          exact Or.inl hfront
      · exact Or.inl hlateral.1
    exact ⟨hstrict, hclass⟩
  exact ⟨hempty, hlower, hboundary⟩

/-- The compact-cylinder lower bound in `EReal` form, preserving the boundary order for the same datum and superparabolic function. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.db_ereal_data {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u)
    (hUclosure : closure
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ z ∈
      ((closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let K : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let C : Set (PParabolic.Space n × ℝ) := closure K
    ((D = ∅ → K = ∅ ∧ P = ∅ ∧
        ∃ v0 : PParabolic.Space n × ℝ → ℝ, v0 = (fun _ => 0) ∧ ContinuousOn v0 C) ∧
      (D.Nonempty → ∃ m : ℝ,
        (m : EReal) < sInf (u '' C) ∧ ∀ z ∈ C, (m : EReal) < u z) ∧
      (∀ z ∈ P,
        ((h z - δ / 2 : ℝ) : EReal) < u z ∧
        (z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a)))) ∧
      (∀ z ∈ P, (h z : EReal) ≤ u z) := by
  refine ⟨?_, horder⟩
  exact Wiener.Resolutivity.Dirichlet.global_lower_bound_for_ereal_data _hn p lo hi _hbox _hfaces a b hab U _hU
    u hu hUclosure h horder δ hδ

end Wiener.Resolutivity.Dirichlet
