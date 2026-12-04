/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Order.Lattice

/-! Lower semicontinuity of zero extensions across open sets. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open Set Filter
open scoped Topology ENNReal
open Classical
/-- Extending a lower semicontinuous function by the order bottom outside an
open set preserves lower semicontinuity. -/
theorem lowerSemicontinuous_piecewise_bot_of_isOpen {α β : Type*} [TopologicalSpace α]
    [Preorder β] [OrderBot β] {U : Set α}
    [DecidablePred (fun x : α => x ∈ U)] (hU : IsOpen U)
    (f : α → β) (hf : LowerSemicontinuousOn f U) :
    LowerSemicontinuous (fun x => if x ∈ U then f x else ⊥) := by
  classical
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  obtain ⟨V, hV, hUV⟩ := (lowerSemicontinuousOn_iff_preimage_Ioi.mp hf) r
  have hpre : (fun x => if x ∈ U then f x else ⊥) ⁻¹' Ioi r = U ∩ V := by
    ext x
    by_cases hx : x ∈ U
    · simp only [Set.mem_preimage, Set.mem_inter_iff, hx, ↓reduceIte, true_and]
      have hxV : x ∈ V ↔ x ∈ f ⁻¹' Ioi r := by
        have h := Set.ext_iff.mp hUV x
        simpa [hx] using h.symm
      exact hxV.symm
    · simp [hx]
  rw [hpre]
  exact hU.inter hV

/-- Extending a nonnegative lower semicontinuous real function by zero outside
an open set preserves lower semicontinuity. -/
theorem lowerSemicontinuous_zeroExtension_of_isOpen_of_nonneg {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : LowerSemicontinuousOn (fun z => (v z : EReal)) U)
    (hvnonneg : ∀ z ∈ U, 0 ≤ v z) :
    LowerSemicontinuous (fun z => if z ∈ U then v z else 0) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro q
  by_cases hq : q < 0
  · have heq : (fun z => if z ∈ U then v z else 0) ⁻¹' Ioi q = univ := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_univ]
      by_cases hz : z ∈ U
      · simp only [if_pos hz]
        exact ⟨fun _ => trivial, fun _ => lt_of_lt_of_le hq (hvnonneg z hz)⟩
      · simp [hz, hq]
    rw [heq]
    exact isOpen_univ
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    obtain ⟨V, hV, hpre⟩ :=
      (lowerSemicontinuousOn_iff_preimage_Ioi.mp hv) (q : EReal)
    have heq : (fun z => if z ∈ U then v z else 0) ⁻¹' Ioi q = U ∩ V := by
      ext z
      by_cases hz : z ∈ U
      · have hset := congrArg (fun s : Set (PParabolic.Space n × ℝ) => z ∈ s) hpre
        have hiff : (↑q < (v z : EReal)) ↔ z ∈ V := by
          have hsetIff :
              (z ∈ U ∧ ↑q < (v z : EReal)) ↔ (z ∈ U ∧ z ∈ V) :=
            Iff.of_eq (by simpa [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi] using hset)
          simpa [hz] using hsetIff
        simpa [hz, EReal.coe_lt_coe_iff] using hiff
      · simp [hz, not_lt_of_ge hq0]
    rw [heq]
    exact hU.inter hV

/-- Extend a real-valued function by zero outside a set, with values in
extended reals. -/
noncomputable def zeroExtensionEReal {n : ℕ} (U : Set (Space n × ℝ))
    (v : Space n × ℝ → ℝ) : Space n × ℝ → EReal := by
  classical
  exact fun z => if z ∈ U then (v z : EReal) else 0

/-- The extended-real zero extension is lower semicontinuous when the input is
continuous on a superset and nonnegative on the open set. -/
theorem lowerSemicontinuous_zeroExtensionEReal_of_continuousOn {n : ℕ}
    (U K : Set (Space n × ℝ)) (hU : IsOpen U) (hUK : U ⊆ K)
    (v : Space n × ℝ → ℝ) (hv : ContinuousOn v K)
    (hvnonneg : ∀ z ∈ U, 0 ≤ v z) :
    LowerSemicontinuous (PParabolic.Analysis.zeroExtensionEReal U v) := by
  classical
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro q
  by_cases hq : q < 0
  · have hnonneg (z : Space n × ℝ) : 0 ≤ PParabolic.Analysis.zeroExtensionEReal U v z := by
      unfold PParabolic.Analysis.zeroExtensionEReal
      by_cases hz : z ∈ U
      · simp only [if_pos hz]
        exact EReal.coe_le_coe_iff.mpr (hvnonneg z hz)
      · simp only [if_neg hz]
        exact le_rfl
    have heq :
        PParabolic.Analysis.zeroExtensionEReal U v ⁻¹' Ioi q = univ := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_univ]
      exact ⟨fun _ => trivial, fun _ => lt_of_lt_of_le hq (hnonneg z)⟩
    rw [heq]
    exact isOpen_univ
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    have heq :
        PParabolic.Analysis.zeroExtensionEReal U v ⁻¹' Ioi q =
          U ∩ (fun z => (v z : EReal)) ⁻¹' Ioi q := by
      ext z
      simp only [mem_preimage, mem_Ioi]
      by_cases hz : z ∈ U
      · simp [PParabolic.Analysis.zeroExtensionEReal, hz]
      · simp [PParabolic.Analysis.zeroExtensionEReal, hz, not_lt_of_ge hq0]
    rw [heq]
    exact (continuous_coe_real_ereal.comp_continuousOn hv).mono hUK |>.isOpen_inter_preimage
      hU isOpen_Ioi
end PParabolic.Analysis

end
