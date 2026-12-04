/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener Wiener.Comparison
open scoped Topology ENNReal

private theorem perron_boundary_nonempty_full {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U) : (frontier U).Nonempty := by
  classical
  by_contra hfront
  have hfrontEq : frontier U = ∅ := Set.not_nonempty_iff_eq_empty.mp hfront
  have hclosureU : closure U = U := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzU
      have hzfront : z ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hz, hzU⟩
      rw [hfrontEq] at hzfront
      exact hzfront
    · exact subset_closure
  have hUcompact : IsCompact U := by
    rw [← hclosureU]
    exact hUbdd.isCompact_closure
  obtain ⟨z₀, hz₀, hzmax⟩ := hUcompact.exists_isMaxOn hUne continuous_snd.continuousOn
  have hlineOpen : IsOpen ((fun t : ℝ => (z₀.1, t)) ⁻¹' U) :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hzline : z₀.2 ∈ (fun t : ℝ => (z₀.1, t)) ⁻¹' U := hz₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hlineOpen.mem_nhds hzline)
  have hstep : z₀.2 + r / 2 ∈ Metric.ball z₀.2 r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hyU : (z₀.1, z₀.2 + r / 2) ∈ U := hball hstep
  have hmaxY := hzmax hyU
  change z₀.2 + r / 2 ≤ z₀.2 at hmaxY
  linarith

/-- Boundary extrema are literal constant lower and upper Perron members. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_constant_class_members {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : C(frontier U, ℝ)) :
    let upper := {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSuperparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (f ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))}
    let lower := {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSubparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
        ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)}
    ∃ m M : ℝ,
      (∃ ζ : frontier U, f ζ = m) ∧ (∀ ζ : frontier U, m ≤ f ζ) ∧
      (∃ ζ : frontier U, f ζ = M) ∧ (∀ ζ : frontier U, f ζ ≤ M) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ lower ∧
      (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ upper := by
  classical
  have hfrontCompact : IsCompact (frontier U) := by
    rw [hU.frontier_eq]
    exact hUbdd.isCompact_closure.diff hU
  obtain ⟨ζ₀, hζ₀⟩ := Wiener.PotentialTheory.perron_boundary_nonempty_full U hU hUne hUbdd
  let : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hfrontCompact
  let : Nonempty (frontier U) := ⟨⟨ζ₀, hζ₀⟩⟩
  obtain ⟨ζmin, _hζmin, hmin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨ζmax, _hζmax, hmax⟩ := isCompact_univ.exists_isMaxOn
    Set.univ_nonempty f.continuous.continuousOn
  refine ⟨f ζmin, f ζmax, ⟨ζmin, rfl⟩, ?_, ⟨ζmax, rfl⟩, ?_, ?_, ?_⟩
  · intro ζ
    exact hmin (Set.mem_univ ζ)
  · intro ζ
    exact hmax (Set.mem_univ ζ)
  · refine ⟨?_, ⟨f ζmin, fun _ _ => le_rfl⟩, ?_⟩
    · change PParabolic.IsSuperparabolic p U (fun _ => -((f ζmin : ℝ) : EReal))
      simpa using PParabolic.IsSuperparabolic.const p U hU (-f ζmin)
    · intro ζ
      let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
      rw [Filter.limsup_const]
      exact EReal.coe_le_coe_iff.mpr (hmin (Set.mem_univ ζ))
  · refine ⟨PParabolic.IsSuperparabolic.const p U hU (f ζmax),
      ⟨f ζmax, fun _ _ => le_rfl⟩, ?_⟩
    intro ζ
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [Filter.liminf_const]
    exact EReal.coe_le_coe_iff.mpr (hmax (Set.mem_univ ζ))
end Wiener.PotentialTheory
