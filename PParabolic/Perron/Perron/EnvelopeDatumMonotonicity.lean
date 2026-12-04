/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Filter Set Wiener Wiener.Comparison
open scoped Topology

/-- Monotonicity of the literal Perron envelopes in every dimension. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_literal_monotonicity {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f g : C(frontier U, ℝ))
    (hfg : ∀ ζ, f ζ ≤ g ζ) :
    let upper := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSuperparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (h ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))}
    let lower := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSubparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
        ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (h ζ : EReal)}
    ∀ z, (⨅ v : upper f, v.1 z) ≤ (⨅ v : upper g, v.1 z) ∧
      (⨆ v : lower f, v.1 z) ≤ (⨆ v : lower g, v.1 z) := by
  dsimp only
  intro z
  constructor
  · apply le_iInf
    intro v
    refine iInf_le_of_le ⟨v.1, ?_⟩ ?_
    · exact ⟨v.2.1, v.2.2.1,
        fun ζ => (EReal.coe_le_coe_iff.mpr (hfg ζ)).trans (v.2.2.2 ζ)⟩
    · exact le_rfl
  · apply iSup_le
    intro v
    refine le_iSup_of_le ⟨v.1, ?_⟩ ?_
    · exact ⟨v.2.1, v.2.2.1,
        fun ζ => (v.2.2.2 ζ).trans (EReal.coe_le_coe_iff.mpr (hfg ζ))⟩
    · exact le_rfl
end Wiener.PotentialTheory
