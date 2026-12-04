/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter MeasureTheory Wiener Wiener.Comparison
open scoped Topology ENNReal

/-- Negation exchanges the literal Perron classes and transports the weak equation. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_duality_and_weak_negation {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) :
    let upper := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSuperparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (h ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))}
    let lower := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSubparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
        ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (h ζ : EReal)}
    (∀ v : PParabolic.Space n × ℝ → EReal, v ∈ lower f ↔ (fun z => -v z) ∈ upper (-f)) ∧
    (∀ z, (⨆ v : lower f, v.1 z) = -(⨅ v : upper (-f), v.1 z)) ∧
    (∀ h : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U h →
      PParabolic.IsWeakSolution p U (fun z => -h z)) := by
  classical
  let upper := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSuperparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (h ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))}
  let lower := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSubparabolic p U v ∧
        (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
        ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (h ζ : EReal)}
  change (∀ v : PParabolic.Space n × ℝ → EReal, v ∈ lower f ↔ (fun z => -v z) ∈ upper (-f)) ∧
    (∀ z, (⨆ v : lower f, v.1 z) = -(⨅ v : upper (-f), v.1 z)) ∧ _
  have hLU (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ lower f) :
      (fun z => -v z) ∈ upper (-f) := by
    rcases hv with ⟨hv, ⟨c,hc⟩, hb⟩
    refine ⟨hv, ⟨-c, ?_⟩, ?_⟩
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      change (-f ζ : ℝ) ≤ Filter.liminf (fun z => -v z) (𝓝[U] (ζ : PParabolic.Space n × ℝ))
      rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hb ζ)
  have hUL (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ upper (-f)) :
      (fun z => -v z) ∈ lower f := by
    rcases hv with ⟨hv, ⟨c,hc⟩, hb⟩
    refine ⟨?_, ⟨-c, ?_⟩, ?_⟩
    · change PParabolic.IsSuperparabolic p U (fun z => - -v z)
      simpa only [neg_neg] using hv
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      rw [show (fun z => -v z) = -v from rfl, EReal.limsup_neg]
      have hh := EReal.neg_le_neg_iff.mpr (hb ζ)
      simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using hh
  refine ⟨?_, ?_, ?_⟩
  · intro v
    constructor
    · exact hLU v
    · intro hv
      have hh := hUL (fun z => -v z) hv
      simpa only [neg_neg] using hh
  · intro y
    apply le_antisymm
    · apply iSup_le
      intro v
      have hv : (⨅ w : upper (-f), w.1 y) ≤ -v.1 y :=
        iInf_le (fun w : upper (-f) => w.1 y) ⟨fun z => -v.1 z, hLU v.1 v.2⟩
      have hh := EReal.neg_le_neg_iff.mpr hv
      simpa only [neg_neg] using hh
    · have hh : -(⨆ v : lower f, v.1 y) ≤ (⨅ w : upper (-f), w.1 y) := by
        apply le_iInf
        intro w
        have hw : -w.1 y ≤ (⨆ v : lower f, v.1 y) :=
          le_iSup (fun v : lower f => v.1 y) ⟨fun z => -w.1 z, hUL w.1 w.2⟩
        have ht := EReal.neg_le_neg_iff.mpr hw
        simpa only [neg_neg] using ht
      have ht := EReal.neg_le_neg_iff.mpr hh
      simpa only [neg_neg] using ht
  · intro h hh
    rcases hh.2 with ⟨G, hG, heq⟩
    refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hh.1, -G, PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
    intro φ
    have he : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -h z)
        (fun z => -G z) φ.val y) =
        (fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val y) := by
      funext y
      exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p h G φ.val y
    change (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -h z)
        (fun z => -G z) φ.val y) = 0
    rw [he, integral_neg, heq φ, neg_zero]
end Wiener.PotentialTheory
