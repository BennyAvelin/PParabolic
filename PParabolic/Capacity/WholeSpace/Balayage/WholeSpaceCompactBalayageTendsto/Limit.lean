/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.Basic
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Capacity.Compact.ExhaustionSqueeze
import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageBounds
import Mathlib.Tactic.Linarith

/-! Convergence of capacitary potentials along cofinal nested reference cylinders. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open PParabolic.GeneralReference
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.WholeSpaceCompactBalayageTendsto

/-- The matching nested finite-reference values converge to the literal
whole-space compact balayage. -/
theorem tendsto_capacitaryPotential_of_cofinal {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2)
    (D : ℕ → GeneralReference.CapacityDatum n)
    (hKD : ∀ k, (D k).compactSet = K) (haD : ∀ k, (D k).height = a)
    (hzD : ∀ k, z ∈ GeneralReference.cylinder (D k).toReferenceCylinder)
    (hnested : ∀ i j : ℕ, i ≤ j →
      GeneralReference.continuation (D i).domain (D i).bottom ⊆
        GeneralReference.continuation (D j).domain (D j).bottom)
    (hcofinal : ∀ R : ℝ, 0 < R → ∃ k,
      (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
        GeneralReference.continuation (D k).domain (D k).bottom) :
    Filter.Tendsto
      (fun k => (GeneralReference.capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
      Filter.atTop
      (nhds (GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z)) := by
  let V : EReal := GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z
  have hVbounds : 0 ≤ V ∧ V ≤ (a : EReal) := by
    simpa only [V] using GeneralReference.wholeSpaceCompactBalayage_bounds
      hn p hp hp₂ K hK a ha z
  have hsqueeze := PParabolic.GeneralReference.cofinal_capacitaryPotential_squeeze
    hn p hp hp₂ K hK a ha z b₀ hb₀ hbz D hKD haD hzD hnested hcofinal
  have hVtop : V ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top a) hVbounds.2
  have hVbot : V ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (0 : ℝ)) hVbounds.1
  have hVreal : (V.toReal : EReal) = V := EReal.coe_toReal hVtop hVbot
  change Filter.Tendsto
    (fun k =>
      (GeneralReference.capacitaryPotential hn p hp (D k) ⟨z, hzD k⟩ : EReal))
    Filter.atTop (nhds V)
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨r, hxr, hrV⟩ := EReal.exists_between_coe_real hx
    have hrV' : (r : EReal) < (V.toReal : EReal) := by
      rw [hVreal]
      exact hrV
    have hrVreal : r < V.toReal := EReal.coe_lt_coe_iff.mp hrV'
    let δ : ℝ := V.toReal - r
    have hδ : 0 < δ := sub_pos.mpr hrVreal
    have happrox : ∀ᶠ k in Filter.atTop,
        V ≤ ((GeneralReference.capacitaryPotential hn p hp (D k)
          ⟨z, hzD k⟩ + δ : ℝ) : EReal) :=
      hsqueeze.2 δ hδ
    filter_upwards [happrox] with k hk
    have hrealBound : V.toReal ≤ GeneralReference.capacitaryPotential hn p hp (D k)
        ⟨z, hzD k⟩ + δ := by
      apply EReal.coe_le_coe_iff.mp
      rw [hVreal]
      exact hk
    have hrCap : r ≤ GeneralReference.capacitaryPotential hn p hp (D k)
        ⟨z, hzD k⟩ := by
      dsimp [δ] at hrealBound
      linarith
    exact lt_of_lt_of_le hxr (EReal.coe_le_coe_iff.mpr hrCap)
  · intro y hVy
    filter_upwards [] with k
    exact (hsqueeze.1 k).trans_lt hVy

end PParabolic.Internal.TierD.WholeSpaceCompactBalayageTendsto

end
