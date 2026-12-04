/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.EReal.Basic
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Capacity.Compact.ReferenceMonotonicity
import PParabolic.Capacity.WholeSpace.Balayage.CapacitaryPotentialLeWholeSpaceCompactBalayage
import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageLeBallAdd
import PParabolic.GeneralReference.Geometry.LargeBallReference

/-! Squeezing capacitary potentials along cofinal compact reference data. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open PParabolic.GeneralReference
open scoped Topology

namespace PParabolic.GeneralReference

/-- Finite values lie below the whole-space balayage, and every positive upper
error holds eventually along any matching nested family cofinal above the
fixed bottom. -/
theorem cofinal_capacitaryPotential_squeeze {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (hbz : b₀ < z.2)
    (D : ℕ → PParabolic.GeneralReference.CapacityDatum n)
    (hKD : ∀ k, (D k).compactSet = K) (haD : ∀ k, (D k).height = a)
    (hzD : ∀ k, z ∈ PParabolic.GeneralReference.cylinder (D k).toReferenceCylinder)
    (hnested : ∀ i j : ℕ, i ≤ j →
      PParabolic.GeneralReference.continuation (D i).domain (D i).bottom ⊆
        PParabolic.GeneralReference.continuation (D j).domain (D j).bottom)
    (hcofinal : ∀ R : ℝ, 0 < R → ∃ k,
      (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆
        PParabolic.GeneralReference.continuation (D k).domain (D k).bottom) :
    (∀ k, (PParabolic.GeneralReference.capacitaryPotential hn p hp (D k)
        ⟨z, hzD k⟩ : EReal) ≤
      PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ k in Filter.atTop,
      PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ≤
        ((PParabolic.GeneralReference.capacitaryPotential hn p hp (D k)
          ⟨z, hzD k⟩ + δ : ℝ) : EReal)) := by
  constructor
  · intro k
    simpa only [hKD k, haD k] using
      PParabolic.GeneralReference.capacitaryPotential_le_wholeSpaceCompactBalayage
        hn p hp hp₂ (D k) ⟨z, hzD k⟩
  · intro δ hδ
    obtain ⟨Rδ, hRδ, hballAdd⟩ :=
      PParabolic.GeneralReference.wholeSpaceCompactBalayage_le_ball_add
        hn p hp hp₂ K hK a ha b₀ hb₀ δ hδ
    obtain ⟨r₀, tStar, hr₀, hbStar, hcomparison⟩ :=
      PParabolic.GeneralReference.exists_capacityDatum_ball_of_large_radius
        K hK a ha z b₀ hb₀ hbz
    let R : ℝ := max r₀ Rδ + 1
    have hr₀R : r₀ < R := by
      dsimp [R]
      exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hRδR : Rδ ≤ R := by
      dsimp [R]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (le_of_lt zero_lt_one))
    have hRpos : 0 < R := lt_trans hr₀ hr₀R
    obtain ⟨k₀, hcover⟩ := hcofinal R hRpos
    obtain ⟨d, hradius, hbottom, htop, hheight, hcompact, hzBall, hcontinuation⟩ :=
      hcomparison R hr₀R
    have hcontinuation' :
        PParabolic.GeneralReference.continuation (ofBall d).domain (ofBall d).bottom =
          euclideanBall R ×ˢ Ioi b₀ := by
      change PParabolic.GeneralReference.continuation
        (ofBall d).domain d.bottom = euclideanBall R ×ˢ Ioi b₀
      exact hcontinuation
    have hU (k : ℕ) (hk : k₀ ≤ k) :
        PParabolic.GeneralReference.continuation (ofBall d).domain (ofBall d).bottom ⊆
          PParabolic.GeneralReference.continuation (D k).domain (D k).bottom := by
      rw [hcontinuation']
      intro y hy
      exact hnested k₀ k hk (hcover hy)
    have hRle : Rδ ≤ d.radius := by
      rw [hradius]
      exact hRδR
    have hbottomle : d.bottom ≤ b₀ := le_of_eq hbottom
    have hupper :
        PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ≤
          ((PParabolic.GeneralReference.capacitaryPotential hn p hp (ofBall d)
            ⟨z, hzBall⟩ + δ : ℝ) : EReal) :=
      hballAdd d hRle hbottomle hcompact hheight ⟨z, hzBall⟩
    have hmono (k : ℕ) (hk : k₀ ≤ k) :
        (PParabolic.GeneralReference.capacitaryPotential hn p hp (ofBall d)
          ⟨z, hzBall⟩ : EReal) ≤
          (PParabolic.GeneralReference.capacitaryPotential hn p hp (D k)
            ⟨z, hzD k⟩ : EReal) := by
      apply PParabolic.GeneralReference.capacitaryPotential_mono_reference
        hn p hp (ofBall d) (D k)
      · change d.compactSet = (D k).compactSet
        exact hcompact.trans (hKD k).symm
      · change d.height = (D k).height
        exact hheight.trans (haD k).symm
      · exact hU k hk
    have hmonoAdd (k : ℕ) (hk : k₀ ≤ k) :
        ((PParabolic.GeneralReference.capacitaryPotential hn p hp (ofBall d)
          ⟨z, hzBall⟩ + δ : ℝ) : EReal) ≤
          ((PParabolic.GeneralReference.capacitaryPotential hn p hp (D k)
            ⟨z, hzD k⟩ + δ : ℝ) : EReal) := by
      apply EReal.coe_le_coe_iff.mpr
      calc
        _ = δ + PParabolic.GeneralReference.capacitaryPotential hn p hp (ofBall d)
            ⟨z, hzBall⟩ := add_comm _ _
        _ ≤ δ + PParabolic.GeneralReference.capacitaryPotential hn p hp (D k)
            ⟨z, hzD k⟩ := add_le_add_right (EReal.coe_le_coe_iff.mp (hmono k hk)) δ
        _ = _ := add_comm _ _
    refine Filter.eventually_atTop.2 ⟨k₀, ?_⟩
    intro k hk
    exact hupper.trans (hmonoAdd k hk)

end PParabolic.GeneralReference

end
