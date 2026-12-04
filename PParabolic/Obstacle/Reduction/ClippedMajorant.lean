/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.Properties
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Clipping and shifting majorants for compact height obstacles. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped Topology

namespace PParabolic.Supersolutions.Comparison

/-- clipping a raw majorant of the compact height obstacle at `a` gives one fixed bounded majorant;
its real representative and its `δ`-shift are comparison-superparabolic on the same open domain. -/
theorem clipped_shifted_majorant {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U)
    (a : ℝ) (ha : 0 < a)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
      (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z))
    (δ : ℝ) (_hδ : 0 < δ) :
    let m : PParabolic.Space n × ℝ → EReal := fun z => min (v z) (a : EReal)
    m ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
        (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) ∧
      (∀ z ∈ U, (0 : EReal) ≤ m z ∧ m z ≤ (a : EReal) ∧
        ((m z).toReal : EReal) = m z ∧ δ ≤ (m z).toReal + δ) ∧
      PParabolic.IsSuperparabolic p U
        (fun z => (((m z).toReal + δ : ℝ) : EReal)) := by
  dsimp only
  let m : PParabolic.Space n × ℝ → EReal := fun z => min (v z) (a : EReal)
  let mReal : PParabolic.Space n × ℝ → ℝ := fun z => (m z).toReal
  have hmSuper : PParabolic.IsSuperparabolic p U m :=
    hv.1.min (PParabolic.IsSuperparabolic.const p U hU a)
  have hmBounds (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (0 : EReal) ≤ m z ∧ m z ≤ (a : EReal) := by
    have hvz := hv.2 z hz
    dsimp [m]
    exact ⟨le_min hvz.1 (EReal.coe_le_coe_iff.mpr ha.le), min_le_right _ _⟩
  have hmCoe (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (mReal z : EReal) = m z := by
    dsimp [mReal]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) (hmBounds z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hmBounds z hz).1))
  have hmMajorant : m ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
      (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) := by
    refine ⟨hmSuper, ?_⟩
    intro z hz
    refine ⟨(hmBounds z hz).1, ?_⟩
    apply le_min
    · exact hv.2 z hz |>.2
    · apply EReal.coe_le_coe_iff.mpr
      by_cases hzK : z ∈ K
      · simp only [Set.indicator_of_mem hzK, mul_one]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hzK, mul_zero]
        exact ha.le
  have hmRealSuper : PParabolic.IsSuperparabolic p U
      (fun z => (mReal z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hmSuper
      (fun z hz => (hmCoe z hz).symm)
  have hmShiftSuper :=
    PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
      p U mReal hmRealSuper δ
  have hrealNonneg (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      0 ≤ mReal z := by
    apply EReal.coe_le_coe_iff.mp
    rw [hmCoe z hz]
    exact (hmBounds z hz).1
  refine ⟨hmMajorant, ?_, hmShiftSuper⟩
  intro z hz
  have hmz := hmBounds z hz
  refine ⟨hmz.1, hmz.2, hmCoe z hz, ?_⟩
  linarith [hrealNonneg z hz]

end PParabolic.Supersolutions.Comparison
