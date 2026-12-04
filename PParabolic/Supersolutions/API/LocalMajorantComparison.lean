/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Sufficiency.LocalMajorantBoundaryComplete

/-! Comparison of a compact capacitary potential with nonnegative superparabolic majorants.

The reference domain is a centered spatial ball times a finite open time interval.
-/

@[expose] public section

open Set
noncomputable section

/-- The compact potential lies below any nonnegative superparabolic function majorizing its obstacle. -/
theorem _root_.PParabolic.capacitaryPotential_le_of_isSuperparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.euclideanBall R ×ˢ Ioo b c) w)
    (hw0 : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioo b c, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ K, (a : EReal) ≤ w z) :
    let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    ∀ z : PParabolic.Capacity.cylinder d, PParabolic.capacitaryPotential p d z ≤ w z.val := by
  have h := PParabolic.Boundary.Internal.Sufficiency.local_majorant_boundary_complete_source hn p hp R b c a hR hbc ha K hK hKQ w hw hw0 hwa
  dsimp only
  intro z
  exact h.2.2.2.2 z.val z.property
