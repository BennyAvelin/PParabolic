/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Condensers.IntrinsicCapacityData

/-! The positive-index partial sums and intrinsic condenser in `def:wiener`. -/

public section

open Filter Set
open scoped BigOperators

namespace PParabolic.Coefficient

/-- The Wiener series diverges when its partial sums starting at index one tend to infinity. -/
theorem divergesWienerSeriesFormula (f : {j : ℕ // 0 < j} → ℝ) :
    DivergesWienerSeries f ↔
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f ⟨k + 1, Nat.succ_pos k⟩) atTop atTop :=
  Iff.rfl

variable {n : ℕ}

/-- The compact intrinsic trial and its reference cylinder in `def:wiener`. -/
theorem intrinsicCondenserFormula (p : Exponent) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j})
    (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
    let s := intrinsicTime j.val
    let r := intrinsicRadius p j.val q hq
    let d := Internal.intrinsicCapacityData p Θ hΘ L hL a ha j q hq hqa
    r = (q ^ (p.val - 2) * s) ^ (1 / p.val) ∧
      d.radius = 8 * L * r ∧ d.bottom = -5 * s ∧ d.top = s ∧ d.height = a ∧
      d.compactSet = Θᶜ ∩ (closure (euclideanBall r) ×ˢ Icc (-4 * s) (-2 * s)) ∧
      IsCompact d.compactSet ∧ d.compactSet ⊆ euclideanBall d.radius ×ˢ Ioo d.bottom d.top := by
  intro s r d
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, d.isCompact, d.subset⟩

end PParabolic.Coefficient
