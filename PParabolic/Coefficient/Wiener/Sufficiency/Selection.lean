/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness

/-!
Defines the advance spacing and removal rule for greedy selection. The predicate
`IsGreedyTrialRun` records successive choices and remainders.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators

namespace PParabolic.Coefficient.Internal

/-- The two requirements on the advance spacing in the proof of Lemma 4.8. -/
def SelectionSpacing (p Λ : ℝ) (m : ℕ) : Prop :=
  Λ ^ p ≤ (2 : ℝ) ^ (m : ℝ) ∧
    Λ ^ (p / |p - 2|) * (∑' ℓ : ℕ, (2 : ℝ) ^ (-((ℓ + m : ℕ) : ℝ) / |p - 2|)) ≤ 1

/-- Indices removed when the largest remaining increment occurs at `j`. -/
def RemovesTrial (p Λ : ℝ) (m : ℕ) (r : ℕ → ℝ) (j i : ℕ) : Prop :=
  (i < j + m ∧ j < i + m) ∨
    (2 < p ∧ i < j ∧ r i < Λ * r j) ∨
    (p < 2 ∧ j < i ∧ r j / Λ < r i)

/-- The remainders and choices in the greedy procedure, in order of removal. -/
def IsGreedyTrialRun (p Λ : ℝ) (m : ℕ) (I : Finset ℕ) (q r : ℕ → ℝ) (N : ℕ)
    (pick : Fin N → ℕ) (R : ℕ → Finset ℕ) : Prop :=
  R 0 = I ∧ R N = ∅ ∧ ∀ k : Fin N,
    pick k ∈ R k.val ∧ (∀ i ∈ R k.val, q i ≤ q (pick k)) ∧
      ∀ i, i ∈ R (k.val + 1) ↔ i ∈ R k.val ∧ ¬ RemovesTrial p Λ m r (pick k) i

end PParabolic.Coefficient.Internal
