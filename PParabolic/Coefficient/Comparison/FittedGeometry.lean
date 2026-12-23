/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Perron.Coefficient.Vocabulary

/-!
Defines `FittedBoxes`, `HasExteriorDensity`, and `HasExteriorConeAt` for the
boundary estimates on fitted domains. The definitions `comparisonBadSet` and
`parabolicModification` describe the comparison superlevel set and cylinder replacement.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (spatialBox)

variable {n : ℕ}

/-- The finite coordinate boxes of A.2, with distinct faces in each coordinate. -/
structure FittedBoxes (n : ℕ) where
  count : ℕ
  lo : Fin count → Space n
  hi : Fin count → Space n
  strict : ∀ j i, lo j i < hi j i
  distinct : ∀ i, Function.Injective fun j : Fin count × Bool =>
    if j.2 then hi j.1 i else lo j.1 i

def FittedBoxes.base (F : FittedBoxes n) : Set (Space n) :=
  ⋃ i, spatialBox (F.lo i) (F.hi i)

/-- The positive exterior density used for the lateral estimates in A.2. -/
def HasExteriorDensity (D : Set (Space n)) : Prop :=
  ∃ α r₀ : ℝ, 0 < α ∧ 0 < r₀ ∧ ∀ x ∈ frontier D, ∀ r ∈ Ioo (0 : ℝ) r₀,
    ENNReal.ofReal α * volume {y | spatialLength (y - x) < r} ≤
      volume ({y | spatialLength (y - x) < r} \ D)

/-- A solid cone with vertex x, expressed as the union of balls along its axis. -/
def HasExteriorConeAt (D : Set (Space n)) (x : Space n) : Prop :=
  ∃ (e : Space n) (α r₀ : ℝ), spatialLength e = 1 ∧ 0 < α ∧ 0 < r₀ ∧
    ∀ r ∈ Ioo (0 : ℝ) r₀, {y | spatialLength (y - (x + r • e)) < α * r} ⊆ Dᶜ

/-- The full space-time superlevel set in the first-bad-time argument. -/
def comparisonBadSet (Θ : PerronDomain n) (u v : Space n × ℝ → EReal) (ε : ℝ) :
    Set (Space n × ℝ) :=
  {z ∈ Θ.carrier | u z + (ε : EReal) ≤ v z}

/-- Real bounds for a finite superparabolic or subparabolic competitor. -/
def BoundedCompetitor (U : Set (Space n × ℝ)) (u : Space n × ℝ → EReal) : Prop :=
  ∃ M : ℝ, ∀ z ∈ U, (-M : EReal) ≤ u z ∧ u z ≤ (M : EReal)

/-- Uniform error on a set, used for both boundary data and continuous solutions. -/
noncomputable def uniformError (U : Set (Space n × ℝ)) (u v : Space n × ℝ → ℝ) : ℝ :=
  ⨆ z : U, |u z - v z|

/-- Replace a function on one open constituent cylinder, retaining the old values elsewhere. -/
noncomputable def parabolicModification (C : Set (Space n × ℝ))
    (u h : Space n × ℝ → ℝ) : Space n × ℝ → ℝ := by
  classical
  exact C.piecewise h u

/-- The active boxes of the common-top obstacle iteration. -/
structure CommonTopBox (D : Set (Space n)) (b c : ℝ) where
  lo : Space n
  hi : Space n
  bottom : ℝ
  spatialStrict : ∀ i, lo i < hi i
  bottom_mem : bottom ∈ Ioo b c
  compactInside : closure (spatialBox lo hi) ⊆ D

/-- Each neighborhood of each admissible box is visited arbitrarily late. -/
def RecurrentBoxSchedule {D : Set (Space n)} {b c : ℝ}
    (B : ℕ → CommonTopBox D b c) : Prop :=
  ∀ (Q : CommonTopBox D b c) (δ : ℝ), 0 < δ → ∀ N : ℕ,
    ∃ j ≥ N, dist (B j).lo Q.lo < δ ∧ dist (B j).hi Q.hi < δ ∧
      dist (B j).bottom Q.bottom < δ

end PParabolic.Coefficient.Internal
