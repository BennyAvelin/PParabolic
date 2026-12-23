/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Definitions

/-!
Defines the value-only Bochner profile `slabSobolev` on a finite slab.
The penalty reaction `obstacleReaction` scales the positive part of the obstacle deficit.
The set `noncontact` records where the solution lies strictly above the obstacle.
-/

@[expose] public section

open Set MeasureTheory

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- On a slab with open spatial base, the value is almost everywhere strongly measurable and agrees
almost everywhere in space, for almost every time, with the value component of a Bochner L^p
Sobolev profile. -/
def slabSobolev (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ)
    (u : Space n × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D b c)) ∧
  ∃ w : ℝ → Sobolev p hD,
    MemLp w p.q (volume.restrict (Ioo b c)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo b c),
      ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)

/-- The nonnegative reaction `N * (ψ - u)₊` in the obstacle penalization (forthcoming revision of arXiv:2610.26466,
`eq:penalty`). It is bounded by `N * a` when `a ≥ 0`, `u ≥ 0` and `ψ ≤ a`. -/
def obstacleReaction (N : ℕ) (ψ u : Space n × ℝ → ℝ) : Space n × ℝ → ℝ :=
  fun z => (N : ℝ) * max (ψ z - u z) 0

/-- The open strict-noncontact region of a continuous obstacle problem. -/
def noncontact (Q : Set (Space n × ℝ)) (ψ u : Space n × ℝ → ℝ) :
    Set (Space n × ℝ) :=
  Q ∩ {z | ψ z < u z}

end PParabolic.Coefficient.Internal
