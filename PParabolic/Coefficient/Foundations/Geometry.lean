/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Coefficient.Vocabulary

/-!
Defines `locallyBoundedValues` for two-sided local bounds on a function's designated values.
The set `stoppedBadSet` combines a time cutoff with an extended-real inequality
of the form `v z + ε ≤ w z`.
-/

public section

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}


/-- Local two-sided bounds on the designated values in an open carrier. -/
@[expose] def locallyBoundedValues (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : Prop :=
  ∀ z ∈ U, ∃ M : ℝ, ∀ᶠ y in 𝓝[U] z, |u y| ≤ M

/-- The time-cut bad set in the proof of stopped comparison.
Use order and addition so the expression also applies at infinite values. -/
@[expose] def stoppedBadSet (U : Set (Space n × ℝ)) (T ε : ℝ)
    (v w : Space n × ℝ → EReal) : Set (Space n × ℝ) :=
  {z ∈ U | z.2 ≤ T - ε ∧ v z + (ε : EReal) ≤ w z}

end PParabolic.Coefficient.Internal
