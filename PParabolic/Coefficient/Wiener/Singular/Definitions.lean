/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public import PParabolic.Capacity.Infrastructure.Necessity.SequenceRegularization
public import PParabolic.Perron.Coefficient.Vocabulary

/-!
Defines the slice excess, the excess level and comparison slab for the singular iteration,
and the regularized tail. Also defines the finite obstacle, past domain and window,
and tail supremum used in the necessity argument.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The excess of a spatial section above level `c`. -/
def sliceExcess (D : Set (Space n)) (u : Space n → ℝ) (c : ℝ) : ℝ :=
  ∫ x in D, max (u x - c) 0

/-- The level used in the one-step estimate (`s:level-increment`). -/
def excessLevel (n : ℕ) (p : Exponent) (C R T E c : ℝ) : ℝ :=
  let lambda := (n : ℝ) * (p.val - 2) + p.val
  c + C * (T ^ (-(n : ℝ) / lambda) * E ^ (p.val / lambda) +
    (T / R ^ p.val) ^ (1 / (2 - p.val)))

/-- The comparison cylinder at the integer clock index (`s:iteration-scales`). -/
def iterationSlab (p : Exponent) (b : ℤ → ℝ) (j : ℤ) : Set (Space n × ℝ) :=
  euclideanBall (Capacity.Necessity.intrinsicRadius p.val (b j) j) ×ˢ
    Boundary.Internal.Necessity.iterationInterval j

/-- The regularized sequence in paper indices, with `d k` the input at `N+k` (`s:regularized-b`). -/
def regularizedTail (p : Exponent) (N : ℕ) (K : ℝ) (d : ℕ → ℝ) (j : ℤ) : ℝ :=
  Capacity.Necessity.regularizedSequence (Capacity.Necessity.regularizationAlpha p.val)
    K d (j - ((N : ℤ) - 1))

/-- The finite maximum with zero included, used for nonnegative obstacles. -/
def finiteObstacle (I : Finset ℕ) (ψ : ℕ → Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  sSup ({h : ℝ | ∃ i ∈ I, h = ψ i z} ∪ {0})

/-- The open past portion of the Perron domain. -/
def pastPart (Θ : PerronDomain n) : Set (Space n × ℝ) :=
  Θ.carrier ∩ {z | z.2 < 0}

/-- The strictly past window on which complementary points are covered. -/
def pastWindow (R : ℝ) (N : ℕ) : Set (Space n × ℝ) :=
  euclideanBall (R / 2) ×ˢ Ioo (-2 * intrinsicTime N) 0

/-- The pointwise supremum of the indexed potential family. -/
def tailSup (N : ℕ) (V : ℕ → Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  ⨆ k : ℕ, V (N+k) z

end PParabolic.Coefficient.Internal
