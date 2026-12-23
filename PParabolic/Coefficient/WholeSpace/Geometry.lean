/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Condensers.IntrinsicCapacityData
public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.Foundations.Obstacle

/-!
Defines `waitingStrip`, `enlargedBand`, and the spatial pieces `innerPiece` and `outerPiece`.
The predicates `IsObstacleCutoff` and `IsWholeSpaceObstaclePotential` specify the obstacle data
used in waiting and restoration.
-/

@[expose] public section
noncomputable section

open Set
open PParabolic.Capacity.Necessity (dyadicTime)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The closed source strip at an integer dyadic time. -/
def waitingStrip (j : ℤ) : Set ℝ :=
  Icc (-4 * dyadicTime j) (-2 * dyadicTime j)

/-- The enlarged band for the fixed obstacle at index j. -/
def enlargedBand (j : ℤ) : Set ℝ :=
  Icc (-9 * dyadicTime j / 2) (-3 * dyadicTime j / 2)

/-- A closed spatial aperture on space-time. -/
def closedAperture (R : ℝ) : Set (Space n × ℝ) :=
  closure (euclideanBall R) ×ˢ univ

/-- The inner compact piece at the dividing radius. -/
def innerPiece (E : Set (Space n × ℝ)) (r : ℝ) : Set (Space n × ℝ) :=
  E ∩ {z | spatialLength z.1 ≤ r}

/-- The outer compact piece at the dividing radius. -/
def outerPiece (E : Set (Space n × ℝ)) (r : ℝ) : Set (Space n × ℝ) :=
  E ∩ {z | r ≤ spatialLength z.1}

/-- Finite pointwise maximum of nonnegative obstacles, with zero for the empty selection. -/
def obstacleMaximum {ι : Type*} (J : Finset ι) (ψ : ι → Space n × ℝ → ℝ)
    (z : Space n × ℝ) : ℝ :=
  J.fold max 0 (fun j => ψ j z)

/-- The fixed cutoff height near the piece and its support in the prescribed enlargement. -/
def IsObstacleCutoff (h : ℝ) (K Kplus : Set (Space n × ℝ)) (ψ : Space n × ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ z, ψ z ∈ Icc 0 h) ∧ tsupport ψ ⊆ Kplus ∧
    ∃ U : Set (Space n × ℝ), IsOpen U ∧ K ⊆ U ∧ ∀ z ∈ U, ψ z = h

/-- The nonnegative finite maximum on a paper index interval, including both endpoints. -/
def positiveInterval (N : {j : ℕ // 0 < j}) (m : ℕ) : Finset {j : ℕ // 0 < j} :=
  (Finset.Icc N.val m).attach.image fun j =>
    ⟨j.val, N.property.trans_le (Finset.mem_Icc.mp j.property).1⟩

/-- The closed Euclidean distance neighborhood in space-time. -/
def obstacleNeighborhood (ε : ℝ) (K : Set (Space n × ℝ)) : Set (Space n × ℝ) :=
  let chart : Space n × ℝ → WithLp 2 (HilbertVec n × ℝ) :=
    fun z => WithLp.toLp 2 (HilbertVec.ofVec z.1, z.2)
  chart ⁻¹' Metric.cthickening ε (chart '' K)

/-- The real representative of the exhausted continuous-obstacle balayage, extended
by the prescribed zero prehistory. -/
def IsWholeSpaceObstaclePotential (p : Exponent) (A : StructureOperator n)
    (b : ℝ) (ψ V : Space n × ℝ → ℝ) : Prop :=
  (∀ z, z.2 ≤ b → V z = 0) ∧
  ∃ (hnonneg : ∀ z, 0 ≤ ψ z) (hbounded : BddAbove (range ψ))
    (hcompact : HasCompactSupport ψ) (hpast : tsupport ψ ⊆ {z | b < z.2}),
    ∀ z : {z : Space n × ℝ // b < z.2},
      (V z.val : EReal) = wholeSpaceBalayage p A b ψ hnonneg hbounded hcompact hpast z

end PParabolic.Coefficient.Internal
