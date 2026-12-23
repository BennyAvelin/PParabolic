/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness

/-!
Defines the complementary pieces and their finite unions for the Wiener argument.
Whole-space balayage at a fixed initial time is defined by a supremum over centered balls.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter
open scoped BigOperators

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The complementary piece in (5.1), at the positive paper index. -/
def finiteComplementPiece (Θ : Set (Space n × ℝ)) (R : ℝ) (j : {j : ℕ // 0 < j}) :
    Set (Space n × ℝ) :=
  Θᶜ ∩ pastStrip n R (intrinsicTime j.val)

/-- The finite union in (5.2), with both endpoints included. -/
def finiteComplementTail (Θ : Set (Space n × ℝ)) (R : ℝ) (N m : ℕ) :
    Set (Space n × ℝ) :=
  ⋃ j : {j : ℕ // 0 < j ∧ N ≤ j ∧ j ≤ m}, finiteComplementPiece Θ R ⟨j.val, j.property.1⟩

/-- The whole-space balayage after the fixed initial time, by the supremum along centered
ball references containing the obstacle and evaluation point. -/
def wholeSpaceBalayage (p : Exponent) (A : StructureOperator n) (b : ℝ)
    (ψ : Space n × ℝ → ℝ) (hnonneg : ∀ z, 0 ≤ ψ z) (hbounded : BddAbove (range ψ))
    (hcompact : HasCompactSupport ψ) (_hpast : tsupport ψ ⊆ {z | b < z.2})
    (z : {z : Space n × ℝ // b < z.2}) : EReal :=
  ⨆ R : {R : {R : ℝ // 0 < R} //
      tsupport ψ ⊆ continuation (ReferenceDomain.ofBall R.val R.property) b ∧
        z.val ∈ continuation (ReferenceDomain.ofBall R.val R.property) b},
    balayage p A (ReferenceDomain.ofBall R.val.val R.val.property) b
      ⟨ψ, hnonneg, hbounded, hcompact, R.property.1⟩ ⟨z.val, R.property.2⟩

/-- The compact-obstacle instance of whole-space exhaustion. -/
def wholeSpaceCompactBalayage (p : Exponent) (A : StructureOperator n) (b : ℝ)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2})
    (a : ℝ) (ha : 0 < a) (z : {z : Space n × ℝ // b < z.2}) : EReal :=
  let ψ := K.indicator (fun _ => a)
  have hsupport : tsupport ψ ⊆ K :=
    closure_minimal Set.support_indicator_subset hK.isClosed
  wholeSpaceBalayage p A b ψ
    (fun z => Set.indicator_nonneg (fun _ _ => ha.le) z)
    ⟨a, by rintro _ ⟨z, rfl⟩; exact Set.indicator_le_self' (fun _ _ => ha.le) z⟩
    (hK.of_isClosed_subset isClosed_closure hsupport) (hsupport.trans hKb) z

/-- The compact mass in the degenerate whole-space convention is the eventual
mass in centered ball references with the same initial time and obstacle. -/
def IsWholeSpaceCompactCapacity (p : Exponent) (A : StructureOperator n)
    (b : ℝ) (K : Set (Space n × ℝ)) (a m : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop,
    ∃ d : CapacityDatum n, d.domain.carrier = euclideanBall R ∧ d.bottom = b ∧
      d.compactSet = K ∧ d.height = a ∧ IsRealCapacity p A d m

/-- The maximum of the old and added obstacles on their common reference. -/
def maxReferenceObstacle {D : ReferenceDomain n} {b : ℝ} (ψ φ : ObstacleDatum D b) :
    ObstacleDatum D b := by
  let f := fun z => max (ψ.function z) (φ.function z)
  have hs : tsupport f ⊆ tsupport ψ.function ∪ tsupport φ.function := by
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro z hz
    by_contra hn
    have hψ : ψ.function z = 0 := Function.notMem_support.mp
      (fun h => hn (Or.inl (subset_closure h)))
    have hφ : φ.function z = 0 := Function.notMem_support.mp
      (fun h => hn (Or.inr (subset_closure h)))
    exact hz (by simp [f, hψ, hφ])
  exact ⟨f, fun z => le_max_of_le_left (ψ.nonneg z),
    by
      obtain ⟨a, ha⟩ := ψ.bounded
      obtain ⟨c, hc⟩ := φ.bounded
      exact ⟨max a c, by rintro _ ⟨z, rfl⟩; exact max_le_max (ha ⟨z,rfl⟩) (hc ⟨z,rfl⟩)⟩,
    ((ψ.compactSupport).union (φ.compactSupport)).of_isClosed_subset isClosed_closure hs,
    hs.trans (union_subset ψ.support_subset φ.support_subset)⟩

/-- The actual centered ball reference used in whole-space exhaustion. -/
def exhaustionCylinder (n : ℕ) (R b T : ℝ) (hR : 0 < R) (hbt : b < T) :
    ReferenceCylinder n :=
  ⟨ReferenceDomain.ofBall R hR, b, T, hbt⟩

end PParabolic.Coefficient.Internal
