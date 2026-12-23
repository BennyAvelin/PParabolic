/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions

/-! Literal penalty data, reference geometry, and testing vocabulary for §4. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces
open FunctionSpaces.Evolution

variable {n : ℕ}

abbrev PositiveIndex := {k : ℕ // 0 < k}

/-- The right-hand side evaluated at the designated penalty value (`eq:penalty`). -/
def penaltySource (k : PositiveIndex) (ψ u : Space n × ℝ → ℝ) :
    Space n × ℝ → ℝ :=
  fun z => (k.val : ℝ) * max (ψ z - u z) 0

/-- The clipped scalar law used for solving the finite Dirichlet problem. -/
def clippedSource (k : PositiveIndex) (ψ : Space n × ℝ → ℝ)
    (u : Space n × ℝ → ℝ) : Space n × ℝ → ℝ :=
  fun z => (k.val : ℝ) * max (ψ z - max (u z) 0) 0

/-- The finite energy realization of a prescribed source, with zero parabolic data. -/
def HasZeroSlabSolution (p : Exponent) (A : StructureOperator n)
    (D : ReferenceDomain n) {b T : ℝ} (hbT : b < T)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) : Prop :=
  _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f ∧
  HasZeroLateralProfile p D (Ioo b T) u G ∧
  ∃ P : HPath D.carrier b T,
    HasInitialTrace P hbT.le 0 ∧
    ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t)

/-- The ray formulation uses the same solution and gradient on every horizon. -/
def HasPenaltyRay (p : Exponent) (A : StructureOperator n) (Q : ReferenceCylinder n)
    (ψ : ObstacleDatum Q.domain Q.bottom) (k : PositiveIndex)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∀ T (hT : Q.bottom < T),
    HasZeroSlabSolution p A Q.domain hT u G (penaltySource k ψ.function u)

/-- The continuous zero-data representative on a closed finite horizon. -/
def HasClosedZeroValues (D : ReferenceDomain n) (b T : ℝ)
    (u : Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure D.carrier ×ˢ Icc b T) ∧
  (∀ x ∈ closure D.carrier, u (x, b) = 0) ∧
  ∀ x ∈ frontier D.carrier, ∀ t ∈ Icc b T, u (x, t) = 0

/-- Locally weak convergence of Radon measures on the same carrier. -/
def ConvergesOnCompactTests {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (l : Filter ι) (μ : ι → Measure X) (m : Measure X) : Prop :=
  ∀ φ : X → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun i => ∫ x, φ x ∂μ i) l (𝓝 (∫ x, φ x ∂m))

/-- The density of the actual reaction on the reference ray. -/
def penaltyMeasure (Q : ReferenceCylinder n) (f : Space n × ℝ → ℝ) :
    Measure (continuation Q.domain Q.bottom) :=
  (volume.comap Subtype.val).withDensity (fun z => ENNReal.ofReal (f z.val))

/-- Identification of a continuous-obstacle value with the literal lsc regularization. -/
def IsObstaclePotential (p : Exponent) (A : StructureOperator n)
    (Q : ReferenceCylinder n) (ψ : ObstacleDatum Q.domain Q.bottom)
    (u : Space n × ℝ → ℝ) : Prop :=
  ∀ z : continuation Q.domain Q.bottom, (u z.val : EReal) =
    balayage p A Q.domain Q.bottom ψ z

/-- The space and time scale in Lemma 4.7. -/
def receptionTime (p : Exponent) (r q : ℝ) : ℝ := q ^ (2 - p.val) * r ^ p.val

/-- The compact source aperture and the open finite reference in Lemma 4.7. -/
def IsReceptionDatum (p : Exponent) (L r q : ℝ) (d : CapacityDatum n) : Prop :=
  let s := receptionTime p r q
  d.domain.carrier = euclideanBall (8 * L * r) ∧ d.bottom = -5 * s ∧ d.top = s ∧
    d.compactSet ⊆ closure (euclideanBall r) ×ˢ Icc (-4 * s) (-2 * s)

/-- The closed time interval used in the receiver's large slice test. -/
def donorTimes (s ε : ℝ) : Set ℝ := Icc ((-4 - 2 * ε) * s) ((-2 + 2 * ε) * s)

/-- The common compact support enclosure of the outer obstacles. -/
def outerSourceBox (r s ε : ℝ) : Set (Space n × ℝ) :=
  closure (euclideanBall ((1 + ε) * r)) ×ˢ Icc ((-4 - ε) * s) ((-2 + ε) * s)

/-- Step 1 uses smooth ordered outer obstacles on the original condenser. -/
def IsOuterObstacleFamily (d : CapacityDatum n) (ψ : ℕ → ObstacleDatum d.domain d.bottom)
    (N : ℕ → Set (Space n × ℝ)) : Prop :=
  Antitone N ∧ (⋂ l, N l) = d.compactSet ∧
  (∀ l, IsCompact (N l) ∧ d.compactSet ⊆ interior (N l) ∧
    N l ⊆ cylinder d.toReferenceCylinder ∧ tsupport (ψ l).function ⊆ N l ∧
    ∀ z, (ψ l).function z ≤ d.height ∧ (z ∈ d.compactSet → (ψ l).function z = d.height)) ∧
  ∀ z, Antitone (fun l => (ψ l).function z)

/-- The normalized spatial slice integral used in the degenerate inputs. -/
def sliceAverage (D : Set (Space n)) (u : Space n × ℝ → ℝ) (t : ℝ) : ℝ :=
  (volume D).toReal⁻¹ * ∫ x in D, u (x, t)

/-- The physical spatial-gradient budget on the space-time set. -/
def gradientEnergy (p : Exponent) (U : Set (Space n × ℝ))
    (G : Space n × ℝ → HilbertVec n) : ℝ :=
  ∫ z in U, ‖G z‖ ^ p.val

/-- The time derivative of an L² pivot path tested against its energy space. -/
def HasPivotDerivative {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b T : ℝ}
    (j : V →L[ℝ] H) (P : C(ClosedTime b T, H))
    (d : Time b T → StrongDual ℝ V) : Prop :=
  ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo b T →
    (∫ τ, inner ℝ (P (Time.toClosed τ)) (j v) * deriv φ τ.val ∂timeMeasure b T) =
      -(∫ τ, d τ v * φ τ.val ∂timeMeasure b T)

/-- Distributional Bochner time derivative on a finite interval. -/
def HasBochnerDerivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (z d : ℝ → X) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
    (∫ t in Ioo b T, deriv φ t • z t) = -(∫ t in Ioo b T, φ t • d t)

end PParabolic.Coefficient.Internal
