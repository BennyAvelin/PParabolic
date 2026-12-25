/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Wiener criteria for parabolic equations with measurable coefficients

Theorem 1.3 of Avelin and Parviainen,
*Wiener's criterion and resolutivity for the p-parabolic equation*.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff BigOperators

namespace PParabolicPalomar.Wiener
variable {n : ℕ}

/-- Spatial coordinates, with their usual finite product topology. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- The spatial gradient and flux use the Euclidean norm and inner product. -/
abbrev HilbertVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A finite real exponent strictly greater than one. -/
structure Exponent where
  val : ℝ
  one_lt : 1 < val

/-- The exponent in Mathlib's Lp indexing convention. -/
def Exponent.q (p : Exponent) : ℝ≥0∞ := ENNReal.ofReal p.val

/-- The Lp index is at least one, as required for the Lp norms. -/
instance Exponent.oneLe_q (p : Exponent) : Fact (1 ≤ p.q) :=
  ⟨ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal p.one_lt.le)⟩

/-- A flux depending on the space-time point and the gradient. -/
abbrev StructureOperator (n : ℕ) := Space n × ℝ → HilbertVec n → HilbertVec n

/-- Global Carathéodory field with coercivity, growth, strict monotonicity and oddness. -/
class IsPStructure (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) : Prop where
  ν_pos : 0 < ν
  Λ_pos : 0 < Λ
  measurable : ∀ ξ, Measurable fun z => A z ξ
  continuous : ∀ᵐ z, Continuous (A z)
  coercive : ∀ᵐ z, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ
  growth : ∀ᵐ z, ∀ ξ, ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)
  strictMono : ∀ᵐ z, ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η)
  odd : ∀ᵐ z, ∀ ξ, A z (-ξ) = -A z ξ

/-- The spatial basis direction for coordinate differentiation. -/
def basisVec (i : Fin n) : Space n := Pi.single i (1 : ℝ)

/-- The distributional gradient of a locally integrable value, with locally integrable components. -/
def HasWeakGradientOn (D : Set (Space n)) (u : Space n → ℝ) (G : Space n → Space n) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧ (∀ i, LocallyIntegrableOn (fun x => G x i) D volume) ∧
  ∀ (i : Fin n) (φ : Space n → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ x in D, u x * (fderiv ℝ φ x) (basisVec i)) = -∫ x in D, G x i * φ x

/-- The product of the value and gradient Lp classes with the p-product norm. -/
abbrev SobolevLpPair (p : Exponent) {D : Set (Space n)} (_hD : IsOpen D) :=
  WithLp p.q (Lp ℝ p.q (volume.restrict D) × Lp (HilbertVec n) p.q (volume.restrict D))

/-- Pairs of Lp classes whose representatives satisfy the weak-gradient relation. -/
def sobolevGraph (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) : Set (SobolevLpPair p hD) :=
  {z | HasWeakGradientOn D (z.fst : Space n → ℝ) (fun x i => z.snd x i)}

/-- The Sobolev graph inherits the extended norm of the Lp pair. -/
instance sobolevGraphENorm (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) : ENorm (sobolevGraph p hD) :=
  ⟨fun z => ‖z.val‖ₑ⟩

/-- A cylinder with spatial section `D` and open time interval `(b, T)`. -/
def spaceTimeCylinder {D : Set (Space n)} {b T : ℝ} (_hD : IsOpen D) (_hb : b < T) : Set (Space n × ℝ) :=
  D ×ˢ Ioo b T

/-- Product Lebesgue measure on the cylinder. -/
def cylinderMeasure {D : Set (Space n)} {b T : ℝ} (_hD : IsOpen D) (_hb : b < T) : Measure (Space n × ℝ) :=
  (volume.restrict D).prod (volume.restrict (Ioo b T))

/-- Local Bochner Sobolev membership on compactly contained open cylinders, with a.e. agreement on slices. -/
def HasLocalBochnerSobolev (p : Exponent) {U : Set (Space n × ℝ)} (_hU : IsOpen U)
    (u : Space n × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict U) ∧
    ∀ (D : Set (Space n)) (hD : IsOpen D) (b T : ℝ) (hb : b < T),
      IsCompact (closure (spaceTimeCylinder hD hb)) → closure (spaceTimeCylinder hD hb) ⊆ U →
      ∃ z : ℝ → sobolevGraph p hD,
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x, t)

/-- Product Lp data with the weak-gradient relation on almost every time slice. -/
structure HasEnergyOn (p : Exponent) {D : Set (Space n)} {b T : ℝ} (hD : IsOpen D) (hb : b < T)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop where
  value_memLp : MemLp u p.q (cylinderMeasure hD hb)
  gradient_memLp : MemLp G p.q (cylinderMeasure hD hb)
  weakGradient : ∀ᵐ t ∂volume.restrict (Ioo b T),
    HasWeakGradientOn D (fun x => u (x, t)) (fun x i => G (x, t) i)

/-- One measurable gradient supplies the energy on every compactly contained cylinder. -/
def HasCoherentSpatialGradient (p : Exponent) {U : Set (Space n × ℝ)} (_hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  AEStronglyMeasurable G (volume.restrict U) ∧
  ∀ (D : Set (Space n)) (hD : IsOpen D) (b T : ℝ) (hb : b < T),
    IsCompact (closure (spaceTimeCylinder hD hb)) → closure (spaceTimeCylinder hD hb) ⊆ U →
    HasEnergyOn p hD hb u G

/-- Smooth compactly supported tests on the domain, extended by zero. -/
def smoothTests {U : Set (Space n × ℝ)} (_hU : IsOpen U) : Set (Space n × ℝ → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}

/-- The time derivative of a joint scalar test. -/
def testTimeDerivative {U : Set (Space n × ℝ)} {hU : IsOpen U} (φ : smoothTests hU) (z : Space n × ℝ) : ℝ :=
  fderiv ℝ φ.val z (0, 1)

/-- The spatial gradient of a joint scalar test. -/
def testSpatialGradient {U : Set (Space n × ℝ)} {hU : IsOpen U}
    (φ : smoothTests hU) (z : Space n × ℝ) : HilbertVec n :=
  WithLp.toLp 2 (fun i => fderiv ℝ φ.val z (basisVec i, 0))

/-- The integrand in the distributional pairing for the coefficient equation. -/
def weakIntegrand (A : StructureOperator n) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) {U : Set (Space n × ℝ)} {hU : IsOpen U}
    (φ : smoothTests hU) (z : Space n × ℝ) : ℝ :=
  -u z * testTimeDerivative φ z + inner ℝ (A z (G z)) (testSpatialGradient φ z)

/-- The distributional pairing is integrable for every smooth compactly supported test. -/
def HasIntegrableTests (A : StructureOperator n) {U : Set (Space n × ℝ)} (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∀ φ : smoothTests hU, Integrable (weakIntegrand A u G φ) (volume.restrict U)

/-- The regularity, gradient and integrability data for the homogeneous weak formulation. -/
structure WeakData (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop where
  isOpen : IsOpen U
  localBochnerSobolev : HasLocalBochnerSobolev p isOpen u
  coherent : HasCoherentSpatialGradient p isOpen u G
  integrableTests : HasIntegrableTests A isOpen u G

/-- Homogeneous weak solution with a designated spatial gradient. -/
def IsWeakSolutionWith (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∃ h : WeakData p A U u G,
    ∀ φ : smoothTests h.isOpen, (∫ z in U, weakIntegrand A u G φ z) = 0

/-- Weak solution with a single spatial gradient for all tests. -/
def IsWeakSolution (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : Prop :=
  ∃ G, IsWeakSolutionWith p A U u G

/-- A continuous homogeneous weak solution, as used in box comparison. -/
def IsParabolic (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u U ∧ IsWeakSolution p A U u

/-- Spatial corners and times of a space-time box, with strict bounds in every direction. -/
structure ComparisonBox (n : ℕ) where
  a : Space n
  b : Space n
  s : ℝ
  t : ℝ
  spatial_lt : ∀ i, a i < b i
  time_lt : s < t

/-- The spatial section of the test box. -/
def spatialBox (Q : ComparisonBox n) : Set (Space n) :=
  {x | ∀ i, Q.a i < x i ∧ x i < Q.b i}

/-- The open space-time test box. -/
def comparisonBox (Q : ComparisonBox n) : Set (Space n × ℝ) :=
  {z | z.1 ∈ spatialBox Q ∧ Q.s < z.2 ∧ z.2 < Q.t}

/-- The bottom and lateral boundary, including the top rim. -/
def comparisonBoundary (Q : ComparisonBox n) : Set (Space n × ℝ) :=
  (closure (spatialBox Q) ×ˢ {Q.s}) ∪ (frontier (spatialBox Q) ×ˢ Icc Q.s Q.t)

/-- Lower semicontinuity, dense finiteness and box comparison on an open domain. -/
def IsSuperparabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal) : Prop :=
  IsOpen U ∧ LowerSemicontinuousOn v U ∧ (∀ z ∈ U, v z ≠ ⊥) ∧
  U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
  ∀ Q : ComparisonBox n, closure (comparisonBox Q) ⊆ U →
    ∀ h : Space n × ℝ → ℝ,
      ContinuousOn h (closure (comparisonBox Q)) →
      IsParabolic p A (comparisonBox Q) h →
      (∀ z ∈ comparisonBoundary Q, (h z : EReal) ≤ v z) →
      ∀ z ∈ comparisonBox Q, (h z : EReal) ≤ v z

/-- The nonempty bounded open space-time domain used for the Perron construction. -/
structure PerronDomain (n : ℕ) where
  carrier : Set (Space n × ℝ)
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  isBounded : Bornology.IsBounded carrier

section Perron
variable (p : Exponent) (A : StructureOperator n) (Θ : PerronDomain n)

/-- Upper competitors have real lower bounds and lower limits dominating the frontier datum. -/
def upperPerronClass (f : C(frontier Θ.carrier, ℝ)) : Set (Space n × ℝ → EReal) :=
  {v | IsSuperparabolic p A Θ.carrier v ∧
    (∃ c : ℝ, ∀ z ∈ Θ.carrier, (c : EReal) ≤ v z) ∧
    ∀ ζ : frontier Θ.carrier, (f ζ : EReal) ≤ liminf v (𝓝[Θ.carrier] (ζ : Space n × ℝ))}

/-- The pointwise infimum of upper Perron competitors at an interior point. -/
def upperPerronEnvelope (f : C(frontier Θ.carrier, ℝ)) (z : Θ.carrier) : EReal :=
  ⨅ v : upperPerronClass p A Θ f, v.val z.val

/-- Regularity is attainment of every continuous frontier datum by the upper envelope. -/
def IsRegularBoundaryPoint (ζ : frontier Θ.carrier) : Prop :=
  ∀ f : C(frontier Θ.carrier, ℝ),
    Tendsto (upperPerronEnvelope p A Θ f) (comap Subtype.val (𝓝[Θ.carrier] ζ.val))
      (𝓝 (f ζ : EReal))

end Perron

/-- The supercritical singular and degenerate ranges of the Wiener criteria. -/
def IsWienerExponent (n : ℕ) (p : Exponent) : Prop :=
  (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val

/-- The quantitative monotonicity constant, defined in the degenerate range. -/
def wienerMonotonicityConstant (p : Exponent) (ν₁ : 2 < p.val → ℝ) (hp : 2 < p.val) : ℝ :=
  ν₁ hp

/-- Coefficient assumptions (7.1)–(7.3) on the global field. -/
class IsWienerStructure (p : Exponent) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) : Prop extends IsPStructure p ν Λ A where
  ν₁_pos : ∀ h : 2 < p.val, 0 < ν₁ h
  uniformMono : ∀ hp : 2 < p.val,
    ∀ᵐ z, ∀ ξ η, wienerMonotonicityConstant p ν₁ hp * ‖ξ - η‖ ^ p.val ≤
      inner ℝ (A z ξ - A z η) (ξ - η)

/-- The Euclidean length in the spatial coordinates. -/
def spatialLength (x : Space n) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- The open Euclidean ball with positive radius and center at the origin. -/
def euclideanBall {r : ℝ} (_hr : 0 < r) : Set (Space n) :=
  {x | spatialLength x < r}

/-- A condenser on a centered Euclidean spatial ball with compact obstacle and positive height. -/
structure BallCondenser (n : ℕ) where
  radius : ℝ
  bottom : ℝ
  top : ℝ
  height : ℝ
  compactSet : Set (Space n × ℝ)
  radius_pos : 0 < radius
  bottom_lt_top : bottom < top
  height_pos : 0 < height
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ euclideanBall radius_pos ×ˢ Ioo bottom top

/-- The full reference continuation, starting at the bottom of the condenser. -/
def BallCondenser.continuation (d : BallCondenser n) : Set (Space n × ℝ) :=
  euclideanBall d.radius_pos ×ˢ Ioi d.bottom

/-- Nonnegative superparabolic majorants of the compact obstacle throughout the continuation. -/
def compactMajorants (p : Exponent) (A : StructureOperator n) (d : BallCondenser n) :
    Set (Space n × ℝ → EReal) :=
  {v | IsSuperparabolic p A d.continuation v ∧
    ∀ z ∈ d.continuation, 0 ≤ v z ∧ ((d.compactSet.indicator (fun _ => d.height) z : ℝ) : EReal) ≤ v z}

/-- The lower regularization at an interior point uses only Euclidean balls contained in the open set. -/
def lowerRegularization {U : Set (Space n × ℝ)} (_hU : IsOpen U)
    (u : Space n × ℝ → EReal) (z : U) : EReal :=
  let B (r : ℝ) := {y : Space n × ℝ |
    Real.sqrt (spatialLength (y.1 - z.val.1) ^ 2 + (y.2 - z.val.2) ^ 2) < r}
  ⨆ r : {r : ℝ // 0 < r ∧ B r ⊆ U}, ⨅ y : B r.val, u y.val

theorem continuous_spatialLength : Continuous (spatialLength (n := n)) :=
  (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt

theorem isOpen_euclideanBall {r : ℝ} (hr : 0 < r) : IsOpen (euclideanBall (n := n) hr) :=
  isOpen_lt continuous_spatialLength continuous_const

theorem BallCondenser.isOpen_continuation (d : BallCondenser n) : IsOpen d.continuation :=
  (isOpen_euclideanBall d.radius_pos).prod isOpen_Ioi

/-- The real compact potential on the full continuation. Restriction gives the
potential on the finite condenser and uses the same values. -/
def compactPotential (_hn : 2 ≤ n) (p : Exponent) (_hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ ν₁ A]
    (d : BallCondenser n) (z : d.continuation) : ℝ :=
  (lowerRegularization d.isOpen_continuation (fun y => ⨅ v : compactMajorants p A d, v.val y) z).toReal


/-- The set of value and classical-gradient classes of smooth spatial tests supported in the open set. -/
def supportedSmoothPairs (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    Set (SobolevLpPair p hD) :=
  {z | ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧
    (z.fst : Space n → ℝ) =ᵐ[volume.restrict D] φ ∧
    (z.snd : Space n → HilbertVec n) =ᵐ[volume.restrict D]
      (fun x => WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (basisVec i)))}

/-- The spatial zero-trace space is the closure of the supported smooth pairs in the Sobolev norm. -/
def zeroTraceGraph (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) : Set (SobolevLpPair p hD) :=
  closure (supportedSmoothPairs p hD)

/-- The zero-trace space inherits the extended norm of the Lp pair. -/
instance zeroTraceGraphENorm (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) : ENorm (zeroTraceGraph p hD) :=
  ⟨fun z => ‖z.val‖ₑ⟩

/-- The right averaged initial squared value, evaluated over a positive time width. -/
def initialSquareAverage (d : BallCondenser n) (u : Space n × ℝ → ℝ)
    (_hu : AEStronglyMeasurable u (volume.restrict d.continuation))
    (δ : {δ : ℝ // 0 < δ}) : ℝ≥0∞ :=
  (ENNReal.ofReal δ.val)⁻¹ * ∫⁻ t in Ioo d.bottom (d.bottom + δ.val),
    ∫⁻ x in euclideanBall d.radius_pos, ENNReal.ofReal ((u (x, t)) ^ 2)

/-- Zero lateral trace on the full continuation and zero right averaged initial trace. -/
def HasZeroReferenceValues (p : Exponent) (d : BallCondenser n) (u : Space n × ℝ → ℝ) : Prop :=
  ∃ hu : AEStronglyMeasurable u (volume.restrict d.continuation),
  (∃ w : ℝ → zeroTraceGraph p (isOpen_euclideanBall d.radius_pos),
    MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict (euclideanBall d.radius_pos)]
        (fun x => u (x, t))) ∧
  Tendsto (initialSquareAverage d u hu) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)

/-- The nonnegative Radon measure giving the distributional residual on the open domain. -/
def IsRieszMeasure (p : Exponent) (A : StructureOperator n) {U : Set (Space n × ℝ)}
    (hU : IsOpen U) (u : Space n × ℝ → ℝ) (μ : Measure U) : Prop :=
  ∃ G, WeakData p A U u G ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
    ∀ φ : smoothTests hU,
      (∫ z in U, weakIntegrand A u G φ z) = ∫ z : U, φ.val z.val ∂μ

/-- The masses of compactly supported sources with height-bounded zero-data solutions. -/
def admissibleCapacityMasses (p : Exponent) (A : StructureOperator n) (d : BallCondenser n) :
    Set ℝ≥0∞ :=
  {m | ∃ μ : Measure d.continuation, μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    (∃ u : Space n × ℝ → ℝ, (∀ z ∈ d.continuation, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsRieszMeasure p A d.isOpen_continuation u μ ∧ HasZeroReferenceValues p d u) ∧
    m = μ (Subtype.val ⁻¹' d.compactSet)}

/-- The real capacity is the supremum of the admissible masses at the prescribed height. -/
def parabolicCapacity (_hn : 2 ≤ n) (p : Exponent) (_hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ ν₁ A]
    (d : BallCondenser n) : ℝ :=
  (sSup (admissibleCapacityMasses p A d)).toReal

/-- The prescribed time scale at the positive paper index. -/
def dyadicTime (j : {j : ℕ // 0 < j}) : ℝ := ((2 : ℝ)⁻¹) ^ j.val

theorem dyadicTime_pos (j : {j : ℕ // 0 < j}) : 0 < dyadicTime j := by
  unfold dyadicTime
  positivity

/-- The prescribed spatial scale of the potential criterion. -/
def potentialRadius (p : Exponent) (j : {j : ℕ // 0 < j}) : ℝ :=
  (dyadicTime j) ^ (1 / (2 * p.val))

theorem potentialRadius_pos (p : Exponent) (j : {j : ℕ // 0 < j}) : 0 < potentialRadius p j :=
  Real.rpow_pos_of_pos (dyadicTime_pos j) _

/-- The positive intrinsic radius solving the fixed-duration equation. -/
def intrinsicRadius (p : Exponent) (j : {j : ℕ // 0 < j}) (q : ℝ) (_hq : 0 < q) : ℝ :=
  (q ^ (p.val - 2) * dyadicTime j) ^ (1 / p.val)

theorem intrinsicRadius_pos (p : Exponent) (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) :
    0 < intrinsicRadius p j q hq :=
  Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hq _) (dyadicTime_pos j)) _

/-- The spatial radius of the receiving slice in the capacity-difference criterion. -/
def receivingRadius (p : Exponent) (j : {j : ℕ // 0 < j}) : ℝ :=
  (dyadicTime j) ^ (2 / p.val)

theorem receivingRadius_pos (p : Exponent) (j : {j : ℕ // 0 < j}) : 0 < receivingRadius p j :=
  Real.rpow_pos_of_pos (dyadicTime_pos j) _

theorem spatialLength_le_of_mem_closure_ball {r : ℝ} (hr : 0 < r)
    {x : Space n} (hx : x ∈ closure (euclideanBall hr)) : spatialLength x ≤ r :=
  closure_minimal (fun _ hy => (show spatialLength _ < r from hy).le)
    (isClosed_le continuous_spatialLength continuous_const) hx

theorem isCompact_closure_euclideanBall {r : ℝ} (hr : 0 < r) :
    IsCompact (closure (euclideanBall (n := n) hr)) := by
  let e : HilbertVec n ≃L[ℝ] Space n := PiLp.continuousLinearEquiv 2 ℝ _
  have hnorm (x : HilbertVec n) : ‖x‖ = spatialLength (e x) := by
    simp only [EuclideanSpace.norm_eq, spatialLength, Real.norm_eq_abs, sq_abs]
    rfl
  refine (isCompact_closedBall (0 : HilbertVec n) r).image e.continuous |>.of_isClosed_subset
    isClosed_closure fun x hx => ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  rw [Metric.mem_closedBall, dist_zero_right, hnorm, e.apply_symm_apply]
  exact spatialLength_le_of_mem_closure_ball hr hx

/-- The prescribed earlier obstacle and its finite reference cylinder. -/
def potentialCondenser (p : Exponent) (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) : BallCondenser n := by
  let s := dyadicTime j
  let R := potentialRadius p j
  have hs : 0 < s := dyadicTime_pos j
  have hR : 0 < R := potentialRadius_pos p j
  let B := euclideanBall (n := n) hR ×ˢ Ioo (-2*s-2*s) (-2*s)
  have hB : closure B ⊆ closure (euclideanBall hR) ×ˢ Icc (-2*s-2*s) (-2*s) :=
    closure_minimal (fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
      (isClosed_closure.prod isClosed_Icc)
  refine ⟨2 * R, -5 * s, s, a, Θ.carrierᶜ ∩ closure B, by positivity, by linarith, ha, ?_, ?_⟩
  · exact ((isCompact_closure_euclideanBall hR).prod isCompact_Icc).of_isClosed_subset
      (Θ.isOpen.isClosed_compl.inter isClosed_closure) (fun _ hz => hB hz.2)
  · intro z hz
    obtain ⟨hx, ht₁, ht₂⟩ := hB hz.2
    exact ⟨show spatialLength z.1 < 2 * R from
      (spatialLength_le_of_mem_closure_ball hR hx).trans_lt (by linarith),
      by linarith, by linarith⟩

theorem potentialCondenser_origin_mem (p : Exponent) (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) : (0 : Space n × ℝ) ∈ (potentialCondenser p Θ a ha j).continuation := by
  have hs := dyadicTime_pos j
  have hr := potentialRadius_pos p j
  change spatialLength (0 : Space n) < 2 * potentialRadius p j ∧ -5 * dyadicTime j < 0
  simp only [spatialLength, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, Real.sqrt_zero]
  exact ⟨by linarith, by linarith⟩

/-- The intrinsic trial condenser for one positive increment no larger than the height. -/
def intrinsicCondenser (p : Exponent) (Θ : PerronDomain n) (L : ℝ) (hL : 4 < L)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) (_hqa : q ≤ a) :
    BallCondenser n := by
  let s := dyadicTime j
  let r := intrinsicRadius p j q hq
  have hs : 0 < s := dyadicTime_pos j
  have hr : 0 < r := intrinsicRadius_pos p j q hq
  have hLpos : 0 < L := by linarith
  refine ⟨8 * L * r, -5 * s, s, a,
    Θ.carrierᶜ ∩ (closure (euclideanBall hr) ×ˢ Icc (-4 * s) (-2 * s)),
    by positivity, by linarith, ha, ?_, ?_⟩
  · exact ((isCompact_closure_euclideanBall hr).prod isCompact_Icc).of_isClosed_subset
      (Θ.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)) inter_subset_right
  · rintro z ⟨_, hx, ht₁, ht₂⟩
    exact ⟨show spatialLength z.1 < 8 * L * r from
      (spatialLength_le_of_mem_closure_ball hr hx).trans_lt
        (lt_mul_of_one_lt_left hr (by linarith)), by linarith, by linarith⟩

/-- The time-zero slice at the same height and in the same cylinder as the earlier obstacle. -/
def receivingCondenser (p : Exponent) (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) : BallCondenser n := by
  let d := potentialCondenser p Θ a ha j
  have hρ := receivingRadius_pos p j
  have hR := potentialRadius_pos p j
  have hs := dyadicTime_pos j
  have hsle : dyadicTime j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρR : receivingRadius p j ≤ potentialRadius p j := by
    apply Real.rpow_le_rpow_of_exponent_ge hs hsle
    have hp : 0 < p.val := lt_trans (by norm_num) p.one_lt
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * p.val) hp).2
    linarith
  refine { d with
    compactSet := closure (euclideanBall hρ) ×ˢ ({0} : Set ℝ)
    isCompact := (isCompact_closure_euclideanBall hρ).prod isCompact_singleton
    subset := ?_ }
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have he : t = 0 := ht
  subst t
  change spatialLength x < 2 * potentialRadius p j ∧ -5 * dyadicTime j < 0 ∧ 0 < dyadicTime j
  exact ⟨(spatialLength_le_of_mem_closure_ball hρ hx).trans_lt (by linarith), by linarith, hs⟩

/-- The union of the earlier obstacle and the receiving slice in their common cylinder. -/
def unionCondenser (p : Exponent) (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) : BallCondenser n :=
  let d := potentialCondenser p Θ a ha j
  let e := receivingCondenser p Θ a ha j
  { d with
    compactSet := d.compactSet ∪ e.compactSet
    isCompact := d.isCompact.union e.isCompact
    subset := union_subset d.subset e.subset }

section Terms

variable (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
  (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
  [IsWienerStructure p ν Λ ν₁ A]

/-- The fraction of the prescribed obstacle height received at the origin. -/
def potentialWienerTerm (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ :=
  compactPotential hn p hp ν Λ ν₁ A (potentialCondenser p Θ a ha j)
    ⟨0, potentialCondenser_origin_mem p Θ a ha j⟩ / a

/-- The supremum of zero and the increments passing the strict intrinsic mass test. -/
def intrinsicWienerTerm (Θ : PerronDomain n) (L Cstar : ℝ) (hL : 4 < L) (_hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : ℝ :=
  sSup ({q : ℝ | ∃ (hq : 0 < q) (hqa : q ≤ a),
    Cstar * q * (intrinsicRadius p j q hq) ^ n <
      parabolicCapacity hn p hp ν Λ ν₁ A (intrinsicCondenser p Θ L hL a ha j q hq hqa)} ∪ {0})

/-- The signed difference of the three capacities divided by height times receiving-ball volume. -/
def capacityDifferenceWienerTerm (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) : ℝ :=
  let cap := parabolicCapacity hn p hp ν Λ ν₁ A
  (cap (potentialCondenser p Θ a ha j) + cap (receivingCondenser p Θ a ha j)
    - cap (unionCondenser p Θ a ha j)) /
      (a * (volume (euclideanBall (n := n) (receivingRadius_pos p j))).toReal)

end Terms

/-- Divergence to positive infinity of the real partial sums starting with paper index one. -/
def DivergesWienerSeries (f : {j : ℕ // 0 < j} → ℝ) : Prop :=
  Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f ⟨k + 1, Nat.succ_pos k⟩) atTop atTop

end PParabolicPalomar.Wiener

namespace PParabolicPalomar.Wiener

variable {n : ℕ}

/-- Theorem 1.3, the prescribed potential criterion. -/
theorem wienerCriterion (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ ν₁ A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a),
        DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ a ha) := by
  sorry

/-- Theorem 1.3, the intrinsic criterion with constants uniform over fields, domains and heights. -/
theorem wienerCriterion_intrinsic (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar),
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ ν₁ A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ L Cstar hL hC a ha)) ∧
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ L Cstar hL hC (1 / (k : ℝ)) (by positivity))) := by
  sorry

/-- Theorem 1.3, the capacity-difference criterion and its reciprocal-height form. -/
theorem wienerCriterion_capacityDifference (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ ν₁ A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ a ha)) ∧
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ (1 / (k : ℝ)) (by positivity))) := by
  sorry

end PParabolicPalomar.Wiener
