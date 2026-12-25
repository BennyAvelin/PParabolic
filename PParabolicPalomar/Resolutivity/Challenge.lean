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

/-!
# Perron resolutivity for parabolic equations with measurable coefficients

Theorem 1.5 of Avelin and Parviainen,
*Wiener's criterion and resolutivity for the p-parabolic equation*.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace PParabolicPalomar.Resolutivity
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

/-- The global structure includes the uniform gradient continuity estimate of (10.3). -/
class IsResolutivityStructure (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) : Prop
    extends IsPStructure p ν Λ A where
  uniformContinuous : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᵐ z, ∀ ξ η,
    ‖A z ξ - A z η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)

/-- The corresponding structure on an open set, with completed section measurability there. -/
structure IsLocalResolutivityStructure (p : Exponent) (ν Λ : ℝ)
    (U : Set (Space n × ℝ)) (A : StructureOperator n) : Prop where
  isOpen : IsOpen U
  ν_pos : 0 < ν
  Λ_pos : 0 < Λ
  measurable : ∀ ξ, AEMeasurable (fun z => A z ξ) (volume.restrict U)
  continuous : ∀ᵐ z ∂volume.restrict U, Continuous (A z)
  coercive : ∀ᵐ z ∂volume.restrict U, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ
  growth : ∀ᵐ z ∂volume.restrict U, ∀ ξ, ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)
  strictMono : ∀ᵐ z ∂volume.restrict U, ∀ ξ η, ξ ≠ η →
    0 < inner ℝ (A z ξ - A z η) (ξ - η)
  odd : ∀ᵐ z ∂volume.restrict U, ∀ ξ, A z (-ξ) = -A z ξ
  uniformContinuous : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᵐ z ∂volume.restrict U, ∀ ξ η,
    ‖A z ξ - A z η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)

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

/-- Homogeneous weak supersolution, tested against nonnegative functions. -/
def IsWeakSupersolution (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : Prop :=
  ∃ G, ∃ h : WeakData p A U u G,
    ∀ φ : smoothTests h.isOpen, (∀ z, 0 ≤ φ.val z) →
      0 ≤ ∫ z in U, weakIntegrand A u G φ z

/-- Homogeneous weak subsolution, tested against nonnegative functions. -/
def IsWeakSubsolution (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : Prop :=
  ∃ G, ∃ h : WeakData p A U u G,
    ∀ φ : smoothTests h.isOpen, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, weakIntegrand A u G φ z) ≤ 0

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

/-- Subparabolicity is superparabolicity of the reflected value, for the same odd field. -/
def IsSubparabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal) : Prop :=
  IsSuperparabolic p A U (fun z => -v z)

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

/-- Lower competitors have real upper bounds and upper limits below or equal to the frontier datum. -/
def lowerPerronClass (f : C(frontier Θ.carrier, ℝ)) : Set (Space n × ℝ → EReal) :=
  {v | IsSubparabolic p A Θ.carrier v ∧
    (∃ c : ℝ, ∀ z ∈ Θ.carrier, v z ≤ (c : EReal)) ∧
    ∀ ζ : frontier Θ.carrier, limsup v (𝓝[Θ.carrier] (ζ : Space n × ℝ)) ≤ (f ζ : EReal)}

/-- The pointwise infimum of upper Perron competitors at an interior point. -/
def upperPerronEnvelope (f : C(frontier Θ.carrier, ℝ)) (z : Θ.carrier) : EReal :=
  ⨅ v : upperPerronClass p A Θ f, v.val z.val

/-- The pointwise supremum of lower Perron competitors at an interior point. -/
def lowerPerronEnvelope (f : C(frontier Θ.carrier, ℝ)) (z : Θ.carrier) : EReal :=
  ⨆ v : lowerPerronClass p A Θ f, v.val z.val

/-- The two Perron envelopes agree at every interior point. -/
def IsResolutive (f : C(frontier Θ.carrier, ℝ)) : Prop :=
  ∀ z : Θ.carrier, lowerPerronEnvelope p A Θ f z = upperPerronEnvelope p A Θ f z

end Perron
end PParabolicPalomar.Resolutivity

namespace PParabolicPalomar.Resolutivity
variable {n : ℕ}

/-- Theorem 1.5 for a supplied global representative. -/
theorem isResolutive (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f := by
  sorry

/-- Theorem 1.5 with the structure imposed on the given domain. -/
theorem isResolutive_of_local (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (Θ : PerronDomain n) (hA : IsLocalResolutivityStructure p ν Λ Θ.carrier A)
    (f : C(frontier Θ.carrier, ℝ)) : IsResolutive p A Θ f := by
  sorry

end PParabolicPalomar.Resolutivity
