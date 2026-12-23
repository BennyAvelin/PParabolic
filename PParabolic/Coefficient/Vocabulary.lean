/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Foundations.Obstacle
import PParabolic.Regularity.Moser.Singular.Exponents

/-! Equation, cylinder, Sobolev, boundary, and structural vocabulary for measurable-coefficient equations. -/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient

open PParabolic.Coefficient.Internal (slabSobolev)
open PParabolic.Boundary.Internal.Necessity (potentialTestData)
open Analysis.Comparison (comparisonBox comparisonBoundary lowerRegularization)

variable {n : ℕ}

set_option linter.unusedVariables false

/-- The homogeneous weak test identity for `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466). -/
theorem coefficientEquation (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : (Space n × ℝ) → ℝ)
    (G : (Space n × ℝ) → HilbertVec n) :
    IsWeakSolutionWith p A U u G ↔ WeakData p A U u G 0 ∧
      ∀ φ : Analysis.smoothTestSubmodule U, (∫ z in U, weakIntegrand A u G φ z) = 0 := by
  simp only [IsWeakSolutionWith, Pi.zero_apply, zero_mul, integral_zero]

/-- The backward and two-sided open cylinders of `eq:parabolic-cylinders`. -/
theorem parabolicCylinders (x₀ : Space n) (t₀ r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    let B := {x : Space n | spatialLength (x - x₀) < r};
    spaceTimeCylinder B (t₀ - s) t₀ = B ×ˢ Ioo (t₀ - s) t₀ ∧
      spaceTimeCylinder B (t₀ - s) (t₀ + s) = B ×ˢ Ioo (t₀ - s) (t₀ + s) :=
  ⟨rfl, rfl⟩

/-- The dyadic times and spatial scales of `eq:potential-scales`. -/
theorem potentialScales (p : Exponent) (j : {j : ℕ // 0 < j}) :
    intrinsicTime j.val = (2 : ℝ) ^ (-(j.val : ℝ)) ∧
      potentialScale p j.val = (intrinsicTime j.val) ^ (1 / (2 * p.val)) := by
  refine ⟨?_, rfl⟩
  rw [intrinsicTime, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]

/-- The compact test set and its open cylinder in `eq:potential-test-sets`. -/
theorem potentialTestSets (p : Exponent) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (j : {j : ℕ // 0 < j}) :
    let s := intrinsicTime j.val
    let R := potentialScale p j.val
    potentialTestSet p Θ j.val = Θᶜ ∩ (closure (euclideanBall R) ×ˢ Icc (-4 * s) (-2 * s)) ∧
      ∀ (a : ℝ) (ha : 0 < a),
        let d := potentialTestData p Θ hΘ a ha j.val
        d.compactSet = potentialTestSet p Θ j.val ∧
          PParabolic.Capacity.cylinder d = spaceTimeCylinder (euclideanBall (2 * R)) (-5 * s) s := by
  intro s R
  refine ⟨?_, fun a ha => ⟨rfl, rfl⟩⟩
  have hs : 0 < s := by
    dsimp [s, intrinsicTime]
    positivity
  have hleft : -2 * s - 2 * s = -4 * s := by ring
  have htime : -4 * s < -2 * s := mul_lt_mul_of_pos_right (by norm_num) hs
  change Θᶜ ∩ closure (euclideanBall R ×ˢ Ioo (-2 * s - 2 * s) (-2 * s)) = _
  rw [hleft, closure_prod_eq, closure_Ioo htime.ne]

/-- The finite-slab Sobolev profiles and time-path convention. -/
theorem sobolevCarrier (p : Exponent) (D : Set (Space n)) (hD : IsOpen D)
    (b c : ℝ) (hbc : b < c) (u : (Space n × ℝ) → ℝ) :
    (slabSobolev p hD b c u ↔
      AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D b c)) ∧
        ∃ w : ℝ → Sobolev p hD, MemLp w p.q (volume.restrict (Ioo b c)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b c),
            ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x, t)) ∧
    (∀ G : (Space n × ℝ) → HilbertVec n, HasZeroLateralProfileOn p hD (Ioo b c) u G ↔
      ∃ w : ℝ → SobolevZero p hD, MemLp w p.q (volume.restrict (Ioo b c)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b c),
          ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] (fun x => u (x, t)) ∧
          ((w t).val.snd : Space n → HilbertVec n) =ᵐ[volume.restrict D] (fun x => G (x, t))) ∧
    ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q < (⊤ : ℝ≥0∞) →
      ∀ f : Icc b c → Lp ℝ q (volume.restrict D),
        Continuous f ↔ ∀ t, Tendsto (fun s => ‖f t - f s‖) (𝓝 t) (𝓝 0) := by
  refine ⟨Iff.rfl, fun _ => Iff.rfl, ?_⟩
  intro q _ _ f
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun t => ?_
  simpa only [ContinuousAt, dist_eq_norm_sub'] using
    (tendsto_iff_dist_tendsto_zero (f := f) (x := 𝓝 t) (a := f t))

/-- The four homogeneous weak solution conventions in `def:weak-solutions`. -/
theorem weakSolutions (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : (Space n × ℝ) → ℝ) :
    (Coefficient.IsWeakSupersolution p A U u ↔ ∃ G, WeakData p A U u G 0 ∧
      ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z in U, weakIntegrand A u G φ z) ∧
    (Coefficient.IsWeakSubsolution p A U u ↔ ∃ G, WeakData p A U u G 0 ∧
      ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
        (∫ z in U, weakIntegrand A u G φ z) ≤ 0) ∧
    (Coefficient.IsWeakSolution p A U u ↔ ∃ G, WeakData p A U u G 0 ∧
      ∀ φ : Analysis.smoothTestSubmodule U, (∫ z in U, weakIntegrand A u G φ z) = 0) ∧
    (Coefficient.IsParabolic p A U u ↔ ContinuousOn u U ∧ Coefficient.IsWeakSolution p A U u) := by
  refine ⟨?_, ?_, ?_, Iff.rfl⟩
  · simp only [Coefficient.IsWeakSupersolution, IsWeakSupersolutionWith,
      Pi.zero_apply, zero_mul, integral_zero]
  · simp only [Coefficient.IsWeakSubsolution, IsWeakSubsolutionWith,
      Pi.zero_apply, zero_mul, integral_zero]
  · unfold Coefficient.IsWeakSolution
    exact exists_congr fun G => coefficientEquation p A U hU u G

/-- Zero reference data are equivalent to almost-everywhere strong measurability on the ray, a
full-ray L^p zero-lateral Sobolev profile, and a vanishing right-averaged squared initial trace. -/
theorem zeroReferenceTraces (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (u : (Space n × ℝ) → ℝ) :
    HasZeroReferenceValues p D b u ↔
      AEStronglyMeasurable u (volume.restrict (continuation D b)) ∧
      (∃ w : ℝ → SobolevZero p D.isOpen, MemLp w p.q (volume.restrict (Ioi b)) ∧
        ∀ᵐ t ∂volume.restrict (Ioi b),
          ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D.carrier] fun x => u (x, t)) ∧
      Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D.carrier b u δ δ.2)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 : ℝ≥0∞)) :=
  Iff.rfl

/-- The bottom and lateral boundary of the comparison box. -/
theorem boxBoundary (lo hi : Space n) (hbox : ∀ i, lo i < hi i) (b c : ℝ) (hbc : b < c) :
    comparisonBoundary lo hi b c = parabolicBoundary (Analysis.Comparison.spatialBox lo hi) b c :=
  comparisonBoundary_eq_parabolicBoundary lo hi b c

/-- The box comparison and reflection conventions of `def:superparabolic`. -/
theorem superparabolicVocabulary (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (v : (Space n × ℝ) → EReal) :
    (Coefficient.IsSuperparabolic p A U v ↔
      LowerSemicontinuousOn v U ∧ (∀ z ∈ U, v z ≠ ⊥) ∧
      U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
      ∀ (lo hi : Space n) (b c : ℝ), (∀ i, lo i < hi i) → b < c →
        closure (comparisonBox lo hi b c) ⊆ U →
        ∀ h : (Space n × ℝ) → ℝ,
          ContinuousOn h (closure (comparisonBox lo hi b c)) →
          Coefficient.IsParabolic p A (comparisonBox lo hi b c) h →
          (∀ z ∈ comparisonBoundary lo hi b c, (h z : EReal) ≤ v z) →
          ∀ z ∈ comparisonBox lo hi b c, (h z : EReal) ≤ v z) ∧
    (Coefficient.IsSubparabolic p A U v ↔
      Coefficient.IsSuperparabolic p A U (fun z => -v z)) :=
  ⟨⟨fun hv => hv.2, fun hv => ⟨hU, hv⟩⟩, Iff.rfl⟩

/-- The full-frontier Perron classes and pointwise envelopes of `def:perron`. -/
theorem perronVocabulary (p : Exponent) (A : StructureOperator n) (Θ : PerronDomain n)
    (f : C(frontier Θ.carrier, ℝ)) :
    let U := Θ.carrier
    (∀ v : (Space n × ℝ) → EReal, v ∈ Coefficient.upperPerronClass p A Θ f ↔
      Coefficient.IsSuperparabolic p A U v ∧ (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (f ζ : EReal) ≤ liminf v (𝓝[U] ζ.val)) ∧
    (∀ v : (Space n × ℝ) → EReal, v ∈ Coefficient.lowerPerronClass p A Θ f ↔
      Coefficient.IsSubparabolic p A U v ∧ (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
        ∀ ζ : frontier U, limsup v (𝓝[U] ζ.val) ≤ (f ζ : EReal)) ∧
    ∀ z : U,
      Coefficient.upperPerronEnvelope p A Θ f z = (⨅ v : Coefficient.upperPerronClass p A Θ f, v.val z.val) ∧
      Coefficient.lowerPerronEnvelope p A Θ f z = (⨆ v : Coefficient.lowerPerronClass p A Θ f, v.val z.val) := by
  intro U
  refine ⟨?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · intro v
    exact ⟨fun h => ⟨⟨Θ.isOpen, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · intro v
    exact ⟨fun h => ⟨⟨Θ.isOpen, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- Resolutivity and the full-frontier boundary limit of `def:regularity`. -/
theorem regularityVocabulary (p : Exponent) (A : StructureOperator n) (Θ : PerronDomain n) :
    (∀ f : C(frontier Θ.carrier, ℝ), Coefficient.IsResolutive p A Θ f ↔
      ∀ z : Θ.carrier,
        Coefficient.lowerPerronEnvelope p A Θ f z = Coefficient.upperPerronEnvelope p A Θ f z) ∧
    ∀ ζ : frontier Θ.carrier, Coefficient.IsRegularBoundaryPoint p A Θ ζ ↔
      ∀ f : C(frontier Θ.carrier, ℝ), Tendsto (Coefficient.upperPerronEnvelope p A Θ f)
        (comap Subtype.val (𝓝[Θ.carrier] ζ.val)) (𝓝 (f ζ : EReal)) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Envelope reflection and the equivalent lower-envelope regularity criterion. -/
theorem perronSignSymmetry (p : Exponent) (A : StructureOperator n) (Θ : PerronDomain n) :
    (∀ (f : C(frontier Θ.carrier, ℝ)) (z : Θ.carrier),
      Coefficient.lowerPerronEnvelope p A Θ f z = -Coefficient.upperPerronEnvelope p A Θ (-f) z) ∧
    ∀ ζ : frontier Θ.carrier, Coefficient.IsRegularBoundaryPoint p A Θ ζ ↔
      ∀ f : C(frontier Θ.carrier, ℝ), Tendsto (Coefficient.lowerPerronEnvelope p A Θ f)
        (comap Subtype.val (𝓝[Θ.carrier] ζ.val)) (𝓝 (f ζ : EReal)) :=
  ⟨Coefficient.lowerPerronEnvelope_eq_neg_upper p A Θ,
    Coefficient.isRegularBoundaryPoint_iff_lower p A Θ⟩

/-- The raw reduction, relative regularization, and finite-cylinder restriction of `def:reduction`. -/
theorem reductionVocabulary (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : ReferenceDomain n) (b : ℝ) (ψ : ObstacleDatum D b) :
    (∀ z : continuation D b, Coefficient.pointwiseReduction p A D b ψ z =
      ⨅ v : {v : (Space n × ℝ) → EReal // Coefficient.IsSuperparabolic p A (continuation D b) v ∧
        ∀ z ∈ continuation D b, 0 ≤ v z ∧ (ψ.function z : EReal) ≤ v z}, v.val z.val) ∧
    (∀ z : continuation D b, balayage p A D b ψ z = lowerRegularization (continuation D b)
      (Coefficient.Internal.pointwiseReduction p A (continuation D b) ψ.function) z.val) ∧
    ∀ (d : CapacityDatum n) (z : cylinder d.toReferenceCylinder),
      Coefficient.Internal.cylinderReduction p A d z =
        balayage p A d.domain d.bottom (compactObstacle d) (d.toReferenceCylinder.rayInclusion z) := by
  refine ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  have hmajorants : Coefficient.pointwiseMajorants p A D b ψ =
      {v | Coefficient.IsSuperparabolic p A (continuation D b) v ∧
        ∀ z ∈ continuation D b, 0 ≤ v z ∧ (ψ.function z : EReal) ≤ v z} := by
    ext v
    exact and_congr_left' ⟨fun hv => ⟨isOpen_continuation D b, hv⟩, fun hv => hv.2⟩
  intro z
  exact congrArg (fun S : Set ((Space n × ℝ) → EReal) => ⨅ v : S, v.val z.val) hmajorants

/-- The compact support, pointwise height bound, and zero data for admissible sources. -/
theorem measureSourceAdmissibility (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (μ : Measure (continuation d.domain d.bottom)) :
    μ ∈ admissibleSources p A d ↔ μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      ∃ u : (Space n × ℝ) → ℝ,
        (∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height) ∧
        IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
        HasZeroReferenceValues p d.domain d.bottom u :=
  Iff.rfl

/-- The compact mass of the finite-cylinder Riesz measure in `def:parabolic-capacity`. -/
theorem capacityMassRelation (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (m : ℝ≥0∞) :
    IsParabolicCapacity p A d m ↔ ∃ μ : Measure (cylinder d.toReferenceCylinder),
      IsPotentialRieszMeasure p A (cylinder d.toReferenceCylinder)
        (Coefficient.Internal.cylinderReduction p A d) μ ∧
      m = μ (Subtype.val ⁻¹' d.compactSet) :=
  Iff.rfl

/-- Positivity of the scaling exponent in `eq:lambda`. -/
theorem lambdaPositive (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / (n + 1) < p.val) :
    0 < (n : ℝ) * (p.val - 2) + p.val := calc
  0 < Regularity.LocalEnergy.Moser.Singular.lambda n p.val :=
    Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hp
  _ = (n : ℝ) * (p.val - 2) + p.val := by
    unfold Regularity.LocalEnergy.Moser.Singular.lambda
    ring

/-- The simultaneous coercivity and flux bound of `eq:coefficient-growth` (forthcoming revision of
arXiv:2610.26466). -/
theorem coefficientGrowth (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] :
    ∀ᵐ z ∂volume, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧
      ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1) :=
  (ae_field_properties p (ν := ν) (Λ := Λ) A).mono fun _ hz ξ => ⟨hz.2.1 ξ, hz.2.2.1 ξ⟩

/-- The degenerate-range bound with the supplied constant of `eq:coefficient-monotonicity`
(forthcoming revision of arXiv:2610.26466). -/
theorem coefficientMonotonicity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [hA : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hplus : 2 < p.val) :
    ∀ᵐ z ∂volume, ∀ ξ η, ν₁ hplus * ‖ξ - η‖ ^ p.val ≤
      inner ℝ (A z ξ - A z η) (ξ - η) := by
  simpa only [wienerMonotonicityConstant_of_two_lt p hplus ν₁] using hA.uniformMono hplus

/-- The uniform p-power monotonicity bound in `eq:monotonicity`. -/
theorem uniformMonotonicity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hplus : 2 < p.val) :
    ∀ᵐ z ∂volume, ∀ ξ η, ν₁ hplus * ‖ξ - η‖ ^ p.val ≤
      inner ℝ (A z ξ - A z η) (ξ - η) :=
  coefficientMonotonicity hn p hp ν Λ ν₁ A hplus

end PParabolic.Coefficient
