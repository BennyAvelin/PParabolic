/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Coefficient.Foundations.Geometry
public import PParabolic.Coefficient.Penalty.Definitions
import PParabolic.Coefficient.Obstacle.Approximation
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Capacity.Capacity.CompactFormulaRestriction
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageLateralLimit
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Coefficient.Equation.Evolution
import all PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Equation.Weak.Testing.TestTimeDerivative
import PParabolic.Comparison.Energy.CappedResidual
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.PositiveDifferencePath
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Coefficient.Obstacle.LowerPoisson
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.Limit
import PParabolic.Coefficient.Reception.OuterObstacles
import PParabolic.Coefficient.Regularity.FamilyModulus
import PParabolic.Coefficient.Obstacle.BoundedLimit
import PParabolic.Capacity.MassMinimumTailComposition

/-!
# Capacity on reference cylinders

The prototype boundary properties used in `lem:local-majorant-comparison`
are transported from the Lipschitz reference solver to the smooth datum.
Shrinking outer obstacles give the compact source and the equation off its
support. Strict plateaus and a terminal cutoff give the admissible mass bound.
Fixed-source comparison uses a compact lift and a zero-reference correction
for the same Radon measure on the smaller ray.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

open Analysis.Comparison (comparisonBox lowerRegularization lowerRegularization_mono_domain
  lowerRegularization_mono_on)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)

/-- Increasing the obstacle orders the raw reduction and its balayage on the
same reference ray. -/
theorem reductionMonoObstacle {p : Exponent} {A : StructureOperator n}
    {D : ReferenceDomain n} {b : ℝ} {φ ψ : ObstacleDatum D b}
    (h : ∀ z ∈ continuation D b, φ.function z ≤ ψ.function z)
    (z : continuation D b) :
    Coefficient.pointwiseReduction p A D b φ z ≤ Coefficient.pointwiseReduction p A D b ψ z ∧
      balayage p A D b φ z ≤ balayage p A D b ψ z :=
  ⟨Coefficient.pointwiseReduction_mono h z, balayage_mono h z⟩

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, the compact balayage for a structural
field is bounded above on the reference continuation by the lower regularization of the
reduction on any open set containing it. -/
theorem compactBalayageMonoReference (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (hR : continuation d.domain d.bottom ⊆ U) :
    ∀ z : continuation d.domain d.bottom,
      Internal.continuationReduction p A d z ≤ lowerRegularization U
        (Internal.pointwiseReduction p A U (d.compactSet.indicator fun _ => d.height)) z.val := by
  let R := continuation d.domain d.bottom
  let ψ := d.compactSet.indicator (fun _ => d.height)
  have hopen : IsOpen R := isOpen_continuation _ _
  have hpoint (y : Space n × ℝ) :
      Internal.pointwiseReduction p A R ψ y ≤ Internal.pointwiseReduction p A U ψ y := by
    apply le_iInf
    intro v
    have hv : v.val ∈ Internal.pointwiseMajorants p A R ψ :=
      ⟨v.property.1.restrict hopen hR, fun x hx => v.property.2 x (hR hx)⟩
    exact iInf_le (fun w : Internal.pointwiseMajorants p A R ψ => w.val y) ⟨v.val, hv⟩
  intro z
  change lowerRegularization R (Internal.pointwiseReduction p A R ψ) z.val ≤
    lowerRegularization U (Internal.pointwiseReduction p A U ψ) z.val
  exact (lowerRegularization_mono_on R _ _ (fun y _ => hpoint y) z.val).trans
    (lowerRegularization_mono_domain R U _ hR z.val)

private theorem capacity_locally_bounded {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {a : ℝ} (hu : ∀ z ∈ U, u z ∈ Icc 0 a) :
    Internal.locallyBoundedValues U u := by
  intro z _
  refine ⟨a, (mem_of_superset self_mem_nhdsWithin fun y hy => ?_)⟩
  change |u y| ≤ a
  rw [abs_of_nonneg (hu y hy).1]
  exact (hu y hy).2

theorem _root_.PParabolic.Coefficient.Internal.capacity_locallyBounded {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {a : ℝ} (hu : ∀ z ∈ U, u z ∈ Icc 0 a) :
    Internal.locallyBoundedValues U u :=
  capacity_locally_bounded hu

private theorem bounded_balayage_real_comparison (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : ReferenceDomain n) (b : ℝ) (ψ : ObstacleDatum D b) (a : ℝ) (ha : 0 ≤ a)
    (hcap : ∀ z, ψ.function z ≤ a) :
    ∃ u : (Space n × ℝ) → ℝ, (∀ z : continuation D b,
      (u z.val : EReal) = balayage p A D b ψ z ∧ u z.val ∈ Icc 0 a) ∧
      Coefficient.IsSuperparabolic p A (continuation D b) (fun z => (u z : EReal)) := by
  let U := continuation D b
  let R := Internal.pointwiseReduction p A U ψ.function
  let r := lowerRegularization U R
  let u := fun z => (r z).toReal
  have hU : IsOpen U := isOpen_continuation D b
  obtain ⟨hlsc, hminor, _⟩ := lowerRegularization_is_lsc_envelope U hU R
  let w : Internal.pointwiseMajorants p A U ψ.function :=
    ⟨fun _ => (a : EReal), (realConstants hn p hp ν Λ ν₁ A U hU a).2.1.2,
      fun z _ => ⟨EReal.coe_nonneg.mpr ha, EReal.coe_le_coe_iff.mpr (hcap z)⟩⟩
  have hbound (z) (hz : z ∈ U) : r z ∈ Icc 0 (a : EReal) :=
    ⟨balayage_nonneg p A ψ ⟨z, hz⟩, (hminor z hz).trans (iInf_le (fun v => v.val z) w)⟩
  have heq (z) (hz : z ∈ U) : (u z : EReal) = r z :=
    Internal.coe_toReal_of_mem_Icc (hbound z hz)
  have hub (z) (hz : z ∈ U) : u z ∈ Icc 0 a := by
    have hz' := hbound z hz
    rw [← heq z hz] at hz'
    exact ⟨EReal.coe_nonneg.mp hz'.1, EReal.coe_le_coe_iff.mp hz'.2⟩
  have hsuper : Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)) := by
    refine ⟨hU, ?_, fun z _ => EReal.coe_ne_bot (u z),
      fun z hz => subset_closure ⟨hz, (EReal.coe_lt_top (u z)).ne⟩, ?_⟩
    · intro z hz
      apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hlsc z hz) hz
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (heq y hy).symm
    · intro lo hi s t hlt hst hbox v hcont hweak hboundary z hz
      let Q := comparisonBox lo hi s t
      have hQU : Q ⊆ U := subset_closure.trans hbox
      have hQ : IsOpen Q := (Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
      change (v z : EReal) ≤ (u z : EReal)
      rw [heq z (hQU hz)]
      apply Analysis.Comparison.le_lowerRegularization_of_continuousOn U Q hQ hQU R v
        (hcont.mono subset_closure) _ z hz
      intro y hy
      apply le_iInf
      intro m
      apply m.property.1.2.2.2 lo hi s t hlt hst hbox v hcont hweak _ y hy
      intro x hx
      have hxU := hbox
        (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hx)
      exact (((hboundary x hx).trans_eq (heq x hxU)).trans (hminor x hxU)).trans
        (iInf_le (fun m => m.val x) m)
  exact ⟨u, fun z => ⟨heq z.val z.property, hub z.val z.property⟩, hsuper⟩

theorem _root_.PParabolic.Coefficient.Internal.boundedBalayageRealComparison
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : ReferenceDomain n) (b : ℝ) (ψ : ObstacleDatum D b) (a : ℝ) (ha : 0 ≤ a)
    (hcap : ∀ z, ψ.function z ≤ a) :
    ∃ u : (Space n × ℝ) → ℝ, (∀ z : continuation D b,
      (u z.val : EReal) = balayage p A D b ψ z ∧ u z.val ∈ Icc 0 a) ∧
      Coefficient.IsSuperparabolic p A (continuation D b) (fun z => (u z : EReal)) :=
  bounded_balayage_real_comparison hn p hp ν Λ ν₁ A D b ψ a ha hcap

set_option linter.unusedVariables false in
/-- The height-bounded reference balayage has a real weak supersolution
representative for the same coefficient field in both obstacle cases. -/
theorem compactBalayageWeak (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : ReferenceDomain n) (b : ℝ) (ψ : ObstacleDatum D b) (a : ℝ) (ha : 0 ≤ a)
    (hcap : ∀ z, ψ.function z ≤ a)
    (hψ : Continuous ψ.function ∨ ∃ d : CapacityDatum n,
      d.domain = D ∧ d.bottom = b ∧ ψ.function = d.compactSet.indicator (fun _ => d.height)) :
    ∃ u : (Space n × ℝ) → ℝ, (∀ z : continuation D b,
      (u z.val : EReal) = balayage p A D b ψ z ∧ u z.val ∈ Icc 0 a) ∧
      Coefficient.IsWeakSupersolution p A (continuation D b) u := by
  obtain ⟨u, hu, hs⟩ := bounded_balayage_real_comparison hn p hp ν Λ ν₁ A D b ψ a ha hcap
  have hb := capacity_locally_bounded (fun z hz => (hu ⟨z, hz⟩).2)
  exact ⟨u, hu, locallyBoundedSuperparabolicWeak hn p hp ν Λ ν₁ A _ (isOpen_continuation D b) u hb hs⟩


/-- In dimension at least two and the Wiener exponent range, the compact p-Laplace potential solves
the homogeneous equation off the compact set and has zero reference values. The finite-cylinder
potential tends to zero at parabolic boundary points outside the compact set. -/
theorem prototypeCompactPotentialBoundary (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    (∃ u : (Space n × ℝ) → ℝ,
      (∀ z : continuation d.domain d.bottom,
        (u z.val : EReal) = Internal.continuationReduction p (pLaplace p) d z) ∧
      Coefficient.IsWeakSolution p (pLaplace p)
        (continuation d.domain d.bottom \ d.compactSet) u ∧
      HasZeroReferenceValues p d.domain d.bottom u) ∧
    ∀ z ∈ parabolicBoundary d.domain.carrier d.bottom d.top, z ∉ d.compactSet →
      Tendsto (Internal.cylinderReduction p (pLaplace p) d)
        (comap Subtype.val (𝓝[cylinder d.toReferenceCylinder] z)) (𝓝 0) := by
  let e := d.toSolverDatum
  obtain ⟨_, _, u, hu, _, _, _, _, hzero, ⟨ε, hε, hstrip⟩, _, hoff, _⟩ :=
    GeneralReference.compactObstacle_support_and_continuation_tail hn p hp e
  have huRay (z : continuation d.domain d.bottom) :
      (u z.val : EReal) = Internal.continuationReduction p (pLaplace p) d z := by
    rw [← continuationReductionOnLipschitz_toSolverDatum, Internal.continuationReductionOnLipschitz,
      balayage_pLaplace]
    exact hu z
  have hopen : IsOpen (continuation d.domain d.bottom \ d.compactSet) :=
    (isOpen_continuation _ _).sdiff d.isCompact.isClosed
  refine ⟨⟨u, huRay, (isWeakSolution_pLaplace_of_isOpen hopen).2 hoff.2,
    (hasZeroReferenceValues_iff_legacy p d.domain
      (smoothBoundary_hasLipschitzBoundary d.domain) d.bottom u).2 hzero⟩, ?_⟩
  obtain ⟨v, hv, hside⟩ :=
    GeneralReference.balayage_lateral_limit hn p hp e.domain e.bottom
      (GeneralReference.compactObstacle e)
  intro z hz _
  have hbottom (ht : z.2 = d.bottom) :
      Tendsto u (𝓝[continuation d.domain d.bottom] z) (𝓝 0) := by
    have htime : ∀ᶠ y : Space n × ℝ in 𝓝[continuation d.domain d.bottom] z,
        y.2 < d.bottom + ε := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply (isOpen_Iio.preimage continuous_snd).mem_nhds
      change z.2 < d.bottom + ε
      rw [ht]
      exact lt_add_of_pos_right d.bottom hε
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, htime] with y hy hyt
    exact (hstrip y ⟨hy.1, hy.2, hyt⟩).symm
  have hlim : Tendsto u (𝓝[continuation d.domain d.bottom] z) (𝓝 0) := by
    rcases hz with hz | hz
    · exact hbottom (mem_singleton_iff.mp hz.2)
    rcases eq_or_lt_of_le hz.2.1 with ht | ht
    · exact hbottom ht.symm
    have hlat : Tendsto v (𝓝[continuation d.domain d.bottom] z) (𝓝 0) :=
      hside z.1 hz.1 z.2 ht
    apply hlat.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact EReal.coe_injective ((hv ⟨y, hy⟩).trans (hu ⟨y, hy⟩).symm)
  have hlimCylinder := hlim.mono_left
    (nhdsWithin_mono z (cylinder_subset_continuation d.toReferenceCylinder))
  have hval : Tendsto (Subtype.val : cylinder d.toReferenceCylinder → Space n × ℝ)
      (comap Subtype.val (𝓝[cylinder d.toReferenceCylinder] z))
      (𝓝[cylinder d.toReferenceCylinder] z) := map_comap_le
  have hcoe : Tendsto (fun r : ℝ => (r : EReal)) (𝓝 0) (𝓝 0) := by
    have h := (continuous_coe_real_ereal.continuousAt (x := (0 : ℝ))).tendsto
    rwa [EReal.coe_zero] at h
  exact (hcoe.comp (hlimCylinder.comp hval)).congr fun y =>
    huRay (d.toReferenceCylinder.rayInclusion y)

end PParabolic.Coefficient.Internal

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative testTimeDerivative_mul)
open Equation.Internal.LocalEnergy.Weak
  (memLp_testSpatialGradient memLp_testTimeDerivative)
open Analysis.Internal.PotentialTheory (exists_smoothTest_cutoff)

variable {n : ℕ}

private theorem test_spatial_gradient_mul (χ φ : Space n × ℝ → ℝ)
    (hχ : ContDiff ℝ (∞ : ℕ∞ω) χ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (z : Space n × ℝ) :
    testSpatialGradient (χ * φ) z =
      φ z • testSpatialGradient χ z + χ z • testSpatialGradient φ z := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (χ * φ) z (FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul (hχ.differentiable (by simp) z) (hφ.differentiable (by simp) z)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, testSpatialGradient, HilbertVec.ofVec]
  exact add_comm _ _

private theorem memLp_of_support_subset {E : Type*} [NormedAddCommGroup E]
    {F : Space n × ℝ → E} {r : ℝ≥0∞} {S : Set (Space n × ℝ)}
    (hS : MeasurableSet S) (hF : MemLp F r (volume.restrict S))
    (hfS : Function.support F ⊆ S) : MemLp F r volume := by
  rw [← indicator_eq_self.mpr hfS]
  exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hF

/-- A smooth cutoff equal to one on the support of the given measure retains
the original Radon source and adds only a compactly supported dual forcing. -/
private theorem cutoff_riesz_residual (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {μ : Measure U} (hμ : IsRieszMeasureWith p A U u G μ)
    (M : ℝ) (hu : ∀ z ∈ U, |u z| ≤ M) (χ : Analysis.smoothTestSubmodule U)
    (hχμ : ∀ᵐ z ∂μ, χ.val z.val = 1) :
    let w : Space n × ℝ → ℝ := fun z => χ.val z * u z
    let F : Space n × ℝ → HilbertVec n := fun z => χ.val z • A z (G z)
    let f : Space n × ℝ → ℝ :=
      fun z => u z * testTimeDerivative χ.val z - inner ℝ (A z (G z)) (testSpatialGradient χ.val z)
    MemLp w p.q volume ∧ MemLp F p.dual.q volume ∧ MemLp f p.dual.q volume ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        (∫ z in U, -w z * testTimeDerivative φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z)) =
          (∫ z : U, φ.val z.val ∂μ) + ∫ z in U, f z * φ.val z := by
  dsimp only
  let S := tsupport χ.val
  have hSU : S ⊆ U := χ.property.2.2
  have hcS : IsCompact S := χ.property.2.1
  have hmS : MeasurableSet S := (isClosed_tsupport χ.val).measurableSet
  let μS : Measure (Space n × ℝ) := volume.restrict S
  let : IsFiniteMeasure μS := isFiniteMeasure_restrict.mpr hcS.measure_lt_top.ne
  obtain ⟨huS, hGS⟩ := hμ.1.rawEnergy.memLp_compact hμ.1.isOpen hcS hSU
  have hFS := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hGS
  have hχS : MemLp χ.val ∞ μS := χ.property.1.continuous.memLp_of_hasCompactSupport χ.property.2.1
  have hwt : MemLp (fun z => χ.val z * u z) p.q μS := hχS.mul huS
  have hFt : MemLp (fun z => χ.val z • A z (G z)) p.dual.q μS := hχS.smul hFS
  have huTop : MemLp u ∞ μS := MemLp.of_bound huS.aestronglyMeasurable M
    ((ae_restrict_mem hmS).mono fun z hz => by simpa only [Real.norm_eq_abs] using hu z (hSU hz))
  have hdχ := memLp_testTimeDerivative χ.property.1 χ.property.2.1 p.dual.q μS
  have hgχ := memLp_testSpatialGradient χ.property.1 χ.property.2.1 ∞ μS
  have htime : MemLp (fun z => u z * testTimeDerivative χ.val z) p.dual.q μS := huTop.mul hdχ
  have hspace : MemLp (fun z => inner ℝ (A z (G z)) (testSpatialGradient χ.val z)) p.dual.q μS :=
    (hFS.norm.mul hgχ.norm).mono (hFS.aestronglyMeasurable.inner hgχ.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        simpa only [Pi.mul_apply, norm_mul, norm_norm, mul_comm] using
          norm_inner_le_norm (𝕜 := ℝ) (A z (G z)) (testSpatialGradient χ.val z))
  have hχzero (z : Space n × ℝ) (hz : z ∉ S) : χ.val z = 0 :=
    image_eq_zero_of_notMem_tsupport hz
  have hdzero (z : Space n × ℝ) (hz : z ∉ S) : testTimeDerivative χ.val z = 0 := by
    rw [testTimeDerivative, fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hgzero (z : Space n × ℝ) (hz : z ∉ S) : testSpatialGradient χ.val z = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ χ.val z (FunctionSpaces.Internal.basisVec i, 0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hw := memLp_of_support_subset hmS hwt (fun z hz => by
    by_contra hn
    exact hz (by simp [hχzero z hn]))
  have hF := memLp_of_support_subset hmS hFt (fun z hz => by
    by_contra hn
    exact hz (by simp [hχzero z hn]))
  have hf := memLp_of_support_subset hmS (htime.sub hspace) (fun z hz => by
    by_contra hn
    exact hz (by simp [Pi.sub_apply, hdzero z hn, hgzero z hn]))
  refine ⟨hw, hF, hf, ?_⟩
  intro φ
  let φχ : Analysis.smoothTestSubmodule U :=
    ⟨χ.val * φ.val, χ.property.1.mul φ.property.1,
      χ.property.2.1.mul_right, tsupport_mul_subset_left.trans hSU⟩
  let L : Space n × ℝ → ℝ := fun z => weakIntegrand A u G φχ.val z
  let R : Space n × ℝ → ℝ := fun z =>
    (u z * testTimeDerivative χ.val z - inner ℝ (A z (G z)) (testSpatialGradient χ.val z)) * φ.val z
  have hL : Integrable L (volume.restrict U) := hμ.1.integrableTests φχ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hφ : MemLp φ.val p.q volume :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  have hR : Integrable R (volume.restrict U) := (hφ.integrable_mul hf).restrict.congr (ae_of_all _ fun z => mul_comm _ _)
  have hsource : (∫ z : U, φχ.val z.val ∂μ) = ∫ z : U, φ.val z.val ∂μ := by
    apply integral_congr_ae
    filter_upwards [hχμ] with z hz
    change χ.val z.val * φ.val z.val = φ.val z.val
    rw [hz, one_mul]
  have hprod (z : Space n × ℝ) :
      -(χ.val z * u z) * testTimeDerivative φ.val z +
        inner ℝ (χ.val z • A z (G z)) (testSpatialGradient φ.val z) = L z + R z := by
    simp only [L, R, φχ, weakIntegrand, testTimeDerivative_mul _ _ χ.property.1 φ.property.1,
      test_spatial_gradient_mul _ _ χ.property.1 φ.property.1, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hprod]
  rw [integral_add hL hR, hμ.2.2.2 φχ, hsource]

end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology


namespace PParabolic.Coefficient.Internal

open Equation.Internal.LocalEnergy.Weak (cappedPositiveEnergy cappedPositiveEnergy_nonneg
  cappedPositiveEnergy_le_quadratic)

open FunctionSpaces (spatialMeasure)
open FunctionSpaces.Evolution (HPath Time timeMeasure initialTime)
open Equation.LocalEnergy.Weak
  (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient SignedCapDistribution
    BottomCapAverage bottomCapAverage_of_zero_initial_path)
open Equation.Internal.LocalEnergy.Weak
  (ae_timeMeasure_iff ae_spatial_sections cappedPositivePart hasEnergyOn_of_profile)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp backwardDifference_forced_residual)

/-- The time-regularized capped test used for smooth penalty comparison also applies to an ordered difference residual. -/
private theorem signed_cap_of_residual {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T k : ℝ} (hbT : b < T) (hk : 0 < k)
    (Q : Space n × ℝ → ℝ) (G F : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hE : HasEnergyOn p D b T Q G)
    (hF : MemLp F p.dual.q (cylinderMeasure D b T))
    (hf : MemLp f p.dual.q (cylinderMeasure D b T))
    (z : Time b T → FunctionSpaces.DirichletSpace hn p hD hDb)
    (hs : ∀ᵐ t ∂timeMeasure b T,
      ((z t).scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => max (Q (x,t.val)) 0) ∧
      ((z t).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then G (x,t.val) else 0))
    (hweak : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * testTimeDerivative φ.val y +
        (∑ i, F y i * testSpatialGradient φ.val y i) - f y * φ.val y
        ∂cylinderMeasure D b T) ≤ 0) :
    SignedCapDistribution D b T k Q G F f := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hQ0 := sourceTimeExtension_memLp Q hE.value_memLp
  have hQ1 : Integrable (sourceTimeExtension b T Q) ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp
      (sourceTimeExtension_memLp Q (hE.value_memLp.mono_exponent p.q_one_lt.le))
  have hF0 (i : Fin n) := sourceTimeExtension_memLp (fun y => F y i) (hF.eval_piLp i)
  have hf0 := sourceTimeExtension_memLp f hf
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual
    Q (fun i y => F y i) f hweak
  exact PParabolic.Comparison.Energy.signedCapDistribution_of_backward_residual
    hn p hD hDb hbT hk Q G F f hE hF hf z hs fun _ hh φ hφ =>
      backwardDifference_forced_residual p (sourceTimeExtension b T Q)
        (fun i => sourceTimeExtension b T (fun y => F y i)) (sourceTimeExtension b T f)
        hQ0 hQ1 hF0 hf0 hr hh φ hφ

/-- Comparison of finite-energy pairs with ordered signed residuals. In the
fixed-source application the residuals agree, including their time atoms. -/
private theorem slab_order_of_residual {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbT : b < T)
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hU : HasEnergyOn p D b T u G) (hV : HasEnergyOn p D b T v H)
    (hside : HasZeroLateralProfileOn p hD (Ioo b T) u G)
    (hv0 : ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ v z)
    (hbottom : BottomCapAverage D b T 1 (fun z => u z - v z))
    (hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T),
      (∀ z, 0 ≤ φ.val z) →
      (∫ z, weakIntegrand A u G φ.val z ∂cylinderMeasure D b T) ≤
        ∫ z, weakIntegrand A v H φ.val z ∂cylinderMeasure D b T) :
    ∀ᵐ z ∂cylinderMeasure D b T, u z ≤ v z := by
  let μ := cylinderMeasure D b T
  have hμ : μ = volume.restrict (spaceTimeCylinder D b T) :=
    Measure.prod_restrict D (Ioo b T)
  have hμle : μ ≤ volume := hμ ▸ Measure.restrict_le_self
  let Q : Space n × ℝ → ℝ := fun y => u y - v y
  let GQ : Space n × ℝ → HilbertVec n := fun y => G y - H y
  let F : Space n × ℝ → HilbertVec n := fun y => A y (G y) - A y (H y)
  have hQ := HasEnergyOn.Internal.sub_value_gradient hD hDb hU hV
  have hF : MemLp F p.dual.q μ := (memLp_flux p A hμle hU.gradient_memLp (ν := ν) (Λ := Λ)).sub
    (memLp_flux p A hμle hV.gradient_memLp (ν := ν) (Λ := Λ))
  have hVs := ae_timeMeasure_iff.mpr (ae_spatial_sections hv0)
  obtain ⟨zu, _, hzu⟩ := hside
  obtain ⟨zv, _, hzv⟩ := HasEnergyOn.Internal.exists_profile hD hDb hV
  let ZU : Time b T → FunctionSpaces.DirichletSpace hn p hD hDb :=
    fun t => FunctionSpaces.DirichletSpace.fromClass (zu t.val)
  let ZV : Time b T → Sobolev p hD := fun t => zv t.val
  have hzu' : ∀ᵐ t ∂timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] (ZU t).scalarLp ∧
      (fun x => G (x,t.val)) =ᵐ[spatialMeasure D] (ZU t).gradientLp := by
    have hs : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (fun x => u (x,t)) =ᵐ[spatialMeasure D] (zu t).val.fst ∧
        (fun x => G (x,t)) =ᵐ[spatialMeasure D] (zu t).val.snd :=
      hzu.mono fun _ ht => ⟨ht.1.symm, ht.2.symm⟩
    exact ae_timeMeasure_iff.mpr hs
  have hzv' : ∀ᵐ t ∂timeMeasure b T,
      ((ZV t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((ZV t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => H (x,t.val)) :=
    ae_timeMeasure_iff.mpr hzv
  have hVnonneg : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (ZV t).val.fst x := by
    filter_upwards [hzv', hVs] with t ht hs
    filter_upwards [ht.1, hs] with x hx hVx
    rwa [hx]
  obtain ⟨z, hz⟩ :=
    PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
      hU hV ZU ZV hzu' hzv' hVnonneg
  have hres' : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * testTimeDerivative φ.val y +
        (∑ i, F y i * testSpatialGradient φ.val y i) - (0 : ℝ) * φ.val y ∂μ) ≤ 0 := by
    intro φ hφ
    have hsplit (y : Space n × ℝ) :
        -Q y * testTimeDerivative φ.val y + (∑ i, F y i * testSpatialGradient φ.val y i) -
          (0 : ℝ) * φ.val y =
        weakIntegrand A u G φ.val y - weakIntegrand A v H φ.val y := by
      have hinner : ∑ i, F y i * testSpatialGradient φ.val y i =
          inner ℝ (F y) (testSpatialGradient φ.val y) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hinner]
      simp only [Q, F, weakIntegrand, inner_sub_left]
      ring
    simp_rw [hsplit]
    rw [integral_sub
      (integrable_weakIntegrand_on_cylinder (ν := ν) (Λ := Λ) (A := A) hU φ)
      (integrable_weakIntegrand_on_cylinder (ν := ν) (Λ := Λ) (A := A) hV φ)]
    exact sub_nonpos.mpr (hres φ hφ)
  have hdist := signed_cap_of_residual hn p hD hDb hbT (by norm_num : 0 < (1 : ℝ))
      Q GQ F 0 hQ hF MemLp.zero z hz hres'
  have hflux : ∀ᵐ y ∂μ, 0 ≤ inner ℝ (F y) (if 0 < Q y ∧ Q y < 1 then GQ y else 0) := by
    filter_upwards [ae_mono hμle hA.strictMono] with y hy
    split
    · by_cases h : G y = H y
      · simp [F, GQ, h]
      · exact (hy (G y) (H y) h).le
    · simp
  exact (Equation.LocalEnergy.Weak.ae_nonpos_of_signedCapDistribution D hbT
    (by norm_num : 0 < (1 : ℝ)) Q GQ F 0 hdist hbottom (by simp) hflux).mono
      (fun _ hz => sub_nonpos.mp hz)

/-- Two solutions with a common Radon source compare on a slab once the smaller
candidate has the zero-lateral profile and the ordered initial average. -/
private theorem slab_order_of_same_riesz_measure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbT : b < T)
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    {μ : Measure (spaceTimeCylinder D b T)}
    (hu : IsRieszMeasureWith p A (spaceTimeCylinder D b T) u G μ)
    (hv : IsRieszMeasureWith p A (spaceTimeCylinder D b T) v H μ)
    (hU : HasEnergyOn p D b T u G) (hV : HasEnergyOn p D b T v H)
    (hside : HasZeroLateralProfileOn p hD (Ioo b T) u G)
    (hv0 : ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ v z)
    (hbottom : BottomCapAverage D b T 1 (fun z => u z - v z)) :
    ∀ᵐ z ∂cylinderMeasure D b T, u z ≤ v z := by
  apply slab_order_of_residual hn p (ν := ν) (Λ := Λ) A hD hDb hbT hU hV hside hv0 hbottom
  intro φ _
  rw [show cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) from
    Measure.prod_restrict D (Ioo b T), hu.2.2.2 φ, hv.2.2.2 φ]

/-- The nonnegative Riesz source gives positivity via the reflected capped test,
including when the measure has time atoms. -/
private theorem slab_nonneg_of_riesz {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbT : b < T)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {μ : Measure (spaceTimeCylinder D b T)}
    (hu : IsRieszMeasureWith p A (spaceTimeCylinder D b T) u G μ)
    (hU : HasEnergyOn p D b T u G)
    (hside : HasZeroLateralProfileOn p hD (Ioo b T) u G)
    (hbottom : BottomCapAverage D b T 1 (fun z => -u z)) :
    ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ u z := by
  have hnegSide : HasZeroLateralProfileOn p hD (Ioo b T) (-u) (-G) := by
    obtain ⟨w, hw, hrep⟩ := hside
    refine ⟨fun t => -w t, hw.neg, ?_⟩
    filter_upwards [hrep] with t ht
    exact ⟨(Lp.coeFn_neg (w t).val.fst).trans (ht.1.fun_comp Neg.neg),
      (Lp.coeFn_neg (w t).val.snd).trans (ht.2.fun_comp Neg.neg)⟩
  have hnegU : HasEnergyOn p D b T (-u) (-G) :=
    HasEnergyOn.Internal.neg_value_gradient hU
  have hzeroU : HasEnergyOn p D b T (fun _ => 0) (fun _ => 0) :=
    Equation.Internal.Comparison.constant_energy p hDb b T 0
  have hbottom' : BottomCapAverage D b T 1 (fun z => -u z - 0) := by
    simpa only [sub_zero] using hbottom
  have h : ∀ᵐ z ∂cylinderMeasure D b T, (-u) z ≤ (0 : ℝ) := by
    apply slab_order_of_residual hn p (ν := ν) (Λ := Λ) A hD hDb hbT
      hnegU hzeroU hnegSide (by simp) hbottom'
    intro φ hφ
    rw [show cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) from
      Measure.prod_restrict D (Ioo b T)]
    have hpos := hu.to_weakSupersolution.2 φ hφ
    have hz : (∫ z in spaceTimeCylinder D b T,
        weakIntegrand A (fun _ => 0) (fun _ => 0) φ.val z) = 0 := by
      calc
        _ = ∫ _ in spaceTimeCylinder D b T, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [ae_mono Measure.restrict_le_self
            (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
          simp [weakIntegrand, hz]
        _ = _ := integral_zero _ _
    rw [integral_congr_ae (weakIntegrand_neg (p := p) (ν := ν) (Λ := Λ) φ.val)]
    change (∫ z in spaceTimeCylinder D b T, -weakIntegrand A u G φ.val z) ≤ _
    rw [integral_neg, hz]
    simpa only [Pi.zero_apply, zero_mul, integral_zero, neg_nonpos] using hpos
  exact h.mono (fun _ hz => neg_nonpos.mp hz)

/-- The full-ray zero-reference profile controls the actual Riesz gradient on
every finite slab. Gradient uniqueness identifies the Sobolev and Riesz witnesses. -/
private theorem finite_slab_of_zero_reference {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (D : ReferenceDomain n) {b T : ℝ} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} {μ : Measure (continuation D b)}
    (hu : IsRieszMeasureWith p A (continuation D b) u G μ)
    (hzero : HasZeroReferenceValues p D b u) :
    HasEnergyOn p D.carrier b T u G ∧ HasZeroLateralProfile p D (Ioo b T) u G := by
  let S := spaceTimeCylinder D.carrier b T
  have hS : S ⊆ continuation D b := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hSt : Ioo b T ⊆ Ioi b := fun _ ht => ht.1
  have hμ : cylinderMeasure D.carrier b T = volume.restrict S :=
    Measure.prod_restrict D.carrier (Ioo b T)
  obtain ⟨hm, ⟨w, hw, hval⟩, _⟩ := hzero
  have hwS := hw.mono_measure (Measure.restrict_mono_set _ hSt)
  have hvalS : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        fun x => u (x,t) := ae_mono (Measure.restrict_mono_set _ hSt) hval
  let incl := FunctionSpaces.ZeroTraceClass.toSobolev p D.isOpen
  let W (t : ℝ) := incl (w t)
  have hW := incl.toContinuousLinearMap.comp_memLp' hwS
  have hWt := Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hW
  obtain ⟨_, K, _, hK, hrep, _⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p D.isOpen b T (fun t => W t.val) hWt.aestronglyMeasurable
  let i : Space n × Time b T → Space n × ℝ := fun z => (z.1,z.2.val)
  have hi : MeasurableEmbedding i := MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo)
  obtain ⟨L, hL, hLK⟩ := hi.exists_measurable_extend hK.measurable (fun _ => ⟨0⟩)
  have hLt : ∀ᵐ t ∂timeMeasure b T,
      ((W t.val).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => L (x,t.val) := by
    filter_upwards [hrep] with t ht
    filter_upwards [ht.2.1] with x hx
    exact hx.trans (congrFun hLK (x,t)).symm
  have hLrep : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((W t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => L (x,t) := ae_timeMeasure_iff.mp hLt
  have hmS : AEStronglyMeasurable u (cylinderMeasure D.carrier b T) :=
    hμ.symm ▸ hm.mono_measure (Measure.restrict_mono_set _ hS)
  have hEL : HasEnergyOn p D.carrier b T u L :=
    hasEnergyOn_of_profile D.isOpen D.isBounded W hW hmS hL.aestronglyMeasurable
      ((hvalS.and hLrep).mono fun _ ht => ⟨ht.1, ht.2⟩)
  have hcoh := (HasEnergyOn.Internal.toLocalEnergy hEL).open_carriers.2
  have hGL := (hu.1.restrict (D.isOpen.prod isOpen_Ioo) hS).gradient_ae_eq hcoh
  have hLG : L =ᵐ[cylinderMeasure D.carrier b T] G := hμ.symm ▸ hGL.symm
  refine ⟨HasEnergyOn.Internal.congr_ae hEL EventuallyEq.rfl hLG, w, hwS, ?_⟩
  filter_upwards [hvalS, hLrep, ae_spatial_sections hLG] with t hvt hLt hGt
  exact ⟨hvt, hLt.trans hGt⟩

private theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

private theorem bottom_cap_average_of_initial_limit {n : ℕ} (D : ReferenceDomain n)
    {b T k : ℝ} (hbT : b < T) (hk : 0 ≤ k) {u Q : Space n × ℝ → ℝ}
    (hinit : Tendsto (fun δ : {δ : ℝ // 0 < δ} =>
      positiveInitialSquareAverage D.carrier b u δ δ.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (hcompare : ∀ᵐ z ∂cylinderMeasure D.carrier b T, max (Q z) 0 ≤ |u z|) :
    BottomCapAverage D.carrier b T k Q := by
  let F : Filter ℝ := 𝓝[>] (0 : ℝ)
  let f (δ : ℝ) := initialSquareAverage D.carrier b u δ
  have hf : Tendsto f F (𝓝 0) := by
    have hrange : range (Subtype.val : {δ : ℝ // 0 < δ} → ℝ) ∈ F := by
      change range (Subtype.val : Ioi (0 : ℝ) → ℝ) ∈ 𝓝[>] 0
      rw [Subtype.range_coe]
      exact self_mem_nhdsWithin
    have h := hinit
    change Tendsto (f ∘ Subtype.val) (comap Subtype.val F) (𝓝 0) at h
    rwa [← tendsto_map'_iff, map_comap_of_mem hrange] at h
  have hftop : ∀ᶠ δ in F, f δ < ⊤ := hf.eventually_lt_const (by simp)
  have hfreal : Tendsto (fun δ => (f δ).toReal) F (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
  unfold BottomCapAverage
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfreal
  · filter_upwards [show Ioi (0 : ℝ) ∈ F from self_mem_nhdsWithin] with δ hδ
    exact mul_nonneg (inv_nonneg.mpr hδ.le)
      (integral_nonneg (fun _ => integral_nonneg (fun _ => cappedPositiveEnergy_nonneg hk _)))
  · have hδT : ∀ᶠ δ in F, δ < T - b :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio (T - b) from sub_pos.mpr hbT))
    filter_upwards [hδT, hftop, show Ioi (0 : ℝ) ∈ F from self_mem_nhdsWithin] with δ hδT ht hδ
    have hδ' : 0 < δ := hδ
    have hsub : Ioo b (b + δ) ⊆ Ioo b T :=
      fun _ hs => ⟨hs.1, hs.2.trans (by linarith only [hδT])⟩
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
    let E (t : ℝ) := ∫ x in D.carrier, cappedPositiveEnergy k (Q (x,t))
    have hE (t : ℝ) : 0 ≤ E t := integral_nonneg (fun _ => cappedPositiveEnergy_nonneg hk _)
    have hnonneg : 0 ≤ δ⁻¹ * ∫ t in Ioo b (b + δ), E t :=
      mul_nonneg (inv_nonneg.mpr hδ'.le) (integral_nonneg hE)
    have hbound : ENNReal.ofReal (δ⁻¹ * ∫ t in Ioo b (b + δ), E t) ≤ f δ := by
      change ENNReal.ofReal (δ⁻¹ * ∫ t in Ioo b (b + δ), E t) ≤
        (ENNReal.ofReal δ)⁻¹ * ∫⁻ t in Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((u (x,t)) ^ 2)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hδ'.le), ENNReal.ofReal_inv_of_pos hδ']
      refine mul_le_mul' le_rfl ((ofReal_integral_le_lintegral hE).trans ?_)
      apply lintegral_mono_ae
      filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) (ae_spatial_sections hcompare)] with t ht
      refine (ofReal_integral_le_lintegral (fun _ => cappedPositiveEnergy_nonneg hk _)).trans ?_
      apply lintegral_mono_ae
      filter_upwards [ht] with x hx
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (le_max_right (Q (x,t)) 0) hx 2
      rw [sq_abs] at h
      exact (cappedPositiveEnergy_le_quadratic hk _).trans
        ((div_le_self (sq_nonneg _) (by norm_num)).trans h)
    simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ht.ne hbound

/-- The averaged reference trace bounds the initial capped comparison term. -/
private theorem bottom_cap_average_of_zero_reference {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T k : ℝ} (hbT : b < T) (hk : 0 ≤ k) {u Q : Space n × ℝ → ℝ}
    (hzero : HasZeroReferenceValues p D b u)
    (hcompare : ∀ z ∈ continuation D b, max (Q z) 0 ≤ |u z|) :
    BottomCapAverage D.carrier b T k Q := by
  apply bottom_cap_average_of_initial_limit D hbT hk hzero.2.2
  rw [show cylinderMeasure D.carrier b T = volume.restrict (spaceTimeCylinder D.carrier b T)
    from Measure.prod_restrict _ _]
  have hS : MeasurableSet (spaceTimeCylinder D.carrier b T) :=
    D.isOpen.measurableSet.prod measurableSet_Ioo
  exact (ae_restrict_mem hS).mono (fun z hz => hcompare z ⟨hz.1, hz.2.1⟩)

/-- The measured source cancels on each finite slab. Only the existence of the
smaller zero-reference realization is needed to invoke the ray comparison. -/
private theorem ray_order_of_same_riesz_measure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D₁ D₂ : ReferenceDomain n} {b₁ b₂ : ℝ}
    (hR : continuation D₁ b₁ ⊆ continuation D₂ b₂)
    {μ : Measure (continuation D₂ b₂)} {u v : Space n × ℝ → ℝ}
    (hu : IsRieszMeasure p A (continuation D₂ b₂) u μ)
    (hv : IsRieszMeasure p A (continuation D₁ b₁) v (μ.comap (Set.inclusion hR)))
    (huData : HasZeroReferenceValues p D₂ b₂ u)
    (hvData : HasZeroReferenceValues p D₁ b₁ v)
    (hu0 : ∀ z ∈ continuation D₂ b₂, 0 ≤ u z) :
    ∀ᵐ z ∂volume.restrict (continuation D₁ b₁), 0 ≤ v z ∧ v z ≤ u z := by
  obtain ⟨G, hG⟩ := hu
  obtain ⟨H, hH⟩ := hv
  have hnonempty : (continuation D₁ b₁).Nonempty :=
    D₁.isConnected.nonempty.prod nonempty_Ioi
  obtain ⟨hD, ht⟩ := (prod_subset_prod_iff' hnonempty).mp hR
  let T (j : ℕ) := b₁ + ((j : ℝ) + 1)
  let S (j : ℕ) := spaceTimeCylinder D₁.carrier b₁ (T j)
  have hund : (⋃ j, S j) = continuation D₁ b₁ := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hz⟩
      exact ⟨hz.1, hz.2.1⟩
    · intro hz
      obtain ⟨j, hj⟩ := exists_nat_gt (z.2 - b₁)
      exact mem_iUnion.mpr ⟨j, hz.1, hz.2, by dsimp [T]; linarith only [hj]⟩
  rw [← hund, ae_restrict_iUnion_iff]
  intro j
  have hbT : b₁ < T j := lt_add_of_pos_right _ (by positivity)
  have hS : S j ⊆ continuation D₁ b₁ := fun _ hz => ⟨hz.1, hz.2.1⟩
  have ho : IsOpen (S j) := D₁.isOpen.prod isOpen_Ioo
  have hμ : cylinderMeasure D₁.carrier b₁ (T j) = volume.restrict (S j) :=
    Measure.prod_restrict _ _
  rw [← hμ]
  obtain ⟨hVE, hVside⟩ := finite_slab_of_zero_reference p A D₁ (T := T j) hH hvData
  have hUE := (finite_slab_of_zero_reference p A D₂ (T := T j) hG huData).1
  have hUE' : HasEnergyOn p D₁.carrier b₁ (T j) u G :=
    HasEnergyOn.Internal.restrict hUE hD (fun _ hz => ⟨ht hz.1, hz.2⟩)
  have hV := hH.restrict ho hS
  have hU := (hG.restrict (isOpen_continuation D₁ b₁) hR).restrict ho hS
  have hnonnegU : ∀ᵐ z ∂cylinderMeasure D₁.carrier b₁ (T j), 0 ≤ u z := by
    rw [hμ]
    exact (ae_restrict_mem ho.measurableSet).mono fun z hz => hu0 z (hR (hS hz))
  have hbot₀ := bottom_cap_average_of_zero_reference p D₁ hbT (by norm_num : 0 ≤ (1 : ℝ))
    hvData (Q := fun z => -v z) (fun z _ => max_le (neg_le_abs _) (abs_nonneg _))
  have hbot₁ := bottom_cap_average_of_zero_reference p D₁ hbT (by norm_num : 0 ≤ (1 : ℝ))
    hvData (Q := fun z => v z - u z) (fun z hz =>
      max_le ((sub_le_self _ (hu0 z (hR hz))).trans (le_abs_self _)) (abs_nonneg _))
  exact (slab_nonneg_of_riesz hn p (ν := ν) (Λ := Λ) A D₁.isOpen D₁.isBounded
    hbT hV hVE hVside hbot₀).and
    (slab_order_of_same_riesz_measure hn p (ν := ν) (Λ := Λ) A D₁.isOpen D₁.isBounded
      hbT hV hU hVE hUE' hVside hnonnegU hbot₁)

variable {n : ℕ}

private theorem continuation_subset_of_cylinder_subset {Q₁ Q₂ : ReferenceCylinder n}
    (hQ : cylinder Q₁ ⊆ cylinder Q₂) :
    continuation Q₁.domain Q₁.bottom ⊆ continuation Q₂.domain Q₂.bottom := by
  have hxIncl : Q₁.domain.carrier ⊆ Q₂.domain.carrier := by
    intro x hx
    have hmid : (Q₁.bottom + Q₁.top) / 2 ∈ Ioo Q₁.bottom Q₁.top := by
      constructor <;> linarith [Q₁.bottom_lt_top]
    exact (hQ (show (x, _) ∈ cylinder Q₁ from ⟨hx, hmid⟩)).1
  obtain ⟨x, hx⟩ := Q₁.domain.isConnected.nonempty
  have hb : Q₂.bottom ≤ Q₁.bottom := by
    by_contra! h
    let t := (Q₁.bottom + min Q₂.bottom Q₁.top) / 2
    have ht : t ∈ Ioo Q₁.bottom (min Q₂.bottom Q₁.top) := by
      have hlt : Q₁.bottom < min Q₂.bottom Q₁.top := lt_min h Q₁.bottom_lt_top
      constructor <;> dsimp [t] <;> linarith
    have hzt : (x, t) ∈ cylinder Q₁ := ⟨hx, ht.1, ht.2.trans_le (min_le_right _ _)⟩
    exact (not_lt_of_ge (ht.2.le.trans (min_le_left _ _))) (hQ hzt).2.1
  intro z hz
  exact ⟨hxIncl hz.1, hb.trans_lt hz.2⟩

private theorem fixed_source_pointwise_of_ae {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (continuation d.domain d.bottom)}
    {u w : Space n × ℝ → ℝ}
    (hμ : IsRieszMeasure p A (continuation d.domain d.bottom) w μ)
    (hzero : HasZeroReferenceValues p d.domain d.bottom w)
    (hu : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
    (horder : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ w z ∧ w z ≤ u z) :
    ∃ v : Space n × ℝ → ℝ, IsRieszMeasure p A (continuation d.domain d.bottom) v μ ∧
      HasZeroReferenceValues p d.domain d.bottom v ∧
      ∀ z ∈ continuation d.domain d.bottom, 0 ≤ v z ∧ v z ≤ u z ∧ v z ≤ d.height := by
  let v : Space n × ℝ → ℝ := fun z => max 0 (min (w z) (u z))
  have heq : w =ᵐ[volume.restrict (continuation d.domain d.bottom)] v := by
    filter_upwards [horder] with z hz
    dsimp [v]
    rw [min_eq_left hz.2, max_eq_right hz.1]
  obtain ⟨G, hG⟩ := hμ
  let hD := smoothBoundary_hasLipschitzBoundary d.domain
  have hlegacy := hasZeroReferenceValues_iff_legacy p d.domain hD d.bottom
  have hvzero := GeneralReference.HasZeroReferenceValues.congr_ae p (d.domain.toLegacy hD)
    d.bottom w v ((hlegacy w).1 hzero) heq
  refine ⟨v, ⟨G, hG.congr_value heq⟩, (hlegacy v).2 hvzero, ?_⟩
  intro z hz
  have hle : v z ≤ u z := max_le (hu z hz).1 (min_le_right _ _)
  exact ⟨le_max_left _ _, hle, hle.trans (hu z hz).2⟩

/-- In dimension at least two, let the larger-ray solution for one structural field have zero
reference values and lie between zero and the common height. Given a zero-reference realization
of the pulled-back source on a nested reference ray, choose one lying pointwise between zero and
the larger solution. -/
private theorem fixed_source_of_zero_reference_realization (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (d₁ d₂ : CapacityDatum n)
    (hQ : cylinder d₁.toReferenceCylinder ⊆ cylinder d₂.toReferenceCylinder)
    (ha : d₁.height = d₂.height)
    (μ : Measure (continuation d₂.domain d₂.bottom)) (u : Space n × ℝ → ℝ)
    (hμ : IsRieszMeasure p A (continuation d₂.domain d₂.bottom) u μ)
    (hdata : HasZeroReferenceValues p d₂.domain d₂.bottom u)
    (hu : ∀ z ∈ continuation d₂.domain d₂.bottom, u z ∈ Icc 0 d₂.height)
    (hsolve : ∀ hR : continuation d₁.domain d₁.bottom ⊆ continuation d₂.domain d₂.bottom,
      ∃ w : Space n × ℝ → ℝ, IsRieszMeasure p A (continuation d₁.domain d₁.bottom)
        w (μ.comap (Set.inclusion hR)) ∧ HasZeroReferenceValues p d₁.domain d₁.bottom w) :
    ∃ hR : continuation d₁.domain d₁.bottom ⊆ continuation d₂.domain d₂.bottom,
      ∃ v : Space n × ℝ → ℝ, IsRieszMeasure p A (continuation d₁.domain d₁.bottom)
        v (μ.comap (Set.inclusion hR)) ∧ HasZeroReferenceValues p d₁.domain d₁.bottom v ∧
        ∀ z ∈ continuation d₁.domain d₁.bottom, 0 ≤ v z ∧ v z ≤ u z ∧ v z ≤ d₁.height := by
  have hR := continuation_subset_of_cylinder_subset hQ
  obtain ⟨w, hw, hwData⟩ := hsolve hR
  have horder := ray_order_of_same_riesz_measure hn p (ν := ν) (Λ := Λ) A hR hμ hw hdata hwData
    (fun z hz => (hu z hz).1)
  exact ⟨hR, fixed_source_pointwise_of_ae (d := d₁) hw hwData
    (fun z hz => ha ▸ hu z (hR hz)) horder⟩

end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (DirichletSpace spatialMeasure smoothSpatialGradient)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffMultiplier cutoffElement_value_ae cutoffElement_gradient_ae)
open Equation.LocalEnergy.Weak (HasEnergyOn)

variable {n : ℕ}

private theorem profile_smul_ae {p : Exponent} {D : Set (Space n)} {hD : IsOpen D}
    (c : ℝ) (s : SobolevZero p hD) :
    (((c • s).val.fst : _) : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => c * s.val.fst x := by
  exact Lp.coeFn_smul c s.val.fst

private theorem gradient_smul_ae {p : Exponent} {D : Set (Space n)} {hD : IsOpen D}
    (c : ℝ) (s : SobolevZero p hD) :
    (((c • s).val.snd : _) : Space n → HilbertVec n) =ᵐ[spatialMeasure D] fun x => c • s.val.snd x := by
  exact Lp.coeFn_smul c s.val.snd

/-- A product cutoff of a full-energy pair has a zero-lateral profile with
the literal product gradient. The temporal cutoff only needs to be bounded. -/
private theorem cutoff_lift_zero_lateral_profile (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOn p D b T u G) {q : Space n → ℝ}
    (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ D)
    (θ : ℝ → ℝ) (hθ : Measurable θ) (C : ℝ) (hC : ∀ t, ‖θ t‖ ≤ C) :
    HasZeroLateralProfileOn p hD (Ioo b T)
      (fun z => (θ z.2 * q z.1) * u z)
      (fun z => θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1)) := by
  obtain ⟨z, hz, hzsec⟩ := HasEnergyOn.Internal.exists_profile hD hDb hu
  let M := cutoffMultiplier (p := p) (ho := hD) hn hDb q hq hqc hqs
  let E := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let W := fun t => E (M (z t))
  have hW : MemLp W p.q (volume.restrict (Ioo b T)) :=
    (E.toContinuousLinearMap.comp M).comp_memLp' hz
  have hWθ : MemLp (fun t => θ t • W t) p.q (volume.restrict (Ioo b T)) := by
    have hC₀ : 0 ≤ C := (norm_nonneg (θ 0)).trans (hC 0)
    refine (hW.const_smul C).mono (hθ.aestronglyMeasurable.smul hW.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hC₀]
    exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
  refine ⟨fun t => θ t • W t, hWθ, ?_⟩
  filter_upwards [hzsec] with t ht
  have hv : ((W t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => q x * (z t).val.fst x :=
    cutoffElement_value_ae hn hDb q hq hqc hqs (z t)
  have hg : ((W t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => q x • (z t).val.snd x + (z t).val.fst x • smoothSpatialGradient q x :=
    cutoffElement_gradient_ae hn hDb q hq hqc hqs (z t)
  constructor
  · filter_upwards [profile_smul_ae (θ t) (W t), hv, ht.1] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, mul_assoc]
  · filter_upwards [gradient_smul_ae (θ t) (W t), hg, ht.1, ht.2] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]

/-- The spatial and temporal projections of a compact source give an
interior product cutoff that one can also apply to Bochner slices. -/
private theorem exists_product_source_cutoff {D : Set (Space n)} (hD : IsOpen D) {b T : ℝ}
    {K : Set (Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ spaceTimeCylinder D b T) :
    ∃ (q : Space n → ℝ) (θ : ℝ → ℝ)
      (χ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T)),
      ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ D ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo b T ∧
      (∀ t, θ t ∈ Icc 0 1) ∧
      χ.val = (fun z => θ z.2 * q z.1) ∧ (∀ᶠ z in 𝓝ˢ K, χ.val z = 1) := by
  have hxD : Prod.fst '' K ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKU hz).1
  have htD : Prod.snd '' K ⊆ Ioo b T := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKU hz).2
  obtain ⟨q, hq, hqc, hqs, _, hqK⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) hD hxD
  obtain ⟨θ, hθ, hθc, hθs, hθ01, hθK⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_snd) isOpen_Ioo htD
  let χ : Space n × ℝ → ℝ := fun z => θ z.2 * q z.1
  have hbox := hqc.isCompact.prod hθc.isCompact
  have hsub : tsupport χ ⊆ tsupport q ×ˢ tsupport θ := by
    refine hbox.isClosed.closure_subset_iff.mpr (fun z hz => ?_)
    change z.1 ∈ tsupport q ∧ z.2 ∈ tsupport θ
    constructor
    · by_contra h
      exact hz (mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h))
    · by_contra h
      exact hz (mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _)
  let ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T) :=
    ⟨χ, (hθ.comp contDiff_snd).mul (hq.comp contDiff_fst),
      hbox.of_isClosed_subset isClosed_closure hsub,
      hsub.trans (Set.prod_mono hqs hθs)⟩
  refine ⟨q, θ, ψ, hq, hqc, hqs, hθ, hθc, hθs, hθ01, rfl, ?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro z hz
  have hx := continuous_fst.continuousAt.eventually
    ((eventually_nhdsSet_iff_forall.mp hqK) z.1 ⟨z, hz, rfl⟩)
  have ht := continuous_snd.continuousAt.eventually
    ((eventually_nhdsSet_iff_forall.mp hθK) z.2 ⟨z, hz, rfl⟩)
  filter_upwards [hx, ht] with y hyx hyt
  change θ y.2 * q y.1 = 1
  rw [hyt, hyx, one_mul]

/-- The compact time factor extends the lift profile by zero to the entire ray. -/
private theorem cutoff_lift_ray_profile (hn : 2 ≤ n) (p : Exponent)
    (D : ReferenceDomain n) {b T : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOn p D.carrier b T u G)
    {q : Space n → ℝ} (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q)
    (hqs : tsupport q ⊆ D.carrier) (θ : ℝ → ℝ) (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ Ioo b T) (C : ℝ) (hC : ∀ t, ‖θ t‖ ≤ C) :
    let w : Space n × ℝ → ℝ := fun z => (θ z.2 * q z.1) * u z
    let H : Space n × ℝ → HilbertVec n :=
      fun z => θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1)
    HasZeroLateralProfile p D (Ioi b) w H := by
  let w : Space n × ℝ → ℝ := fun z => (θ z.2 * q z.1) * u z
  let H : Space n × ℝ → HilbertVec n :=
    fun z => θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1)
  obtain ⟨W, hW, hsec⟩ :=
    cutoff_lift_zero_lateral_profile hn p D.isOpen D.isBounded hu hq hqc hqs θ hθ.measurable C hC
  let Wext := (Ioo b T).indicator W
  have hWext : MemLp Wext p.q (volume.restrict (Ioi b)) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hW).restrict _
  have hx : ∀ t ∉ Ioo b T, θ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => ht (hθs h))
  have hsections : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((Wext t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => w (x,t)) ∧
      ((Wext t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] (fun x => H (x,t)) := by
    have himp := (ae_restrict_iff' measurableSet_Ioo).1 hsec
    filter_upwards [ae_mono Measure.restrict_le_self himp] with t ht
    by_cases h : t ∈ Ioo b T
    · simpa only [Wext, indicator_of_mem h] using ht h
    · simp only [Wext, indicator_of_notMem h, w, H, hx t h, zero_mul, zero_smul]
      exact ⟨Lp.coeFn_zero ℝ p.q _, Lp.coeFn_zero (HilbertVec n) p.q _⟩
  exact ⟨Wext, hWext, hsections⟩

end PParabolic.Coefficient.Internal

open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (testSpatialGradient)

variable {n : ℕ}

private abbrev Point (n : ℕ) := Space n × ℝ

private noncomputable def coordDerivative (i : Fin n) (φ : Point n → ℝ) (z : Point n) : ℝ :=
  fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0)

private theorem coord_derivative_memLp (i : Fin n) (p : Exponent) {U : Set (Point n)}
    (φ : Analysis.smoothTestSubmodule U) :
    MemLp (coordDerivative i φ.val) p.q (volume.restrict U) :=
  ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (φ.property.2.1.fderiv_apply ℝ (FunctionSpaces.Internal.basisVec i, 0))

private theorem coordinate_poincare_on_slab (i : Fin n) (p : Exponent)
    {D : Set (Space n)} (hDb : Bornology.IsBounded D) (b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c),
      (eLpNorm φ.val p.q (volume.restrict (spaceTimeCylinder D b c))).toReal ≤
        C * (eLpNorm (coordDerivative i φ.val) p.q
          (volume.restrict (spaceTimeCylinder D b c))).toReal := by
  obtain ⟨R, hR, hRbound⟩ := hDb.exists_pos_norm_le
  let C := p.val * R
  have hC : 0 ≤ C := mul_nonneg p.pos.le hR.le
  refine ⟨C, hC, fun φ => ?_⟩
  let dφ := coordDerivative i φ.val
  let μ : Measure (Space n) := volume.restrict D
  let τ : Measure ℝ := volume.restrict (Ioo b c)
  have hφm : Continuous φ.val := φ.property.1.continuous
  have hdm : Continuous dφ :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs (t : ℝ) : eLpNorm (fun x => φ.val (x,t)) p.q μ ≤
      ENNReal.ofReal C * eLpNorm (fun x => dφ (x,t)) p.q μ := by
    let j : Space n → Point n := fun x => (x,t)
    let f := φ.val ∘ j
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have hfc : HasCompactSupport f := by
      apply φ.property.2.1.comp_isClosedEmbedding
      refine ⟨isEmbedding_prodMkLeft t, ?_⟩
      rw [show range j = Prod.snd ⁻¹' ({t} : Set ℝ) by
        ext z
        rcases z with ⟨x, s⟩
        simp [j, eq_comm]]
      exact isClosed_singleton.preimage continuous_snd
    have hfs : tsupport f ⊆ D := fun x hx =>
      (φ.property.2.2 (tsupport_comp_subset_preimage φ.val hj hx)).1
    have hf : ContDiff ℝ 1 f := (φ.property.1.of_le (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
    let df : Space n → ℝ := fun x => (fderiv ℝ f x) (FunctionSpaces.Internal.basisVec i)
    have hdf : df = fun x => dφ (x,t) := by
      funext x
      have h := Equation.LocalEnergy.Weak.smoothSpatialGradient_slice_eq_testSpatialGradient
        (φ.property.1.differentiable (by simp)) x t
      exact congrArg (fun v : HilbertVec n => v i) h
    have hfull := FunctionSpaces.Internal.smooth_poincare_coord hf hfc i hR.le
      (fun x hx => (norm_le_pi_norm x i).trans (hRbound x (hfs hx))) p.one_lt
    have hdfc : Continuous df := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [← eLpNorm_restrict_eq_of_support_subset hf.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans hfs),
      ← eLpNorm_restrict_eq_of_support_subset hdfc.aestronglyMeasurable
        (Wiener.deriv_support_subset hfs i)] at hfull
    have hfmem := (hf.continuous.memLp_of_hasCompactSupport (μ := volume) hfc (p := p.q)).restrict D
    have hdfmem : MemLp df p.q μ :=
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport (μ := volume)
        (hfc.fderiv_apply ℝ (FunctionSpaces.Internal.basisVec i))).restrict D
    rw [← hdf]
    apply (ENNReal.toReal_le_toReal hfmem.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdfmem.eLpNorm_ne_top)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
    exact hfull
  have hpow (g : Point n → ℝ) (hg : Continuous g) :
      eLpNorm g p.q (μ.prod τ) ^ p.val =
        ∫⁻ t, eLpNorm (fun x => g (x,t)) p.q μ ^ p.val ∂τ := by
    have hnorm (α : Type) [MeasurableSpace α] (η : Measure α) (F : α → ℝ)
        (hF : AEStronglyMeasurable F η) :
        eLpNorm F p.q η ^ p.val = ∫⁻ x, ‖F x‖ₑ ^ p.val ∂η := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hF,
        p.q_toReal, one_div, ENNReal.rpow_inv_rpow p.pos.ne']
    rw [hnorm _ _ _ hg.aestronglyMeasurable, lintegral_prod_symm _ (hg.aemeasurable.eNorm.pow_const _)]
    congr 1
    funext t
    exact (hnorm _ _ _ (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).symm
  have hbound : eLpNorm φ.val p.q (μ.prod τ) ^ p.val ≤
      (ENNReal.ofReal C * eLpNorm dφ p.q (μ.prod τ)) ^ p.val := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, hpow _ hφm, hpow _ hdm,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro t
    change eLpNorm (fun x => φ.val (x,t)) p.q μ ^ p.val ≤
      ENNReal.ofReal C ^ p.val * eLpNorm (fun x => dφ (x,t)) p.q μ ^ p.val
    rw [← ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
    exact ENNReal.rpow_le_rpow (hs t) p.pos.le
  have hbound' := (ENNReal.rpow_le_rpow_iff p.pos).mp hbound
  have hprod : μ.prod τ = volume.restrict (spaceTimeCylinder D b c) := by
    rw [Measure.prod_restrict]
    rfl
  rw [hprod] at hbound'
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (coord_derivative_memLp i p φ).eLpNorm_ne_top) hbound').trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

/-- On a bounded slab, a scalar load in the conjugate exponent can be
represented entirely by a vector flux against spatial derivatives. -/
private theorem exists_flux_of_scalar_load (i : Fin n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ)
    {f : Point n → ℝ} (hf : MemLp f p.dual.q (volume.restrict (spaceTimeCylinder D b c))) :
    ∃ J : Point n → HilbertVec n, MemLp J p.dual.q (volume.restrict (spaceTimeCylinder D b c)) ∧
      ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c),
        (∫ z in spaceTimeCylinder D b c, f z * φ.val z) =
          ∫ z in spaceTimeCylinder D b c, inner ℝ (J z) (testSpatialGradient φ.val z) := by
  classical
  let U := spaceTimeCylinder D b c
  let m : Measure (Point n) := volume.restrict U
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure m := by
    rw [show m = (volume.restrict D).prod (volume.restrict (Ioo b c)) by
      rw [Measure.prod_restrict]; rfl]
    infer_instance
  let S := Analysis.smoothTestSubmodule U
  let X := Lp ℝ p.q m
  have hV (φ : S) : MemLp φ.val p.q m :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  let V : S →ₗ[ℝ] X :=
    { toFun := fun φ => (hV φ).toLp φ.val
      map_add' := fun φ ψ => MemLp.toLp_add (hV φ) (hV ψ)
      map_smul' := fun c φ => MemLp.toLp_const_smul c (hV φ) }
  let G : S →ₗ[ℝ] X :=
    { toFun := fun φ => (coord_derivative_memLp i p φ).toLp (coordDerivative i φ.val)
      map_add' := by
        intro φ ψ
        have h : coordDerivative i (φ + ψ).val = coordDerivative i φ.val + coordDerivative i ψ.val := by
          funext x
          change fderiv ℝ (φ.val + ψ.val) x _ = _
          rw [fderiv_add (φ.property.1.differentiable (by simp) x)
            (ψ.property.1.differentiable (by simp) x)]
          rfl
        exact (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq h)).trans
          (MemLp.toLp_add (coord_derivative_memLp i p φ) (coord_derivative_memLp i p ψ))
      map_smul' := by
        intro a φ
        have h : coordDerivative i (a • φ).val = a • coordDerivative i φ.val := by
          funext x
          change fderiv ℝ (a • φ.val) x _ = _
          rw [fderiv_const_smul (φ.property.1.differentiable (by simp) x)]
          rfl
        exact (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq h)).trans
          (MemLp.toLp_const_smul a (coord_derivative_memLp i p φ)) }
  obtain ⟨C, _, hC⟩ := coordinate_poincare_on_slab i p hDb b c
  have hGV (φ : S) : ‖V φ‖ ≤ C * ‖G φ‖ := by
    change ‖(hV φ).toLp φ.val‖ ≤ C * ‖(coord_derivative_memLp i p φ).toLp
      (coordDerivative i φ.val)‖
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact hC φ
  have hGin : Function.Injective G := by
    intro φ ψ h
    have hzero : G (φ - ψ) = 0 := by rw [map_sub, h, sub_self]
    have hVzero : V (φ - ψ) = 0 := norm_le_zero_iff.mp
      (by simpa only [hzero, norm_zero, mul_zero] using hGV (φ - ψ))
    have hae : (φ - ψ).val =ᵐ[m] (0 : Point n → ℝ) := by
      have hrep := (hV (φ - ψ)).coeFn_toLp
      change ((V (φ - ψ) : X) : Point n → ℝ) =ᵐ[m] (φ - ψ).val at hrep
      rw [hVzero] at hrep
      exact hrep.symm.trans (Lp.coeFn_zero ℝ p.q m)
    have heq : EqOn (φ - ψ).val (0 : Point n → ℝ) U := by
      exact Measure.eqOn_open_of_ae_eq hae (hD.prod isOpen_Ioo)
        (φ - ψ).property.1.continuous.continuousOn continuousOn_const
    apply sub_eq_zero.mp
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ U
    · exact heq hz
    · exact image_eq_zero_of_notMem_tsupport (fun hz' => hz ((φ - ψ).property.2.2 hz'))
  let E := LinearEquiv.ofInjective G hGin
  let T := Analysis.Internal.LpDuality.integralPairing p (hf.toLp f)
  let L : G.range →ₗ[ℝ] ℝ := T.toLinearMap.comp (V.comp E.symm.toLinearMap)
  have hL (x : G.range) : ‖L x‖ ≤ (‖T‖ * C) * ‖x‖ := by
    have hx : G (E.symm x) = x.val := congrArg Subtype.val (E.apply_symm_apply x)
    change ‖T (V (E.symm x))‖ ≤ _
    calc
      _ ≤ ‖T‖ * ‖V (E.symm x)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (C * ‖G (E.symm x)‖) := mul_le_mul_of_nonneg_left (hGV _) (norm_nonneg T)
      _ = _ := by rw [hx, mul_assoc]; rfl
  obtain ⟨F, hF, _⟩ := exists_extension_norm_eq G.range (L.mkContinuous _ hL)
  obtain ⟨g, hg, _⟩ := Analysis.Internal.LpDuality.exists_integral_representation p F
  let e : HilbertVec n := EuclideanSpace.single i 1
  let J : Point n → HilbertVec n := fun z => g z • e
  have hgm : MemLp (g : Point n → ℝ) p.dual.q m := Lp.memLp g
  refine ⟨J, ((ContinuousLinearMap.id ℝ ℝ).smulRight e).comp_memLp' hgm, fun φ => ?_⟩
  have hFφ : F (G φ) = T (V φ) := by
    have he : (E φ).val = G φ := rfl
    rw [← he, hF]
    change T (V (E.symm (E φ))) = _
    rw [E.symm_apply_apply]
  calc
    (∫ z in U, f z * φ.val z) = T (V φ) := by
      rw [Analysis.Internal.LpDuality.integralPairing_apply]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, (hV φ).coeFn_toLp] with z h₁ h₂
      change f z * φ.val z = (hf.toLp f) z * ((hV φ).toLp φ.val) z
      rw [h₁, h₂]
    _ = F (G φ) := hFφ.symm
    _ = ∫ z in U, inner ℝ (J z) (testSpatialGradient φ.val z) := by
      rw [hg]
      apply integral_congr_ae
      filter_upwards [(coord_derivative_memLp i p φ).coeFn_toLp] with z hz
      change g z * ((coord_derivative_memLp i p φ).toLp (coordDerivative i φ.val)) z = _
      rw [hz]
      simp only [J, e, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
      rfl

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

set_option maxHeartbeats 1000000 in
/-- Integrating the zero-load mixed balance against a compact smooth graph
test gives the signed equation on the slab. -/
private theorem correction_signed_tests {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T : ℝ} (hbT : b < T)
    (A : StructureOperator n) (a J : Space n × ℝ → HilbertVec n)
    (W : CorrectionSlab p hD b T) (hW : MixedSlabBalance W A a J 0 0)
    (hF : MemLp (fun z => A z (a z + W.gradient z) - J z) p.dual.q
      (cylinderMeasure D b T))
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T)) :
    (∫ z in spaceTimeCylinder D b T, -W.value z * testTimeDerivative φ.val z +
      inner ℝ (A z (a z + W.gradient z) - J z) (testSpatialGradient φ.val z)) = 0 := by
  obtain ⟨H, rfl⟩ : ∃ H, T = b + H := ⟨T - b, by ring⟩
  let T := b + H
  have hH : 0 < H := by linarith
  obtain ⟨ψ, hψ, hψv, hψg⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p hD hDb φ
  obtain ⟨Q, hQc, hQ, hQd⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hDb φ
  obtain ⟨e, he, heval, heTest⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual
      p hD (a := b) (H := H) Q hQc
  let V : HPath D b T := ⟨fun t => Q t.val, hQc.continuous.comp continuous_subtype_val⟩
  have hV : Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD V e :=
    ⟨heTest⟩
  have hVψ : ∀ᵐ t ∂timeMeasure b T,
      FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = V.interior t :=
    ae_of_all _ fun t => Lp.ext ((hψv t).trans (hQ t.val).symm)
  have hzero (t : ℝ) (ht : t ∉ Ioo b T) : Q t = 0 := by
    apply Lp.ext
    filter_upwards [hQ t, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hzx
    rw [hx, hzx]
    exact image_eq_zero_of_notMem_tsupport (fun hz => ht (φ.property.2.2 hz).2)
  have hbV : V (initialTime hbT) = 0 := hzero b (fun ht => lt_irrefl b ht.1)
  have hTV : V (terminalTime hbT) = 0 := hzero T (fun ht => lt_irrefl T ht.2)
  have hprod := Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product
    p hD hH W.profile ψ W.path V W.derivative e W.profile_memLp hψ W.derivative_memLp he
    W.profile_eq hVψ W.derivative_eq hV (initialTime hbT) (terminalTime hbT) hbT.le
  simp only [hbV, hTV, inner_zero_right, sub_self,
    timeSliceMeasure_initialTime_terminalTime] at hprod
  let m := cylinderMeasure D b T
  have hm : m = volume.restrict (spaceTimeCylinder D b T) := Measure.prod_restrict _ _
  let : IsFiniteMeasureOnCompacts m := by rw [hm]; infer_instance
  let f (z : Space n × ℝ) := W.value z * testTimeDerivative φ.val z
  let F (z : Space n × ℝ) := A z (a z + W.gradient z) - J z
  let g (z : Space n × ℝ) := inner ℝ (F z) (testSpatialGradient φ.val z)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hf : Integrable f m := W.energy.value_memLp.integrable_mul
    (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m)
  have hg : Integrable g m := Analysis.Internal.integrable_dual_inner p hF
    (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q m)
  have hfub (k : Space n × ℝ → ℝ) (hk : Integrable k m) :
      (∫ z, k z ∂m) = ∫ t : Time b T, ∫ x, k (x,t.val) ∂spatialMeasure D ∂timeMeasure b T := by
    rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
      (fun t => ∫ x, k (x,t) ∂spatialMeasure D)]
    exact integral_prod_symm k hk
  have htime : (∫ t, e t (W.profile t) ∂timeMeasure b T) = ∫ z, f z ∂m := by
    rw [hfub f hf]
    apply integral_congr_ae
    filter_upwards [W.profile_eq, W.value_eq] with t hp hv
    rw [heval t (W.profile t), hp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQd t.val, hv] with x hx hval
    simp only [f, hx, hval, Real.inner_apply, mul_comm]
  have hflux : (∫ t, W.derivative t (ψ t) ∂timeMeasure b T) = -(∫ z, g z ∂m) := by
    rw [hfub g hg, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hW] with t ht
    have hbalance : W.derivative t (ψ t) +
        (∫ x in D, inner ℝ (F (x,t.val)) ((ψ t).val.fst.val.snd x)) = 0 := by
      simpa only [Pi.zero_apply, zero_mul, add_zero, integral_zero] using (ht (ψ t)).2.2
    have hcongr : (∫ x in D, inner ℝ (F (x,t.val)) ((ψ t).val.fst.val.snd x)) =
        ∫ x, g (x,t.val) ∂spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hψg t] with x hx
      change ((ψ t).val.fst.val.snd : Space n → HilbertVec n) x =
        testSpatialGradient φ.val (x,t.val) at hx
      simp only [g, hx]
    exact eq_neg_of_add_eq_zero_left (hcongr ▸ hbalance)
  rw [htime, hflux] at hprod
  rw [← hm]
  simp only [neg_mul]
  change (∫ z, (-f) z + g z ∂m) = 0
  rw [integral_add hf.neg hg, integral_neg']
  linarith only [hprod]

set_option maxHeartbeats 800000 in
private theorem correction_power_budget {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b T : ℝ} (hbT : b < T) (ν Λ : ℝ) (A : StructureOperator n)
    [IsPStructure p ν Λ A] (a J : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (cylinderMeasure D b T)) (hJ : MemLp J p.dual.q (cylinderMeasure D b T))
    (W : CorrectionSlab p hD b T)
    (hW : MixedSlabBalance W A a (fun z => A z (a z) - J z) 0 0)
    (hstart : W.path (initialTime hbT) = 0) :
    let ν₀ := Internal.shiftedCoercivityConstant p ν
    let C₀ := Internal.shiftedDefectConstant p ν Λ
    let Y := (p.val * (ν₀/2)) ^ (-p.conjugate / p.val) / p.conjugate
    (ν₀ / 2) * (∫ z, ‖W.gradient z‖ ^ p.val ∂cylinderMeasure D b T) ≤
      C₀ * (∫ z, ‖a z‖ ^ p.val ∂cylinderMeasure D b T) +
      Y * (∫ z, ‖J z‖ ^ p.conjugate ∂cylinderMeasure D b T) := by
  let m := cylinderMeasure D b T
  have hm : m = volume.restrict (spaceTimeCylinder D b T) := Measure.prod_restrict _ _
  have hmle : m ≤ volume := hm ▸ Measure.restrict_le_self
  let ν₀ := Internal.shiftedCoercivityConstant p ν
  let C₀ := Internal.shiftedDefectConstant p ν Λ
  let Y := (p.val * (ν₀/2)) ^ (-p.conjugate / p.val) / p.conjugate
  let G := W.gradient
  let F : Space n × ℝ → HilbertVec n := fun z => A z (a z + G z) - (A z (a z) - J z)
  have hg := W.energy.gradient_memLp
  have hF := (memLp_flux p (ν := ν) (Λ := Λ) A hmle (ha.add hg)).sub
    ((memLp_flux p (ν := ν) (Λ := Λ) A hmle ha).sub hJ)
  have hFi := Analysis.Internal.integrable_dual_inner p hF hg
  have hFlux : (∫ z, inner ℝ (F z) (G z) ∂m) =
      -(∫ t, W.derivative t (W.profile t) ∂timeMeasure b T) := by
    rw [show (∫ z, inner ℝ (F z) (G z) ∂m) =
        ∫ t : Time b T, ∫ x, inner ℝ (F (x,t.val)) (G (x,t.val))
          ∂spatialMeasure D ∂timeMeasure b T by
      rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
        (fun t => ∫ x in D, inner ℝ (F (x,t)) (G (x,t)))]
      exact integral_prod_symm _ hFi]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hW, W.gradient_eq] with t ht hg
    have e : (∫ x in D, inner ℝ (F (x,t.val)) (G (x,t.val))) =
        ∫ x in D, inner ℝ (F (x,t.val)) ((W.profile t).val.fst.val.snd x) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [show G (x,t.val) = _ from hx]
    rw [e]
    have hb : W.derivative t (W.profile t) +
        (∫ x in D, inner ℝ (F (x,t.val)) ((W.profile t).val.fst.val.snd x)) = 0 := by
      simpa only [F, G, Pi.zero_apply, zero_mul, add_zero, integral_zero] using (ht (W.profile t)).2.2
    linarith only [hb]
  have htime : 0 ≤ ∫ t, W.derivative t (W.profile t) ∂timeMeasure b T := by
    obtain ⟨H, rfl⟩ : ∃ H, T = b + H := ⟨T - b, by ring⟩
    have hH : 0 < H := by linarith
    have he := Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product p hD hH
      W.profile W.profile W.path W.path W.derivative W.derivative
      W.profile_memLp W.profile_memLp W.derivative_memLp W.derivative_memLp
      W.profile_eq W.profile_eq W.derivative_eq W.derivative_eq
      (initialTime hbT) (terminalTime hbT) hbT.le
    have hwhole : timeSliceMeasure (initialTime hbT) (terminalTime hbT) = timeMeasure b (b + H) := by
      change (timeMeasure b (b + H)).restrict
        (FunctionSpaces.Internal.Evolution.timeSlice (initialTime hbT) (terminalTime hbT)) = _
      rw [show FunctionSpaces.Internal.Evolution.timeSlice (initialTime hbT) (terminalTime hbT) = univ by
        ext t
        exact iff_true_intro ⟨t.property.1, t.property.2.le⟩, Measure.restrict_univ]
    rw [hwhole, hstart, inner_zero_left, sub_zero] at he
    linarith only [he, real_inner_self_nonneg (x := W.path (terminalTime hbT))]
  obtain ⟨hν₀, _, hco⟩ := Internal.shiftedField_coercivity_constants p
    (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hpa : Integrable (fun z => ‖a z‖ ^ p.val) m := by
    simpa only [p.q_toReal] using ha.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpg : Integrable (fun z => ‖G z‖ ^ p.val) m := by
    simpa only [p.q_toReal] using hg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpJ : Integrable (fun z => ‖J z‖ ^ p.conjugate) m := by
    simpa only [p.dual.q_toReal, Exponent.dual_val] using
      hJ.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hbound : ∀ᵐ z ∂m, (ν₀ / 2) * ‖G z‖ ^ p.val -
      (C₀ * ‖a z‖ ^ p.val + Y * ‖J z‖ ^ p.conjugate) ≤ inner ℝ (F z) (G z) := by
    filter_upwards [hco A hmle] with z hz
    have hz' : ν₀ * ‖G z‖ ^ p.val - C₀ * ‖a z‖ ^ p.val ≤
        inner ℝ (Internal.shiftedField A a z (G z)) (G z) := hz (a z) (G z)
    have hY : ‖G z‖ * ‖J z‖ ≤ (ν₀ / 2) * ‖G z‖ ^ p.val + Y * ‖J z‖ ^ p.conjugate :=
      Analysis.Internal.young_epsilon_reciprocal_power
      p.val p.conjugate (ν₀ / 2) ‖G z‖ ‖J z‖ p.real_holder_conjugate (by positivity)
      (norm_nonneg _) (norm_nonneg _)
    have hJ' : - inner ℝ (J z) (G z) ≤ ‖G z‖ * ‖J z‖ := by
      rw [← inner_neg_left]
      simpa only [norm_neg, mul_comm] using real_inner_le_norm (-(J z)) (G z)
    have hsplit : inner ℝ (F z) (G z) =
        inner ℝ (Internal.shiftedField A a z (G z)) (G z) + inner ℝ (J z) (G z) := by
      rw [show F z = Internal.shiftedField A a z (G z) + J z by
        simp only [F, Internal.shiftedField]; abel, inner_add_left]
    rw [hsplit]
    linarith only [hz', hY, hJ']
  have hh := integral_mono_ae
    ((hpg.const_mul (ν₀ / 2)).sub ((hpa.const_mul C₀).add (hpJ.const_mul Y))) hFi hbound
  let f₀ : Space n × ℝ → ℝ := fun z => (ν₀ / 2) * ‖G z‖ ^ p.val
  let f₁ : Space n × ℝ → ℝ := fun z => C₀ * ‖a z‖ ^ p.val
  let f₂ : Space n × ℝ → ℝ := fun z => Y * ‖J z‖ ^ p.conjugate
  change (∫ z, f₀ z - (f₁ + f₂) z ∂m) ≤ ∫ z, inner ℝ (F z) (G z) ∂m at hh
  have hi₀ : Integrable f₀ m := hpg.const_mul _
  have hi₁ : Integrable f₁ m := hpa.const_mul _
  have hi₂ : Integrable f₂ m := hpJ.const_mul _
  have he₀ : (∫ z, f₀ z - (f₁ + f₂) z ∂m) =
      (∫ z, f₀ z ∂m) - ((∫ z, f₁ z ∂m) + (∫ z, f₂ z ∂m)) :=
    (integral_sub hi₀ (hi₁.add hi₂)).trans (congrArg (fun r => (∫ z, f₀ z ∂m) - r)
      (integral_add hi₁ hi₂))
  rw [he₀, hFlux] at hh
  simp only [f₀, f₁, f₂, integral_const_mul] at hh
  dsimp only
  exact by linarith only [hh, htime]

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

private noncomputable def correctionZeroProfile {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b T : ℝ} (W : CorrectionSlab p hD b T) (t : ℝ) :
    SobolevZero p hD :=
  if ht : t ∈ Ioo b T then (W.profile ⟨t, ht⟩).val.fst else 0

private theorem correction_zero_profile {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) {b T : ℝ} (W : CorrectionSlab p hD b T) :
    MemLp (correctionZeroProfile p hD W) p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        (((correctionZeroProfile p hD W t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
          fun x => W.value (x,t)) ∧
        (((correctionZeroProfile p hD W t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
          fun x => W.gradient (x,t)) := by
  let Q : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
    (WithLp.fstL 1 ℝ _ _).comp (MixedGraph p hD).subtypeL
  have he (t : Time b T) : correctionZeroProfile p hD W t.val = (W.profile t).val.fst := by
    simp only [correctionZeroProfile, dif_pos t.property]
  refine ⟨memLp_timeMeasure_iff.mp ?_, ae_timeMeasure_iff.mp ?_⟩
  · exact MemLp.ae_eq (Eventually.of_forall fun t => (he t).symm) (Q.comp_memLp' W.profile_memLp)
  · filter_upwards [W.profile_eq, W.value_eq, W.gradient_eq] with t hp hv hg
    rw [he]
    have hmatch := (W.profile t).property
    change ((W.profile t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      (FunctionSpaces.Internal.sourceMixedInclusion p hD (W.profile t) : Space n → ℝ) at hmatch
    exact ⟨(hp ▸ hmatch).trans hv.symm, hg.symm⟩

private theorem initial_average_of_path {n : ℕ} {D : Set (Space n)}
    {b T : ℝ} (hbT : b < T) (P : HPath D b T) (hstart : P (initialTime hbT) = 0)
    (u : Space n × ℝ → ℝ)
    (hu : ∀ᵐ t ∂timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D]
      (P.interior t : Space n → ℝ)) :
    Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D b u δ δ.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hnorm (t : Time b T) :
      (∫⁻ x in D, ENNReal.ofReal ((P.interior t x)^2)) = ‖P.interior t‖ₑ ^ (2 : ℕ) := by
    let v := P.interior t
    have hv : Integrable (fun x => (v x)^2) (spatialMeasure D) := by
      have htwo : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simpa only [htwo, Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using
        (Lp.memLp v).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    have hnormsq : (∫ x, (v x)^2 ∂spatialMeasure D) = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change v x ^ 2 = inner ℝ (v x) (v x)
        rw [Real.inner_apply, pow_two]
    change (∫⁻ x, ENNReal.ofReal ((v x)^2) ∂spatialMeasure D) = ‖v‖ₑ ^ (2 : ℕ)
    rw [← ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ fun _ => sq_nonneg _),
      hnormsq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hs : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T, (∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2)) =
        ‖P.interior ⟨t,ht⟩‖ₑ ^ (2 : ℕ) := by
    apply ae_timeMeasure_iff.mp
    filter_upwards [hu] with t ht he
    rw [← hnorm ⟨t.val, he⟩]
    exact lintegral_congr_ae (ht.mono fun x hx => congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) hx)
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have hc : Continuous (fun t : ClosedTime b T => ‖P t‖ₑ ^ (2 : ℕ)) :=
    (ENNReal.continuous_pow 2).comp P.continuous.enorm
  have hnear : ∀ᶠ t : ClosedTime b T in 𝓝 (initialTime hbT), ‖P t‖ₑ ^ (2 : ℕ) < ε :=
    (hc.continuousAt).eventually (Iio_mem_nhds (by simpa only [hstart, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hd : ∀ᶠ δ : {δ : ℝ // 0 < δ} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      δ.val < min r (T-b) :=
    ((show ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < min r (T-b) from
      Iio_mem_nhds (lt_min hr (sub_pos.mpr hbT))).filter_mono nhdsWithin_le_nhds).comap Subtype.val
  filter_upwards [hd] with δ hd
  rw [positiveInitialSquareAverage_eq_initialSquareAverage, initialSquareAverage]
  have hsub : Ioo b (b + δ.val) ⊆ Ioo b T := fun s h =>
    ⟨h.1, by linarith [h.2, hd.trans_le (min_le_right r (T-b))]⟩
  have hA :
      (∫⁻ t in Ioo b (b+δ.val), ∫⁻ x in D, ENNReal.ofReal ((u (x,t))^2)) ≤
        ε * ENNReal.ofReal δ.val := by
    rw [← show (∫⁻ _ in Ioo b (b+δ.val), ε) = ε * ENNReal.ofReal δ.val by
      simp [Real.volume_Ioo]]
    apply lintegral_mono_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) hs,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t hts ht
    rw [hts (hsub ht)]
    have htball : Time.toClosed ⟨t, hsub ht⟩ ∈ Metric.ball (initialTime hbT) r := by
      change dist t b < r
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith only [ht.2, hd.trans_le (min_le_left r (T-b))]
    exact (hball htball).le
  calc
    _ ≤ (ENNReal.ofReal δ.val)⁻¹ * (ε * ENNReal.ofReal δ.val) := mul_le_mul_right hA _
    _ = ε := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr δ.property).ne'
        ENNReal.ofReal_ne_top, mul_one]

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient
  testSpatialGradient_mul_time)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

private theorem flux_of_compact_time_load {n : ℕ} (i : Fin n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T : ℝ}
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioo b T)
    {f : Space n × ℝ → ℝ} (hf : MemLp f p.dual.q volume)
    (hf0 : ∀ z, z.2 ∉ K → f z = 0) :
    ∃ L : Space n × ℝ → HilbertVec n, MemLp L p.dual.q volume ∧
      ∀ φ : Analysis.smoothTestSubmodule (D ×ˢ Ioi b),
        (∫ z in D ×ˢ Ioi b, f z * φ.val z) =
          ∫ z in D ×ˢ Ioi b, inner ℝ (L z) (testSpatialGradient φ.val z) := by
  let S := spaceTimeCylinder D b T
  have hS : MeasurableSet S := hD.measurableSet.prod measurableSet_Ioo
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (hDb.prod
      (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)).measure_lt_top.ne
  obtain ⟨timeCutoff, hcut, hcutc, hcutS, hcut01, hcutK⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_Ioo hKT
  obtain ⟨L, hL, heq⟩ := exists_flux_of_scalar_load i p hD hDb b T (hf.restrict S)
  let L' : Space n × ℝ → HilbertVec n := S.indicator (fun z => timeCutoff z.2 • L z)
  have hbound : MemLp (fun z : Space n × ℝ => timeCutoff z.2) ∞ (volume.restrict S) :=
    MemLp.of_bound (hcut.continuous.comp continuous_snd).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hcut01 z.2).1]; exact (hcut01 z.2).2)
  refine ⟨L', (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (hbound.smul hL), ?_⟩
  intro φ
  let ψ : Space n × ℝ → ℝ := fun z => timeCutoff z.2 * φ.val z
  have hsupp : tsupport ψ ⊆ S := by
    refine closure_minimal ?_ (isClosed_tsupport φ.val |>.inter
      ((isClosed_tsupport timeCutoff).preimage continuous_snd)) |>.trans ?_
    · intro z hz
      exact ⟨subset_tsupport _ (fun h => hz (mul_eq_zero_of_right _ h)),
        subset_tsupport _ (fun h => hz (mul_eq_zero_of_left h _))⟩
    · intro z hz
      exact ⟨(φ.property.2.2 hz.1).1, hcutS hz.2⟩
  let ψ₀ : Analysis.smoothTestSubmodule S := ⟨ψ, (hcut.comp contDiff_snd).mul φ.property.1,
    φ.property.2.1.mul_left, hsupp⟩
  have hleft (z : Space n × ℝ) : f z * ψ z = f z * φ.val z := by
    by_cases hz : z.2 ∈ K
    · rw [show ψ z = φ.val z by
        dsimp only [ψ]; rw [hcutK.self_of_nhdsSet _ hz, one_mul]]
    · rw [hf0 z hz, zero_mul, zero_mul]
  have hsub : S ⊆ D ×ˢ Ioi b := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hl : (∫ z in S, f z * φ.val z) = ∫ z in D ×ˢ Ioi b, f z * φ.val z := by
    have hs (z : Space n × ℝ) (hz : z ∉ S) : f z * φ.val z = 0 := by
      by_cases hzD : z.1 ∈ D
      · exact mul_eq_zero_of_left (hf0 z (fun ht => hz ⟨hzD, hKT ht⟩)) _
      · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
          (fun ht => hzD (φ.property.2.2 ht).1))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hs z (fun h => hz (hsub h)))]
  have hr : (∫ z in S, inner ℝ (L z) (testSpatialGradient ψ z)) =
      ∫ z in D ×ˢ Ioi b, inner ℝ (L' z) (testSpatialGradient φ.val z) := by
    let g : Space n × ℝ → ℝ := fun z => inner ℝ (L' z) (testSpatialGradient φ.val z)
    have hzero (z : Space n × ℝ) (hz : z ∉ S) : g z = 0 := by
      simp only [g, L', indicator_of_notMem hz, inner_zero_left]
    calc
      _ = ∫ z in S, g z := by
        apply setIntegral_congr_fun hS
        intro z hz
        change inner ℝ (L z) (testSpatialGradient ψ z) =
          inner ℝ (L' z) (testSpatialGradient φ.val z)
        rw [show L' z = timeCutoff z.2 • L z from indicator_of_mem hz _, real_inner_smul_left]
        have hψ := testSpatialGradient_mul_time timeCutoff φ.val hcut φ.property.1 z
        change testSpatialGradient ψ z = _ at hψ
        rw [hψ, real_inner_smul_right]
      _ = ∫ z, g z := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => hzero z (fun h => hz (hsub h)))).symm
  have he := heq ψ₀
  change (∫ z in S, f z * ψ z) = ∫ z in S, inner ℝ (L z) (testSpatialGradient ψ z) at he
  simp_rw [hleft] at he
  exact hl.symm.trans (he.trans hr)

private theorem correction_profile_norm {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b T : ℝ} (W : CorrectionSlab p hD b T),
      (eLpNorm (correctionZeroProfile p hD W) p.q (volume.restrict (Ioo b T))) ^ p.val ≤
        ENNReal.ofReal (C ^ p.val * ∫ z, ‖W.gradient z‖ ^ p.val ∂cylinderMeasure D b T) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC, hnorm⟩ := ZeroTraceClass.exists_graph_gradient_bound p hD hDb
  refine ⟨C, hC, fun {b T} W => ?_⟩
  let P := correctionZeroProfile p hD W
  let τ : Measure ℝ := volume.restrict (Ioo b T)
  let m := cylinderMeasure D b T
  obtain ⟨hP, hsec⟩ := correction_zero_profile p hD W
  have hGp : Integrable (fun z => ‖W.gradient z‖ ^ p.val) m := by
    simpa only [p.q_toReal] using
      W.energy.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hGpna : ∀ z, 0 ≤ ‖W.gradient z‖ ^ p.val := fun _ => by positivity
  have hg (t : ℝ) : ∫ x in D, ‖((P t).val.snd : Space n → HilbertVec n) x‖ ^ p.val =
      ‖(P t).val.snd‖ ^ p.val := (Analysis.Internal.lp_norm_rpow_integral p _).symm
  have hpow : ∀ᵐ t ∂τ, ‖P t‖ₑ ^ p.val ≤ ENNReal.ofReal
      (C ^ p.val * ∫ x in D, ‖W.gradient (x,t)‖ ^ p.val) := by
    filter_upwards [hsec] with t ht
    have he := integral_congr_ae (ht.2.mono fun x hx =>
      congrArg (fun (v : HilbertVec n) => ‖v‖ ^ p.val) hx)
    change (∫ x in D, ‖((P t).val.snd : Space n → HilbertVec n) x‖ ^ p.val) =
      ∫ x in D, ‖W.gradient (x,t)‖ ^ p.val at he
    rw [hg] at he
    rw [← he, ← Real.mul_rpow hC (norm_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg hC (norm_nonneg _)) p.pos.le, ← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hnorm _)) p.pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne hP.aestronglyMeasurable,
    p.q_toReal, one_div, ENNReal.rpow_inv_rpow p.pos.ne']
  refine (lintegral_mono_ae hpow).trans_eq ?_
  have hi := hGp.integral_prod_right.const_mul (C ^ p.val)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t =>
    mul_nonneg (by positivity) (integral_nonneg (fun _ => hGpna _))), integral_const_mul]
  congr 2
  exact (integral_prod_symm _ hGp).symm

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

private theorem initial_average_congr_slab {n : ℕ} {D : Set (Space n)}
    {b c : ℝ} (hbc : b < c) {u v : Space n × ℝ → ℝ}
    (h : u =ᵐ[cylinderMeasure D b c] v) :
    (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D b u δ δ.2) =ᶠ[
      comap Subtype.val (𝓝[>] (0 : ℝ))]
    fun δ => positiveInitialSquareAverage D b v δ δ.2 := by
  have hd : ∀ᶠ δ : {δ : ℝ // 0 < δ} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      δ.val < c - b :=
    ((show ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < c-b from Iio_mem_nhds (sub_pos.mpr hbc)).filter_mono
      nhdsWithin_le_nhds).comap Subtype.val
  filter_upwards [hd] with δ hd
  simp only [positiveInitialSquareAverage_eq_initialSquareAverage, initialSquareAverage]
  congr 1
  apply lintegral_congr_ae
  have hsub : Ioo b (b+δ.val) ⊆ Ioo b c := fun t ht => ⟨ht.1, by linarith only [ht.2, hd]⟩
  filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) (ae_spatial_sections h)] with t ht
  exact lintegral_congr_ae (ht.mono fun x hx => congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) hx)

private theorem correction_with_lift_slab {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : ReferenceDomain n) {b T : ℝ} (hbT : b < T)
    {w : Space n × ℝ → ℝ} {a B : Space n × ℝ → HilbertVec n}
    (hL : HasEnergyOn p D.carrier b T w a)
    (hB : MemLp B p.dual.q (cylinderMeasure D.carrier b T))
    {μ : Measure (spaceTimeCylinder D.carrier b T)} [IsLocallyFiniteMeasure μ] [Measure.Regular μ]
    (hLtest : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D.carrier b T),
      (∫ z in spaceTimeCylinder D.carrier b T, -w z * testTimeDerivative φ.val z +
        inner ℝ (B z) (testSpatialGradient φ.val z)) = ∫ z, φ.val z.val ∂μ)
    (W : CorrectionSlab p D.isOpen b T) (hW : MixedSlabBalance W A a B 0 0) :
    let v := w + W.value
    let H := a + W.gradient
    HasEnergyOn p D.carrier b T v H ∧
      IsRieszMeasureWith p A (spaceTimeCylinder D.carrier b T) v H μ := by
  let S := spaceTimeCylinder D.carrier b T
  have hS : IsOpen S := D.isOpen.prod isOpen_Ioo
  let m := cylinderMeasure D.carrier b T
  have hm : m = volume.restrict S := Measure.prod_restrict _ _
  let v := w + W.value
  let H := a + W.gradient
  have hE : HasEnergyOn p D.carrier b T v H :=
    HasEnergyOn.Internal.add_raw D.isOpen D.isBounded hL W.energy
  obtain ⟨hl, hc⟩ := (HasEnergyOn.Internal.toLocalEnergy hE).open_carriers
  have hV : WeakData p A S v H 0 := by
    refine ⟨hS, hl, hc, fun φ => ?_, MemLp.zero⟩
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hflux := memLp_flux p (ν := ν) (Λ := Λ) A (hm.le.trans Measure.restrict_le_self)
      hE.gradient_memLp
    exact (((show MemLp v p.q (volume.restrict S) from hm ▸
      (show MemLp v p.q m from hE.value_memLp)).neg.integrable_mul
      (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q (volume.restrict S))).add
      (Analysis.Internal.integrable_dual_inner p (hm ▸ hflux)
        (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q (volume.restrict S))))
  have hF : MemLp (fun z => A z (H z) - B z) p.dual.q m :=
    (memLp_flux p (ν := ν) (Λ := Λ) A (hm.le.trans Measure.restrict_le_self)
      hE.gradient_memLp).sub hB
  refine ⟨hE, hV, inferInstance, inferInstance, fun φ => ?_⟩
  let L : Space n × ℝ → ℝ := fun z =>
    -w z * testTimeDerivative φ.val z + inner ℝ (B z) (testSpatialGradient φ.val z)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hLi : Integrable L (volume.restrict S) :=
    (((show MemLp w p.q (volume.restrict S) from hm ▸
      (show MemLp w p.q m from hL.value_memLp)).neg.integrable_mul
      (memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q (volume.restrict S))).add
      (Analysis.Internal.integrable_dual_inner p (hm ▸ hB)
        (memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q (volume.restrict S))))
  have ht := correction_signed_tests p D.isOpen D.isBounded hbT A a B W hW hF φ
  have he (z : Space n × ℝ) :
      -W.value z * testTimeDerivative φ.val z +
        inner ℝ (A z (a z + W.gradient z) - B z) (testSpatialGradient φ.val z) =
        weakIntegrand A v H φ.val z - L z := by
    simp only [weakIntegrand, L, inner_sub_left, v, H, Pi.add_apply]
    ring
  simp_rw [he] at ht
  rw [integral_sub (hV.integrableTests φ) hLi, show (∫ z in S, L z) = _ from hLtest φ] at ht
  exact sub_eq_zero.mp ht

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

private theorem source_comap_comap {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {S T U : Set X} (hST : S ⊆ T) (hTU : T ⊆ U)
    (hS : IsOpen S) (hT : IsOpen T) (μ : Measure U) :
    (μ.comap (Set.inclusion hTU)).comap (Set.inclusion hST) =
      μ.comap (Set.inclusion (hST.trans hTU)) := by
  let e : Topology.IsOpenEmbedding (Set.inclusion hST) :=
    .inclusion hST (hS.preimage continuous_subtype_val)
  let f : Topology.IsOpenEmbedding (Set.inclusion hTU) :=
    .inclusion hTU (hT.preimage continuous_subtype_val)
  exact Measure.comap_comap (fun _ hs => e.measurableEmbedding.measurableSet_image.mpr hs)
    f.injective (fun _ hs => f.measurableEmbedding.measurableSet_image.mpr hs) μ

private theorem source_integral_restrict {n : ℕ} {S U : Set (Space n × ℝ)}
    (hS : IsOpen S) (hSU : S ⊆ U) (μ : Measure U) (φ : Analysis.smoothTestSubmodule S) :
    (∫ z : S, φ.val z.val ∂(μ.comap (Set.inclusion hSU))) = ∫ z : U, φ.val z.val ∂μ := by
  let i := Set.inclusion hSU
  have he := (Topology.IsOpenEmbedding.inclusion hSU
    (hS.preimage continuous_subtype_val)).measurableEmbedding
  have hzero (z : U) (hz : z ∉ range i) : φ.val z.val = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hz ⟨⟨z.val, φ.property.2.2 hm⟩, Subtype.ext rfl⟩
  rw [← he.integral_map (fun z : U => φ.val z.val), he.map_comap]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero

private structure FixedSourceSlab {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (D : ReferenceDomain n) (b T : ℝ) (μ : Measure (continuation D b)) where
  value : Space n × ℝ → ℝ
  gradient : Space n × ℝ → HilbertVec n
  profile : ℝ → SobolevZero p D.isOpen
  profile_memLp : MemLp profile p.q (volume.restrict (Ioo b T))
  profile_eq : ∀ᵐ t ∂volume.restrict (Ioo b T),
    ((profile t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => value (x,t)) ∧
    ((profile t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] (fun x => gradient (x,t))
  energy : HasEnergyOn p D.carrier b T value gradient
  riesz : IsRieszMeasureWith p A (spaceTimeCylinder D.carrier b T) value gradient
    (μ.comap (Set.inclusion (show spaceTimeCylinder D.carrier b T ⊆ continuation D b from Set.prod_mono subset_rfl Ioo_subset_Ioi_self)))
  initial : Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D.carrier b value δ δ.2)
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)

private theorem FixedSourceSlab.nonneg {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : ReferenceDomain n} {b T : ℝ} {μ : Measure (continuation D b)}
    (hbT : b < T) (v : FixedSourceSlab p A D b T μ) :
    ∀ᵐ z ∂cylinderMeasure D.carrier b T, 0 ≤ v.value z := by
  have hbot := bottom_cap_average_of_initial_limit D hbT (by norm_num : 0 ≤ (1 : ℝ))
    v.initial (Q := fun z => -v.value z)
    (ae_of_all _ fun z => max_le (neg_le_abs _) (abs_nonneg _))
  exact slab_nonneg_of_riesz hn p (ν := ν) (Λ := Λ) A D.isOpen D.isBounded
    hbT v.riesz v.energy ⟨v.profile, v.profile_memLp, v.profile_eq⟩ hbot

private theorem FixedSourceSlab.compatible {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : ReferenceDomain n} {b S T : ℝ} {μ : Measure (continuation D b)}
    (hbS : b < S) (hST : S ≤ T)
    (v : FixedSourceSlab p A D b S μ) (u : FixedSourceSlab p A D b T μ) :
    v.value =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b S)] u.value ∧
    v.gradient =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b S)] u.gradient := by
  let Q := spaceTimeCylinder D.carrier b S
  let Q' := spaceTimeCylinder D.carrier b T
  have hSQ : IsOpen Q := D.isOpen.prod isOpen_Ioo
  have hTQ : IsOpen Q' := D.isOpen.prod isOpen_Ioo
  have hI : Ioo b S ⊆ Ioo b T := fun _ h => ⟨h.1, h.2.trans_le hST⟩
  have hsub : Q ⊆ Q' := Set.prod_mono Subset.rfl hI
  have hR : Q' ⊆ continuation D b := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hmu : cylinderMeasure D.carrier b S = volume.restrict Q := Measure.prod_restrict _ _
  have hmono : cylinderMeasure D.carrier b S ≤ cylinderMeasure D.carrier b T :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set _ hI)
  have huR := u.riesz.restrict hSQ hsub
  change IsRieszMeasureWith p A Q u.value u.gradient
    ((μ.comap (Set.inclusion hR)).comap (Set.inclusion hsub)) at huR
  rw [source_comap_comap hsub hR hSQ hTQ μ] at huR
  have huE := HasEnergyOn.Internal.restrict u.energy (Subset.rfl : D.carrier ⊆ D.carrier) hI
  have hsideu : HasZeroLateralProfile p D (Ioo b S) u.value u.gradient :=
    ⟨u.profile, u.profile_memLp.mono_measure (Measure.restrict_mono_set _ hI),
      ae_mono (Measure.restrict_mono_set _ hI) u.profile_eq⟩
  have hsidev : HasZeroLateralProfile p D (Ioo b S) v.value v.gradient :=
    ⟨v.profile, v.profile_memLp, v.profile_eq⟩
  have hun : ∀ᵐ z ∂cylinderMeasure D.carrier b S, 0 ≤ u.value z :=
    ae_mono hmono (u.nonneg hn p (ν := ν) (Λ := Λ) A (hbS.trans_le hST))
  have hvn := v.nonneg hn p (ν := ν) (Λ := Λ) A hbS
  have hbotv := bottom_cap_average_of_initial_limit D hbS (by norm_num : 0 ≤ (1 : ℝ))
    v.initial (Q := fun z => v.value z - u.value z)
    (hun.mono fun z hz => max_le ((sub_le_self _ hz).trans (le_abs_self _)) (abs_nonneg _))
  have hbotu := bottom_cap_average_of_initial_limit D hbS (by norm_num : 0 ≤ (1 : ℝ))
    u.initial (Q := fun z => u.value z - v.value z)
    (hvn.mono fun z hz => max_le ((sub_le_self _ hz).trans (le_abs_self _)) (abs_nonneg _))
  have hle := slab_order_of_same_riesz_measure hn p (ν := ν) (Λ := Λ) A D.isOpen D.isBounded hbS
    v.riesz huR v.energy huE hsidev hun hbotv
  have hge := slab_order_of_same_riesz_measure hn p (ν := ν) (Λ := Λ) A D.isOpen D.isBounded hbS
    huR v.riesz huE v.energy hsideu hvn hbotu
  have he : v.value =ᵐ[volume.restrict Q] u.value :=
    hmu ▸ (hle.and hge).mono (fun _ h => le_antisymm h.1 h.2)
  exact ⟨he, (v.riesz.congr_value he).1.gradient_ae_eq huR.1.coherent⟩

private theorem exists_ray_of_fixed_source_slabs {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : ReferenceDomain n) (b : ℝ) (μ : Measure (continuation D b))
    [IsLocallyFiniteMeasure μ] [Measure.Regular μ] (C : ℝ≥0∞) (hC : C < ⊤)
    (hsolve : ∀ T, b < T → ∃ v : FixedSourceSlab p A D b T μ,
      eLpNorm v.profile p.q (volume.restrict (Ioo b T)) ≤ C) :
    ∃ v : Space n × ℝ → ℝ, IsRieszMeasure p A (continuation D b) v μ ∧
      HasZeroReferenceValues p D b v := by
  classical
  let T (j : ℕ) := b + (j : ℝ) + 1
  let S (j : ℕ) := spaceTimeCylinder D.carrier b (T j)
  let U := continuation D b
  have hT (j : ℕ) : b < T j := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hS (j : ℕ) : IsOpen (S j) := D.isOpen.prod isOpen_Ioo
  have hSU (j : ℕ) : S j ⊆ U := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hSμ (j : ℕ) : cylinderMeasure D.carrier b (T j) = volume.restrict (S j) :=
    Measure.prod_restrict _ _
  have hcover : (⋃ j, S j) = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact hSU j hj
    · intro hz
      obtain ⟨j, hj⟩ := exists_nat_gt (z.2 - b)
      exact mem_iUnion.mpr ⟨j, hz.1, hz.2, by dsimp [T]; linarith⟩
  choose v hv using fun j => hsolve (T j) (hT j)
  have hcompat (i j : ℕ) :
      (v i).value =ᵐ[volume.restrict (S i ∩ S j)] (v j).value ∧
      (v i).gradient =ᵐ[volume.restrict (S i ∩ S j)] (v j).gradient := by
    rcases le_total i j with hij | hij
    · have h := (v i).compatible hn p (ν := ν) (Λ := Λ) A (hT i)
        (by dsimp [T]; gcongr) (v j)
      exact ⟨ae_mono (Measure.restrict_mono_set _ inter_subset_left) h.1,
        ae_mono (Measure.restrict_mono_set _ inter_subset_left) h.2⟩
    · have h := (v j).compatible hn p (ν := ν) (Λ := Λ) A (hT j)
        (by dsimp [T]; gcongr) (v i)
      exact ⟨ae_mono (Measure.restrict_mono_set _ inter_subset_right) h.1.symm,
        ae_mono (Measure.restrict_mono_set _ inter_subset_right) h.2.symm⟩
  obtain ⟨V, hVm, hV⟩ := Wiener.SobolevFoundations.coherent_glue volume S
    (fun j => (hS j).measurableSet) (fun j => (v j).value)
    (fun j => (hSμ j) ▸ (v j).energy.value_memLp.aestronglyMeasurable) (fun i j => (hcompat i j).1)
  obtain ⟨G, hGm, hG⟩ := Wiener.SobolevFoundations.coherent_glue volume S
    (fun j => (hS j).measurableSet) (fun j => (v j).gradient)
    (fun j => (hSμ j) ▸ (v j).energy.gradient_memLp.aestronglyMeasurable) (fun i j => (hcompat i j).2)
  rw [hcover] at hVm hGm
  have hE (j : ℕ) : HasEnergyOn p D.carrier b (T j) V G :=
    HasEnergyOn.Internal.congr_ae (v j).energy
      ((hSμ j).symm ▸ (hV j).symm) ((hSμ j).symm ▸ (hG j).symm)
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U V G := by
    refine ⟨hVm, hGm, fun E hEopen hEc l r hlr hsub => ?_⟩
    rcases E.eq_empty_or_nonempty with hE0 | ⟨x, hx⟩
    · subst E
      have hμ0 : cylinderMeasure (∅ : Set (Space n)) l r = 0 := by
        simp only [cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨by rw [hμ0]; exact memLp_measure_zero, by rw [hμ0]; exact memLp_measure_zero, ?_⟩
      filter_upwards with τ
      intro i φ _
      simp
    · have hbase : E ⊆ D.carrier := fun y hy =>
        (hsub (show (y,l) ∈ closure E ×ˢ Icc l r from
          ⟨subset_closure hy, left_mem_Icc.mpr hlr.le⟩)).1
      have hbl : b < l := (hsub (show (x,l) ∈ closure E ×ˢ Icc l r from
        ⟨subset_closure hx, left_mem_Icc.mpr hlr.le⟩)).2
      obtain ⟨j, hj⟩ := exists_nat_gt (r - b)
      have hr : r < T j := by dsimp [T]; linarith
      exact HasEnergyOn.Internal.restrict (hE j) hbase
        (fun _ ht => ⟨hbl.trans ht.1, ht.2.trans hr⟩)
  have hU : IsOpen U := isOpen_continuation _ _
  have hWeak : WeakData p A U V G 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hraw MemLp.zero
  refine ⟨V, ⟨G, hWeak, inferInstance, inferInstance, ?_⟩, hVm, ?_, ?_⟩
  · intro φ
    obtain ⟨M, hM⟩ := (φ.property.2.1.isCompact.image continuous_snd).bddAbove
    obtain ⟨j, hj⟩ := exists_nat_gt (M - b)
    have hφS : tsupport φ.val ⊆ S j := fun z hz =>
      ⟨(φ.property.2.2 hz).1, (φ.property.2.2 hz).2, by
        have h := hM (show z.2 ∈ Prod.snd '' tsupport φ.val from ⟨z, hz, rfl⟩)
        dsimp [T]; linarith⟩
    let ψ : Analysis.smoothTestSubmodule (S j) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφS⟩
    calc
      (∫ z in U, weakIntegrand A V G φ.val z) =
          ∫ z in S j, weakIntegrand A V G ψ.val z :=
        (integral_weakIntegrand_of_subset (hSU j) ψ).symm
      _ = ∫ z in S j, weakIntegrand A (v j).value (v j).gradient ψ.val z := by
        apply integral_congr_ae
        filter_upwards [hV j, hG j] with z hVz hGz
        simp only [weakIntegrand, hVz, hGz]
      _ = ∫ z : S j, ψ.val z.val ∂(μ.comap (Set.inclusion (hSU j))) := (v j).riesz.2.2.2 ψ
      _ = ∫ z : U, φ.val z.val ∂μ := source_integral_restrict (hS j) (hSU j) μ ψ
  · apply Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
      p D.carrier D.isOpen b V C hC
    intro R hbR
    obtain ⟨j, hj⟩ := exists_nat_gt (R - b)
    have hR : Ioo b R ⊆ Ioo b (T j) := fun _ ht => ⟨ht.1, by dsimp [T]; linarith [ht.2]⟩
    have hle := Measure.restrict_mono_set (volume : Measure ℝ) hR
    refine ⟨(v j).profile, (v j).profile_memLp.mono_measure hle,
      (eLpNorm_mono_measure _ hle).trans (hv j), ?_⟩
    filter_upwards [ae_mono hle (v j).profile_eq, ae_mono hle
      (ae_spatial_sections ((hSμ j).symm ▸ hV j))] with t hp he
    exact hp.1.trans (Filter.EventuallyEq.symm he)
  · exact (v 0).initial.congr' (initial_average_congr_slab (hT 0) ((hSμ 0).symm ▸ (hV 0).symm))

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

private theorem solve_ray_from_cutoff_lift {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : ReferenceDomain n) (b : ℝ) (μ : Measure (continuation D b))
    [IsLocallyFiniteMeasure μ] [Measure.Regular μ]
    (w : Space n × ℝ → ℝ) (a B : Space n × ℝ → HilbertVec n)
    (hw : MemLp w p.q volume) (ha : MemLp a p.q volume) (hB : MemLp B p.dual.q volume)
    (hside : HasZeroLateralProfile p D (Ioi b) w a)
    (hstrip : ∃ c, b < c ∧ ∀ z ∈ spaceTimeCylinder D.carrier b c, w z = 0)
    (hLtest : ∀ φ : Analysis.smoothTestSubmodule (continuation D b),
      (∫ z in continuation D b, -w z * testTimeDerivative φ.val z +
        inner ℝ (B z) (testSpatialGradient φ.val z)) = ∫ z, φ.val z.val ∂μ) :
    ∃ v : Space n × ℝ → ℝ, IsRieszMeasure p A (continuation D b) v μ ∧
      HasZeroReferenceValues p D b v := by
  let J : Space n × ℝ → HilbertVec n := fun z => A z (a z) - B z
  have hJ : MemLp J p.dual.q volume :=
    (memLp_flux p (ν := ν) (Λ := Λ) A le_rfl ha).sub hB
  let ν₀ := Internal.shiftedCoercivityConstant p ν
  let C₀ := Internal.shiftedDefectConstant p ν Λ
  let Y := (p.val * (ν₀/2)) ^ (-p.conjugate / p.val) / p.conjugate
  let M := (C₀ * (∫ z, ‖a z‖ ^ p.val) + Y * (∫ z, ‖J z‖ ^ p.conjugate)) / (ν₀ / 2)
  obtain ⟨hν₀, hC₀, _⟩ := Internal.shiftedField_coercivity_constants p
    (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hνpos : 0 < ν₀ / 2 := half_pos hν₀
  have hY : 0 ≤ Y := div_nonneg (Real.rpow_nonneg (mul_pos p.pos hνpos).le _) p.real_holder_conjugate.symm.pos.le
  obtain ⟨C, hC, hCbound⟩ := correction_profile_norm (by omega : 1 ≤ n) p D.isOpen D.isBounded
  obtain ⟨Z, hZ, hZeq⟩ := hside
  let N := ENNReal.ofReal (C ^ p.val * M) ^ p.val⁻¹ + eLpNorm Z p.q (volume.restrict (Ioi b))
  have hN : N < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr p.pos.le) ENNReal.ofReal_ne_top, hZ.eLpNorm_lt_top⟩
  apply exists_ray_of_fixed_source_slabs hn p (ν := ν) (Λ := Λ) A D b μ N hN
  intro T hbT
  let S := spaceTimeCylinder D.carrier b T
  have hS : IsOpen S := D.isOpen.prod isOpen_Ioo
  have hSU : S ⊆ continuation D b := fun _ hz => ⟨hz.1, hz.2.1⟩
  let m := cylinderMeasure D.carrier b T
  have hm : m = volume.restrict S := Measure.prod_restrict _ _
  have hmle : m ≤ volume := hm.le.trans Measure.restrict_le_self
  obtain ⟨W, hW, hstart⟩ := Internal.monotone_mixed_energy_evolution
    (by omega : 1 ≤ n) p ν Λ A D.carrier D.isOpen D.isBounded b T hbT a J
    (ha.restrict S) (hJ.restrict S) 0 MemLp.zero 0 le_rfl 0
  have hW' : MixedSlabBalance W A a B 0 0 := by
    simpa only [J, sub_sub_cancel] using hW
  have hab := correction_power_budget p D.isOpen hbT ν Λ A a J
    (ha.mono_measure hmle) (hJ.mono_measure hmle) W hW hstart
  have hga : (∫ z, ‖W.gradient z‖ ^ p.val ∂m) ≤ M := by
    have hpa : Integrable (fun z => ‖a z‖ ^ p.val) volume := by
      simpa only [p.q_toReal] using ha.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hpJ : Integrable (fun z => ‖J z‖ ^ p.conjugate) volume := by
      simpa only [p.dual.q_toReal, Exponent.dual_val] using
        hJ.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
    apply (le_div_iff₀ hνpos).mpr
    rw [mul_comm]
    exact hab.trans (add_le_add
      (mul_le_mul_of_nonneg_left (integral_mono_measure hmle (ae_of_all _ fun _ => by positivity) hpa) hC₀.le)
      (mul_le_mul_of_nonneg_left (integral_mono_measure hmle (ae_of_all _ fun _ => by positivity) hpJ) hY))
  have hN' : eLpNorm (correctionZeroProfile p D.isOpen W) p.q (volume.restrict (Ioo b T)) ≤
      ENNReal.ofReal (C ^ p.val * M) ^ p.val⁻¹ := by
    have h := (hCbound W).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hga (by positivity : 0 ≤ C ^ p.val)))
    exact (ENNReal.rpow_rpow_inv p.pos.ne' _).symm.trans_le
      (ENNReal.rpow_le_rpow h (inv_nonneg.mpr p.pos.le))
  have htS : Ioo b T ⊆ Ioi b := fun _ ht => ht.1
  have htm := Measure.restrict_mono_set (volume : Measure ℝ) htS
  have hZs := ae_mono htm hZeq
  have hZmem := hZ.mono_measure htm
  let incl := ZeroTraceClass.toSobolev p D.isOpen
  have hliftE : HasEnergyOn p D.carrier b T w a :=
    hasEnergyOn_of_profile D.isOpen D.isBounded (fun t => incl (Z t))
      (incl.toContinuousLinearMap.comp_memLp' hZmem)
      (hw.mono_measure hmle).aestronglyMeasurable (ha.mono_measure hmle).aestronglyMeasurable hZs
  let i := Set.inclusion hSU
  have hi : Topology.IsOpenEmbedding i := .inclusion hSU (hS.preimage continuous_subtype_val)
  let : IsLocallyFiniteMeasure (μ.comap i) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨E, hE, hfin⟩ := μ.finiteAt_nhds (i x)
    refine ⟨i ⁻¹' E, hi.continuous.continuousAt.preimage_mem_nhds hE, ?_⟩
    rw [hi.measurableEmbedding.comap_apply]
    exact (measure_mono (image_preimage_subset i E)).trans_lt hfin
  let : Measure.Regular (μ.comap i) := Measure.Regular.comap' μ hi
  have hLtestS (φ : Analysis.smoothTestSubmodule S) :
      (∫ z in S, -w z * testTimeDerivative φ.val z +
        inner ℝ (B z) (testSpatialGradient φ.val z)) = ∫ z : S, φ.val z.val ∂(μ.comap i) := by
    rw [source_integral_restrict hS hSU μ φ]
    have htest := hLtest (smoothTestOfSubset hSU φ)
    change (∫ z in continuation D b, -w z * testTimeDerivative φ.val z +
      inner ℝ (B z) (testSpatialGradient φ.val z)) = ∫ z, φ.val z.val ∂μ at htest
    rw [← htest]
    let g : Space n × ℝ → ℝ := fun z => -w z * testTimeDerivative φ.val z +
      inner ℝ (B z) (testSpatialGradient φ.val z)
    change (∫ z in S, g z) = ∫ z in continuation D b, g z
    have hzero (z : Space n × ℝ) (hz : z ∉ S) : g z = 0 := by
      have hz' : z ∉ tsupport φ.val := fun h => hz (φ.property.2.2 h)
      have hd : testTimeDerivative φ.val z = 0 := by
        rw [testTimeDerivative, fderiv_of_notMem_tsupport ℝ hz', zero_apply]
      have hg := image_eq_zero_of_notMem_tsupport
        (fun h => hz' (Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset φ.val h))
      exact by simp only [g, hd, hg, mul_zero, inner_zero_right, add_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hzero z (fun h => hz (hSU h)))]
  obtain ⟨hE, hR⟩ := correction_with_lift_slab p ν Λ A D hbT hliftE
    (hB.mono_measure hmle) hLtestS W hW'
  obtain ⟨hPm, hPs⟩ := correction_zero_profile p D.isOpen W
  let P := correctionZeroProfile p D.isOpen W + Z
  have hP : MemLp P p.q (volume.restrict (Ioo b T)) := hPm.add hZmem
  have hPe : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((P t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => (w + W.value) (x,t)) ∧
      ((P t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        (fun x => (a + W.gradient) (x,t)) := by
    filter_upwards [hPs, hZs] with t hp hz
    constructor
    · change (((correctionZeroProfile p D.isOpen W t).val.fst + (Z t).val.fst : Lp ℝ p.q _) :
          Space n → ℝ) =ᵐ[_] _
      exact ((Lp.coeFn_add _ _).trans (hp.1.add hz.1)).trans
        (ae_of_all _ fun _ => add_comm _ _)
    · change (((correctionZeroProfile p D.isOpen W t).val.snd + (Z t).val.snd : Lp (HilbertVec n) p.q _) :
          Space n → HilbertVec n) =ᵐ[_] _
      exact ((Lp.coeFn_add _ _).trans (hp.2.add hz.2)).trans
        (ae_of_all _ fun _ => add_comm _ _)
  have hInit : Tendsto (fun δ : {δ : ℝ // 0 < δ} =>
      positiveInitialSquareAverage D.carrier b (w + W.value) δ δ.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    obtain ⟨c, hbc, hzero⟩ := hstrip
    have hS' : IsOpen (spaceTimeCylinder D.carrier b c) := D.isOpen.prod isOpen_Ioo
    have hm' : cylinderMeasure D.carrier b c = volume.restrict (spaceTimeCylinder D.carrier b c) :=
      Measure.prod_restrict _ _
    have he : W.value =ᵐ[cylinderMeasure D.carrier b c] w + W.value := by
      rw [hm']
      apply (ae_restrict_mem hS'.measurableSet).mono
      intro z hz
      rw [Pi.add_apply, hzero z hz, zero_add]
    exact (initial_average_of_path hbT W.path hstart W.value W.value_eq).congr'
      (initial_average_congr_slab hbc he)
  refine ⟨⟨w + W.value, a + W.gradient, P, hP, hPe, hE, hR, hInit⟩, ?_⟩
  exact (eLpNorm_add_le p.q_one_lt.le).trans (add_le_add hN'
    (eLpNorm_mono_measure _ htm))

end PParabolic.Coefficient.Internal
namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open scoped ENNReal Topology ContDiff InnerProductSpace
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient
  testSpatialGradient_mul_time)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff ae_spatial_sections
  hasEnergyOn_of_profile memLp_testTimeDerivative memLp_testSpatialGradient)
open Coefficient.Internal (CorrectionSlab MixedSlabBalance)

private theorem localized_gradient_memLp {n : ℕ} (p : Exponent)
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (h : WeakData p A U u G 0) (χ : Analysis.smoothTestSubmodule U) :
    MemLp (fun z => χ.val z • G z + u z • testSpatialGradient χ.val z) p.q volume := by
  let S := tsupport χ.val
  have hS : MeasurableSet S := (isClosed_tsupport χ.val).measurableSet
  obtain ⟨hu, hG⟩ := h.rawEnergy.memLp_compact h.isOpen χ.property.2.1 χ.property.2.2
  have hχ : MemLp χ.val ∞ (volume.restrict S) :=
    χ.property.1.continuous.memLp_of_hasCompactSupport χ.property.2.1
  have hgrad := memLp_testSpatialGradient χ.property.1 χ.property.2.1 (⊤ : ℝ≥0∞) (volume.restrict S)
  have hmul : MemLp (fun z => u z • testSpatialGradient χ.val z) p.q (volume.restrict S) :=
    hu.smul hgrad
  apply memLp_of_support_subset hS ((hχ.smul hG).add hmul)
  intro z hz
  by_contra hn
  have hχz := image_eq_zero_of_notMem_tsupport hn
  have hg := image_eq_zero_of_notMem_tsupport (fun hz' => hn
    (Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset χ.val hz'))
  apply hz
  change χ.val z • G z + u z • testSpatialGradient χ.val z = 0
  rw [hχz, hg, zero_smul, smul_zero, add_zero]

private theorem fixed_source_realization {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (d₁ d₂ : CapacityDatum n)
    (hR : continuation d₁.domain d₁.bottom ⊆ continuation d₂.domain d₂.bottom)
    (hK : d₁.compactSet = d₂.compactSet)
    {μ : Measure (continuation d₂.domain d₂.bottom)} {u : Space n × ℝ → ℝ}
    (hμ : IsRieszMeasure p A (continuation d₂.domain d₂.bottom) u μ)
    (hs : μ.support ⊆ Subtype.val ⁻¹' d₂.compactSet)
    (hdata : HasZeroReferenceValues p d₂.domain d₂.bottom u)
    (hu : ∀ z ∈ continuation d₂.domain d₂.bottom, u z ∈ Icc 0 d₂.height) :
    ∃ v : Space n × ℝ → ℝ, IsRieszMeasure p A (continuation d₁.domain d₁.bottom) v
      (μ.comap (Set.inclusion hR)) ∧ HasZeroReferenceValues p d₁.domain d₁.bottom v := by
  let D := d₁.domain
  let b := d₁.bottom
  let T := d₁.top
  let U := continuation D b
  let S := spaceTimeCylinder D.carrier b T
  have hSU : S ⊆ U := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hU : IsOpen U := isOpen_continuation _ _
  let i := Set.inclusion hR
  let η := μ.comap i
  have he := (Topology.IsOpenEmbedding.inclusion hR
    (hU.preimage continuous_subtype_val)).measurableEmbedding
  obtain ⟨G, hG⟩ := hμ
  let : IsLocallyFiniteMeasure μ := hG.2.1
  let hGU := hG.restrict hU hR
  let : IsLocallyFiniteMeasure η := hGU.2.1
  let : Measure.Regular η := hGU.2.2.1
  have hKae : ∀ᵐ z ∂η, z.val ∈ d₁.compactSet := by
    have hl : ∀ᵐ z ∂μ, z.val ∈ d₂.compactSet :=
      Filter.mem_of_superset μ.support_mem_ae hs
    have hs' : ∀ᵐ z ∂η.map i, z.val ∈ d₂.compactSet := by
      rw [show η.map i = μ.restrict (range i) from he.map_comap μ]
      exact ae_restrict_of_ae hl
    have h := ae_of_ae_map he.measurable.aemeasurable hs'
    rw [hK]
    exact h
  obtain ⟨q, θ, χ₀, hq, hqc, hqs, hθ, hθc, hθs, hθ01, hχ, hχK⟩ :=
    exists_product_source_cutoff D.isOpen d₁.isCompact (show d₁.compactSet ⊆ S from d₁.subset)
  let χ := smoothTestOfSubset hSU χ₀
  let w : Space n × ℝ → ℝ := fun z => χ.val z * u z
  let F : Space n × ℝ → HilbertVec n := fun z => χ.val z • A z (G z)
  let f : Space n × ℝ → ℝ := fun z =>
    u z * testTimeDerivative χ.val z - inner ℝ (A z (G z)) (testSpatialGradient χ.val z)
  let a : Space n × ℝ → HilbertVec n := fun z =>
    θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1)
  have hc : χ.val = fun z => θ z.2 * q z.1 := hχ
  have hχae : ∀ᵐ z ∂η, χ.val z.val = 1 :=
    hKae.mono fun z hz => hχK.self_of_nhdsSet z.val hz
  have hab (z : Space n × ℝ) (hz : z ∈ U) : |u z| ≤ d₂.height := by
    rw [abs_of_nonneg (hu z (hR hz)).1]
    exact (hu z (hR hz)).2
  obtain ⟨hw, hF, hf, heq⟩ := cutoff_riesz_residual p ν Λ A hGU d₂.height hab χ hχae
  have hθsupp : tsupport χ.val ⊆ Prod.snd ⁻¹' tsupport θ := by
    apply closure_minimal _ ((isClosed_tsupport θ).preimage continuous_snd)
    intro z hz
    by_contra h
    exact hz (by simp only [hc, image_eq_zero_of_notMem_tsupport h, zero_mul])
  have hf0 (z : Space n × ℝ) (hz : z.2 ∉ tsupport θ) : f z = 0 := by
    have hz' : z ∉ tsupport χ.val := fun h => hz (hθsupp h)
    have hd : testTimeDerivative χ.val z = 0 := by
      rw [testTimeDerivative, fderiv_of_notMem_tsupport ℝ hz', zero_apply]
    have hg := image_eq_zero_of_notMem_tsupport (fun h => hz'
      (Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset χ.val h))
    simp only [f, hd, hg, mul_zero, inner_zero_right, sub_zero]
  let k : Fin n := ⟨0, by omega⟩
  obtain ⟨L, hL, hLf⟩ := flux_of_compact_time_load k p D.isOpen D.isBounded
    (tsupport θ) hθc.isCompact hθs hf hf0
  let B := F - L
  have hB := hF.sub hL
  have hgrad (z : Space n × ℝ) :
      testSpatialGradient (fun z : Space n × ℝ => q z.1) z = smoothSpatialGradient q z.1 := by
    apply PiLp.ext
    intro k
    change fderiv ℝ (q ∘ Prod.fst) z (FunctionSpaces.Internal.basisVec k, 0) =
      fderiv ℝ q z.1 (FunctionSpaces.Internal.basisVec k)
    rw [fderiv_comp _ (hq.differentiable (by simp)).differentiableAt differentiableAt_fst,
      ContinuousLinearMap.comp_apply, fderiv_fst]
    rfl
  have ha : MemLp a p.q volume := by
    apply (localized_gradient_memLp p hGU.1 χ).ae_eq
    apply ae_of_all
    intro z
    have hχgrad : testSpatialGradient χ.val z = θ z.2 • smoothSpatialGradient q z.1 := by
      have h := testSpatialGradient_mul_time θ (fun z : Space n × ℝ => q z.1)
        hθ (hq.comp contDiff_fst) z
      rw [hc]
      exact h.trans (congrArg (fun x => θ z.2 • x) (hgrad z))
    change χ.val z • G z + u z • testSpatialGradient χ.val z =
      θ z.2 • (q z.1 • G z + u z • smoothSpatialGradient q z.1)
    have hχz : χ.val z = θ z.2 * q z.1 := congrFun hc z
    rw [hχz, hχgrad, smul_add, smul_smul, smul_smul, smul_smul, mul_comm (u z) (θ z.2)]
  obtain ⟨hbase, htimes⟩ := (prod_subset_prod_iff' (D.isConnected.nonempty.prod nonempty_Ioi)).mp hR
  have hE := HasEnergyOn.Internal.restrict
    (finite_slab_of_zero_reference p A d₂.domain (T := T) hG hdata).1 hbase
    (fun _ hz => ⟨htimes hz.1, hz.2⟩)
  have hWside : HasZeroLateralProfile p D (Ioi b) w a := by
    have hθbd (t : ℝ) : ‖θ t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hθ01 t).1]
      exact (hθ01 t).2
    simpa only [w, hc, a] using cutoff_lift_ray_profile hn p D hE (hq.of_le (by simp)) hqc hqs
      θ hθ.continuous hθs 1 hθbd
  have hstrip : ∃ c, b < c ∧ ∀ z ∈ spaceTimeCylinder D.carrier b c, w z = 0 := by
    have hb : b ∉ tsupport θ := fun h => lt_irrefl _ (hθs h).1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((isClosed_tsupport θ).isOpen_compl.mem_nhds hb)
    refine ⟨b + r, lt_add_of_pos_right _ hr, fun z hz => ?_⟩
    have ht : z.2 ∈ Metric.ball b r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.2.1)]
      linarith only [hz.2.2]
    simp only [w, hc, image_eq_zero_of_notMem_tsupport (hball ht), zero_mul]
  apply solve_ray_from_cutoff_lift hn p ν Λ A D b η w a B hw ha hB hWside hstrip
  intro φ
  let dt := testTimeDerivative φ.val
  let dx := testSpatialGradient φ.val
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hdt := memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q (volume.restrict U)
  have hdx := memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q (volume.restrict U)
  have hmain : Integrable (fun z => -w z * dt z + inner ℝ (F z) (dx z)) (volume.restrict U) :=
    ((hw.restrict U).neg.integrable_mul hdt).add (Analysis.Internal.integrable_dual_inner p (hF.restrict U) hdx)
  have hLdx : Integrable (fun z => inner ℝ (L z) (dx z)) (volume.restrict U) :=
    Analysis.Internal.integrable_dual_inner p (hL.restrict U) hdx
  change (∫ z in U, -w z * dt z + inner ℝ (F z - L z) (dx z)) = _
  simp_rw [inner_sub_left, ← add_sub_assoc]
  have hl : (∫ z in U, f z * φ.val z) = ∫ z in U, inner ℝ (L z) (dx z) := hLf φ
  have he' : (∫ z in U, -w z * dt z + inner ℝ (F z) (dx z)) =
      (∫ z : U, φ.val z.val ∂η) + ∫ z in U, f z * φ.val z := heq φ
  rw [integral_sub hmain hLdx, he', ← hl, add_sub_cancel_right]

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, consider a structural field and nested
reference cylinders with the same compact set and height. Pull back a source supported on that
set. If its larger-ray solution has zero reference values and lies between zero and the height,
the smaller-ray solution has the same zero data and lies pointwise between zero and the larger
solution. -/
theorem fixedSourceOnNestedReferences {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d₁ d₂ : CapacityDatum n)
    (hQ : cylinder d₁.toReferenceCylinder ⊆ cylinder d₂.toReferenceCylinder)
    (hK : d₁.compactSet = d₂.compactSet) (ha : d₁.height = d₂.height)
    (μ : Measure (continuation d₂.domain d₂.bottom)) (u : (Space n × ℝ) → ℝ)
    (hμ : IsRieszMeasure p A (continuation d₂.domain d₂.bottom) u μ)
    (hs : μ.support ⊆ Subtype.val ⁻¹' d₂.compactSet)
    (hdata : HasZeroReferenceValues p d₂.domain d₂.bottom u)
    (hu : ∀ z ∈ continuation d₂.domain d₂.bottom, u z ∈ Icc 0 d₂.height) :
    ∃ hR : continuation d₁.domain d₁.bottom ⊆ continuation d₂.domain d₂.bottom,
      ∃ v : (Space n × ℝ) → ℝ,
        IsRieszMeasure p A (continuation d₁.domain d₁.bottom) v (μ.comap (Set.inclusion hR)) ∧
        HasZeroReferenceValues p d₁.domain d₁.bottom v ∧
        ∀ z ∈ continuation d₁.domain d₁.bottom, 0 ≤ v z ∧ v z ≤ u z ∧ v z ≤ d₁.height := by
  exact fixed_source_of_zero_reference_realization hn p (ν := ν) (Λ := Λ) A d₁ d₂ hQ ha μ u hμ hdata hu
    (fun hR => fixed_source_realization hn p ν Λ A d₁ d₂ hR hK hμ hs hdata hu)

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

open Analysis.Comparison (comparisonBox lowerRegularization)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)
open Analysis.Internal.PotentialTheory (exists_smoothTest_cutoff restrictSmoothTest)
open PParabolic.Analysis renaming
  LocalEnergy.Singular.Lower.essLiminf_congr_ae → essLiminf_congr_ae,
  LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt → essLiminf_eq_of_continuousAt,
  LocalEnergy.Singular.Lower.essLiminf_mono_ae → essLiminf_mono_ae
open Equation.LocalEnergy.Weak
  (testSpatialGradient testTimeDerivative testSpatialGradient_mul_time testTimeDerivative_mul_time)
open PParabolic.Coefficient.Internal

variable {n : ℕ}

private theorem capacity_ae_mem_of_support_local {U C : Set (Space n × ℝ)} (μ : Measure U)
    (hs : μ.support ⊆ Subtype.val ⁻¹' C) :
    ∀ᵐ z ∂μ, z.val ∈ C :=
  (ae_iff.mpr μ.support_mem_ae : ∀ᵐ z ∂μ, z ∈ μ.support).mono (fun _ hz => hs hz)

theorem _root_.PParabolic.Coefficient.Internal.capacity_ae_mem_of_support
    {U C : Set (Space n × ℝ)} (μ : Measure U)
    (hs : μ.support ⊆ Subtype.val ⁻¹' C) :
    ∀ᵐ z ∂μ, z.val ∈ C :=
  capacity_ae_mem_of_support_local μ hs

private theorem capacity_mass_eq_univ_local {U C : Set (Space n × ℝ)} (μ : Measure U)
    (hs : μ.support ⊆ Subtype.val ⁻¹' C) :
    μ (Subtype.val ⁻¹' C) = μ univ := by
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  calc
    μ univ ≤ μ (Subtype.val ⁻¹' C) + μ (Subtype.val ⁻¹' C)ᶜ := measure_univ_le_add_compl _
    _ = _ := by rw [show μ (Subtype.val ⁻¹' C)ᶜ = 0 from ae_iff.mp
      (capacity_ae_mem_of_support_local μ hs), add_zero]

theorem _root_.PParabolic.Coefficient.Internal.capacity_mass_eq_univ {U C : Set (Space n × ℝ)} (μ : Measure U)
    (hs : μ.support ⊆ Subtype.val ⁻¹' C) :
    μ (Subtype.val ⁻¹' C) = μ univ :=
  capacity_mass_eq_univ_local μ hs

private theorem capacity_test_convergence {ι : Type*} {l : Filter ι}
    {U : Set (Space n × ℝ)} {μ : ι → Measure U} {m : Measure U}
    (h : ConvergesOnCompactTests l μ m) (φ : Analysis.smoothTestSubmodule U) :
    Tendsto (fun j => ∫ z : U, φ.val z.val ∂μ j) l
      (𝓝 (∫ z : U, φ.val z.val ∂m)) :=
  h (restrictSmoothTest φ) (restrictSmoothTest φ).continuous (restrictSmoothTest φ).hasCompactSupport

/-- A common compact carrier gives total mass convergence from compact tests. -/
private theorem capacity_mass_convergence_local {ι : Type*} {l : Filter ι}
    {U C : Set (Space n × ℝ)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {μ : ι → Measure U} {m : Measure U} (hm : IsLocallyFiniteMeasure m)
    (hμ : ∀ j, IsLocallyFiniteMeasure (μ j))
    (hms : m.support ⊆ Subtype.val ⁻¹' C) (hμs : ∀ j, (μ j).support ⊆ Subtype.val ⁻¹' C)
    (hconv : ∀ φ : Analysis.smoothTestSubmodule U,
      Tendsto (fun j => ∫ z : U, φ.val z.val ∂μ j) l (𝓝 (∫ z : U, φ.val z.val ∂m))) :
    Tendsto (fun j => μ j univ) l (𝓝 (m univ)) := by
  obtain ⟨χ, _, hχ⟩ := exists_smoothTest_cutoff hU hC hCU
  have hc : IsCompact (Subtype.val ⁻¹' C : Set U) :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' hC (by simpa only [Subtype.range_coe])
  have hmass (ρ : Measure U) (hρ : IsLocallyFiniteMeasure ρ)
      (hs : ρ.support ⊆ Subtype.val ⁻¹' C) :
      ENNReal.ofReal (∫ z : U, χ.val z.val ∂ρ) = ρ univ := by
    let : IsLocallyFiniteMeasure ρ := hρ
    have hfin : ρ univ < ⊤ := by
      rw [← capacity_mass_eq_univ_local ρ hs]
      exact hc.measure_lt_top
    calc
      _ = ENNReal.ofReal (∫ _ : U, (1 : ℝ) ∂ρ) := congrArg ENNReal.ofReal
        (integral_congr_ae ((capacity_ae_mem_of_support_local ρ hs).mono fun _ hz =>
          subset_of_mem_nhdsSet hχ hz))
      _ = ρ univ := by simp [measureReal_def, ENNReal.ofReal_toReal hfin.ne]
  simpa only [Function.comp_def, hmass m hm hms, fun j => hmass (μ j) (hμ j) (hμs j)]
    using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hconv χ)

theorem _root_.PParabolic.Coefficient.Internal.capacity_mass_convergence {ι : Type*} {l : Filter ι}
    {U C : Set (Space n × ℝ)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {μ : ι → Measure U} {m : Measure U} (hm : IsLocallyFiniteMeasure m)
    (hμ : ∀ j, IsLocallyFiniteMeasure (μ j))
    (hms : m.support ⊆ Subtype.val ⁻¹' C) (hμs : ∀ j, (μ j).support ⊆ Subtype.val ⁻¹' C)
    (hconv : ∀ φ : Analysis.smoothTestSubmodule U,
      Tendsto (fun j => ∫ z : U, φ.val z.val ∂μ j) l (𝓝 (∫ z : U, φ.val z.val ∂m))) :
    Tendsto (fun j => μ j univ) l (𝓝 (m univ)) :=
  capacity_mass_convergence_local hU hC hCU hm hμ hms hμs hconv

/-- Signed convergence on tests eventually disjoint from the sources gives
the homogeneous equation using the existing gradient of the limit. -/
private theorem capacity_homogeneous_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : Exponent} {A : StructureOperator n} {U K : Set (Space n × ℝ)}
    (hU : IsOpen U) (hK : IsClosed K)
    {u : Space n × ℝ → ℝ} {m : Measure U} (hm : IsRieszMeasure p A U u m)
    {μ : ι → Measure U} {N : ι → Set (Space n × ℝ)}
    (hs : ∀ j, (μ j).support ⊆ Subtype.val ⁻¹' N j)
    (hnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in l, N j ⊆ O)
    (htest : ∀ φ : Analysis.smoothTestSubmodule U,
      Tendsto (fun j => ∫ z : U, φ.val z.val ∂μ j) l (𝓝 (∫ z : U, φ.val z.val ∂m))) :
    Coefficient.IsWeakSolution p A (U \ K) u ∧ m.support ⊆ Subtype.val ⁻¹' K := by
  obtain ⟨G, hG⟩ := hm
  let V := U \ K
  have hV : IsOpen V := hU.sdiff hK
  have hVU : V ⊆ U := sdiff_subset
  have hhom : Coefficient.IsWeakSolution p A V u := by
    refine ⟨G, hG.1.restrict hV hVU, fun φ => ?_⟩
    let ψ := smoothTestOfSubset hVU φ
    have hlim0 : Tendsto (fun j => ∫ z : U, ψ.val z.val ∂μ j) l (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hnear (tsupport φ.val)ᶜ (isClosed_tsupport φ.val).isOpen_compl
        (fun z hzK hzφ => (φ.property.2.2 hzφ).2 hzK)] with j hj
      rw [← integral_zero U]
      exact integral_congr_ae ((capacity_ae_mem_of_support_local (μ j) (hs j)).mono fun _ hz =>
        (image_eq_zero_of_notMem_tsupport (hj hz)).symm)
    rw [integral_weakIntegrand_of_subset hVU φ, hG.2.2.2 ψ,
      tendsto_nhds_unique (htest ψ) hlim0]
    simp
  exact ⟨hhom, hG.support_subset_of_weakSolution hK hhom⟩

/-- The continuous penalty rays and their supported Riesz limit for a continuous obstacle. -/
structure _root_.PParabolic.Coefficient.Internal.CapacityObstacleApproximation
    (p : Exponent) (A : StructureOperator n)
    (Q : ReferenceCylinder n) (ψ : ObstacleDatum Q.domain Q.bottom) (a : ℝ) where
  potential : Space n × ℝ → ℝ
  source : Measure (continuation Q.domain Q.bottom)
  penalty : PositiveIndex → Space n × ℝ → ℝ
  penaltyGradient : PositiveIndex → Space n × ℝ → HilbertVec n
  penaltyRay : ∀ k, HasPenaltyRay p A Q ψ k (penalty k) (penaltyGradient k)
  penaltyContinuous : ∀ k, ContinuousOn (penalty k) (continuation Q.domain Q.bottom)
  identifies : IsObstaclePotential p A Q ψ potential
  continuous : ContinuousOn potential (continuation Q.domain Q.bottom)
  bounded : ∀ z ∈ continuation Q.domain Q.bottom, potential z ∈ Icc 0 a
  riesz : IsRieszMeasure p A (continuation Q.domain Q.bottom) potential source
  support : source.support ⊆ Subtype.val ⁻¹' tsupport ψ.function
  penaltyRiesz : ∀ k, IsRieszMeasure p A (continuation Q.domain Q.bottom) (penalty k)
    (penaltyMeasure Q (penaltySource k ψ.function (penalty k)))
  penaltyBounded : ∀ k z, z ∈ continuation Q.domain Q.bottom → penalty k z ∈ Icc 0 a
  penaltySupport : ∀ k, (penaltyMeasure Q (penaltySource k ψ.function (penalty k))).support ⊆
    Subtype.val ⁻¹' tsupport ψ.function
  closedZero : ∀ k T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T (penalty k)
  locallyUniform : TendstoLocallyUniformlyOn penalty potential atTop (continuation Q.domain Q.bottom)
  converges : ConvergesOnCompactTests atTop
    (fun k => penaltyMeasure Q (penaltySource k ψ.function (penalty k))) source

open PParabolic.Coefficient.Internal (CapacityObstacleApproximation)

/-- The continuous penalty rays and their supported Riesz limit for one
continuous obstacle on the full reference continuation. -/
private theorem exists_capacity_obstacle_approximation (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 < a) (ψ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψQ : tsupport ψ.function ⊆ cylinder Q) :
    Nonempty (CapacityObstacleApproximation p A Q ψ a) := by
  let U := continuation Q.domain Q.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hray (k : PositiveIndex) := penaltyContinuation hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ k
  choose v G hv _ _ _ _ _ using hray
  choose u hu hclosed hc hb using fun k =>
    Internal.penalty_continuous_ray hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ k (v k) (G k) (hv k)
  let w (z : Space n × ℝ) : ℝ := ⨆ k, u k z
  have hidentify := penaltyIdentifyLimit hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ ha u G hu hclosed
  have hinc (z : Space n × ℝ) (hz : z ∈ U) : Monotone (fun k => u k z) := by
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    have hsub : spaceTimeCylinder Q.domain.carrier Q.bottom T ⊆ U :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    exact Internal.penalty_order_on_slab hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ u G hu
      (hz.2.trans hzT) (fun k => (hc k).mono hsub)
      (fun k y hy => (hb k y (hsub hy)).1) z ⟨hz.1, hz.2, hzT⟩
  have htend (z : Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun k => u k z) atTop (𝓝 (w z)) :=
    tendsto_atTop_ciSup (hinc z hz) ⟨a, by rintro _ ⟨k, rfl⟩; exact (hb k z hz).2⟩
  have hwb (z : Space n × ℝ) (hz : z ∈ U) : w z ∈ Icc 0 a :=
    isClosed_Icc.mem_of_tendsto (htend z hz) (Eventually.of_forall fun k => hb k z hz)
  obtain ⟨hwc, hlocal⟩ := penaltyLocallyUniform hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ ha
    u G hu hc w hidentify htend (fun k z hz =>
      ⟨(hb k z hz).1, hinc z hz (Nat.le_succ k.val), (hb _ z hz).2⟩)
  obtain ⟨m, hm, hk, hconv⟩ := penaltyRieszConvergence hn p hp ν Λ ν₁ A Q a ha.le
    ψ hψ hψa hψQ ha u G hu hc w hidentify
  let μ (k : PositiveIndex) := penaltyMeasure Q (penaltySource k ψ.function (u k))
  have hs (k : PositiveIndex) : (μ k).support ⊆ Subtype.val ⁻¹' tsupport ψ.function := by
    let S : Set U := Subtype.val ⁻¹' tsupport ψ.function
    have hS : IsClosed S := (isClosed_tsupport ψ.function).preimage continuous_subtype_val
    apply Measure.support_subset_of_isClosed hS
    change ((volume.comap Subtype.val : Measure U).withDensity
      (fun z => ENNReal.ofReal (penaltySource k ψ.function (u k) z.val))) Sᶜ = 0
    rw [withDensity_apply _ hS.measurableSet.compl]
    rw [show (∫⁻ z in Sᶜ, ENNReal.ofReal (penaltySource k ψ.function (u k) z.val)
          ∂(volume.comap Subtype.val : Measure U)) =
        ∫⁻ _ in Sᶜ, (0 : ℝ≥0∞) ∂(volume.comap Subtype.val : Measure U) by
      apply setLIntegral_congr_fun hS.measurableSet.compl
      intro z hz
      have hzψ := image_eq_zero_of_notMem_tsupport (show z.val ∉ tsupport ψ.function from hz)
      simp [penaltySource, hzψ, max_eq_right (neg_nonpos.mpr (hb k z.val z.property).1)]]
    simp
  obtain ⟨_, hms⟩ := capacity_homogeneous_limit hU (isClosed_tsupport ψ.function) hm hs
    (fun _ _ hsub => Eventually.of_forall fun _ => hsub) (capacity_test_convergence hconv)
  exact ⟨⟨w, m, u, G, hu, hc, hidentify, hwc, hwb, hm, hms, fun k => ⟨G k, hk k⟩,
    hb, hs, hclosed, hlocal, hconv⟩⟩

theorem _root_.PParabolic.Coefficient.Internal.exists_capacityObstacleApproximation
    (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 < a) (ψ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψQ : tsupport ψ.function ⊆ cylinder Q) :
    Nonempty (CapacityObstacleApproximation p A Q ψ a) :=
  exists_capacity_obstacle_approximation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ

/-- Select one penalty parameter per obstacle so that the approximation error
vanishes on each compact subset of the ray. -/
private theorem capacity_penalty_diagonal {U : Set (Space n × ℝ)} (hU : IsOpen U)
    (v : ℕ → Space n × ℝ → ℝ) (u : ℕ → PositiveIndex → Space n × ℝ → ℝ)
    (h : ∀ j, TendstoLocallyUniformlyOn (u j) (v j) atTop U) :
    ∃ k : ℕ → PositiveIndex, ∀ z ∈ U,
      Tendsto (fun j => dist (v j z) (u j (k j) z)) atTop (𝓝 0) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (j : ℕ) : Set (Space n × ℝ) := Subtype.val '' E j
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hK (j : ℕ) : K j ⊆ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hchoose (j : ℕ) : ∃ k, ∀ z ∈ K j, dist (v j z) (u j k z) < ε j := by
    have hc : IsCompact (K j) := (E.isCompact j).image continuous_subtype_val
    have hlocal := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      ((h j).mono (hK j))
    exact (Metric.tendstoUniformlyOn_iff.mp hlocal (ε j) (he j)).exists
  choose k hk using hchoose
  refine ⟨k, fun z hz => ?_⟩
  let x : U := ⟨z, hz⟩
  obtain ⟨i, hi⟩ := E.exists_mem x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he0
    (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop i).mono fun j hij => (hk j z ⟨x, E.subset hij hi, rfl⟩).le)

/-- A common cutoff bounds the diagonal penalty profiles on the entire ray.
The same compact buffer gives a common source-free strip at the bottom. -/
private theorem capacity_zero_reference_of_outer_limit (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hf : IsOuterObstacleFamily d ψ N) (hc : ∀ j, Continuous (ψ j).function)
    (P : ∀ j, CapacityObstacleApproximation p A d.toReferenceCylinder (ψ j) d.height)
    (w : Space n × ℝ → ℝ)
    (hw : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom),
      Tendsto (fun j => (P j).potential z) atTop (𝓝 (w z))) :
    HasZeroReferenceValues p d.domain d.bottom w := by
  let Q := d.toReferenceCylinder
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hsupp (j : ℕ) : tsupport (ψ j).function ⊆ N 0 :=
    (hf.2.2.1 j).2.2.2.1.trans (hf.1 (Nat.zero_le j))
  have hsuppQ (j : ℕ) : tsupport (ψ j).function ⊆ cylinder Q :=
    (hsupp j).trans (hf.2.2.1 0).2.2.1
  have hheight (j : ℕ) (z : Space n × ℝ) : (ψ j).function z ≤ d.height :=
    ((hf.2.2.1 j).2.2.2.2 z).1
  obtain ⟨η, hη, hηc, hηQ, hη01, hηone⟩ := Analysis.Internal.exists_smooth_compact_cutoff
    (hf.2.2.1 0).1 (isOpen_cylinder Q) (hf.2.2.1 0).2.2.1
  obtain ⟨V, hVo, hNV, hV⟩ := mem_nhdsSet_iff_exists.mp hηone
  have hplateau (j : ℕ) : tsupport (ψ j).function ⊆ interior {z | η z = 1} :=
    (hsupp j).trans (hNV.trans (interior_maximal hV hVo))
  obtain ⟨C, hC⟩ := penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q d.height d.height_pos
    η hη hηc hηQ hη01
  obtain ⟨k, hk⟩ := capacity_penalty_diagonal hU
    (fun j => (P j).potential) (fun j => (P j).penalty) (fun j => (P j).locallyUniform)
  let v (j : ℕ) := (P j).penalty (k j)
  let G (j : ℕ) := (P j).penaltyGradient (k j)
  have hv (j : ℕ) : HasPenaltyRay p A Q (ψ j) (k j) (v j) (G j) := (P j).penaltyRay (k j)
  have henergy (j : ℕ) := hC (ψ j) (hc j) (hheight j) (hplateau j) (k j) (v j) (G j) (hv j)
  have hGmeas (j : ℕ) : AEStronglyMeasurable (G j) (volume.restrict U) := by
    rw [show U = continuation d.domain d.bottom from rfl, ← Internal.penalty_slab_cover,
      aestronglyMeasurable_iUnion_iff]
    intro i
    have hT : Q.bottom < Q.bottom + (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (hv j _ hT).1.1.rawEnergy.2.1
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (w z)) := by
    filter_upwards [hw, ae_restrict_mem hU.measurableSet] with z hz hzU
    exact hz.congr_dist (hk z hzU)
  have hmeas : AEStronglyMeasurable w (volume.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (P j).continuous.aestronglyMeasurable hU.measurableSet) hw
  refine ⟨hmeas, Internal.penalty_ordered_limit_profile hn p d.domain d.bottom C v G
    (fun j => (henergy j).2.2.2.2) hGmeas (fun j => (henergy j).2.2.1)
    (fun j => (henergy j).2.2.2.1) d.height d.height_pos.le w hmeas
    (fun j => (ae_restrict_mem hU.measurableSet).mono fun z hz => (P j).penaltyBounded (k j) z hz)
    hlim, ?_⟩
  obtain ⟨c, hbc, hNc⟩ : ∃ c : ℝ, Q.bottom < c ∧ ∀ z ∈ N 0, c ≤ z.2 := by
    by_cases hne : (N 0).Nonempty
    · obtain ⟨z, hz, hm⟩ := (hf.2.2.1 0).1.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨z.2, ((hf.2.2.1 0).2.2.1 hz).2.1, hm⟩
    · exact ⟨Q.top, Q.bottom_lt_top, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let S := spaceTimeCylinder d.domain.carrier d.bottom c
  have hS : IsOpen S := d.domain.isOpen.prod isOpen_Ioo
  have hSU : S ⊆ U := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hzero (j : ℕ) : EqOn (v j) 0 S :=
    Internal.penalty_zero_on_source_free_start hn p hp ν Λ ν₁ A Q d.height d.height_pos.le
      (ψ j) (hc j) (hheight j) (hsuppQ j) hbc (fun z hz => hNc z (hsupp j hz))
      (k j) (v j) (G j) (hv j) ((P j).penaltyContinuous (k j))
  have hstart : w =ᵐ[volume.restrict S] (0 : Space n × ℝ → ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hSU) hlim,
      ae_restrict_mem hS.measurableSet] with z hz hzS
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr fun j => (hzero j hzS).symm)
  have hstart' : w =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom c]
      (0 : Space n × ℝ → ℝ) := by
    rw [GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact hstart
  exact (Internal.penalty_initial_average_of_zero_slab d.domain hbc 0 (fun _ _ => rfl)).congr'
    (initial_average_congr_slab hbc hstart').symm

/-- The height-bounded compact balayage retains zero reference data on the
full ray under approximation by smooth outer obstacles. -/
theorem compactBalayageReferenceData (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃ u : (Space n × ℝ) → ℝ, (∀ z : continuation d.domain d.bottom,
      (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
      Coefficient.IsWeakSupersolution p A (continuation d.domain d.bottom) u ∧
      HasZeroReferenceValues p d.domain d.bottom u := by
  classical
  obtain ⟨ψ, N, hf, hsmooth, _⟩ := generalOuterObstacles d
  have hc (j : ℕ) : Continuous (ψ j).function := (hsmooth j).1.continuous
  let P (j : ℕ) : CapacityObstacleApproximation p A d.toReferenceCylinder (ψ j) d.height :=
    Classical.choice (exists_capacity_obstacle_approximation hn p hp ν Λ ν₁ A
      d.toReferenceCylinder d.height d.height_pos (ψ j) (hc j)
      (fun z => ((hf.2.2.1 j).2.2.2.2 z).1)
      ((hf.2.2.1 j).2.2.2.1.trans (hf.2.2.1 j).2.2.1))
  obtain ⟨w, m, hw, hm, hlim, _⟩ := outerObstacleConvergence hn p hp ν Λ ν₁ A d ψ N hf hc
    (fun j => (P j).potential) (fun j => (P j).source) (fun j => ⟨(P j).identifies, (P j).riesz⟩)
  obtain ⟨u, hu, _⟩ := bounded_balayage_real_comparison hn p hp ν Λ ν₁ A d.domain d.bottom
    (compactObstacle d) d.height d.height_pos.le (indicator_le_self' (fun _ _ => d.height_pos.le))
  refine ⟨w, fun z => ⟨hw z, ?_⟩, hm.to_weakSupersolution,
    capacity_zero_reference_of_outer_limit hn p hp ν Λ ν₁ A d ψ N hf hc P w hlim⟩
  rw [EReal.coe_injective ((hw z).trans (hu z).1.symm)]
  exact (hu z).2

/-- The full essential lower limit only uses the measure near the point. -/
private theorem capacity_ess_liminf_restrict {U V : Set (Space n × ℝ)}
    (hV : IsOpen V) (hVU : V ⊆ U) (u : Space n × ℝ → ℝ) (z : V) :
    essLiminf U u ⟨z.val, hVU z.property⟩ = essLiminf V u z := by
  unfold essLiminf
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le s (le_iSup_of_le hs ?_)
    exact essInf_antitone_measure
      (Measure.restrict_mono Subset.rfl (Measure.restrict_mono_set _ hVU)).absolutelyContinuous
  · refine iSup_le fun s => iSup_le fun hs => ?_
    refine le_iSup_of_le (s ∩ V) (le_iSup_of_le (inter_mem hs (hV.mem_nhds z.property)) ?_)
    rw [← Measure.restrict_restrict' hV.measurableSet,
      Measure.restrict_restrict_of_subset hVU]

theorem _root_.PParabolic.Coefficient.Internal.capacity_essLiminf_restrict {U V : Set (Space n × ℝ)}
    (hV : IsOpen V) (hVU : V ⊆ U) (u : Space n × ℝ → ℝ) (z : V) :
    essLiminf U u ⟨z.val, hVU z.property⟩ = essLiminf V u z :=
  capacity_ess_liminf_restrict hV hVU u z

/-- The compact balayage has its signed homogeneous equation and continuous
representative off the compact set on the full continuation. -/
theorem compactBalayageOffSupport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃ (u : (Space n × ℝ) → ℝ) (μ : Measure (continuation d.domain d.bottom)),
      (∀ z : continuation d.domain d.bottom,
        (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
      IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
      μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      Coefficient.IsWeakSolution p A (continuation d.domain d.bottom \ d.compactSet) u ∧
      ContinuousOn u (continuation d.domain d.bottom \ d.compactSet) := by
  classical
  let U := continuation d.domain d.bottom
  let V := U \ d.compactSet
  have hU : IsOpen U := isOpen_continuation _ _
  have hV : IsOpen V := hU.sdiff d.isCompact.isClosed
  have hVU : V ⊆ U := sdiff_subset
  obtain ⟨ψ, N, hf, hsmooth, hnear⟩ := generalOuterObstacles d
  let P (j : ℕ) : CapacityObstacleApproximation p A d.toReferenceCylinder (ψ j) d.height :=
    Classical.choice (exists_capacity_obstacle_approximation hn p hp ν Λ ν₁ A
      d.toReferenceCylinder d.height d.height_pos (ψ j) (hsmooth j).1.continuous
      (fun z => ((hf.2.2.1 j).2.2.2.2 z).1)
      ((hf.2.2.1 j).2.2.2.1.trans (hf.2.2.1 j).2.2.1))
  obtain ⟨w, m, hw, hm, _, hconv⟩ := outerObstacleConvergence hn p hp ν Λ ν₁ A d ψ N hf
    (fun j => (hsmooth j).1.continuous) (fun j => (P j).potential) (fun j => (P j).source)
    (fun j => ⟨(P j).identifies, (P j).riesz⟩)
  obtain ⟨u, hu, hus⟩ := bounded_balayage_real_comparison hn p hp ν Λ ν₁ A d.domain d.bottom
    (compactObstacle d) d.height d.height_pos.le
    (indicator_le_self' (fun _ _ => d.height_pos.le))
  have heq : EqOn w u U := fun z hz => EReal.coe_injective (by
    exact (hw ⟨z, hz⟩).trans (hu ⟨z, hz⟩).1.symm)
  have hmu := hm.congr_on heq
  obtain ⟨hhom, hms⟩ := capacity_homogeneous_limit hU d.isCompact.isClosed hmu
    (fun j z hz => (hf.2.2.1 j).2.2.2.1 ((P j).support hz)) hnear
    (capacity_test_convergence hconv)
  have hbound (z) (hz : z ∈ U) : u z ∈ Icc 0 d.height := (hu ⟨z, hz⟩).2
  have hcanon := pointwiseCanonical hn p hp ν Λ ν₁ A U hU u (capacity_locally_bounded hbound) hus
  obtain ⟨_, _, hmod⟩ := sourceFreeFamilyModulus hn p hp ν Λ ν₁ d.height V (∅ : Set (Space n × ℝ))
    hV isCompact_empty (empty_subset _) 1 zero_lt_one
  obtain ⟨v, hvc, hvae, _⟩ := hmod A u hhom
    ((ae_restrict_mem hV.measurableSet).mono fun z hz => hbound z (hVU hz))
  refine ⟨u, m, hu, hmu, hms, hhom, hvc.congr ?_⟩
  intro z hz
  symm
  apply EReal.coe_injective
  calc
    (v z : EReal) = essLiminf V v ⟨z, hz⟩ :=
      (essLiminf_eq_of_continuousAt V hV v ⟨z, hz⟩
        ((hvc z hz).continuousAt (hV.mem_nhds hz))).symm
    _ = essLiminf V u ⟨z, hz⟩ := essLiminf_congr_ae V hvae ⟨z, hz⟩
    _ = essLiminf U u ⟨z, hVU hz⟩ := (capacity_ess_liminf_restrict hV hVU u ⟨z, hz⟩).symm
    _ = (u z : EReal) := (hcanon ⟨z, hVU hz⟩).symm

/-- The order part of compact-obstacle approximation works for the literal
same-field reduction, before passing gradients, traces or measures. -/
private theorem strict_compact_outer_reduction (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) (ψ : ℕ → ObstacleDatum d.domain d.bottom)
    (N : ℕ → Set (Space n × ℝ)) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 d.height))
    (hcap : ∀ l z, (ψ l).function z ≤ a l)
    (hplateau : ∀ l z, z ∈ d.compactSet → d.height ≤ (ψ l).function z)
    (hsupport : ∀ l, tsupport (ψ l).function ⊆ N l)
    (hN : ∀ O : Set (Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
      ∀ᶠ l in atTop, N l ⊆ O) :
    let U := continuation d.domain d.bottom
    let W : Space n × ℝ → EReal := fun z =>
      ⨅ l, lowerRegularization U (Internal.pointwiseReduction p A U (ψ l).function) z
    (∀ z ∈ U, W z ≤ Internal.pointwiseReduction p A U (compactObstacle d).function z) ∧
      ∀ z : U, Internal.continuationReduction p A d z = lowerRegularization U W z.val := by
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  let R := Internal.pointwiseReduction p A U (compactObstacle d).function
  let P := lowerRegularization U R
  let W : Space n × ℝ → EReal := fun z =>
    ⨅ l, lowerRegularization U (Internal.pointwiseReduction p A U (ψ l).function) z
  have hPW (z : Space n × ℝ) (hz : z ∈ U) : P z ≤ W z := by
    apply le_iInf
    intro l
    apply balayage_mono (z := ⟨z, hz⟩)
    intro y _
    change d.compactSet.indicator (fun _ => d.height) y ≤ (ψ l).function y
    by_cases hy : y ∈ d.compactSet
    · rw [indicator_of_mem hy]
      exact hplateau l y hy
    · rw [indicator_of_notMem hy]
      exact (ψ l).nonneg y
  have hWR (z : Space n × ℝ) (hz : z ∈ U) : W z ≤ R z := by
    apply le_iInf
    intro v
    by_contra! hgap
    obtain ⟨c, hvc, hcW⟩ := EReal.exists_between_coe_real hgap
    have hzbot := v.property.1.2.1 z hz
    have hztop := ne_of_lt (hvc.trans (EReal.coe_lt_top c))
    have hzcoe := EReal.coe_toReal hztop hzbot
    have hc : (v.val z).toReal < c := EReal.coe_lt_coe_iff.mp (hzcoe.trans_lt hvc)
    let δ : ℝ := (c - (v.val z).toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let O : Set (Space n × ℝ) := {y | y ∈ U ∧ ((d.height - δ / 2 : ℝ) : EReal) < v.val y}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hev := v.property.1.1 y hy.1 ((d.height - δ / 2 : ℝ) : EReal) hy.2
      rw [hU.nhdsWithin_eq hy.1] at hev
      exact inter_mem (hU.mem_nhds hy.1) hev
    have hKO : d.compactSet ⊆ O := by
      intro y hy
      have hyU := cylinder_subset_continuation _ (d.subset hy)
      have hmajor := (v.property.2 y hyU).2
      change ((d.compactSet.indicator (fun _ => d.height) y : ℝ) : EReal) ≤ v.val y at hmajor
      rw [indicator_of_mem hy] at hmajor
      exact ⟨hyU, (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (half_pos hδ))).trans_le hmajor⟩
    have hlate : ∀ᶠ l in atTop, a l < d.height + δ / 2 :=
      ha.eventually_lt_const (lt_add_of_pos_right _ (half_pos hδ))
    obtain ⟨l, hl, hal⟩ := ((hN O hO hKO).and hlate).exists
    let vShift : Space n × ℝ → EReal := fun y => v.val y + (δ : EReal)
    have hnonneg (y : Space n × ℝ) (hy : y ∈ U) : 0 ≤ vShift y :=
      add_nonneg (v.property.2 y hy).1 (EReal.coe_nonneg.mpr hδ.le)
    let V : Internal.pointwiseMajorants p A U (ψ l).function :=
      ⟨vShift, (Internal.superparabolic_add_const ⟨hU, v.property.1⟩ δ).2, fun y hy => ⟨hnonneg y hy, by
        by_cases hmem : y ∈ N l
        · have hs := EReal.add_lt_add_right_coe (hl hmem).2 δ
          rw [← EReal.coe_add] at hs
          exact (EReal.coe_le_coe_iff.mpr ((hcap l y).trans
            (show a l ≤ d.height - δ / 2 + δ by linarith only [hal]))).trans hs.le
        · have hnot : y ∉ tsupport (ψ l).function := fun hb => hmem (hsupport l hb)
          rw [image_eq_zero_of_notMem_tsupport hnot, EReal.coe_zero]
          exact hnonneg y hy⟩⟩
    have hWle : W z ≤ vShift z :=
      (iInf_le _ l).trans (((lowerRegularization_is_lsc_envelope U hU _).2.1 z hz).trans
        (iInf_le (fun q : Internal.pointwiseMajorants p A U (ψ l).function => q.val z) V))
    have hsmall : vShift z < (c : EReal) := by
      dsimp only [vShift]
      rw [← hzcoe, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      dsimp [δ]
      linarith
    exact (hcW.trans_le hWle).not_ge hsmall.le
  refine ⟨hWR, fun z => ?_⟩
  change P z.val = lowerRegularization U W z.val
  have hP := lowerRegularization_is_lsc_envelope U hU R
  have hW := lowerRegularization_is_lsc_envelope U hU W
  exact le_antisymm (hW.2.2 P hP.1 hPW z.val z.property)
    (hP.2.2 _ hW.1 (fun y hy => (hW.2.1 y hy).trans (hWR y hy)) z.val z.property)

/-- Strict plateaus decrease to the original height while their support shrinks to
the compact set. Their regularized lower limit is the literal compact balayage. -/
private theorem exists_strict_compact_outer_reduction (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) :
    ∃ (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ)) (a : ℕ → ℝ),
      Antitone N ∧ (∀ j, IsCompact (N j) ∧ N j ⊆ cylinder d.toReferenceCylinder) ∧
      (∀ O : Set (Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, N j ⊆ O) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j).function ∧ tsupport (ψ j).function ⊆ N j ∧
        d.height < a j ∧ (∀ z, (ψ j).function z ≤ a j) ∧
        d.compactSet ⊆ interior {z | (ψ j).function z = a j}) ∧
      (∀ z, Antitone (fun j => (ψ j).function z)) ∧ Tendsto a atTop (𝓝 d.height) ∧
      (∀ z : continuation d.domain d.bottom,
        Internal.continuationReduction p A d z =
          lowerRegularization (continuation d.domain d.bottom)
            (fun y => ⨅ j, lowerRegularization (continuation d.domain d.bottom)
              (Internal.pointwiseReduction p A (continuation d.domain d.bottom) (ψ j).function) y)
            z.val) := by
  obtain ⟨φ, N, hN, hφ, hnear⟩ := Internal.generalOuterObstacles d
  let c (j : ℕ) : ℝ := 1 + ((j : ℝ) + 1)⁻¹
  have hc (j : ℕ) : 1 < c j := lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
  have hcpos (j : ℕ) : 0 < c j := zero_lt_one.trans (hc j)
  have hcanti : Antitone c := by
    intro i j hij
    change 1 + ((j : ℝ) + 1)⁻¹ ≤ 1 + ((i : ℝ) + 1)⁻¹
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hj : 0 < (j : ℝ) + 1 := by positivity
    exact add_le_add le_rfl ((inv_le_inv₀ hj hi).2 (add_le_add (Nat.cast_le.mpr hij) le_rfl))
  have hclim : Tendsto c atTop (𝓝 1) := by
    have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp ht
    simpa only [c, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  let a (j : ℕ) := c j * d.height
  have ha (j : ℕ) : d.height < a j := by
    rw [← one_mul d.height] at ⊢
    exact mul_lt_mul_of_pos_right (hc j) d.height_pos
  have halim : Tendsto a atTop (𝓝 d.height) := by
    simpa only [one_mul] using hclim.mul (tendsto_const_nhds (x := d.height))
  have hsupport (j : ℕ) :
      tsupport (fun z => c j * (φ j).function z) = tsupport (φ j).function := by
    apply congrArg closure
    ext z
    simp [Function.mem_support, (hcpos j).ne']
  let ψ (j : ℕ) : ObstacleDatum d.domain d.bottom :=
    { function := fun z => c j * (φ j).function z
      nonneg := fun z => mul_nonneg (hcpos j).le ((φ j).nonneg z)
      bounded := ⟨a j, by
        rintro _ ⟨z, rfl⟩
        exact mul_le_mul_of_nonneg_left ((hN.2.2.1 j).2.2.2.2 z).1 (hcpos j).le⟩
      compactSupport := by
        change IsCompact (tsupport (fun z => c j * (φ j).function z))
        rw [hsupport j]
        exact (φ j).compactSupport
      support_subset := by
        rw [hsupport j]
        exact (φ j).support_subset }
  have hsupp (j : ℕ) : tsupport (ψ j).function ⊆ N j :=
    (hsupport j).subset.trans (hN.2.2.1 j).2.2.2.1
  have hcap (j : ℕ) (z : Space n × ℝ) : (ψ j).function z ≤ a j :=
    mul_le_mul_of_nonneg_left ((hN.2.2.1 j).2.2.2.2 z).1 (hcpos j).le
  have hplateau (j : ℕ) : d.compactSet ⊆ interior {z | (ψ j).function z = a j} := by
    apply (hφ j).2.trans (interior_mono ?_)
    intro z hz
    change (φ j).function z = d.height at hz
    change c j * (φ j).function z = c j * d.height
    rw [hz]
  refine ⟨ψ, N, a, hN.1, fun j => ⟨(hN.2.2.1 j).1, (hN.2.2.1 j).2.2.1⟩, hnear,
    fun j => ⟨contDiff_const.mul (hφ j).1, hsupp j, ha j, hcap j, hplateau j⟩,
    ?_, halim, (strict_compact_outer_reduction p A d ψ N a halim hcap ?_ hsupp hnear).2⟩
  · intro z i j hij
    exact mul_le_mul (hcanti hij) (hN.2.2.2 z hij) ((φ j).nonneg z) (hcpos i).le
  · intro j z hz
    exact (ha j).le.trans_eq (interior_subset (hplateau j hz)).symm

/-- Comparison representatives let us take the minimum before returning to
the original almost-everywhere weak representatives. -/
private theorem capacity_weak_min_local (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u v : Space n × ℝ → ℝ} {a b : ℝ}
    (hu : Coefficient.IsWeakSupersolution p A U u) (hv : Coefficient.IsWeakSupersolution p A U v)
    (hub : ∀ z ∈ U, u z ∈ Icc 0 a) (hvb : ∀ z ∈ U, v z ∈ Icc 0 b) :
    Coefficient.IsWeakSupersolution p A U (fun z => min (u z) (v z)) := by
  classical
  have hrep (w : Space n × ℝ → ℝ) (c : ℝ)
      (hw : Coefficient.IsWeakSupersolution p A U w) (hb : ∀ z ∈ U, w z ∈ Icc 0 c) :
      ∃ f : Space n × ℝ → ℝ, (∀ z ∈ U, f z ∈ Icc 0 c) ∧ f =ᵐ[volume.restrict U] w ∧
        Coefficient.IsSuperparabolic p A U (fun z => (f z : EReal)) := by
    let r (z : Space n × ℝ) : EReal := if hz : z ∈ U then essLiminf U w ⟨z, hz⟩ else 0
    let f (z : Space n × ℝ) := (r z).toReal
    have hloc := capacity_locally_bounded hb
    have hs : Coefficient.IsSuperparabolic p A U r :=
      (weakToComparison hn p hp ν Λ ν₁ A U hU w hloc).1 hw
    have hb' : ∀ᵐ z ∂volume.restrict U, w z ∈ Icc 0 c :=
      (ae_restrict_mem hU.measurableSet).mono hb
    have hrb (z : U) : r z.val ∈ Icc 0 (c : EReal) := by
      change (if hz : z.val ∈ U then essLiminf U w ⟨z.val, hz⟩ else 0) ∈ _
      rw [dif_pos z.property]
      refine ⟨?_, ?_⟩
      · rw [← EReal.coe_zero, ← essLiminf_eq_of_continuousAt U hU (fun _ => (0 : ℝ)) z
          continuousAt_const]
        exact essLiminf_mono_ae U (hb'.mono fun _ hz => hz.1) z
      · rw [← essLiminf_eq_of_continuousAt U hU (fun _ => c) z continuousAt_const]
        exact essLiminf_mono_ae U (hb'.mono fun _ hz => hz.2) z
    have hcoe (z : Space n × ℝ) : (f z : EReal) = r z := by
      by_cases hz : z ∈ U
      · exact Internal.coe_toReal_of_mem_Icc (hrb ⟨z, hz⟩)
      · simp [f, r, hz]
    refine ⟨f, fun z hz => ?_, ?_, by simpa only [hcoe] using hs⟩
    · have h := hrb ⟨z, hz⟩
      rw [← hcoe z] at h
      exact ⟨EReal.coe_nonneg.mp h.1, EReal.coe_le_coe_iff.mp h.2⟩
    · filter_upwards [(canonicalFullWiener hn p hp ν Λ ν₁ A U hU w hloc hw).2,
        ae_restrict_mem hU.measurableSet] with z h hz
      exact EReal.coe_injective ((hcoe z).trans ((dif_pos hz).trans (h hz)))
  obtain ⟨f, hfb, hfae, hfs⟩ := hrep u a hu hub
  obtain ⟨g, hgb, hgae, hgs⟩ := hrep v b hv hvb
  have hmin (z : Space n × ℝ) (hz : z ∈ U) : min (f z) (g z) ∈ Icc 0 a :=
    ⟨le_min (hfb z hz).1 (hgb z hz).1, (min_le_left _ _).trans (hfb z hz).2⟩
  have hsuper : Coefficient.IsSuperparabolic p A U (fun z => ((min (f z) (g z) : ℝ) : EReal)) := by
    have hmono : Monotone (fun c : ℝ => (c : EReal)) :=
      fun _ _ h => EReal.coe_le_coe_iff.mpr h
    simpa only [hmono.map_min] using hfs.min hgs
  have hw := locallyBoundedSuperparabolicWeak hn p hp ν Λ ν₁ A U hU _
    (capacity_locally_bounded hmin) hsuper
  obtain ⟨_, ⟨G, hG⟩, _⟩ := existsUnique_rieszMeasure hw
  have heq : (fun z => min (f z) (g z)) =ᵐ[volume.restrict U] (fun z => min (u z) (v z)) := by
    filter_upwards [hfae, hgae] with z hf hg
    rw [hf, hg]
  exact ⟨G, (hG.congr_value heq).to_weakSupersolution⟩

theorem _root_.PParabolic.Coefficient.Internal.capacity_weak_min (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u v : Space n × ℝ → ℝ} {a b : ℝ}
    (hu : Coefficient.IsWeakSupersolution p A U u) (hv : Coefficient.IsWeakSupersolution p A U v)
    (hub : ∀ z ∈ U, u z ∈ Icc 0 a) (hvb : ∀ z ∈ U, v z ∈ Icc 0 b) :
    Coefficient.IsWeakSupersolution p A U (fun z => min (u z) (v z)) :=
  capacity_weak_min_local hn p hp ν Λ ν₁ A hU hu hv hub hvb

/-- An upper bound for the mass of a compact set from one nonnegative test.
On the changed region only the nonpositive time derivative contributes. -/
private theorem mass_le_of_terminal_cutoff {p : Exponent} {A : StructureOperator n}
    {U V : Set (Space n × ℝ)} (hV : IsOpen V) (hVU : V ⊆ U)
    {u w : Space n × ℝ → ℝ} {μ η : Measure U}
    (hu : IsRieszMeasure p A U u μ) (hw : IsRieszMeasure p A U w η)
    (horder : ∀ z ∈ U, w z ≤ u z) (heq : EqOn w u V)
    (K : Set U) (hK : MeasurableSet K) (φ : Analysis.smoothTestSubmodule U)
    (hφ : ∀ z, φ.val z ∈ Icc 0 1) (hφK : ∀ z ∈ K, φ.val z.val = 1)
    (hspace : ∀ z ∈ U \ V, testSpatialGradient φ.val z = 0)
    (htime : ∀ z ∈ U \ V, testTimeDerivative φ.val z ≤ 0) :
    η K ≤ μ univ := by
  obtain ⟨G, hG⟩ := hu
  obtain ⟨H, hH⟩ := hw
  have heqAE : w =ᵐ[volume.restrict V] u := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz using heq hz
  have hgradV : H =ᵐ[volume.restrict V] G :=
    ((hH.restrict hV hVU).congr_value heqAE).1.gradient_ae_eq (hG.restrict hV hVU).1.coherent
  have hgrad : ∀ᵐ z ∂volume.restrict U, z ∈ V → H z = G z := by
    apply (ae_restrict_iff' hV.measurableSet).mp
    rwa [Measure.restrict_restrict_of_subset hVU]
  have hpair : weakIntegrand A w H φ.val ≤ᵐ[volume.restrict U] weakIntegrand A u G φ.val := by
    filter_upwards [hgrad, ae_restrict_mem hG.1.isOpen.measurableSet] with z hgrad hz
    by_cases hzV : z ∈ V
    · simp only [weakIntegrand, heq hzV, hgrad hzV, le_refl]
    · simp only [weakIntegrand, hspace z ⟨hz, hzV⟩, inner_zero_right, add_zero]
      exact mul_le_mul_of_nonpos_right (neg_le_neg (horder z hz)) (htime z ⟨hz, hzV⟩)
  have hi : (∫ z : U, φ.val z.val ∂η) ≤ ∫ z : U, φ.val z.val ∂μ := by
    rw [← hH.2.2.2 φ, ← hG.2.2.2 φ]
    exact integral_mono_ae (hH.1.integrableTests φ) (hG.1.integrableTests φ) hpair
  let : IsLocallyFiniteMeasure μ := hG.2.1
  let : IsLocallyFiniteMeasure η := hH.2.1
  have hmass (m : Measure U) [IsLocallyFiniteMeasure m] :=
    PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_measure_bounds m K hK
      (fun z => φ.val z.val) (fun z => (hφ z.val).1) (fun z => (hφ z.val).2) hφK
      (restrictSmoothTest φ).integrable
  exact (hmass η).1.trans ((ENNReal.ofReal_le_ofReal hi).trans (hmass μ).2)

/-- The upper potential only needs boundary attainment on the finite interval
containing the temporal cutoff. -/
private theorem mass_le_of_finite_lateral_attainment {p : Exponent} {A : StructureOperator n}
    (D : Set (Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (b T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let U := D ×ˢ Ioi b
    ∀ {u v : Space n × ℝ → ℝ} {μ η : Measure U},
    IsRieszMeasure p A U u μ →
    IsRieszMeasure p A U (fun z => min (u z) (v z + ε)) η →
    ContinuousOn u (closure D ×ˢ Icc b (T + 1)) →
    (∀ x ∈ closure D, u (x, b) = 0) →
    (∀ x ∈ frontier D, ∀ t ∈ Icc b (T + 1), u (x, t) = 0) →
    (∀ z ∈ U, 0 ≤ v z) →
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ D ×ˢ Ioo b T →
      η (Subtype.val ⁻¹' K) ≤ μ univ := by
  intro U u v μ η hu hw hcont hbottom hside hv K hK hKT
  let S := closure D ×ˢ Icc b (T + 1)
  let E := S ∩ {z | ε ≤ u z}
  have hS : IsCompact S := hDc.prod isCompact_Icc
  have hE : IsClosed E := hcont.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici
  have hEc : IsCompact E := hS.of_isClosed_subset hE inter_subset_left
  have hEU : E ⊆ U := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hεu⟩
    refine ⟨?_, ?_⟩
    · by_contra hnD
      have hf : x ∈ frontier D := ⟨hx, by simpa only [hD.interior_eq] using hnD⟩
      exact hε.not_ge ((hside x hf t ht) ▸ hεu)
    · apply lt_of_le_of_ne ht.1
      intro he
      change b = t at he
      subst t
      exact hε.not_ge ((hbottom x hx) ▸ hεu)
  have hKU : K ⊆ U := fun z hz => ⟨(hKT hz).1, (hKT hz).2.1⟩
  have hU : IsOpen U := hD.prod isOpen_Ioi
  obtain ⟨χ, hχ, hχc, hχU, hχ01, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (hK.union hEc) hU (union_subset hKU hEU)
  let θ (t : ℝ) : ℝ := Real.smoothTransition (2 * (T + 1 / 2 - t))
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hθone (t : ℝ) (ht : t < T) : θ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθzero (t : ℝ) (ht : T + 1 / 2 < t) : θ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθanti : Antitone θ := fun s t hst =>
    Real.smoothTransition.monotone (by linarith)
  let f (z : Space n × ℝ) : ℝ := θ z.2 * χ z
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (hθ.comp contDiff_snd).mul hχ
  have hfs : tsupport f ⊆ tsupport χ :=
    closure_mono fun z hz hnot => hz (mul_eq_zero_of_right _ hnot)
  let φ : Analysis.smoothTestSubmodule U :=
    ⟨f, hf, hχc.of_isClosed_subset isClosed_closure hfs, hfs.trans hχU⟩
  have hφ (z : Space n × ℝ) : φ.val z ∈ Icc 0 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχ01 z).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hχ01 z).1 (hχ01 z).2⟩
  have hφK (z : U) (hz : z ∈ Subtype.val ⁻¹' K) : φ.val z.val = 1 := by
    change θ z.val.2 * χ z.val = 1
    rw [hθone _ (hKT hz).2.2, subset_of_mem_nhdsSet hχone (Or.inl hz), one_mul]
  let V := (U ∩ {z | z.2 < T + 1}) \ E
  have hV : IsOpen V := (hU.inter (isOpen_Iio.preimage continuous_snd)).sdiff hE
  have hVU : V ⊆ U := fun _ hz => hz.1.1
  have heq : EqOn (fun z => min (u z) (v z + ε)) u V := by
    intro z hz
    have hzS : z ∈ S := ⟨subset_closure hz.1.1.1, hz.1.1.2.le, hz.1.2.le⟩
    have hlt : u z < ε := lt_of_not_ge (fun h => hz.2 ⟨hzS, h⟩)
    exact min_eq_left (hlt.le.trans (le_add_of_nonneg_left (hv z hz.1.1)))
  have hderiv (z : Space n × ℝ) (hz : z ∈ U \ V) :
      testSpatialGradient φ.val z = 0 ∧ testTimeDerivative φ.val z ≤ 0 := by
    by_cases hlate : T + 1 ≤ z.2
    · have hnear : ∀ᶠ y : Space n × ℝ in 𝓝 z, T + 1 / 2 < y.2 :=
        (isOpen_Ioi.preimage continuous_snd).mem_nhds (show T + 1 / 2 < z.2 by linarith)
      have hzero : (fun _ : Space n × ℝ => (0 : ℝ)) =ᶠ[𝓝 z] φ.val := by
        filter_upwards [hnear] with y hy
        change 0 = θ y.2 * χ y
        rw [hθzero _ hy, zero_mul]
      have hfd : fderiv ℝ φ.val z = 0 := hzero.fderiv_eq.symm.trans (fderiv_const_apply _)
      constructor
      · apply PiLp.ext
        intro i
        simp [testSpatialGradient, hfd, HilbertVec.ofVec]
      · simp [testTimeDerivative, hfd]
    · have hzE : z ∈ E := by
        by_contra hnE
        exact hz.2 ⟨⟨hz.1, lt_of_not_ge hlate⟩, hnE⟩
      have hχnear : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        eventually_nhdsSet_iff_forall.mp hχone z (Or.inr hzE)
      have hfd : fderiv ℝ χ z = 0 := hχnear.fderiv_eq.trans (fderiv_const_apply _)
      constructor
      · rw [testSpatialGradient_mul_time θ χ hθ hχ]
        have hx : testSpatialGradient χ z = 0 := by
          apply PiLp.ext
          intro i
          simp [testSpatialGradient, hfd, HilbertVec.ofVec]
        rw [hx, smul_zero]
      · rw [testTimeDerivative_mul_time θ χ hθ hχ]
        have hθd := hθanti.deriv_nonpos (x := z.2)
        simpa [testTimeDerivative, hfd, hχnear.self_of_nhds] using hθd
  exact mass_le_of_terminal_cutoff hV hVU hu hw (fun _ _ => min_le_left _ _) heq
    (Subtype.val ⁻¹' K) (hK.measurableSet.preimage continuous_subtype_val.measurable)
    φ hφ hφK (fun z hz => (hderiv z hz).1) (fun z hz => (hderiv z hz).2)

/-- A strict outer potential bounds a competing mass when it attains zero
bottom and lateral values on one finite cylinder containing the compact set. -/
private theorem admissible_mass_le_outer_mass (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a b₀ : ℝ)
    (D : Set (Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (b T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let U := D ×ˢ Ioi b
    ∀ {u v : Space n × ℝ → ℝ} {μ η : Measure U},
    IsRieszMeasure p A U u μ →
    IsRieszMeasure p A U v η →
    ContinuousOn u (closure D ×ˢ Icc b (T + 1)) →
    (∀ x ∈ closure D, u (x, b) = 0) →
    (∀ x ∈ frontier D, ∀ t ∈ Icc b (T + 1), u (x, t) = 0) →
    (∀ z ∈ U, u z ∈ Icc 0 a) →
    (∀ z ∈ U, v z ∈ Icc 0 b₀) →
    ∀ (K N : Set (Space n × ℝ)), IsCompact K → K ⊆ D ×ˢ Ioo b T →
      IsOpen N → K ⊆ N → N ⊆ U → (∀ z ∈ N, v z + ε ≤ u z) →
      η (Subtype.val ⁻¹' K) ≤ μ univ := by
  intro U u v μ η hu hv hcont hb hs hub hvb K N hK hKT hN hKN hNU hstrict
  let w (z : Space n × ℝ) := min (u z) (v z + ε)
  obtain ⟨G, hG⟩ := hv
  have hshift : IsRieszMeasureWith p A U (fun z => v z + ε) G η :=
    ⟨hG.1.add_const ε, hG.2.1, hG.2.2.1, fun φ =>
      (integral_weakIntegrand_add_const hG.1.integrableTests φ ε).trans (hG.2.2.2 φ)⟩
  have hw : Coefficient.IsWeakSupersolution p A U w :=
    capacity_weak_min_local hn p hp ν Λ ν₁ A (hD.prod isOpen_Ioi)
      hu.to_weakSupersolution ⟨G, hshift.to_weakSupersolution⟩ hub
      (fun z hz => ⟨add_nonneg (hvb z hz).1 hε.le, add_le_add_left (hvb z hz).2 ε⟩)
  obtain ⟨ρ, hρ, _⟩ := existsUnique_rieszMeasure hw
  have hρbound := mass_le_of_finite_lateral_attainment D hD hDc b T ε hε
    hu hρ hcont hb hs (fun z hz => (hvb z hz).1) K hK hKT
  let i : N → U := Set.inclusion hNU
  have hi : MeasurableEmbedding i :=
    (Topology.IsOpenEmbedding.inclusion hNU (hN.preimage continuous_subtype_val)).measurableEmbedding
  have hlocal : IsRieszMeasure p A N (fun z => v z + ε) (ρ.comap i) :=
    (hρ.restrict hN hNU).congr_on (fun z hz => min_eq_right (hstrict z hz))
  have hm : ρ.comap i = η.comap i :=
    (existsUnique_rieszMeasure hlocal.to_weakSupersolution).unique hlocal ⟨G, hshift.restrict hN hNU⟩
  have hpre : i '' (Subtype.val ⁻¹' K) = (Subtype.val ⁻¹' K : Set U) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z.val, hKN hz⟩, hz, Subtype.ext rfl⟩
  have he := congrArg (fun m : Measure N => m (Subtype.val ⁻¹' K)) hm
  rw [hi.comap_apply, hi.comap_apply, hpre] at he
  rwa [← he]

/-- A strict plateau separates sufficiently large penalties from every
admissible competitor on an open neighborhood of the compact source. -/
private theorem capacity_mass_le_strict_obstacle (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) {ψ : ObstacleDatum d.domain d.bottom} (hψ : Continuous ψ.function)
    {a : ℝ} (ha : d.height < a) (hplateau : ∀ z ∈ d.compactSet, ψ.function z = a)
    (P : CapacityObstacleApproximation p A d.toReferenceCylinder ψ a)
    {v : Space n × ℝ → ℝ} {η : Measure (continuation d.domain d.bottom)}
    (hη : IsRieszMeasure p A (continuation d.domain d.bottom) v η)
    (hv : ∀ z ∈ continuation d.domain d.bottom, v z ∈ Icc 0 d.height) :
    η (Subtype.val ⁻¹' d.compactSet) ≤ P.source univ := by
  let Q := d.toReferenceCylinder
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hKU : d.compactSet ⊆ U := d.subset.trans (cylinder_subset_continuation _)
  let ε := (a - d.height) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr ha) (by norm_num)
  have hdom (z : U) : ψ.function z.val ≤ P.potential z.val := by
    apply EReal.coe_le_coe_iff.mp
    rw [P.identifies z]
    change (ψ.function z.val : EReal) ≤
      lowerRegularization U (Internal.pointwiseReduction p A U ψ.function) z.val
    refine (lowerRegularization_is_lsc_envelope U hU _).2.2 (fun y => (ψ.function y : EReal))
      (continuous_coe_real_ereal.comp hψ).continuousOn.lowerSemicontinuousOn ?_ z.val z.property
    intro y hy
    exact le_iInf fun w => (w.property.2 y hy).2
  have huni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact d.isCompact).mp
    (P.locallyUniform.mono hKU)
  have hlarge : ∀ᶠ k in atTop, ∀ z ∈ d.compactSet, d.height + ε < P.penalty k z := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with k hk z hz
    have habs := abs_lt.mp (by simpa only [Real.dist_eq] using hk z hz)
    have hheight : a ≤ P.potential z := (hplateau z hz) ▸ hdom ⟨z, hKU hz⟩
    dsimp [ε] at habs ⊢
    linarith only [habs.2, hheight, ha]
  let m (k : PositiveIndex) := penaltyMeasure Q (penaltySource k ψ.function (P.penalty k))
  obtain ⟨G, hG⟩ := P.riesz
  have hfin (k : PositiveIndex) : IsLocallyFiniteMeasure (m k) := by
    obtain ⟨_, h⟩ := P.penaltyRiesz k
    exact h.2.1
  have hmass := capacity_mass_convergence_local hU ψ.compactSupport
    (ψ.support_subset) hG.2.1 hfin P.support P.penaltySupport
    (capacity_test_convergence P.converges)
  apply ge_of_tendsto hmass
  filter_upwards [hlarge] with k hk
  let N := {z | z ∈ U ∧ d.height + ε < P.penalty k z}
  have hNU : N ⊆ U := fun _ hz => hz.1
  have hN : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hc : ContinuousAt (P.penalty k) z := by
      have hclosed := P.closedZero k (z.2 + 1) (hz.1.2.trans (lt_add_one _))
      let S := spaceTimeCylinder d.domain.carrier d.bottom (z.2 + 1)
      have hS : IsOpen S := d.domain.isOpen.prod isOpen_Ioo
      have hzS : z ∈ S := ⟨hz.1.1, hz.1.2, lt_add_one _⟩
      exact (hclosed.1.mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)
        z hzS).continuousAt (hS.mem_nhds hzS)
    exact inter_mem (hU.mem_nhds hz.1) (hc (lt_mem_nhds hz.2))
  have hKN : d.compactSet ⊆ N := fun z hz => ⟨hKU hz, hk z hz⟩
  have hT : Q.bottom < Q.top + 1 := Q.bottom_lt_top.trans (lt_add_one _)
  obtain ⟨hc, hb, hs⟩ := P.closedZero k (Q.top + 1) hT
  exact admissible_mass_le_outer_mass hn p hp ν Λ ν₁ A a d.height d.domain.carrier
    d.domain.isOpen d.domain.isBounded.isCompact_closure d.bottom Q.top ε hε
    (P.penaltyRiesz k) hη hc hb hs (P.penaltyBounded k) hv d.compactSet N d.isCompact
    d.subset hN hKN hNU (fun z hz => (add_le_add_left (hv z hz.1).2 ε).trans hz.2.le)
/-- For strict shrinking plateaus, the almost-everywhere limit is the
literal compact reduction. The signed limit retains the Riesz pairings. -/
private theorem capacity_strict_limit_tests (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 d.height))
    (hanti : ∀ z, Antitone (fun j => (ψ j).function z))
    (P : ∀ j, CapacityObstacleApproximation p A d.toReferenceCylinder (ψ j) (a j))
    (hred : ∀ z : continuation d.domain d.bottom,
      Internal.continuationReduction p A d z =
        lowerRegularization (continuation d.domain d.bottom)
          (fun y => ⨅ j, lowerRegularization (continuation d.domain d.bottom)
            (Internal.pointwiseReduction p A (continuation d.domain d.bottom) (ψ j).function) y)
          z.val)
    (μ : Measure (continuation d.domain d.bottom)) (hμ : IsContinuationMeasure p A d μ) :
    ∀ φ : Analysis.smoothTestSubmodule (continuation d.domain d.bottom),
      Tendsto (fun j => ∫ z, φ.val z.val ∂(P j).source) atTop (𝓝 (∫ z, φ.val z.val ∂μ)) := by
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  let v (j : ℕ) := (P j).potential
  let W (y : Space n × ℝ) : EReal :=
    ⨅ j, lowerRegularization U (Internal.pointwiseReduction p A U (ψ j).function) y
  let w (z : Space n × ℝ) : ℝ := ⨅ j, v j z
  obtain ⟨B, hB⟩ := ha.bddAbove_range
  have hb (j z) (hz : z ∈ U) : v j z ∈ Icc 0 B :=
    ⟨((P j).bounded z hz).1, ((P j).bounded z hz).2.trans (hB (mem_range_self j))⟩
  have hbdd (z : U) : BddBelow (range fun j => v j z.val) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (hb j z.val z.property).1⟩
  have htend (z : U) : Tendsto (fun j => v j z.val) atTop (𝓝 (w z.val)) := by
    refine tendsto_atTop_ciInf (fun i j hij => EReal.coe_le_coe_iff.mp ?_) (hbdd z)
    change ((P j).potential z.val : EReal) ≤ ((P i).potential z.val : EReal)
    rw [(P j).identifies z, (P i).identifies z]
    exact balayage_mono (fun y _ => hanti y hij) z
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (w z)) :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => htend ⟨z, hz⟩
  have hw (z : Space n × ℝ) (hz : z ∈ U) : w z ∈ Icc 0 B :=
    isClosed_Icc.mem_of_tendsto (htend ⟨z, hz⟩) (Eventually.of_forall fun j => hb j z hz)
  have hW (z : U) : (w z.val : EReal) = W z.val := by
    have hWv : W z.val = ⨅ j, (v j z.val : EReal) :=
      congrArg iInf (funext fun j => ((P j).identifies z).symm)
    rw [hWv]
    exact le_antisymm (le_iInf fun j => EReal.coe_le_coe_iff.mpr (ciInf_le (hbdd z) j))
      (ge_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp (htend z))
        (Eventually.of_forall fun j => iInf_le _ j))
  choose G hG using fun j => (P j).riesz
  obtain ⟨H, hH, ht⟩ := Internal.boundedRieszPairingLimitAE hn p (ν := ν) (Λ := Λ) A
    hU B v G (fun j => (P j).source) hG hb w hlim
  have hcanonical := canonicalFullWiener hn p hp ν Λ ν₁ A U hU w
    (capacity_locally_bounded hw) ⟨H, hH⟩
  let s := Function.extend (Subtype.val : U → Space n × ℝ) (essLiminf U w) (fun _ => 0)
  have hs (z : U) : s z.val = essLiminf U w z := Subtype.val_injective.extend_apply _ _ z
  have hslsc : LowerSemicontinuousOn s U :=
    lowerSemicontinuous_restrict_iff.mp (by
      change LowerSemicontinuous (fun z : U => s z.val)
      simpa only [hs] using hcanonical.1)
  have hsW (z : U) : s z.val ≤ W z.val := by
    rw [hs]
    apply le_iInf
    intro j
    have hbelow : w ≤ᵐ[volume.restrict U] v j :=
      (ae_restrict_mem hU.measurableSet).mono fun y hy => ciInf_le (hbdd ⟨y, hy⟩) j
    have hcv : ContinuousAt (v j) z.val :=
      (((P j).continuous) z.val z.property).continuousAt (hU.mem_nhds z.property)
    exact (essLiminf_mono_ae U hbelow z).trans
      ((essLiminf_eq_of_continuousAt U hU (v j) z hcv).trans ((P j).identifies z)).le
  obtain ⟨u, hu, J, hJ⟩ := hμ
  have hwu : w =ᵐ[volume.restrict U] u := by
    filter_upwards [hcanonical.2, ae_restrict_mem hU.measurableSet] with z hcanon hz
    let x : U := ⟨z, hz⟩
    apply EReal.coe_injective
    rw [hu x, hred x]
    have henv := lowerRegularization_is_lsc_envelope U hU W
    exact le_antisymm
      (((hcanon hz).symm.trans (hs x).symm).trans_le
        (henv.2.2 s hslsc (fun y hy => hsW ⟨y, hy⟩) z hz))
      ((henv.2.1 z hz).trans_eq (hW x).symm)
  obtain ⟨m, hm, _⟩ := existsUnique_rieszMeasureWith hH
  have hmu : m = μ := (hm.congr_value hwu).measure_eq hJ
  intro φ
  rw [← hmu, ← hm.2.2.2 φ]
  refine (ht φ).congr (fun j => ?_)
  exact (hG j).2.2.2 φ

/-- Admissible compact sources have at most the mass of the compact reduction. -/
theorem admissibleMassLeCompactMass (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n)
    (μ : Measure (continuation d.domain d.bottom)) (hμ : IsContinuationMeasure p A d μ) :
    ∀ η ∈ admissibleSources p A d,
      η (Subtype.val ⁻¹' d.compactSet) ≤ μ (Subtype.val ⁻¹' d.compactSet) := by
  classical
  intro η hη
  obtain ⟨_, v, hv, hva, _⟩ := hη
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  obtain ⟨ψ, N, a, hN, hNQ, hnear, hψ, hanti, ha, hred⟩ := exists_strict_compact_outer_reduction p A d
  let P (j : ℕ) : CapacityObstacleApproximation p A d.toReferenceCylinder (ψ j) (a j) :=
    Classical.choice (exists_capacity_obstacle_approximation hn p hp ν Λ ν₁ A
      d.toReferenceCylinder (a j) (d.height_pos.trans (hψ j).2.2.1) (ψ j) (hψ j).1.continuous
      (hψ j).2.2.2.1 ((hψ j).2.1.trans (hNQ j).2))
  have hplateau (j : ℕ) (z : Space n × ℝ) (hz : z ∈ d.compactSet) : (ψ j).function z = a j :=
    interior_subset (s := {y | (ψ j).function y = a j}) ((hψ j).2.2.2.2 hz)
  have hb (j : ℕ) : η (Subtype.val ⁻¹' d.compactSet) ≤ (P j).source univ :=
    capacity_mass_le_strict_obstacle hn p hp ν Λ ν₁ A d (hψ j).1.continuous
      (hψ j).2.2.1 (hplateau j) (P j) hva hv
  have htest := capacity_strict_limit_tests hn p hp ν Λ ν₁ A d ψ a ha hanti P hred μ hμ
  obtain ⟨u, _, hu⟩ := hμ
  have hsup (j : ℕ) : (P j).source.support ⊆ Subtype.val ⁻¹' N j :=
    fun z hz => (hψ j).2.1 ((P j).support hz)
  obtain ⟨_, hμs⟩ := capacity_homogeneous_limit hU d.isCompact.isClosed hu hsup hnear htest
  have hKC : d.compactSet ⊆ N 0 := by
    intro z hz
    apply (hψ 0).2.1
    apply subset_closure
    exact Function.mem_support.mpr (ne_of_gt (by
      rw [hplateau 0 z hz]
      exact d.height_pos.trans (hψ 0).2.2.1))
  have hloc (j : ℕ) : IsLocallyFiniteMeasure (P j).source := by
    obtain ⟨_, h⟩ := (P j).riesz
    exact h.2.1
  obtain ⟨J, hJ⟩ := hu
  have hmass := capacity_mass_convergence_local hU (hNQ 0).1
    ((hNQ 0).2.trans (cylinder_subset_continuation _)) hJ.2.1 hloc
    (fun z hz => hKC (hμs hz)) (fun j z hz => hN (Nat.zero_le j) (hsup j hz)) htest
  rw [capacity_mass_eq_univ_local μ hμs]
  exact ge_of_tendsto hmass (Eventually.of_forall hb)

/-- The Riesz measure of the compact reduction attains the admissible mass supremum. -/
theorem compactMassRepresentation (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃ μ : Measure (continuation d.domain d.bottom), IsContinuationMeasure p A d μ ∧
      μ (Subtype.val ⁻¹' d.compactSet) = sSup (admissibleCapacityMasses p A d) := by
  obtain ⟨u, μ, hu, hμ, hs, _, _⟩ := compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  obtain ⟨w, hw, _, hz⟩ := compactBalayageReferenceData hn p hp ν Λ ν₁ A d
  have heq : EqOn u w (continuation d.domain d.bottom) := fun z hz =>
    EReal.coe_injective ((hu ⟨z, hz⟩).1.trans (hw ⟨z, hz⟩).1.symm)
  have hcont : IsContinuationMeasure p A d μ := ⟨u, fun z => (hu z).1, hμ⟩
  have hadm : μ ∈ admissibleSources p A d :=
    ⟨hs, w, fun z hz => (hw ⟨z, hz⟩).2, hμ.congr_on heq, hz⟩
  refine ⟨μ, hcont, le_antisymm (le_sSup ⟨μ, hadm, rfl⟩) ?_⟩
  apply sSup_le
  rintro _ ⟨η, hη, rfl⟩
  exact admissibleMassLeCompactMass hn p hp ν Λ ν₁ A d μ hcont η hη

/-- The finite compact Riesz mass of the balayage is the supremum of admissible source masses. -/
theorem finiteRealMass (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∃! m : ℝ, IsRealCapacity p A d m ∧
      ENNReal.ofReal m = sSup (admissibleCapacityMasses p A d) ∧
      ∃ (μ : Measure (continuation d.domain d.bottom)) (u : Space n × ℝ → ℝ),
        (∀ z : continuation d.domain d.bottom,
          (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height) ∧
        IsRieszMeasure p A (continuation d.domain d.bottom) u μ ∧
        HasZeroReferenceValues p d.domain d.bottom u ∧
        μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
        ENNReal.ofReal m = μ (Subtype.val ⁻¹' d.compactSet) := by
  obtain ⟨u, μ, hu, hμ, hsupport, _, _⟩ := compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  obtain ⟨w, hw, _, hzero⟩ := compactBalayageReferenceData hn p hp ν Λ ν₁ A d
  obtain ⟨η, hη, hηMass⟩ := compactMassRepresentation hn p hp ν Λ ν₁ A d
  have hcontinuation : IsContinuationMeasure p A d μ := ⟨u, fun z => (hu z).1, hμ⟩
  have hsameMeasure : η = μ := IsPotentialRieszMeasure.measure_eq hη hcontinuation
  have hsup : μ (Subtype.val ⁻¹' d.compactSet) = sSup (admissibleCapacityMasses p A d) := by
    rw [← hsameMeasure]
    exact hηMass
  have hcapacity : IsParabolicCapacity p A d (μ (Subtype.val ⁻¹' d.compactSet)) :=
    ⟨_, hcontinuation.restrict, (hcontinuation.compactMass_eq hcontinuation.restrict).symm⟩
  have hreal := hcapacity.toReal
  have hmass : ENNReal.ofReal (μ (Subtype.val ⁻¹' d.compactSet)).toReal =
      μ (Subtype.val ⁻¹' d.compactSet) := ENNReal.ofReal_toReal hcapacity.lt_top.ne
  have heq : EqOn u w (continuation d.domain d.bottom) := fun z hz =>
    EReal.coe_injective ((hu ⟨z, hz⟩).1.trans (hw ⟨z, hz⟩).1.symm)
  refine ⟨(μ (Subtype.val ⁻¹' d.compactSet)).toReal, ?_, ?_⟩
  · exact ⟨hreal, hmass.trans hsup, μ, w, hw, hμ.congr_on heq, hzero, hsupport, hmass⟩
  · intro m hm
    exact hm.1.mass_eq hreal


end PParabolic.Coefficient.Internal
