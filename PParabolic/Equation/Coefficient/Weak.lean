/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Coefficient.Field
public import PParabolic.Equation.API.ExplicitGradientWeakSolutions
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
import PParabolic.Equation.Weak.Affine.OpenDomainAddConstant
import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Equation.Weak.Trace.LocalPath
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Analysis.LpDuality.InnerPairing
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Degenerate.SourceEnergyData
import PParabolic.Equation.Weak.Trace.ConstantPath
import PParabolic.Equation.Evolution.TruncationDissipativity

/-!
# Weak equations for measurable coefficient fields

The weak tests of `def:weak-solutions` for `eq:coefficient-equation` use a single
physical gradient. Local paths for `eq:weak-harnack` identify that gradient
with their Sobolev profiles and carry the full local dual time derivative.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient

open Equation.LocalEnergy.Weak
  (testTimeDerivative testSpatialGradient HasCoherentSpatialGradient HasEnergyOn cylinderMeasure)
open Equation.Internal.SobolevFoundations (HasLocalBochnerSobolev)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

variable {n : ℕ}

/-- The space-time test integrand of `def:weak-solutions` for `eq:coefficient-equation`. -/
def weakIntegrand (A : StructureOperator n) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (φ : Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  -u z * testTimeDerivative φ z + inner ℝ (A z (G z)) (testSpatialGradient φ z)

/-- The finite signed test pairings in `def:weak-solutions`. -/
def HasIntegrableTests (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∀ φ : Analysis.smoothTestSubmodule U,
    Integrable (weakIntegrand A u G φ) (volume.restrict U)

variable {p : Exponent} {A B : StructureOperator n} {U V : Set (Space n × ℝ)}
  {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}

/-- The weak integrand of `def:weak-solutions` specializes definitionally to the p-flux. -/
theorem weakIntegrand_pLaplace (p : Exponent) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (φ : Space n × ℝ → ℝ) :
    weakIntegrand (pLaplace p) u G φ = Equation.LocalEnergy.Weak.weakIntegrand p u G φ := rfl

/-- Both derivatives in the test of `def:weak-solutions` vanish off its support. -/
theorem weakIntegrand_eq_zero_of_notMem_tsupport {φ : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (hz : z ∉ tsupport φ) : weakIntegrand A u G φ z = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hz
  have hg : testSpatialGradient φ z = 0 := by
    apply PiLp.ext
    intro i
    simp only [testSpatialGradient, hd, zero_apply, HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
  simp only [weakIntegrand, testTimeDerivative, hd, zero_apply, mul_zero, hg, inner_zero_right,
    add_zero]

/-- Cylinder integrability for the two terms of `def:weak-solutions` by Hölder. -/
theorem integrable_weakIntegrand_on_cylinder {ν Λ : ℝ} [IsPStructure p ν Λ A]
    {D : Set (Space n)} {b t : ℝ} (h : HasEnergyOn p D b t u G)
    (φ : Analysis.smoothTestSubmodule U) :
    Integrable (weakIntegrand A u G φ) (cylinderMeasure D b t) := by
  let μ := cylinderMeasure D b t
  have hμ : μ = volume.restrict (spaceTimeCylinder D b t) := by
    change (volume.restrict D).prod (volume.restrict (Ioo b t)) = _
    rw [Measure.prod_restrict]
    rfl
  let : IsFiniteMeasureOnCompacts μ := hμ ▸ inferInstanceAs
    (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D b t)))
  have hp : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hp.ennrealOfReal
  have ht := Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
    (ENNReal.ofReal p.conjugate) μ
  have hg := Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1
    φ.property.2.1 p.q μ
  have hμle : cylinderMeasure D b t ≤ volume := by
    change μ ≤ volume
    rw [hμ]
    exact Measure.restrict_le_self
  have hf := memLp_flux p (ν := ν) (Λ := Λ) A hμle h.gradient_memLp
  rw [Exponent.dual_q] at hf
  exact (h.value_memLp.neg.integrable_mul ht).add
    ((hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (ae_of_all μ fun z => norm_inner_le_norm _ _))

/-- Local coherent energy gives all the signed pairings of `def:weak-solutions`. -/
theorem hasIntegrableTests_of_coherent {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) (hG : HasCoherentSpatialGradient p U u G) :
    HasIntegrableTests A U u G := by
  intro φ
  have hlocal : LocallyIntegrableOn (weakIntegrand A u G φ) U volume := by
    intro z hz
    obtain ⟨D, b, t, hD, hDc, hbt, hsub, hmem⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU ⟨z, hz⟩
    have hc : closure (spaceTimeCylinder D b t) = closure D ×ˢ Icc b t := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbt.ne]
    have hEnergy :=
      hG.2 D hD b t hbt (hc.symm ▸ hDc.prod isCompact_Icc) (hc.symm ▸ hsub)
    refine ⟨spaceTimeCylinder D b t, nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hmem), ?_⟩
    have hi := integrable_weakIntegrand_on_cylinder (ν := ν) (Λ := Λ) (A := A) hEnergy φ
    rw [cylinderMeasure, Measure.prod_restrict] at hi
    exact hi
  have hi := hlocal.integrableOn_compact_subset φ.property.2.2 φ.property.2.1
  have hs : Function.support (weakIntegrand A u G φ) ⊆ tsupport φ.val :=
    fun z hz => by
      by_contra hn
      exact hz (weakIntegrand_eq_zero_of_notMem_tsupport hn)
  exact ((integrableOn_iff_integrable_of_support_subset hs).mp hi).mono_measure
    Measure.restrict_le_self

/-- An essentially bounded source has a finite pairing with every test of `def:weak-solutions`. -/
theorem integrable_source_mul_test (hf : MemLp f ∞ (volume.restrict U))
    (φ : Analysis.smoothTestSubmodule U) :
    Integrable (fun z => f z * φ.val z) (volume.restrict U) := by
  have hφ := (φ.property.1.continuous.integrable_of_hasCompactSupport
    (μ := volume) φ.property.2.1).mono_measure (μ := volume.restrict U) Measure.restrict_le_self
  exact hf.integrable_mul (memLp_one_iff_integrable.mpr hφ)

/-- Open domain, local Sobolev regularity and finite signed tests for
`def:weak-solutions`, with essentially bounded forcing. -/
structure WeakData (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  localBochnerSobolev : HasLocalBochnerSobolev p U u
  coherent : HasCoherentSpatialGradient p U u G
  integrableTests : HasIntegrableTests A U u G
  source_memLp : MemLp f ∞ (volume.restrict U)

/-- A supersolution of `def:weak-solutions` with the designated gradient and bounded source. -/
def IsWeakSupersolutionWith (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ := 0) : Prop :=
  WeakData p A U u G f ∧
    ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, f z * φ.val z) ≤ ∫ z in U, weakIntegrand A u G φ z

/-- A subsolution of `def:weak-solutions` with the designated gradient and bounded source. -/
def IsWeakSubsolutionWith (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ := 0) : Prop :=
  WeakData p A U u G f ∧
    ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, weakIntegrand A u G φ z) ≤ ∫ z in U, f z * φ.val z

/-- A solution of `def:weak-solutions` with the designated gradient and bounded source. -/
def IsWeakSolutionWith (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ := 0) : Prop :=
  WeakData p A U u G f ∧
    ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand A u G φ z) = ∫ z in U, f z * φ.val z

/-- The supersolution of `def:weak-solutions`, with one gradient for every test. -/
def IsWeakSupersolution (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (f : Space n × ℝ → ℝ := 0) : Prop :=
  ∃ G, IsWeakSupersolutionWith p A U u G f

/-- The subsolution of `def:weak-solutions`, with one gradient for every test. -/
def IsWeakSubsolution (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (f : Space n × ℝ → ℝ := 0) : Prop :=
  ∃ G, IsWeakSubsolutionWith p A U u G f

/-- The solution of `def:weak-solutions`, with one gradient for every test. -/
def IsWeakSolution (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (f : Space n × ℝ → ℝ := 0) : Prop :=
  ∃ G, IsWeakSolutionWith p A U u G f

/-- The continuous homogeneous solution of `def:weak-solutions`. -/
def IsParabolic (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u U ∧ IsWeakSolution p A U u

/-- Convert a coherent pair for `def:weak-solutions` to raw local energy on the same pair. -/
theorem hasEnergyOnOpen_of_coherent (hu : HasLocalBochnerSobolev p U u)
    (hG : HasCoherentSpatialGradient p U u G) : HasEnergyOnOpen p U u G := by
  refine ⟨hu.1, hG.1, ?_⟩
  intro D hD hc b t hbt hsub
  have he : closure (spaceTimeCylinder D b t) = closure D ×ˢ Icc b t := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbt.ne]
  exact hG.2 D hD b t hbt (he.symm ▸ hc.prod isCompact_Icc) (he.symm ▸ hsub)

/-- The raw energy of the very same gradient used in `def:weak-solutions`. -/
theorem WeakData.rawEnergy (h : WeakData p A U u G f) : HasEnergyOnOpen p U u G :=
  hasEnergyOnOpen_of_coherent h.localBochnerSobolev h.coherent

/-- On an open set, structural growth and raw energy supply the data of `def:weak-solutions`. -/
theorem WeakData.of_rawEnergy {ν Λ : ℝ} [IsPStructure p ν Λ A] (hU : IsOpen U)
    (h : HasEnergyOnOpen p U u G) (hf : MemLp f ∞ (volume.restrict U)) :
    WeakData p A U u G f :=
  ⟨hU, h.localBochnerSobolev, h.coherent,
    hasIntegrableTests_of_coherent (ν := ν) (Λ := Λ) hU h.coherent, hf⟩

namespace Internal

/-- The legacy-shaped supersolution of `def:weak-solutions` for the prototype bridge. -/
def IsWeakSupersolution (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) : Prop :=
  HasLocalBochnerSobolev p U u ∧
  ∃ G : Space n × ℝ → HilbertVec n, HasCoherentSpatialGradient p U u G ∧
    ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      0 ≤ ∫ z in U, weakIntegrand A u G φ z

/-- The fixed-gradient raw supersolution of `def:weak-solutions` for the prototype bridge. -/
def IsWeakSupersolutionWith (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  HasEnergyOnOpen p U u G ∧
  ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      0 ≤ ∫ z in U, weakIntegrand A u G φ z

/-- At the p-flux, the raw supersolution of `def:weak-solutions` is the frozen predicate. -/
theorem isWeakSupersolution_pLaplace :
    IsWeakSupersolution p (pLaplace p) U u ↔ PParabolic.IsWeakSupersolution p U u := Iff.rfl

/-- At the p-flux, the fixed-gradient supersolution of `def:weak-solutions` is the frozen predicate. -/
theorem isWeakSupersolutionWith_pLaplace :
    IsWeakSupersolutionWith p (pLaplace p) U u G ↔ PParabolic.IsWeakSupersolutionWith p U u G := Iff.rfl

/-- The legacy-shaped subsolution of `def:weak-solutions` for the prototype bridge. -/
def IsWeakSubsolution (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) : Prop :=
  HasLocalBochnerSobolev p U u ∧
  ∃ G : Space n × ℝ → HilbertVec n, HasCoherentSpatialGradient p U u G ∧
    ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, weakIntegrand A u G φ z) ≤ 0

/-- The fixed-gradient raw subsolution of `def:weak-solutions` for the prototype bridge. -/
def IsWeakSubsolutionWith (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  HasEnergyOnOpen p U u G ∧
  ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, weakIntegrand A u G φ z) ≤ 0

/-- At the p-flux, the raw subsolution of `def:weak-solutions` is the frozen predicate. -/
theorem isWeakSubsolution_pLaplace :
    IsWeakSubsolution p (pLaplace p) U u ↔ PParabolic.IsWeakSubsolution p U u := Iff.rfl

/-- At the p-flux, the fixed-gradient subsolution of `def:weak-solutions` is the frozen predicate. -/
theorem isWeakSubsolutionWith_pLaplace :
    IsWeakSubsolutionWith p (pLaplace p) U u G ↔ PParabolic.IsWeakSubsolutionWith p U u G := Iff.rfl

/-- The legacy-shaped solution of `def:weak-solutions` for the prototype bridge. -/
def IsWeakSolution (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) : Prop :=
  HasLocalBochnerSobolev p U u ∧
  ∃ G : Space n × ℝ → HilbertVec n, HasCoherentSpatialGradient p U u G ∧
    ∀ φ : Analysis.smoothTestSubmodule U,
    (∫ z in U, weakIntegrand A u G φ z) = 0

/-- The fixed-gradient raw solution of `def:weak-solutions` for the prototype bridge. -/
def IsWeakSolutionWith (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  HasEnergyOnOpen p U u G ∧
  ∀ φ : Analysis.smoothTestSubmodule U,
    (∫ z in U, weakIntegrand A u G φ z) = 0

/-- At the p-flux, the raw solution of `def:weak-solutions` is the frozen predicate. -/
theorem isWeakSolution_pLaplace :
    IsWeakSolution p (pLaplace p) U u ↔ PParabolic.IsWeakSolution p U u := Iff.rfl

/-- At the p-flux, the fixed-gradient solution of `def:weak-solutions` is the frozen predicate. -/
theorem isWeakSolutionWith_pLaplace :
    IsWeakSolutionWith p (pLaplace p) U u G ↔ PParabolic.IsWeakSolutionWith p U u G := Iff.rfl

/-- The legacy-shaped continuous comparator from `def:weak-solutions`. -/
def IsParabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u U ∧ IsWeakSolution p A U u

end Internal

namespace Internal

/-- Raw fixed-gradient supersolution tests with bounded forcing for `def:weak-solutions`. -/
def IsRawWeakSupersolution (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) : Prop :=
  HasEnergyOnOpen p U u G ∧ MemLp f ∞ (volume.restrict U) ∧
    ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, f z * φ.val z) ≤ (∫ z in U, weakIntegrand A u G φ z)

end Internal

/-- Raw energy and the bounded-forcing test of `def:weak-solutions` characterize
the fixed-gradient supersolution on an open set. -/
theorem isWeakSupersolutionWith_iff_raw {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) : IsWeakSupersolutionWith p A U u G f ↔
      Internal.IsRawWeakSupersolution p A U u G f :=
  ⟨fun h => ⟨h.1.rawEnergy, h.1.source_memLp, h.2⟩,
    fun ⟨h, hf, hs⟩ => ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU h hf, hs⟩⟩

/-- The homogeneous supersolution of `def:weak-solutions` recovers the raw open-domain comparator. -/
theorem isWeakSupersolution_iff_internal {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) : IsWeakSupersolution p A U u ↔ Internal.IsWeakSupersolution p A U u := by
  constructor
  · rintro ⟨G, h, hs⟩
    exact ⟨h.localBochnerSobolev, G, h.coherent, by simpa using hs⟩
  · rintro ⟨hu, G, hG, hs⟩
    exact ⟨G, ⟨hU, hu, hG, hasIntegrableTests_of_coherent (ν := ν) (Λ := Λ) hU hG,
      MemLp.zero⟩, by simpa using hs⟩

/-- The homogeneous fixed-gradient supersolution of `def:weak-solutions` at the p-flux. -/
theorem isWeakSupersolutionWith_pLaplace_of_isOpen (hU : IsOpen U) :
    IsWeakSupersolutionWith p (pLaplace p) U u G ↔ PParabolic.IsWeakSupersolutionWith p U u G := by
  rw [isWeakSupersolutionWith_iff_raw (ν := 1) (Λ := 1) hU]
  change _ ↔ Internal.IsWeakSupersolutionWith p (pLaplace p) U u G
  simp [Internal.IsRawWeakSupersolution, Internal.IsWeakSupersolutionWith, MemLp.zero]

/-- On open domains the supersolution of `def:weak-solutions` at the p-flux is the frozen predicate. -/
theorem isWeakSupersolution_pLaplace_of_isOpen (hU : IsOpen U) :
    IsWeakSupersolution p (pLaplace p) U u ↔ PParabolic.IsWeakSupersolution p U u :=
  (isWeakSupersolution_iff_internal (ν := 1) (Λ := 1) hU).trans
    Internal.isWeakSupersolution_pLaplace

namespace Internal

/-- Raw fixed-gradient subsolution tests with bounded forcing for `def:weak-solutions`. -/
def IsRawWeakSubsolution (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) : Prop :=
  HasEnergyOnOpen p U u G ∧ MemLp f ∞ (volume.restrict U) ∧
    ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) →
      (∫ z in U, weakIntegrand A u G φ z) ≤ (∫ z in U, f z * φ.val z)

end Internal

/-- Raw energy and the bounded-forcing test of `def:weak-solutions` characterize
the fixed-gradient subsolution on an open set. -/
theorem isWeakSubsolutionWith_iff_raw {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) : IsWeakSubsolutionWith p A U u G f ↔
      Internal.IsRawWeakSubsolution p A U u G f :=
  ⟨fun h => ⟨h.1.rawEnergy, h.1.source_memLp, h.2⟩,
    fun ⟨h, hf, hs⟩ => ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU h hf, hs⟩⟩

/-- The homogeneous subsolution of `def:weak-solutions` recovers the raw open-domain comparator. -/
theorem isWeakSubsolution_iff_internal {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) : IsWeakSubsolution p A U u ↔ Internal.IsWeakSubsolution p A U u := by
  constructor
  · rintro ⟨G, h, hs⟩
    exact ⟨h.localBochnerSobolev, G, h.coherent, by simpa using hs⟩
  · rintro ⟨hu, G, hG, hs⟩
    exact ⟨G, ⟨hU, hu, hG, hasIntegrableTests_of_coherent (ν := ν) (Λ := Λ) hU hG,
      MemLp.zero⟩, by simpa using hs⟩

/-- The homogeneous fixed-gradient subsolution of `def:weak-solutions` at the p-flux. -/
theorem isWeakSubsolutionWith_pLaplace_of_isOpen (hU : IsOpen U) :
    IsWeakSubsolutionWith p (pLaplace p) U u G ↔ PParabolic.IsWeakSubsolutionWith p U u G := by
  rw [isWeakSubsolutionWith_iff_raw (ν := 1) (Λ := 1) hU]
  change _ ↔ Internal.IsWeakSubsolutionWith p (pLaplace p) U u G
  simp [Internal.IsRawWeakSubsolution, Internal.IsWeakSubsolutionWith, MemLp.zero]

/-- On open domains the subsolution of `def:weak-solutions` at the p-flux is the frozen predicate. -/
theorem isWeakSubsolution_pLaplace_of_isOpen (hU : IsOpen U) :
    IsWeakSubsolution p (pLaplace p) U u ↔ PParabolic.IsWeakSubsolution p U u :=
  (isWeakSubsolution_iff_internal (ν := 1) (Λ := 1) hU).trans
    Internal.isWeakSubsolution_pLaplace

namespace Internal

/-- Raw fixed-gradient solution tests with bounded forcing for `def:weak-solutions`. -/
def IsRawWeakSolution (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) : Prop :=
  HasEnergyOnOpen p U u G ∧ MemLp f ∞ (volume.restrict U) ∧
    ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand A u G φ z) = (∫ z in U, f z * φ.val z)

end Internal

/-- Raw energy and the bounded-forcing test of `def:weak-solutions` characterize
the fixed-gradient solution on an open set. -/
theorem isWeakSolutionWith_iff_raw {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) : IsWeakSolutionWith p A U u G f ↔
      Internal.IsRawWeakSolution p A U u G f :=
  ⟨fun h => ⟨h.1.rawEnergy, h.1.source_memLp, h.2⟩,
    fun ⟨h, hf, hs⟩ => ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU h hf, hs⟩⟩

/-- The homogeneous solution of `def:weak-solutions` recovers the raw open-domain comparator. -/
theorem isWeakSolution_iff_internal {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hU : IsOpen U) : IsWeakSolution p A U u ↔ Internal.IsWeakSolution p A U u := by
  constructor
  · rintro ⟨G, h, hs⟩
    exact ⟨h.localBochnerSobolev, G, h.coherent, by simpa using hs⟩
  · rintro ⟨hu, G, hG, hs⟩
    exact ⟨G, ⟨hU, hu, hG, hasIntegrableTests_of_coherent (ν := ν) (Λ := Λ) hU hG,
      MemLp.zero⟩, by simpa using hs⟩

/-- The homogeneous fixed-gradient solution of `def:weak-solutions` at the p-flux. -/
theorem isWeakSolutionWith_pLaplace_of_isOpen (hU : IsOpen U) :
    IsWeakSolutionWith p (pLaplace p) U u G ↔ PParabolic.IsWeakSolutionWith p U u G := by
  rw [isWeakSolutionWith_iff_raw (ν := 1) (Λ := 1) hU]
  change _ ↔ Internal.IsWeakSolutionWith p (pLaplace p) U u G
  simp [Internal.IsRawWeakSolution, Internal.IsWeakSolutionWith, MemLp.zero]

/-- On open domains the solution of `def:weak-solutions` at the p-flux is the frozen predicate. -/
theorem isWeakSolution_pLaplace_of_isOpen (hU : IsOpen U) :
    IsWeakSolution p (pLaplace p) U u ↔ PParabolic.IsWeakSolution p U u :=
  (isWeakSolution_iff_internal (ν := 1) (Λ := 1) hU).trans
    Internal.isWeakSolution_pLaplace

/-- On an open set the comparator of `def:weak-solutions` has the same continuous values. -/
theorem isParabolic_iff_internal {ν Λ : ℝ} [IsPStructure p ν Λ A] (hU : IsOpen U) :
    IsParabolic p A U u ↔ Internal.IsParabolic p A U u :=
  and_congr_right (fun _ => isWeakSolution_iff_internal (ν := ν) (Λ := Λ) hU)

/-- Continuous solutions of `def:weak-solutions` specialize to the frozen p-parabolic predicate. -/
theorem isParabolic_pLaplace_of_isOpen (hU : IsOpen U) :
    IsParabolic p (pLaplace p) U u ↔ PParabolic.IsPParabolic p U u :=
  and_congr_right (fun _ => isWeakSolution_pLaplace_of_isOpen hU)

/-- View a compact test on a smaller open set as a test of `def:weak-solutions` on the larger set. -/
def smoothTestOfSubset (hVU : V ⊆ U) (φ : Analysis.smoothTestSubmodule V) :
    Analysis.smoothTestSubmodule U :=
  ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩

/-- Weak pairings of `def:weak-solutions` localize to the domain of the compact test. -/
theorem integral_weakIntegrand_of_subset (hVU : V ⊆ U) (φ : Analysis.smoothTestSubmodule V) :
    (∫ z in V, weakIntegrand A u G φ z) =
      ∫ z in U, weakIntegrand A u G (smoothTestOfSubset hVU φ) z := by
  change (∫ z in V, weakIntegrand A u G φ.val z) = ∫ z in U, weakIntegrand A u G φ.val z
  have hz (z : Space n × ℝ) (hz : z ∉ tsupport φ.val) : weakIntegrand A u G φ z = 0 :=
    weakIntegrand_eq_zero_of_notMem_tsupport hz
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hzV => hz z (fun hm => hzV (φ.property.2.2 hm))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hzU => hz z (fun hm => hzU (hVU (φ.property.2.2 hm))))]

/-- Source pairings in `def:weak-solutions` localize to the domain of the compact test. -/
theorem integral_source_of_subset (hVU : V ⊆ U) (φ : Analysis.smoothTestSubmodule V) :
    (∫ z in V, f z * φ.val z) = ∫ z in U, f z * (smoothTestOfSubset hVU φ).val z := by
  change (∫ z in V, f z * φ.val z) = ∫ z in U, f z * φ.val z
  have hz (z : Space n × ℝ) (hz : z ∉ tsupport φ.val) : f z * φ.val z = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hzV => hz z (fun hm => hzV (φ.property.2.2 hm))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hzU => hz z (fun hm => hzU (hVU (φ.property.2.2 hm))))]

/-- Restrict the data of `def:weak-solutions` while keeping the designated gradient. -/
theorem WeakData.restrict (h : WeakData p A U u G f) (hV : IsOpen V) (hVU : V ⊆ U) :
    WeakData p A V u G f := by
  have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  have hr := h.rawEnergy
  have hraw : HasEnergyOnOpen p V u G :=
    ⟨hr.1.mono_measure hμ, hr.2.1.mono_measure hμ,
      fun D hD hc b t hbt hs => hr.2.2 D hD hc b t hbt (hs.trans hVU)⟩
  exact ⟨hV, hraw.localBochnerSobolev, hraw.coherent,
    fun φ => (h.integrableTests (smoothTestOfSubset hVU φ)).mono_measure hμ,
    h.source_memLp.mono_measure hμ⟩

/-- The spatial flux is unchanged by a constant shift in `eq:coefficient-equation`. -/
theorem weakIntegrand_add_const (φ : Space n × ℝ → ℝ) (c : ℝ) :
    weakIntegrand A (fun z => u z + c) G φ =
      fun z => weakIntegrand A u G φ z + (-c) * testTimeDerivative φ z := by
  funext z
  unfold weakIntegrand
  ring

/-- The time correction for a constant shift in `def:weak-solutions` is integrable. -/
private theorem integrable_shiftCorrection (φ : Analysis.smoothTestSubmodule U) (c : ℝ) :
    Integrable (fun z => (-c) * testTimeDerivative φ z) (volume.restrict U) := by
  have hcont : Continuous (testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : HasCompactSupport (testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0, 1)
  exact ((hcont.integrable_of_hasCompactSupport (μ := volume) hc).const_mul (-c)).mono_measure
    Measure.restrict_le_self

/-- The correction for a constant shift in `def:weak-solutions` has integral zero. -/
theorem integral_weakIntegrand_add_const (h : HasIntegrableTests A U u G)
    (φ : Analysis.smoothTestSubmodule U) (c : ℝ) :
    (∫ z in U, weakIntegrand A (fun z => u z + c) G φ z) =
      ∫ z in U, weakIntegrand A u G φ z := by
  have hz (z : Space n × ℝ) (hz : z ∉ U) : testTimeDerivative φ z = 0 := by
    simp [testTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))]
  simp only [weakIntegrand_add_const]
  rw [integral_add (h φ) (integrable_shiftCorrection φ c), integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero
      (φ.property.1.of_le (by simp)) φ.property.2.1, mul_zero, add_zero]

/-- Constant shifts preserve the gradient and forcing in `def:weak-solutions`. -/
theorem WeakData.add_const (h : WeakData p A U u G f) (c : ℝ) :
    WeakData p A U (fun z => u z + c) G f := by
  have hr := Equation.LocalEnergy.Weak.raw_energy_add_const_open h.rawEnergy c
  refine ⟨h.isOpen, hr.localBochnerSobolev, hr.coherent, ?_, h.source_memLp⟩
  intro φ
  rw [weakIntegrand_add_const]
  exact (h.integrableTests φ).add (integrable_shiftCorrection φ c)

/-- Oddness from `eq:coefficient-symmetry` negates the weak integrand on the test domain. -/
theorem weakIntegrand_neg {ν Λ : ℝ} [hA : IsPStructure p ν Λ A]
    (φ : Space n × ℝ → ℝ) :
    weakIntegrand A (-u) (-G) φ =ᵐ[volume.restrict U] -(weakIntegrand A u G φ) := by
  filter_upwards [ae_mono (Measure.restrict_le_self (s := U)) hA.odd] with z hz
  simp only [weakIntegrand, Pi.neg_apply, neg_neg, hz (G z), inner_neg_left]
  ring

/-- Negate the data of `def:weak-solutions` using `eq:coefficient-symmetry`. -/
theorem WeakData.neg {ν Λ : ℝ} [IsPStructure p ν Λ A] (h : WeakData p A U u G f) :
    WeakData p A U (-u) (-G) (-f) :=
  ⟨h.isOpen, Equation.Internal.Comparison.localBochnerSobolev_neg h.localBochnerSobolev,
    Equation.Internal.Comparison.coherentSpatialGradient_neg h.coherent,
    fun φ => (h.integrableTests φ).neg.congr
      (weakIntegrand_neg (p := p) (ν := ν) (Λ := Λ) φ.val).symm, h.source_memLp.neg⟩

/-- Equality of coefficient fields on the domain preserves the pairing of `def:weak-solutions`. -/
theorem FieldsAgree.pairing (h : FieldsAgree U A B) (φ : Space n × ℝ → ℝ) :
    weakIntegrand A u G φ =ᵐ[volume.restrict U] weakIntegrand B u G φ := by
  filter_upwards [h.flux_ae_eq G] with z hz
  simp only [weakIntegrand, hz]

/-- Field agreement preserves the finite test data of `def:weak-solutions`. -/
theorem WeakData.congr_field (h : WeakData p A U u G f) (hAB : FieldsAgree U A B) :
    WeakData p B U u G f :=
  ⟨h.isOpen, h.localBochnerSobolev, h.coherent,
    fun φ => (h.integrableTests φ).congr (hAB.pairing φ.val), h.source_memLp⟩

/-- Restriction of the supersolution inequality or equality of `def:weak-solutions`. -/
theorem IsWeakSupersolutionWith.restrict (h : IsWeakSupersolutionWith p A U u G f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsWeakSupersolutionWith p A V u G f := by
  refine ⟨h.1.restrict hV hVU, ?_⟩
  intro φ hφ
  rw [integral_weakIntegrand_of_subset hVU φ, integral_source_of_subset hVU φ]
  exact h.2 (smoothTestOfSubset hVU φ) hφ

/-- A constant value shift preserves the supersolution of `def:weak-solutions`. -/
theorem IsWeakSupersolutionWith.add_const (h : IsWeakSupersolutionWith p A U u G f)
    (c : ℝ) : IsWeakSupersolutionWith p A U (fun z => u z + c) G f := by
  refine ⟨h.1.add_const c, ?_⟩
  intro φ hφ
  rw [integral_weakIntegrand_add_const h.1.integrableTests φ c]
  exact h.2 φ hφ

/-- Simultaneous negation transports the supersolution of `def:weak-solutions`. -/
theorem IsWeakSupersolutionWith.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSupersolutionWith p A U u G f) : IsWeakSubsolutionWith p A U (-u) (-G) (-f) := by
  refine ⟨h.1.neg (ν := ν) (Λ := Λ), ?_⟩
  intro φ hφ
  rw [integral_congr_ae (weakIntegrand_neg (p := p) (ν := ν) (Λ := Λ) φ.val)]
  simpa only [Pi.neg_apply, neg_mul, integral_neg] using neg_le_neg (h.2 φ hφ)

/-- Local field agreement preserves the supersolution of `def:weak-solutions`. -/
theorem IsWeakSupersolutionWith.congr_field (h : IsWeakSupersolutionWith p A U u G f)
    (hAB : FieldsAgree U A B) : IsWeakSupersolutionWith p B U u G f := by
  refine ⟨h.1.congr_field hAB, ?_⟩
  intro φ hφ
  rw [← integral_congr_ae (hAB.pairing (u := u) (G := G) φ.val)]
  exact h.2 φ hφ

/-- Local field agreement gives the same supersolution class of `def:weak-solutions`. -/
theorem FieldsAgree.weakSupersolution_iff (h : FieldsAgree U A B) :
    IsWeakSupersolution p A U u f ↔ IsWeakSupersolution p B U u f :=
  ⟨fun ⟨G, hG⟩ => ⟨G, hG.congr_field h⟩,
    fun ⟨G, hG⟩ => ⟨G, hG.congr_field (Filter.Eventually.mono h fun _ hz ξ => (hz ξ).symm)⟩⟩

/-- Restriction of the subsolution inequality or equality of `def:weak-solutions`. -/
theorem IsWeakSubsolutionWith.restrict (h : IsWeakSubsolutionWith p A U u G f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsWeakSubsolutionWith p A V u G f := by
  refine ⟨h.1.restrict hV hVU, ?_⟩
  intro φ hφ
  rw [integral_weakIntegrand_of_subset hVU φ, integral_source_of_subset hVU φ]
  exact h.2 (smoothTestOfSubset hVU φ) hφ

/-- A constant value shift preserves the subsolution of `def:weak-solutions`. -/
theorem IsWeakSubsolutionWith.add_const (h : IsWeakSubsolutionWith p A U u G f)
    (c : ℝ) : IsWeakSubsolutionWith p A U (fun z => u z + c) G f := by
  refine ⟨h.1.add_const c, ?_⟩
  intro φ hφ
  rw [integral_weakIntegrand_add_const h.1.integrableTests φ c]
  exact h.2 φ hφ

/-- Simultaneous negation transports the subsolution of `def:weak-solutions`. -/
theorem IsWeakSubsolutionWith.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSubsolutionWith p A U u G f) : IsWeakSupersolutionWith p A U (-u) (-G) (-f) := by
  refine ⟨h.1.neg (ν := ν) (Λ := Λ), ?_⟩
  intro φ hφ
  rw [integral_congr_ae (weakIntegrand_neg (p := p) (ν := ν) (Λ := Λ) φ.val)]
  simpa only [Pi.neg_apply, neg_mul, integral_neg] using neg_le_neg (h.2 φ hφ)

/-- The height complement of a subsolution in `def:weak-solutions`. -/
theorem IsWeakSubsolutionWith.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSubsolutionWith p A U u G f) (c : ℝ) :
    IsWeakSupersolutionWith p A U (fun z => c - u z) (-G) (-f) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm c] using
    IsWeakSupersolutionWith.add_const (h.neg (ν := ν) (Λ := Λ)) c

/-- Local field agreement preserves the subsolution of `def:weak-solutions`. -/
theorem IsWeakSubsolutionWith.congr_field (h : IsWeakSubsolutionWith p A U u G f)
    (hAB : FieldsAgree U A B) : IsWeakSubsolutionWith p B U u G f := by
  refine ⟨h.1.congr_field hAB, ?_⟩
  intro φ hφ
  rw [← integral_congr_ae (hAB.pairing (u := u) (G := G) φ.val)]
  exact h.2 φ hφ

/-- Local field agreement gives the same subsolution class of `def:weak-solutions`. -/
theorem FieldsAgree.weakSubsolution_iff (h : FieldsAgree U A B) :
    IsWeakSubsolution p A U u f ↔ IsWeakSubsolution p B U u f :=
  ⟨fun ⟨G, hG⟩ => ⟨G, hG.congr_field h⟩,
    fun ⟨G, hG⟩ => ⟨G, hG.congr_field (Filter.Eventually.mono h fun _ hz ξ => (hz ξ).symm)⟩⟩

/-- Restriction of the solution inequality or equality of `def:weak-solutions`. -/
theorem IsWeakSolutionWith.restrict (h : IsWeakSolutionWith p A U u G f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsWeakSolutionWith p A V u G f := by
  refine ⟨h.1.restrict hV hVU, ?_⟩
  intro φ
  rw [integral_weakIntegrand_of_subset hVU φ, integral_source_of_subset hVU φ]
  exact h.2 (smoothTestOfSubset hVU φ)

/-- A constant value shift preserves the solution of `def:weak-solutions`. -/
theorem IsWeakSolutionWith.add_const (h : IsWeakSolutionWith p A U u G f)
    (c : ℝ) : IsWeakSolutionWith p A U (fun z => u z + c) G f := by
  refine ⟨h.1.add_const c, ?_⟩
  intro φ
  rw [integral_weakIntegrand_add_const h.1.integrableTests φ c]
  exact h.2 φ

/-- Simultaneous negation transports the solution of `def:weak-solutions`. -/
theorem IsWeakSolutionWith.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolutionWith p A U u G f) : IsWeakSolutionWith p A U (-u) (-G) (-f) := by
  refine ⟨h.1.neg (ν := ν) (Λ := Λ), ?_⟩
  intro φ
  rw [integral_congr_ae (weakIntegrand_neg (p := p) (ν := ν) (Λ := Λ) φ.val)]
  simpa only [Pi.neg_apply, neg_mul, integral_neg] using congrArg Neg.neg (h.2 φ)

/-- The height complement of a solution in `def:weak-solutions`. -/
theorem IsWeakSolutionWith.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolutionWith p A U u G f) (c : ℝ) :
    IsWeakSolutionWith p A U (fun z => c - u z) (-G) (-f) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm c] using
    IsWeakSolutionWith.add_const (h.neg (ν := ν) (Λ := Λ)) c

/-- Local field agreement preserves the solution of `def:weak-solutions`. -/
theorem IsWeakSolutionWith.congr_field (h : IsWeakSolutionWith p A U u G f)
    (hAB : FieldsAgree U A B) : IsWeakSolutionWith p B U u G f := by
  refine ⟨h.1.congr_field hAB, ?_⟩
  intro φ
  rw [← integral_congr_ae (hAB.pairing (u := u) (G := G) φ.val)]
  exact h.2 φ

/-- Local field agreement gives the same solution class of `def:weak-solutions`. -/
theorem FieldsAgree.weakSolution_iff (h : FieldsAgree U A B) :
    IsWeakSolution p A U u f ↔ IsWeakSolution p B U u f :=
  ⟨fun ⟨G, hG⟩ => ⟨G, hG.congr_field h⟩,
    fun ⟨G, hG⟩ => ⟨G, hG.congr_field (Filter.Eventually.mono h fun _ hz ξ => (hz ξ).symm)⟩⟩

/-- Pairing locality also holds for the raw solution comparator of `def:weak-solutions`. -/
theorem FieldsAgree.internalWeakSolution_iff (h : FieldsAgree U A B) :
    Internal.IsWeakSolution p A U u ↔ Internal.IsWeakSolution p B U u := by
  constructor
  · rintro ⟨hl, G, hG, hs⟩
    exact ⟨hl, G, hG, fun φ => (integral_congr_ae (h.pairing φ.val)).symm.trans (hs φ)⟩
  · rintro ⟨hl, G, hG, hs⟩
    exact ⟨hl, G, hG, fun φ => (integral_congr_ae (h.pairing φ.val)).trans (hs φ)⟩

/-- The height complement of a supersolution in `def:weak-solutions`. -/
theorem IsWeakSupersolutionWith.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSupersolutionWith p A U u G f) (c : ℝ) :
    IsWeakSubsolutionWith p A U (fun z => c - u z) (-G) (-f) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm c] using
    IsWeakSubsolutionWith.add_const (h.neg (ν := ν) (Λ := Λ)) c



/-- The supersolution of `def:weak-solutions` restricts to any open subset. -/
theorem IsWeakSupersolution.restrict (h : IsWeakSupersolution p A U u f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsWeakSupersolution p A V u f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.restrict hV hVU⟩

/-- Adding a constant preserves the supersolution of `def:weak-solutions`. -/
theorem IsWeakSupersolution.add_const (h : IsWeakSupersolution p A U u f) (r : ℝ) :
    IsWeakSupersolution p A U (fun y => u y + r) f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.add_const r⟩

/-- Negation transports the supersolution in `def:weak-solutions` by `eq:coefficient-symmetry`. -/
theorem IsWeakSupersolution.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSupersolution p A U u f) : IsWeakSubsolution p A U (-u) (-f) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨-G, hG.neg (ν := ν) (Λ := Λ)⟩

/-- The constant-height complement of a supersolution in `def:weak-solutions`. -/
theorem IsWeakSupersolution.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSupersolution p A U u f) (r : ℝ) :
    IsWeakSubsolution p A U (fun z => r - u z) (-f) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨-G, hG.const_sub (ν := ν) (Λ := Λ) r⟩

/-- The subsolution of `def:weak-solutions` restricts to any open subset. -/
theorem IsWeakSubsolution.restrict (h : IsWeakSubsolution p A U u f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsWeakSubsolution p A V u f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.restrict hV hVU⟩

/-- Adding a constant preserves the subsolution of `def:weak-solutions`. -/
theorem IsWeakSubsolution.add_const (h : IsWeakSubsolution p A U u f) (r : ℝ) :
    IsWeakSubsolution p A U (fun y => u y + r) f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.add_const r⟩

/-- Negation transports the subsolution in `def:weak-solutions` by `eq:coefficient-symmetry`. -/
theorem IsWeakSubsolution.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSubsolution p A U u f) : IsWeakSupersolution p A U (-u) (-f) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨-G, hG.neg (ν := ν) (Λ := Λ)⟩

/-- The constant-height complement of a subsolution in `def:weak-solutions`. -/
theorem IsWeakSubsolution.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSubsolution p A U u f) (r : ℝ) :
    IsWeakSupersolution p A U (fun z => r - u z) (-f) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨-G, hG.const_sub (ν := ν) (Λ := Λ) r⟩

/-- The solution of `def:weak-solutions` restricts to any open subset. -/
theorem IsWeakSolution.restrict (h : IsWeakSolution p A U u f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsWeakSolution p A V u f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.restrict hV hVU⟩

/-- Adding a constant preserves the solution of `def:weak-solutions`. -/
theorem IsWeakSolution.add_const (h : IsWeakSolution p A U u f) (r : ℝ) :
    IsWeakSolution p A U (fun y => u y + r) f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.add_const r⟩

/-- Negation transports the solution in `def:weak-solutions` by `eq:coefficient-symmetry`. -/
theorem IsWeakSolution.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolution p A U u f) : IsWeakSolution p A U (-u) (-f) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨-G, hG.neg (ν := ν) (Λ := Λ)⟩

/-- The constant-height complement of a solution in `def:weak-solutions`. -/
theorem IsWeakSolution.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolution p A U u f) (r : ℝ) :
    IsWeakSolution p A U (fun z => r - u z) (-f) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨-G, hG.const_sub (ν := ν) (Λ := Λ) r⟩
/-- The nonnegative and nonpositive signs in `def:weak-solutions` follow from the equation. -/
theorem IsWeakSolutionWith.to_super_and_sub (h : IsWeakSolutionWith p A U u G f) :
    IsWeakSupersolutionWith p A U u G f ∧ IsWeakSubsolutionWith p A U u G f :=
  ⟨⟨h.1, fun φ _ => (h.2 φ).ge⟩, ⟨h.1, fun φ _ => (h.2 φ).le⟩⟩

/-- Additivity in the test for the pairing of `def:weak-solutions`. -/
theorem weakIntegrand_add_test {φ ψ : Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    weakIntegrand A u G (φ + ψ) = weakIntegrand A u G φ + weakIntegrand A u G ψ := by
  funext z
  have hd := fderiv_add (hφ.differentiable (by simp)).differentiableAt
    (hψ.differentiable (by simp)).differentiableAt (x := z)
  have ht : testTimeDerivative (φ + ψ) z =
      testTimeDerivative φ z + testTimeDerivative ψ z := by
    unfold testTimeDerivative
    rw [hd]
    rfl
  have hg : testSpatialGradient (φ + ψ) z =
      testSpatialGradient φ z + testSpatialGradient ψ z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ + ψ) z (FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hd]
    rfl
  simp only [weakIntegrand, ht, hg, inner_add_right, Pi.add_apply, mul_add]
  ring

/-- Both signs of `def:weak-solutions` on the same pair give equality on all signed tests. -/
theorem IsWeakSolutionWith.of_super_and_sub
    (hs : IsWeakSupersolutionWith p A U u G f) (ht : IsWeakSubsolutionWith p A U u G f) :
    IsWeakSolutionWith p A U u G f := by
  refine ⟨hs.1, fun φ => ?_⟩
  have he (ψ : Analysis.smoothTestSubmodule U) (hψ : ∀ z, 0 ≤ ψ.val z) :=
    le_antisymm (ht.2 ψ hψ) (hs.2 ψ hψ)
  obtain ⟨ζ, hζ, hsum⟩ := Analysis.exists_nonneg_smoothTest_add_nonneg hs.1.isOpen φ
  have h := he (φ + ζ) hsum
  change (∫ z in U, weakIntegrand A u G (φ.val + ζ.val) z) =
    ∫ z in U, f z * (φ.val + ζ.val) z at h
  simp only [weakIntegrand_add_test φ.property.1 ζ.property.1, Pi.add_apply, mul_add] at h
  rw [integral_add (hs.1.integrableTests φ) (hs.1.integrableTests ζ),
    integral_add (integrable_source_mul_test hs.1.source_memLp φ)
      (integrable_source_mul_test hs.1.source_memLp ζ), ← he ζ hζ] at h
  exact add_right_cancel h

/-- Any two coherent gradients for `def:weak-solutions` agree almost everywhere. -/
theorem WeakData.gradient_ae_eq {H : Space n × ℝ → HilbertVec n}
    (h : WeakData p A U u G f) (hH : HasCoherentSpatialGradient p U u H) :
    G =ᵐ[volume.restrict U] H := by
  obtain ⟨K, _, _, _, hK⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p h.isOpen u
      h.localBochnerSobolev
  exact ((hK G h.coherent.1 h.coherent.2).1).symm.trans (hK H hH.1 hH.2).1

/-- The subsolution of `def:weak-solutions` can use any coherent gradient for its value. -/
theorem IsWeakSubsolutionWith.congr_gradient {H : Space n × ℝ → HilbertVec n}
    (h : IsWeakSubsolutionWith p A U u G f) (hH : HasCoherentSpatialGradient p U u H) :
    IsWeakSubsolutionWith p A U u H f := by
  have he (φ : Analysis.smoothTestSubmodule U) :
      weakIntegrand A u G φ =ᵐ[volume.restrict U] weakIntegrand A u H φ := by
    filter_upwards [h.1.gradient_ae_eq hH] with z hz
    simp only [weakIntegrand, hz]
  refine ⟨⟨h.1.isOpen, h.1.localBochnerSobolev, hH,
    fun φ => (h.1.integrableTests φ).congr (he φ), h.1.source_memLp⟩, ?_⟩
  intro φ hφ
  rw [← integral_congr_ae (he φ)]
  exact h.2 φ hφ

/-- The two weak signs with the same source give the equation of `def:weak-solutions`. -/
theorem isWeakSolution_iff_super_and_sub :
    IsWeakSolution p A U u f ↔ IsWeakSupersolution p A U u f ∧ IsWeakSubsolution p A U u f := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨⟨G, hG.to_super_and_sub.1⟩, ⟨G, hG.to_super_and_sub.2⟩⟩
  · rintro ⟨⟨G, hG⟩, ⟨H, hH⟩⟩
    exact ⟨G, IsWeakSolutionWith.of_super_and_sub hG (hH.congr_gradient hG.1.coherent)⟩

section Paths

open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution (Time ClosedTime HPath DirichletDual timeMeasure)
open FunctionSpaces.Internal.Evolution (HasDistributionalTimeDerivative)
open FunctionSpaces.Internal.Legacy.Evolution (IsFullEnergyWitness)

variable {D : Set (Space n)} {a c : ℝ} {hn : 2 ≤ n} {ho : IsOpen D}
  {hb : Bornology.IsBounded D} {hp : IsEnergyExponent n p}

/-- The full local witness used in `eq:weak-harnack`. The two slice
identifications use the value and gradient of the weak equation. -/
structure IsFullEnergyOn (hn : 2 ≤ n) (p : Exponent) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hp : IsEnergyExponent n p)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (P : HPath D a c) (z : Time a c → Sobolev p ho)
    (d : Time a c → DirichletDual hn p ho hb) : Prop where
  full : IsFullEnergyWitness hn p ho hb ((isEnergyExponent_iff n p).mp hp) P z d
  slices : ∀ᵐ t ∂timeMeasure a c,
    (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ) ∧
    (fun x => G (x, t.val)) =ᵐ[spatialMeasure D] ((z t).val.snd : Space n → HilbertVec n)

/-- The full energy witness for `eq:weak-harnack` on a strict time window. -/
structure IsStrictFullEnergyOn (hn : 2 ≤ n) (p : Exponent) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hp : IsEnergyExponent n p)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (P : HPath D a c) (z : Time a c → Sobolev p ho)
    (d : Time a c → DirichletDual hn p ho hb) : Prop extends
      IsFullEnergyOn hn p ho hb hp u G P z d where
  time_nonempty : a < c

/-- The full energy predicates for `eq:weak-harnack` agree on strict time windows. -/
theorem isStrictFullEnergyOn_iff_of_lt {P : HPath D a c} {z : Time a c → Sobolev p ho}
    {d : Time a c → DirichletDual hn p ho hb} (hac : a < c) :
    IsStrictFullEnergyOn hn p ho hb hp u G P z d ↔ IsFullEnergyOn hn p ho hb hp u G P z d :=
  ⟨fun h => h.toIsFullEnergyOn, fun h => ⟨h, hac⟩⟩

/-- The local part of the full energy contract for `eq:weak-harnack` on an open domain. -/
def HasLocalFullEnergy (hn : 2 ≤ n) (p : Exponent) (hp : IsEnergyExponent n p)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  ∀ (D : Set (Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D),
    IsCompact (closure D) → ∀ a c : ℝ, a < c → closure D ×ˢ Icc a c ⊆ U →
      ∃ (P : HPath D a c) (z : Time a c → Sobolev p ho)
        (d : Time a c → DirichletDual hn p ho hb), IsFullEnergyOn hn p ho hb hp u G P z d

/-- The separate identification of a specified slice needed for `eq:weak-harnack`. -/
def IsIdentifiedSlice (u : Space n × ℝ → ℝ) (P : HPath D a c) (t : ClosedTime a c) : Prop :=
  (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P t : Space n → ℝ)

/-- The separate prescribed initial pivot in the initial form of `eq:weak-harnack`. -/
def HasInitialTrace (P : HPath D a c) (hac : a ≤ c) (v : ValueLp D) : Prop :=
  P ⟨a, left_mem_Icc.mpr hac⟩ = v

/-- The local witness of `eq:weak-harnack` pairs the Sobolev slice with the raw value
and the raw gradient on one full time-measure set. -/
theorem IsFullEnergyOn.sobolev_slices {P : HPath D a c} {z : Time a c → Sobolev p ho}
    {d : Time a c → DirichletDual hn p ho hb} (h : IsFullEnergyOn hn p ho hb hp u G P z d) :
    ∀ᵐ t ∂timeMeasure a c,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] ((z t).val.fst : Space n → ℝ) ∧
      (fun x => G (x, t.val)) =ᵐ[spatialMeasure D] ((z t).val.snd : Space n → HilbertVec n) := by
  filter_upwards [h.full.2.2.1, h.slices] with t hz hraw
  exact ⟨hraw.1.trans hz.symm, hraw.2⟩

/-- A continuous identified pivot is unique on the closed interval of the witness
for `eq:weak-harnack`. -/
theorem IsStrictFullEnergyOn.path_eq {P Q : HPath D a c} {z w : Time a c → Sobolev p ho}
    {d e : Time a c → DirichletDual hn p ho hb}
    (h : IsStrictFullEnergyOn hn p ho hb hp u G P z d)
    (k : IsStrictFullEnergyOn hn p ho hb hp u G Q w e) : P = Q :=
  Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw h.time_nonempty P Q
    (h.slices.mono fun _ ht => ht.1.symm) (k.slices.mono fun _ ht => ht.1.symm)

/-- Build the full witness for `eq:weak-harnack` from cylinder energy, an identified
continuous pivot, and its actual distributional derivative. -/
theorem exists_fullEnergyOn_of_energyOn {P : HPath D a c} {d : Time a c → DirichletDual hn p ho hb}
    (hac : a < c) (hE : HasEnergyOn p D a c u G)
    (hP : ∀ᵐ t ∂timeMeasure a c,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (hd : MemLp d (ENNReal.ofReal p.conjugate) (timeMeasure a c))
    (hder : HasDistributionalTimeDerivative hn p ho hb ((isEnergyExponent_iff n p).mp hp) P d) :
    ∃ z, IsStrictFullEnergyOn hn p ho hb hp u G P z d := by
  obtain ⟨z, hz, hshare⟩ := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    (h := hE) ho hb
  have ht := (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare
  refine ⟨fun t => z t.val, ⟨⟨⟨Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz, hd,
    ?_, hder⟩, ?_⟩, hac⟩⟩
  · filter_upwards [ht, hP] with t hzt hPt
    exact hzt.1.trans hPt
  · filter_upwards [ht, hP] with t hzt hPt
    exact ⟨hPt, hzt.2.symm⟩

/-- A joint Bochner density in the tests of `def:weak-solutions` has an
iterated Bochner representative with the same spatial slices. -/
private theorem exists_densityProfile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hb : Bornology.IsBounded D) {F : Space n × Time a c → X}
    (hF : MemLp F p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D a c)) :
    ∃ ℱ : Time a c → Lp X p.dual.q (spatialMeasure D), MemLp ℱ p.dual.q (timeMeasure a c) ∧
      ∀ᵐ t ∂timeMeasure a c, (ℱ t : Space n → X) =ᵐ[spatialMeasure D] fun x => F (x, t) := by
  let L := hF.toLp F
  obtain ⟨e, he, _⟩ :=
    FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb a c (E := X) p.dual
  refine ⟨fun t => e L t, Lp.memLp (e L), ?_⟩
  filter_upwards [he L, FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
    hF.coeFn_toLp] with t heq ht
  exact heq.trans ht

/-- The actual source and flux of `eq:coefficient-equation` give an
`L^{p'}` Dirichlet-dual profile, identified on one time set for every test. -/
theorem exists_source_flux_dual {F : Space n × ℝ → HilbertVec n}
    (hF : MemLp F p.dual.q (cylinderMeasure D a c))
    (hf : MemLp f p.dual.q (cylinderMeasure D a c)) :
    ∃ d : Time a c → DirichletDual hn p ho hb, MemLp d p.dual.q (timeMeasure a c) ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : FunctionSpaces.DirichletSpace hn p ho hb,
        d t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (F (x, t.val)) (v.gradientLp x) ∂spatialMeasure D) := by
  obtain ⟨ℱ, hℱ, hFraw⟩ := exists_densityProfile hb
    (Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hF)
  obtain ⟨ℛ, hℛ, hRraw⟩ := exists_densityProfile hb
    (Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hf)
  let Φ := FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let R := FunctionSpaces.DirichletSpace.reactionDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  refine ⟨fun t => R (ℛ t) - Φ (ℱ t), (R.comp_memLp' hℛ).sub (Φ.comp_memLp' hℱ), ?_⟩
  filter_upwards [hFraw, hRraw] with t hFt hRt
  intro v
  change R (ℛ t) v - Φ (ℱ t) v = _
  rw [FunctionSpaces.DirichletSpace.reactionDensityToDual_apply,
    FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hRt] with x hx
    simp [hx]
  · apply integral_congr_ae
    filter_upwards [hFt] with x hx
    rw [hx]

/-- Fubini with the time factor pulled outside the spatial integral in `def:weak-solutions`. -/
private theorem integral_tensor {w : Space n × ℝ → ℝ} {η : ℝ → ℝ}
    (hw : Integrable (fun y => w y * η y.2) (cylinderMeasure D a c)) :
    (∫ y, w y * η y.2 ∂cylinderMeasure D a c) =
      ∫ t : Time a c, (∫ x, w (x, t.val) ∂spatialMeasure D) * η t.val ∂timeMeasure a c := by
  rw [cylinderMeasure, integral_prod_symm _ hw,
    ← FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
  apply integral_congr_ae
  filter_upwards with t
  exact integral_mul_const _ _

/-- Testing `eq:coefficient-equation` with separated smooth functions identifies
its time distribution with the source-minus-flux dual action. -/
theorem IsWeakSolutionWith.integral_tensor_identity {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G f)
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ Ioo a c) :
    (∫ t : Time a c, (∫ x, u (x, t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
      ∂timeMeasure a c) =
    -(∫ t : Time a c, ((∫ x, f (x, t.val) * ψ x ∂spatialMeasure D) -
      (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (FunctionSpaces.smoothSpatialGradient ψ x)
        ∂spatialMeasure D)) * η t.val ∂timeMeasure a c) := by
  open Equation.Internal.LocalEnergy.Weak.Trace in
  let Φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a c) :=
    ⟨productTest ψ η, contDiff_productTest hψ hη, hasCompactSupport_productTest hcψ hcη,
      fun y hy => ⟨hsψ (tsupport_productTest hy).1, hsη (tsupport_productTest hy).2⟩⟩
  let μ := cylinderMeasure D a c
  have hμ : μ = volume.restrict (spaceTimeCylinder D a c) := by
    change (volume.restrict D).prod (volume.restrict (Ioo a c)) = _
    rw [Measure.prod_restrict]
    rfl
  let m := fun y : Space n × ℝ => (u y * ψ y.1) * deriv η y.2
  let g := fun y : Space n × ℝ =>
    inner ℝ (A y (G y)) (FunctionSpaces.smoothSpatialGradient ψ y.1) * η y.2
  let r := fun y : Space n × ℝ => (f y * ψ y.1) * η y.2
  by_cases hηz : η = 0
  · simp [hηz]
  have hηne : (tsupport η).Nonempty := by
    obtain ⟨t, ht⟩ : (Function.support η).Nonempty := by
      by_contra hn
      apply hηz
      funext t
      by_contra ht
      exact hn ⟨t, ht⟩
    exact ⟨t, subset_tsupport η ht⟩
  obtain ⟨lo, hlo, hmin⟩ := hcη.isCompact.exists_isMinOn hηne continuous_id.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hcη.isCompact.exists_isMaxOn hηne continuous_id.continuousOn
  obtain ⟨b, hab, hb⟩ := exists_between (hsη hlo).1
  obtain ⟨T, hT, hTc⟩ := exists_between (hsη hhi).2
  have hbT : b < T := hb.trans_le ((hmin hhi).trans hT.le)
  have htI : tsupport η ⊆ Ioo b T := fun _ hx =>
    ⟨hb.trans_le (hmin hx), (hmax hx).trans_lt hT⟩
  have hD : IsOpen D := by
    have hh := h.1.isOpen.preimage (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : Space n => lo)))
    simpa [spaceTimeCylinder, hsη hlo] using hh
  obtain ⟨E, hEo, hψE, hED, hEc⟩ :=
    exists_open_between_and_isCompact_closure hcψ.isCompact hD hsψ
  have hsub : closure E ×ˢ Icc b T ⊆ spaceTimeCylinder D a c :=
    prod_mono hED (Icc_subset_Ioo hab hTc)
  have hE := h.1.rawEnergy.2.2 E hEo hEc b T hbT hsub
  let μ' := cylinderMeasure E b T
  have hμ' : μ' = volume.restrict (spaceTimeCylinder E b T) := by
    change (volume.restrict E).prod (volume.restrict (Ioo b T)) = _
    rw [Measure.prod_restrict]
    rfl
  have hQ : spaceTimeCylinder E b T ⊆ spaceTimeCylinder D a c :=
    fun _ hz => hsub ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
  have hres : μ.restrict (spaceTimeCylinder E b T) = μ' := by
    have hm : MeasurableSet (spaceTimeCylinder E b T) := (hEo.prod isOpen_Ioo).measurableSet
    rw [hμ, hμ', Measure.restrict_restrict hm, inter_eq_left.mpr hQ]
  have liftIntegral (w : Space n × ℝ → ℝ) (hw : Integrable w μ')
      (hz : ∀ y, y ∉ spaceTimeCylinder E b T → w y = 0) : Integrable w μ := by
    have hi : IntegrableOn w (spaceTimeCylinder E b T) μ := by
      rwa [IntegrableOn, hres]
    exact hi.integrable_of_forall_notMem_eq_zero hz
  let : IsFiniteMeasure (spatialMeasure E) :=
    isFiniteMeasure_restrict.mpr (hEc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ' := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure E).prod (volume.restrict (Ioo b T))))
  have hψtop : MemLp ψ ∞ (spatialMeasure E) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict E
  have hηtop : MemLp η ∞ (volume.restrict (Ioo b T)) :=
    (hη.continuous.memLp_of_hasCompactSupport hcη).restrict _
  have hdηtop : MemLp (deriv η) ∞ (volume.restrict (Ioo b T)) :=
    ((hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcη.deriv).restrict _
  have hf : MemLp f ∞ μ' := by
    rw [hμ']
    exact h.1.source_memLp.mono_measure (Measure.restrict_mono hQ le_rfl)
  have hμ'le : cylinderMeasure E b T ≤ volume := by
    change μ' ≤ volume
    rw [hμ']
    exact Measure.restrict_le_self
  have hF := memLp_flux p (ν := ν) (Λ := Λ) A hμ'le hE.gradient_memLp
  have hm : Integrable m μ := by
    apply liftIntegral m (((hE.value_memLp.integrable p.q_one_lt.le).mul_of_top_left
      (hψtop.comp_fst _)).mul_of_top_left (hdηtop.comp_snd _))
    intro y hy
    by_cases hx : y.1 ∈ E
    · have ht : y.2 ∉ tsupport η := fun hmem => hy ⟨hx, htI hmem⟩
      simp [m, deriv_of_notMem_tsupport ht]
    · simp [m, image_eq_zero_of_notMem_tsupport (fun hmem => hx (hψE hmem))]
  have hg : Integrable g μ := by
    apply liftIntegral g ((Analysis.Internal.integrable_dual_inner p hF
      ((FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst _)).mul_of_top_left
        (hηtop.comp_snd _))
    intro y hy
    by_cases hx : y.1 ∈ E
    · have ht : y.2 ∉ tsupport η := fun hmem => hy ⟨hx, htI hmem⟩
      simp [g, image_eq_zero_of_notMem_tsupport ht]
    · have hzero := fderiv_of_notMem_tsupport ℝ (fun hmem => hx (hψE hmem))
      have hgrad : FunctionSpaces.smoothSpatialGradient ψ y.1 = 0 := by
        ext i
        simp [FunctionSpaces.smoothSpatialGradient, hzero]
      simp [g, hgrad]
  have hr : Integrable r μ := by
    apply liftIntegral r (((hf.integrable le_top).mul_of_top_left (hψtop.comp_fst _)).mul_of_top_left
      (hηtop.comp_snd _))
    intro y hy
    by_cases hx : y.1 ∈ E
    · have ht : y.2 ∉ tsupport η := fun hmem => hy ⟨hx, htI hmem⟩
      simp [r, image_eq_zero_of_notMem_tsupport ht]
    · simp [r, image_eq_zero_of_notMem_tsupport (fun hmem => hx (hψE hmem))]
  have heq := h.2 Φ
  rw [← hμ] at heq
  have he : weakIntegrand A u G Φ = -m + g := by
    funext y
    open Equation.Internal.LocalEnergy.Weak.Trace in
    change weakIntegrand A u G (productTest ψ η) y = _
    rw [weakIntegrand,
      Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hψ hη,
      Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψ hη,
      inner_smul_right]
    simp only [m, g, Pi.add_apply, Pi.neg_apply]
    ring
  have hrΦ : (fun y => f y * Φ.val y) = r := by
    funext y
    change f y * (ψ y.1 * η y.2) = _
    exact (mul_assoc _ _ _).symm
  rw [he, hrΦ] at heq
  change (∫ y, (-m) y + g y ∂μ) = ∫ y, r y ∂μ at heq
  rw [integral_add hm.neg hg] at heq
  simp only [Pi.neg_apply, integral_neg] at heq
  rw [integral_tensor hm, integral_tensor hg, integral_tensor hr] at heq
  have hi : Integrable (fun t : ℝ => ∫ x, r (x, t) ∂spatialMeasure D)
      (volume.restrict (Ioo a c)) := hr.integral_prod_right
  have hj : Integrable (fun t : ℝ => ∫ x, g (x, t) ∂spatialMeasure D)
      (volume.restrict (Ioo a c)) := hg.integral_prod_right
  have htime := Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving a c
  have hri : Integrable (fun t : Time a c =>
      (∫ x, f (x, t.val) * ψ x ∂spatialMeasure D) * η t.val) (timeMeasure a c) := by
    apply (htime.integrable_comp_of_integrable hi).congr
    filter_upwards with t
    change (∫ x, (f (x, t.val) * ψ x) * η t.val ∂spatialMeasure D) =
      (∫ x, f (x, t.val) * ψ x ∂spatialMeasure D) * η t.val
    exact integral_mul_const _ _
  have hgi : Integrable (fun t : Time a c =>
      (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (FunctionSpaces.smoothSpatialGradient ψ x)
        ∂spatialMeasure D) * η t.val) (timeMeasure a c) := by
    apply (htime.integrable_comp_of_integrable hj).congr
    filter_upwards with t
    change (∫ x, inner ℝ (A (x, t.val) (G (x, t.val)))
        (FunctionSpaces.smoothSpatialGradient ψ x) * η t.val ∂spatialMeasure D) = _
    exact integral_mul_const _ _
  simp_rw [sub_mul]
  rw [integral_sub hri hgi]
  linarith only [heq]

/-- The local source and flux of `eq:coefficient-equation` in the dual carrier
used to construct and identify its pivot. -/
private theorem exists_solution_window_dual {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G f)
    (hE : HasEnergyOn p D a c u G) :
    ∃ d : Time a c → DirichletDual hn p ho hb, MemLp d p.dual.q (timeMeasure a c) ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : FunctionSpaces.DirichletSpace hn p ho hb,
        d t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  have hμ : cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hμle : cylinderMeasure D a c ≤ volume := by
    rw [hμ]
    exact Measure.restrict_le_self
  have hF := memLp_flux p (ν := ν) (Λ := Λ) A hμle hE.gradient_memLp
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a c))))
  have hf : MemLp f p.dual.q (cylinderMeasure D a c) :=
    (hμ.symm ▸ h.1.source_memLp : MemLp f ∞ (cylinderMeasure D a c)).mono_exponent le_top
  exact exists_source_flux_dual (hn := hn) (ho := ho) (hb := hb)
    (F := fun y => A y (G y)) (f := f) hF hf

/-- For a solution of `eq:coefficient-equation`, an identified continuous pivot
has the full local derivative given by the source-minus-flux density. -/
theorem IsWeakSolutionWith.exists_fullEnergyOn {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolutionWith p A U u G f)
    (hc : IsCompact (closure D)) (hac : a < c) (hsub : closure D ×ˢ Icc a c ⊆ U)
    (P : HPath D a c) (hP : ∀ᵐ t ∂timeMeasure a c,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ)) :
    ∃ (z : Time a c → Sobolev p ho) (d : Time a c → DirichletDual hn p ho hb),
      IsStrictFullEnergyOn hn p ho hb hp u G P z d ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : FunctionSpaces.DirichletSpace hn p ho hb,
        d t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  have hQ : spaceTimeCylinder D a c ⊆ U := fun _ hz =>
    hsub ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
  have hC := h.restrict (ho.prod isOpen_Ioo) hQ
  have hE := h.1.rawEnergy.2.2 D ho hc a c hac hsub
  obtain ⟨d, hd, hdraw⟩ := exists_solution_window_dual (hn := hn) (ho := ho) (hb := hb) (ν := ν) (Λ := Λ) hC hE
  let hp' := (isEnergyExponent_iff n p).mp hp
  have hder : HasDistributionalTimeDerivative hn p ho hb hp' P d := by
    apply Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp'
      (P.memLp_interior ∞) hd
    intro ψ hψ hcψ hsψ η hη hcη hsη
    let v := FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
    have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
    have hg : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        FunctionSpaces.smoothSpatialGradient ψ :=
      Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
    have hl : (∫ t, inner ℝ (P.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) * deriv η t.val
          ∂timeMeasure a c) =
        ∫ t : Time a c, (∫ x, u (x, t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
          ∂timeMeasure a c := by
      apply integral_congr_ae
      filter_upwards [hP] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, (FunctionSpaces.DirichletSpace.toValueLp_ae hp' v).trans hval]
        with x hx hv
      simp only [← hx, hv, Real.inner_apply, mul_comm]
    have hr : (∫ t, d t v * η t.val ∂timeMeasure a c) =
        ∫ t : Time a c, ((∫ x, f (x, t.val) * ψ x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (FunctionSpaces.smoothSpatialGradient ψ x)
            ∂spatialMeasure D)) * η t.val ∂timeMeasure a c := by
      apply integral_congr_ae
      filter_upwards [hdraw] with t ht
      rw [ht v,
        integral_congr_ae (hval.mono fun x hx => congrArg (f (x, t.val) * ·) hx),
        integral_congr_ae (hg.mono fun x hx => congrArg (inner ℝ (A (x, t.val) (G (x, t.val)))) hx)]
    change (∫ t, inner ℝ (P.interior t)
      (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) * deriv η t.val
        ∂timeMeasure a c) = -(∫ t, d t v * η t.val ∂timeMeasure a c)
    rw [hl, hr]
    exact hC.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη
  rw [Exponent.dual_q] at hd
  obtain ⟨z, hz⟩ := exists_fullEnergyOn_of_energyOn (hp := hp) hac hE hP hd hder
  exact ⟨z, d, hz, hdraw⟩

/-- The distribution of `eq:coefficient-equation` is determined by the
compact smooth Dirichlet tests, also for merely integrable pivot profiles. -/
private theorem weakIdentity_of_integrable_profile
    {H : Time a c → ValueLp D} {d : Time a c → DirichletDual hn p ho hb}
    (hH : Integrable H (timeMeasure a c)) (hd : Integrable d (timeMeasure a c))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h : ∀ ψ hψ hcψ hsψ,
      let v := FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
      (∫ t, inner ℝ (H t) (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((isEnergyExponent_iff n p).mp hp) v) * deriv φ t.val ∂timeMeasure a c) =
        -(∫ t, d t v * φ t.val ∂timeMeasure a c)) :
    ∀ v : FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ t, inner ℝ (H t) (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((isEnergyExponent_iff n p).mp hp) v) * deriv φ t.val ∂timeMeasure a c) =
        -(∫ t, d t v * φ t.val ∂timeMeasure a c) := by
  let J := FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
    (hn := hn) (ho := ho) (hb := hb) ((isEnergyExponent_iff n p).mp hp)
  let L : DirichletDual hn p ho hb := ∫ t, deriv φ t.val • J (H t) ∂timeMeasure a c
  let R : DirichletDual hn p ho hb := -(∫ t, φ t.val • d t ∂timeMeasure a c)
  have hiL : Integrable (fun t => deriv φ t.val • J (H t)) (timeMeasure a c) :=
    (J.integrable_comp hH).smul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction (hφ.continuous_deriv (by simp)) ∞)
  have hiR : Integrable (fun t => φ t.val • d t) (timeMeasure a c) :=
    hd.smul_of_top_right (FunctionSpaces.Internal.Evolution.memLp_time_restriction hφ.continuous ∞)
  have hL (v : FunctionSpaces.DirichletSpace hn p ho hb) :
      L v = ∫ t, inner ℝ (H t) (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        ((isEnergyExponent_iff n p).mp hp) v) * deriv φ t.val ∂timeMeasure a c := by
    rw [ContinuousLinearMap.integral_apply hiL]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  have hR (v : FunctionSpaces.DirichletSpace hn p ho hb) :
      R v = -(∫ t, d t v * φ t.val ∂timeMeasure a c) := by
    change -((∫ t, φ t.val • d t ∂timeMeasure a c) v) = _
    rw [ContinuousLinearMap.integral_apply hiR]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  have he := Equation.Internal.LocalEnergy.Weak.Trace.eq_on_dirichlet_of_eq_on_supportedSmooth
    L.continuous R.continuous (fun ψ hψ hcψ hsψ => by rw [hL, hR]; exact h ψ hψ hcψ hsψ)
  intro v
  rw [← hL, ← hR, he]

open FunctionSpaces (DirichletSpace smoothSpatialGradient) in
open FunctionSpaces.Internal.LocalEnergy.Spatial in
open Equation.Internal.LocalEnergy.Weak.Trace in
/-- A weak solution of `eq:coefficient-equation` has the full local energy
witness of `eq:weak-harnack`, obtained by localizing its equation in space. -/
theorem IsWeakSolutionWith.hasLocalFullEnergy {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsWeakSolutionWith p A U u G f) : HasLocalFullEnergy hn p hp U u G := by
  intro D ho hb hc a c hac hsub
  obtain ⟨V, I, hVo, _, hDV, hI, hVI⟩ :=
    generalized_tube_lemma hc isCompact_Icc h.1.isOpen hsub
  obtain ⟨E, hEo, hDE, hEV, hEc⟩ :=
    exists_open_between_and_isCompact_closure hc hVo hDV
  have hEb : Bornology.IsBounded E := hEc.isBounded.subset subset_closure
  have hsubE : closure E ×ˢ Icc a c ⊆ U := (prod_mono hEV hI).trans hVI
  have hC := h.restrict (hEo.prod isOpen_Ioo) (fun _ hz =>
    hsubE ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hE := h.1.rawEnergy.2.2 E hEo hEc a c hac hsubE
  obtain ⟨w, hw, hraw⟩ := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    (h := hE) hEo hEb
  obtain ⟨d, hd, hdrep⟩ := exists_solution_window_dual (hn := hn) (ho := hEo) (hb := hEb) (ν := ν) (Λ := Λ) hC hE
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hc hEo hDE
  let C := cutoffMultiplier (p := p) (ho := hEo) hn hEb χ (hχ.of_le (by simp)) hcχ hsχ
  let B : DirichletSpace hn p hEo hEb →L[ℝ] DirichletSpace hn p hEo hEb :=
    C.comp DirichletSpace.toSobolevContinuousLinearMap
  let adj : DirichletDual hn p hEo hEb →L[ℝ] DirichletDual hn p hEo hEb :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip B
  let hp' := (isEnergyExponent_iff n p).mp hp
  let J := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (p := p) (ho := hEo) (hb := hEb) hp'
  let z : Time a c → FunctionSpaces.DirichletSpace hn p hEo hEb := fun t => C (w t.val)
  have hz : MemLp z p.q (timeMeasure a c) := C.comp_memLp' (memLp_on_time hw)
  have hadj : MemLp (fun t => adj (d t)) p.dual.q (timeMeasure a c) := adj.comp_memLp' hd
  have hval : ∀ᵐ t ∂timeMeasure a c, (J (z t) : Space n → ℝ) =ᵐ[spatialMeasure E]
      fun x => χ x * u (x, t.val) := by
    filter_upwards [(ae_restrict_iff_subtype measurableSet_Ioo).mp hraw] with t ht
    exact (DirichletSpace.toValueLp_ae hp' (z t)).trans
      ((cutoffElement_value_ae hn hEb χ _ hcχ hsχ (w t.val)).trans
        (ht.1.mono fun x hx => congrArg (χ x * ·) hx))
  have hweak (v : FunctionSpaces.DirichletSpace hn p hEo hEb)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
      (hsφ : tsupport φ ⊆ Ioo a c) :
      (∫ t, inner ℝ (J (z t)) (J v) * deriv φ t.val ∂timeMeasure a c) =
        -(∫ t, adj (d t) v * φ t.val ∂timeMeasure a c) := by
    apply weakIdentity_of_integrable_profile (hp := hp)
      ((J.comp_memLp' hz).integrable p.q_one_lt.le) (hadj.integrable p.dual.q_one_lt.le) φ hφ
    intro ψ hψ hcψ hsψ
    let ψ' := χ * ψ
    have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := hχ.mul hψ
    have hcψ' : HasCompactSupport ψ' := hcχ.mul_right
    have hsψ' : tsupport ψ' ⊆ E := tsupport_mul_subset_left.trans hsχ
    let v := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := hEo) (hb := hEb)
      ψ hψ hcψ hsψ
    let v' := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := hEo) (hb := hEb)
      ψ' hψ' hcψ' hsψ'
    have hψv : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure E] ψ :=
      ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
    have hψv' : (v'.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure E] ψ' :=
      ofSupportedSmooth_scalar_ae ψ' hψ' hcψ' hsψ'
    have hB : B v = v' := by
      apply DirichletSpace.scalarLp_injective
      apply Lp.ext
      filter_upwards [cutoffElement_value_ae hn hEb χ (hχ.of_le (by simp)) hcχ hsχ
        (DirichletSpace.toSobolevContinuousLinearMap v), hψv, hψv'] with x hx hv hv'
      change (B v).scalarLp x = χ x * v.scalarLp x at hx
      rw [hx, hv, hv']
      rfl
    change (∫ t, inner ℝ (J (z t)) (J v) * deriv φ t.val ∂timeMeasure a c) =
      -(∫ t, d t (B v) * φ t.val ∂timeMeasure a c)
    rw [hB]
    have hl : (∫ t, inner ℝ (J (z t)) (J v) * deriv φ t.val ∂timeMeasure a c) =
        ∫ t, (∫ x, u (x, t.val) * ψ' x ∂spatialMeasure E) * deriv φ t.val ∂timeMeasure a c := by
      apply integral_congr_ae
      filter_upwards [hval] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, (DirichletSpace.toValueLp_ae hp' v).trans hψv] with x hx hv
      change (J v : Space n → ℝ) x = ψ x at hv
      simp only [hx, hv, Real.inner_apply, ψ', Pi.mul_apply]
      ring
    have hr : (∫ t, d t v' * φ t.val ∂timeMeasure a c) =
        ∫ t, ((∫ x, f (x, t.val) * ψ' x ∂spatialMeasure E) -
          (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (smoothSpatialGradient ψ' x)
            ∂spatialMeasure E)) * φ t.val ∂timeMeasure a c := by
      have hg := ofSupportedSmooth_gradient_ae (hn := hn) (p := p) (ho := hEo) (hb := hEb)
        ψ' hψ' hcψ' hsψ'
      apply integral_congr_ae
      filter_upwards [hdrep] with t ht
      rw [ht v',
        integral_congr_ae (hψv'.mono fun x hx => congrArg (f (x, t.val) * ·) hx),
        integral_congr_ae (hg.mono fun x hx => congrArg (inner ℝ (A (x, t.val) (G (x, t.val)))) hx)]
    rw [hl, hr]
    exact hC.integral_tensor_identity (ν := ν) (Λ := Λ) ψ' hψ' hcψ' hsψ' φ hφ hcφ hsφ
  obtain ⟨Q, hQ, _⟩ :=
    FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent J hac hz hadj
      (fun v φ hφ hcφ hsφ => by linarith only [hweak v φ hφ hcφ hsφ])
  have hDsub : D ⊆ E := subset_closure.trans hDE
  have hμ : spatialMeasure D ≤ spatialMeasure E := Measure.restrict_mono hDsub le_rfl
  have hμ' : spatialMeasure D ≤ (1 : ℝ≥0∞) • spatialMeasure E := by simpa using hμ
  let L : ValueLp E →L[ℝ] ValueLp D := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ'
  let P : HPath D a c := ⟨fun t => L (Q t), L.continuous.comp Q.continuous⟩
  have hP : ∀ᵐ t ∂timeMeasure a c,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ) := by
    filter_upwards [hQ.1, hval] with t ht hv
    filter_upwards [ae_mono hμ hv, Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ'
      (Q (Time.toClosed t)), ae_restrict_mem ho.measurableSet] with x hx hL hDx
    have hχx : x ∈ {y | χ y = 1} :=
      mem_of_mem_nhds (nhds_le_nhdsSet (subset_closure hDx) hχone)
    change u (x, t.val) = L (Q (Time.toClosed t)) x
    rw [hL, ← ht, hx, show χ x = 1 from hχx, one_mul]
  obtain ⟨z', d', he, _⟩ := h.exists_fullEnergyOn (ν := ν) (Λ := Λ) hc hac hsub P hP
  exact ⟨P, z', d', he.toIsFullEnergyOn⟩

/-- A specified slice in `eq:weak-harnack` belongs to the spatial pivot space. -/
theorem IsIdentifiedSlice.memLp {P : HPath D a c} {t : ClosedTime a c}
    (h : IsIdentifiedSlice u P t) : MemLp (fun x => u (x, t.val)) 2 (spatialMeasure D) :=
  (Lp.memLp (P t)).ae_eq h.symm

/-- The prescribed pivot of `eq:weak-harnack` is the right limit of the interior path. -/
theorem HasInitialTrace.tendsto {P : HPath D a c} {hac : a < c} {v : ValueLp D}
    (h : HasInitialTrace P hac.le v) :
    Tendsto (fun t : Time a c => P.interior t)
      (Filter.comap Subtype.val (𝓝[>] a)) (𝓝 v) := by
  rw [← h]
  apply P.continuous.continuousAt.tendsto.comp
  apply tendsto_subtype_rng.mpr
  exact tendsto_comap.mono_right nhdsWithin_le_nhds

/-- Restrict the full local witness of `eq:weak-harnack` to an open subdomain. -/
theorem HasLocalFullEnergy.restrict (h : HasLocalFullEnergy hn p hp U u G) (hVU : V ⊆ U) :
    HasLocalFullEnergy hn p hp V u G :=
  fun D ho hb hc a c hac hsub => h D ho hb hc a c hac (hsub.trans hVU)

/-- The bounded-source witness for `eq:weak-harnack` on a cylinder supplies
the existing prototype full local energy contract. -/
theorem hasLocalFullEnergy_cylinder_iff {E : Set (Space n)} {b T : ℝ} :
    HasLocalFullEnergy hn p hp (spaceTimeCylinder E b T) u G ↔
      Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths
        hn p ((isEnergyExponent_iff n p).mp hp) E b T u G := by
  constructor
  · intro h D ho hb hc hDE a c hba hac hcT
    obtain ⟨P, z, d, he⟩ := h D ho hb hc a c hac
      (prod_mono hDE fun _ ht => ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩)
    exact ⟨P, z, d, he.full, he.slices⟩
  · intro h D ho hb hc a c hac hsub
    have hcyl : closure D ×ˢ Icc a c ⊆ E ×ˢ Ioo b T := hsub
    by_cases hD : D.Nonempty
    · obtain ⟨x, hx⟩ := hD
      have ha := hcyl (a := (x, a)) ⟨subset_closure hx, left_mem_Icc.mpr hac.le⟩
      have hct := hcyl (a := (x, c)) ⟨subset_closure hx, right_mem_Icc.mpr hac.le⟩
      have hDE : closure D ⊆ E := fun y hy =>
        (hcyl (a := (y, a)) ⟨hy, left_mem_Icc.mpr hac.le⟩).1
      obtain ⟨P, z, d, he, hs⟩ := h D ho hb hc hDE a c ha.2.1 hac hct.2.2
      exact ⟨P, z, d, he, hs⟩
    · have hD' : D = ∅ := not_nonempty_iff_eq_empty.mp hD
      have hμ : spatialMeasure D = 0 := by
        simp [FunctionSpaces.spatialMeasure, hD']
      have hempty : ∀ᵐ _ ∂spatialMeasure D, False := by rw [hμ, ae_zero]; exact eventually_bot
      let P : HPath D a c := ⟨fun _ => 0, continuous_const⟩
      let z : Time a c → Sobolev p ho := 0
      let d : Time a c → DirichletDual hn p ho hb := 0
      have hz : MemLp z p.q (timeMeasure a c) := memLp_const (0 : Sobolev p ho)
      have hd : MemLp d (ENNReal.ofReal p.conjugate) (timeMeasure a c) :=
        memLp_const (0 : DirichletDual hn p ho hb)
      have hder : HasDistributionalTimeDerivative hn p ho hb ((isEnergyExponent_iff n p).mp hp)
          P d :=
        FunctionSpaces.Evolution.hasDistributionalTimeDerivative_const hn p
          (ho := ho) (hb := hb) hp hac (0 : ValueLp D)
      exact ⟨P, z, d, ⟨⟨hz, hd, Eventually.of_forall fun _ => hempty.mono fun _ hf => hf.elim,
        hder⟩, Eventually.of_forall fun _ =>
          ⟨hempty.mono fun _ hf => hf.elim, hempty.mono fun _ hf => hf.elim⟩⟩⟩

/-- A constant shift of the pivot in the trace clause of `eq:weak-harnack`. -/
def shiftPath (P : HPath D a c) (k : ValueLp D) : HPath D a c :=
  P + ContinuousMap.const _ k

/-- A constant shift preserves the distributional time derivative used in `eq:weak-harnack`. -/
theorem hasDistributionalTimeDerivative_shiftPath {P : HPath D a c}
    {d : Time a c → DirichletDual hn p ho hb} (hac : a < c)
    (h : HasDistributionalTimeDerivative hn p ho hb ((isEnergyExponent_iff n p).mp hp) P d)
    (k : ValueLp D) :
    HasDistributionalTimeDerivative hn p ho hb ((isEnergyExponent_iff n p).mp hp)
      (shiftPath P k) d := by
  let hp' := (isEnergyExponent_iff n p).mp hp
  intro v φ hφ hcφ hsφ
  let w := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v
  have hk := FunctionSpaces.Evolution.hasDistributionalTimeDerivative_const
    hn p (ho := ho) (hb := hb) hp hac k v φ hφ hcφ hsφ
  change (∫ t : Time a c, inner ℝ k w * deriv φ t.val ∂timeMeasure a c) = _ at hk
  simp only [zero_apply, zero_mul, integral_zero, neg_zero] at hk
  have hi : Integrable (fun t : Time a c => deriv φ t.val) (timeMeasure a c) :=
    (Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving a c).integrable_comp_of_integrable
      (((hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcφ.deriv).mono_measure
        Measure.restrict_le_self)
  have hm : MemLp (fun t : Time a c => inner ℝ (P.interior t) w) ∞ (timeMeasure a c) :=
    ((innerSL ℝ w).comp_memLp' (P.memLp_interior ∞)).ae_eq (Eventually.of_forall fun _ =>
      real_inner_comm _ _)
  have he (t : Time a c) : inner ℝ ((shiftPath P k).interior t) w * deriv φ t.val =
      inner ℝ (P.interior t) w * deriv φ t.val + inner ℝ k w * deriv φ t.val := by
    change inner ℝ (P.interior t + k) w * deriv φ t.val = _
    rw [inner_add_left, add_mul]
  change (∫ t : Time a c, inner ℝ ((shiftPath P k).interior t) w * deriv φ t.val
    ∂timeMeasure a c) = _
  simp_rw [he]
  have hm' : Integrable (fun t : Time a c => inner ℝ (P.interior t) w * deriv φ t.val)
      (timeMeasure a c) := by
    exact hi.mul_of_top_right hm
  rw [integral_add hm' (hi.const_mul _), hk, add_zero]
  exact h v φ hφ hcφ hsφ

/-- Shifting an identified slice of `eq:weak-harnack` shifts its pivot value. -/
theorem IsIdentifiedSlice.shift {P : HPath D a c} {t : ClosedTime a c}
    (h : IsIdentifiedSlice u P t) {k : ValueLp D} {r : ℝ}
    (hk : (k : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => r) :
    IsIdentifiedSlice (fun y => u y + r) (shiftPath P k) t := by
  unfold IsIdentifiedSlice at *
  change (fun x => u (x, t.val) + r) =ᵐ[spatialMeasure D] (P t + k : ValueLp D)
  exact (h.add hk.symm).trans (Lp.coeFn_add _ _).symm

/-- Negating an identified slice of `eq:weak-harnack` negates its pivot value. -/
theorem IsIdentifiedSlice.neg {P : HPath D a c} {t : ClosedTime a c}
    (h : IsIdentifiedSlice u P t) : IsIdentifiedSlice (-u) (-P) t := by
  have he : (-P) t = -P t := rfl
  change (fun x => -u (x, t.val)) =ᵐ[spatialMeasure D] ((-P) t : Space n → ℝ)
  rw [he]
  change (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P t : Space n → ℝ) at h
  exact h.neg.trans (Lp.coeFn_neg (P t)).symm

/-- Restricting the time window of `eq:weak-harnack` keeps each identified slice in it. -/
theorem IsIdentifiedSlice.restrict {P : HPath D a c} {b T : ℝ} (hab : a ≤ b) (hTc : T ≤ c)
    {t : ClosedTime b T}
    (h : IsIdentifiedSlice u P
      (Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hab hTc t)) :
    IsIdentifiedSlice u (Equation.LocalEnergy.Weak.Trace.restrictPath P hab hTc) t :=
  h

/-- A shorter time horizon with the same bottom retains the initial pivot in `eq:weak-harnack`. -/
theorem HasInitialTrace.restrict {P : HPath D a c} {hac : a ≤ c} {v : ValueLp D}
    (h : HasInitialTrace P hac v) {T : ℝ} (haT : a ≤ T) (hTc : T ≤ c) :
    HasInitialTrace (Equation.LocalEnergy.Weak.Trace.restrictPath P le_rfl hTc) haT v :=
  h

/-- The prescribed initial trace of `eq:weak-harnack` shifts with the path. -/
theorem HasInitialTrace.shift {P : HPath D a c} {hac : a ≤ c} {v : ValueLp D}
    (h : HasInitialTrace P hac v) (k : ValueLp D) :
    HasInitialTrace (shiftPath P k) hac (v + k) :=
  congrArg (· + k) h

/-- The prescribed initial trace of `eq:weak-harnack` negates with the path. -/
theorem HasInitialTrace.neg {P : HPath D a c} {hac : a ≤ c} {v : ValueLp D}
    (h : HasInitialTrace P hac v) : HasInitialTrace (-P) hac (-v) :=
  congrArg Neg.neg h

/-- The constant Sobolev slice used in shifts of the path in `eq:weak-harnack`. -/
private theorem exists_constant_sobolev (r : ℝ) (hb : Bornology.IsBounded D) :
    ∃ k : Sobolev p ho,
      (k.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun _ => r) ∧
      (k.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] 0 := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let m : MemLp (fun _ : Space n => r) p.q (spatialMeasure D) := memLp_const r
  let v : FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (m.toLp _, 0)
  have hv : (v.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => r := m.coeFn_toLp
  have hg : (v.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] 0 :=
    Lp.coeFn_zero _ _ _
  have hw : v ∈ FunctionSpaces.Internal.sobolevGraph p ho := by
    apply FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := Equation.Internal.LocalEnergy.Weak.weakGradient_const D r) hv.symm
    intro i
    exact hg.mono fun x hx => by simp [hx]
  exact ⟨⟨v, hw⟩, hv, hg⟩

/-- Adding a constant preserves the full local witness of `eq:weak-harnack`. -/
theorem HasLocalFullEnergy.add_const (h : HasLocalFullEnergy hn p hp U u G) (r : ℝ) :
    HasLocalFullEnergy hn p hp U (fun y => u y + r) G := by
  intro D ho hb hc a c hac hsub
  obtain ⟨P, z, d, he⟩ := h D ho hb hc a c hac hsub
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let k : ValueLp D := (memLp_const (μ := spatialMeasure D) (p := 2) r).toLp (fun _ => r)
  have hk : (k : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => r :=
    (memLp_const (μ := spatialMeasure D) (p := 2) r).coeFn_toLp
  obtain ⟨w, hw, hwg⟩ := exists_constant_sobolev (p := p) (ho := ho) r hb
  refine ⟨shiftPath P k, fun t => z t + w, d,
    ⟨he.full.1.add (memLp_const w), he.full.2.1, ?_,
      hasDistributionalTimeDerivative_shiftPath (hp := hp) hac he.full.2.2.2 k⟩, ?_⟩
  · filter_upwards [he.full.2.2.1] with t ht
    change ((z t).val.fst + w.val.fst : Lp ℝ p.q (spatialMeasure D)) =ᵐ[spatialMeasure D]
      (P.interior t + k : ValueLp D)
    exact (Lp.coeFn_add _ _).trans ((ht.add (hw.trans hk.symm)).trans (Lp.coeFn_add _ _).symm)
  · filter_upwards [he.slices] with t ht
    refine ⟨IsIdentifiedSlice.shift (t := Time.toClosed t) ht.1 hk, ?_⟩
    change (fun x => G (x, t.val)) =ᵐ[spatialMeasure D]
      ((z t).val.snd + w.val.snd : Lp (HilbertVec n) p.q (spatialMeasure D))
    filter_upwards [ht.2, hwg, Lp.coeFn_add (z t).val.snd w.val.snd] with x hx hwx hadd
    rw [hadd, Pi.add_apply, hwx, Pi.zero_apply, add_zero, hx]

/-- Negation preserves the full local witness of `eq:weak-harnack`. -/
theorem HasLocalFullEnergy.neg (h : HasLocalFullEnergy hn p hp U u G) :
    HasLocalFullEnergy hn p hp U (-u) (-G) := by
  intro D ho hb hc a c hac hsub
  obtain ⟨P, z, d, he⟩ := h D ho hb hc a c hac hsub
  refine ⟨-P, fun t => -z t, fun t => -d t,
    ⟨he.full.1.neg, he.full.2.1.neg, ?_, he.full.2.2.2.neg ((isEnergyExponent_iff n p).mp hp)⟩, ?_⟩
  · filter_upwards [he.full.2.2.1] with t ht
    exact (Lp.coeFn_neg (z t).val.fst).trans (ht.neg.trans (Lp.coeFn_neg (P.interior t)).symm)
  · filter_upwards [he.slices] with t ht
    exact ⟨IsIdentifiedSlice.neg (t := Time.toClosed t) ht.1,
      ht.2.neg.trans (Lp.coeFn_neg (z t).val.snd).symm⟩

/-- The supersolution of `def:weak-solutions` with full local path data for `eq:weak-harnack`. -/
def IsPathWeakSupersolution (hn : 2 ≤ n) (p : Exponent) (hp : IsEnergyExponent n p)
    (A : StructureOperator n) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ := 0) : Prop :=
  IsWeakSupersolutionWith p A U u G f ∧ HasLocalFullEnergy hn p hp U u G

/-- The subsolution of `def:weak-solutions` with full local path data for `eq:weak-harnack`. -/
def IsPathWeakSubsolution (hn : 2 ≤ n) (p : Exponent) (hp : IsEnergyExponent n p)
    (A : StructureOperator n) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ := 0) : Prop :=
  IsWeakSubsolutionWith p A U u G f ∧ HasLocalFullEnergy hn p hp U u G

/-- The solution of `def:weak-solutions` with full local path data for `eq:weak-harnack`. -/
def IsPathWeakSolution (hn : 2 ≤ n) (p : Exponent) (hp : IsEnergyExponent n p)
    (A : StructureOperator n) (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ := 0) : Prop :=
  IsWeakSolutionWith p A U u G f ∧ HasLocalFullEnergy hn p hp U u G

/-- Restrict the supersolution and local paths of `eq:weak-harnack` to an open subset. -/
theorem IsPathWeakSupersolution.restrict (h : IsPathWeakSupersolution hn p hp A U u G f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsPathWeakSupersolution hn p hp A V u G f :=
  ⟨h.1.restrict hV hVU, h.2.restrict hVU⟩

/-- Constant shifts preserve the supersolution and full local paths of `eq:weak-harnack`. -/
theorem IsPathWeakSupersolution.add_const (h : IsPathWeakSupersolution hn p hp A U u G f)
    (r : ℝ) : IsPathWeakSupersolution hn p hp A U (fun y => u y + r) G f :=
  ⟨h.1.add_const r, h.2.add_const r⟩

/-- Oddness in `eq:coefficient-symmetry` reflects a path supersolution. -/
theorem IsPathWeakSupersolution.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsPathWeakSupersolution hn p hp A U u G f) :
    IsPathWeakSubsolution hn p hp A U (-u) (-G) (-f) :=
  ⟨h.1.neg (ν := ν) (Λ := Λ), h.2.neg⟩

/-- Restrict the subsolution and local paths of `eq:weak-harnack` to an open subset. -/
theorem IsPathWeakSubsolution.restrict (h : IsPathWeakSubsolution hn p hp A U u G f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsPathWeakSubsolution hn p hp A V u G f :=
  ⟨h.1.restrict hV hVU, h.2.restrict hVU⟩

/-- Constant shifts preserve the subsolution and full local paths of `eq:weak-harnack`. -/
theorem IsPathWeakSubsolution.add_const (h : IsPathWeakSubsolution hn p hp A U u G f)
    (r : ℝ) : IsPathWeakSubsolution hn p hp A U (fun y => u y + r) G f :=
  ⟨h.1.add_const r, h.2.add_const r⟩

/-- Oddness in `eq:coefficient-symmetry` reflects a path subsolution. -/
theorem IsPathWeakSubsolution.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsPathWeakSubsolution hn p hp A U u G f) :
    IsPathWeakSupersolution hn p hp A U (-u) (-G) (-f) :=
  ⟨h.1.neg (ν := ν) (Λ := Λ), h.2.neg⟩

/-- The height complement of a path subsolution for `eq:weak-harnack`. -/
theorem IsPathWeakSubsolution.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsPathWeakSubsolution hn p hp A U u G f) (r : ℝ) :
    IsPathWeakSupersolution hn p hp A U (fun y => r - u y) (-G) (-f) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm r] using
    IsPathWeakSupersolution.add_const (h.neg (ν := ν) (Λ := Λ)) r

/-- Restrict the solution and local paths of `eq:weak-harnack` to an open subset. -/
theorem IsPathWeakSolution.restrict (h : IsPathWeakSolution hn p hp A U u G f)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsPathWeakSolution hn p hp A V u G f :=
  ⟨h.1.restrict hV hVU, h.2.restrict hVU⟩

/-- Constant shifts preserve the solution and full local paths of `eq:weak-harnack`. -/
theorem IsPathWeakSolution.add_const (h : IsPathWeakSolution hn p hp A U u G f)
    (r : ℝ) : IsPathWeakSolution hn p hp A U (fun y => u y + r) G f :=
  ⟨h.1.add_const r, h.2.add_const r⟩

/-- Oddness in `eq:coefficient-symmetry` reflects a path solution. -/
theorem IsPathWeakSolution.neg {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsPathWeakSolution hn p hp A U u G f) :
    IsPathWeakSolution hn p hp A U (-u) (-G) (-f) :=
  ⟨h.1.neg (ν := ν) (Λ := Λ), h.2.neg⟩

/-- The height complement of a path solution for `eq:weak-harnack`. -/
theorem IsPathWeakSolution.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsPathWeakSolution hn p hp A U u G f) (r : ℝ) :
    IsPathWeakSolution hn p hp A U (fun y => r - u y) (-G) (-f) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm r] using
    IsPathWeakSolution.add_const (h.neg (ν := ν) (Λ := Λ)) r

/-- The height complement of a path supersolution for `eq:weak-harnack`. -/
theorem IsPathWeakSupersolution.const_sub {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (h : IsPathWeakSupersolution hn p hp A U u G f) (r : ℝ) :
    IsPathWeakSubsolution hn p hp A U (fun y => r - u y) (-G) (-f) := by
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm r] using
    IsPathWeakSubsolution.add_const (h.neg (ν := ν) (Λ := Λ)) r

end Paths

end PParabolic.Coefficient
