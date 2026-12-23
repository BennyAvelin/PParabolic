/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Reference
public import PParabolic.Coefficient.Equation.MixedSlab
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
import all PParabolic.Equation.Coefficient.Weak
public import PParabolic.Coefficient.Equation.EnergyPaths
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore

import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Graph
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound

import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

/-!
Constructs the load and zero-data evolution for a compactly restricted source.
Comparison with the original solution and continuation in time yield a capacity bound
on the restricted source mass.
-/

public section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open PParabolic.FunctionSpaces (DirichletSpace ValueLp spatialMeasure smoothSpatialGradient)
open PParabolic.FunctionSpaces.Evolution (Time ClosedTime HPath DirichletDual spaceTimeMeasure timeMeasure)
open PParabolic.FunctionSpaces.Internal (sourceMixedInclusion source_function_space_A2)
open PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

private theorem cylinder_measure_reference (Q : ReferenceCylinder n) :
    cylinderMeasure Q.domain.carrier Q.bottom Q.top = volume.restrict (cylinder Q) := by
  rw [cylinderMeasure, Measure.prod_restrict]
  rfl

private theorem exists_iterated_scalar_lp {D : Set (Space n)} (hD : Bornology.IsBounded D)
    (b c : ℝ) (r : Exponent) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : r.q = q) :
    ∃ e : Lp ℝ q (spaceTimeMeasure D b c) ≃ₗᵢ[ℝ]
        Lp (Lp ℝ q (spatialMeasure D)) q (timeMeasure b c),
      ∀ F, ∀ᵐ t ∂timeMeasure b c, (e F t : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => F (x, t) := by
  subst q
  obtain ⟨e, he, _⟩ :=
    FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hD b c (E := ℝ) r
  exact ⟨e, he⟩

/-- A bounded joint scalar density has uniformly bounded Hilbert slices on a bounded base. -/
private theorem exists_bounded_pivot_slices {D : Set (Space n)} (hD : Bornology.IsBounded D)
    {b c : ℝ} {F : Space n × ℝ → ℝ} (hF : MemLp F ∞ (cylinderMeasure D b c))
    (q : ℝ≥0∞) :
    ∃ g : Time b c → ValueLp D, MemLp g q (timeMeasure b c) ∧
      ∀ᵐ t ∂timeMeasure b c, (g t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => F (x, t.val) := by
  let μ := spatialMeasure D
  let νt := timeMeasure b c
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let Ftime : Space n × Time b c → ℝ := fun y => F (y.1, y.2.val)
  have hFinfty : MemLp Ftime ∞ (spaceTimeMeasure D b c) := memLp_on_spaceTime hF
  let : IsFiniteMeasure (spaceTimeMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure (μ.prod νt))
  have hFtwo : MemLp Ftime 2 (spaceTimeMeasure D b c) := hFinfty.mono_exponent le_top
  let two : Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two, Exponent.q]
  obtain ⟨e, he⟩ := exists_iterated_scalar_lp hD b c two 2 htwo
  let g := e (hFtwo.toLp Ftime)
  have hrep : ∀ᵐ t ∂νt, (g t : Space n → ℝ) =ᵐ[μ] fun x => Ftime (x, t) := by
    filter_upwards [he (hFtwo.toLp Ftime),
      FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hFtwo.coeFn_toLp] with t ht hs
    exact ht.trans hs
  let C := (eLpNorm Ftime ∞ (spaceTimeMeasure D b c)).toReal
  have hC : ∀ᵐ y ∂spaceTimeMeasure D b c, ‖Ftime y‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := Ftime) (μ := spaceTimeMeasure D b c)] with y hy
    simpa [C, eLpNorm_exponent_top] using ENNReal.toReal_mono hFinfty.2.ne hy
  refine ⟨g, ?_, hrep⟩
  apply MemLp.of_bound (Lp.aestronglyMeasurable g)
    (↑(measureUnivNNReal μ ^ (2 : ℝ)⁻¹) * C)
  filter_upwards [hrep, FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hC] with t ht hbound
  have htbound : ‖g t‖ ≤ ↑(measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹) * C := by
    apply Lp.norm_le_of_ae_bound ENNReal.toReal_nonneg
    filter_upwards [ht, hbound] with x hx hBx
    rw [hx]
    exact hBx
  simpa only [ENNReal.toReal_ofNat] using htbound

private theorem memLp_h_to_dual {V H X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace X]
    (J : V →L[ℝ] H) {q : ℝ≥0∞} {μ : Measure X} {g : X → H} (hg : MemLp g q μ) :
    MemLp (fun t => FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (g t)) q μ :=
  (FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J).comp_memLp' hg

set_option linter.unusedVariables false in
/-- The compactly restricted source defines an integrable load in the mixed evolution dual. -/
theorem restricted_load_carrier (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (f : Space n × ℝ → ℝ)
    (hf : MemLp f ∞ (volume.restrict (cylinder d.toReferenceCylinder)))
    (hfn : ∀ᵐ z ∂volume.restrict (cylinder d.toReferenceCylinder), 0 ≤ f z) :
    let J := FunctionSpaces.Internal.sourceMixedInclusion p d.domain.isOpen;
    let Jstar := FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J;
    MemLp (d.compactSet.indicator f) ∞ (volume.restrict (cylinder d.toReferenceCylinder)) ∧
      Function.Injective J ∧ DenseRange J ∧ Function.Injective Jstar ∧ DenseRange Jstar ∧
      ∃ g : Time d.bottom d.top → ValueLp d.domain.carrier,
        MemLp (fun t => Jstar (g t)) p.dual.q (timeMeasure d.bottom d.top) ∧
        (∀ᵐ t ∂timeMeasure d.bottom d.top, (g t : Space n → ℝ) =ᵐ[spatialMeasure d.domain.carrier]
          fun x => (d.compactSet.indicator f) (x, t.val)) := by
  intro J Jstar
  have htriple := source_function_space_A2 (D := d.domain.carrier)
    p d.domain.isOpen d.domain.isBounded
  have hF : MemLp (d.compactSet.indicator f) ∞ (volume.restrict (cylinder d.toReferenceCylinder)) :=
    hf.indicator d.isCompact.isClosed.measurableSet
  have hFc : MemLp (d.compactSet.indicator f) ∞ (cylinderMeasure d.domain.carrier d.bottom d.top) :=
    (cylinder_measure_reference d.toReferenceCylinder).symm ▸ hF
  let slices := exists_bounded_pivot_slices d.domain.isBounded hFc p.dual.q
  let g := Classical.choose slices
  have hg := Classical.choose_spec slices
  let : NormedSpace ℝ (MixedGraph p d.domain.isOpen) :=
    FunctionSpaces.Internal.sourceMixedGraph_normedSpace p d.domain.isOpen
  exact ⟨hF, htriple.1, htriple.2.1, htriple.2.2.1, htriple.2.2.2.1,
    g, memLp_h_to_dual (V := MixedGraph p d.domain.isOpen) J hg.1, hg.2⟩

section Comparison

variable {p : Exponent} {A : StructureOperator n} {D : Set (Space n)} {b c : ℝ}
  {hn : 2 ≤ n} {ho : IsOpen D} {hb : Bornology.IsBounded D}
  {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}

/-- The embedded pivot pairing of a profile represented by a spatially weighted raw value. -/
private theorem pivot_pairing {V : Time b c → ValueLp D} {χ : Space n → ℝ}
    (hV : ∀ᵐ t ∂timeMeasure b c, (V t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => χ x * u (x, t.val))
    (hp : IsEnergyExponent n p) (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) (η : ℝ → ℝ) :
    let v := DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
    (∫ t, inner ℝ (V t)
      (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp ((isEnergyExponent_iff n p).mp hp) v) *
        deriv η t.val ∂timeMeasure b c) =
      ∫ t : Time b c, (∫ x, u (x, t.val) * (χ * ψ) x ∂spatialMeasure D) *
        deriv η t.val ∂timeMeasure b c := by
  let v := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
  let hcrit := (isEnergyExponent_iff n p).mp hp
  have hv := (DirichletSpace.toValueLp_ae hcrit v).trans
    (ofSupportedSmooth_scalar_ae (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ)
  apply integral_congr_ae
  filter_upwards [hV] with t ht
  congr 1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht, hv] with x hx htest
  change (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hcrit
    (DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ) : Space n → ℝ) x = ψ x at htest
  simp only [hx, htest, Real.inner_apply, Pi.mul_apply]
  ring

/-- On a compactly supported test, the dual density yields the raw tensor equation. -/
private theorem tensor_eq_of_source_flux {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) u G f)
    {e : Time b c → DirichletDual hn p ho hb}
    (he : ∀ᵐ t ∂timeMeasure b c, ∀ v : DirichletSpace hn p ho hb,
      e t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D))
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo b c) :
    let v := DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
    (∫ t : Time b c, (∫ x, u (x, t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
      ∂timeMeasure b c) = -(∫ t, e t v * η t.val ∂timeMeasure b c) := by
  dsimp only
  rw [hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]
  have hv := ofSupportedSmooth_scalar_ae (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
  have hg := ofSupportedSmooth_gradient_ae (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
  rw [integral_congr_ae (hv.mono fun x hx => congrArg (f (x, t.val) * ·) hx),
    integral_congr_ae (hg.mono fun x hx => congrArg (inner ℝ (A (x, t.val) (G (x, t.val)))) hx)]

/-- Compact spatial multiplication produces a zero-trace profile to which the
energy path theorem applies over the entire time interval. -/
private theorem exists_cutoff_pivot {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hp : IsEnergyExponent n p) (hbc : b < c)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) u G f)
    {w : Time b c → Sobolev p ho} (hw : MemLp w p.q (timeMeasure b c))
    (hwraw : ∀ᵐ t ∂timeMeasure b c, ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => u (x, t.val))
    {M : ℝ} (hM : 0 ≤ M)
    (hwbound : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, |(w t).val.fst x| ≤ M)
    {e : Time b c → DirichletDual hn p ho hb} (he : MemLp e p.dual.q (timeMeasure b c))
    (heraw : ∀ᵐ t ∂timeMeasure b c, ∀ v : DirichletSpace hn p ho hb,
      e t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    ∃ P : HPath D b c, ∀ᵐ t ∂timeMeasure b c,
      (P.interior t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => χ x * u (x, t.val) := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  let C := cutoffMultiplier (p := p) (ho := ho) hn hb χ hχ₁ hcχ hsχ
  let B : DirichletSpace hn p ho hb →L[ℝ] DirichletSpace hn p ho hb :=
    C.comp DirichletSpace.toSobolevContinuousLinearMap
  let Tadj : DirichletDual hn p ho hb →L[ℝ] DirichletDual hn p ho hb :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip B
  let hcrit := (isEnergyExponent_iff n p).mp hp
  let J := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
    (hn := hn) (p := p) (ho := ho) (hb := hb) hcrit
  let z := fun t => C (w t)
  have hz : MemLp z p.q (timeMeasure b c) := C.comp_memLp' hw
  have hae : MemLp (fun t => Tadj (e t)) p.dual.q (timeMeasure b c) := Tadj.comp_memLp' he
  have hV : MemLp (fun t => J (z t)) ∞ (timeMeasure b c) :=
    memLp_infty_cutoffValue hcrit χ hχ₁ hcχ hsχ hw hM hwbound
  have hval : ∀ᵐ t ∂timeMeasure b c, (J (z t) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => χ x * u (x, t.val) := by
    filter_upwards [hwraw] with t ht
    exact (DirichletSpace.toValueLp_ae hcrit (z t)).trans
      ((cutoffElement_value_ae hn hb χ hχ₁ hcχ hsχ (w t)).trans
        (ht.mono fun x hx => congrArg (χ x * ·) hx))
  have hweak := weakIdentity_of_supportedSmooth hcrit hV hae
  specialize hweak (by
    intro ψ hψ hcψ hsψ η hη hcη hsη
    let ψ' := χ * ψ
    have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := hχ.mul hψ
    have hcψ' : HasCompactSupport ψ' := hcχ.mul_right
    have hsψ' : tsupport ψ' ⊆ D := tsupport_mul_subset_left.trans hsχ
    let v := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      ψ hψ hcψ hsψ
    let v' := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      ψ' hψ' hcψ' hsψ'
    have hB : B v = v' := by
      apply DirichletSpace.scalarLp_injective
      apply Lp.ext
      filter_upwards [cutoffElement_value_ae hn hb χ hχ₁ hcχ hsχ
          (DirichletSpace.toSobolevContinuousLinearMap v),
        ofSupportedSmooth_scalar_ae (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ,
        ofSupportedSmooth_scalar_ae (hn := hn) (p := p) (ho := ho) (hb := hb) ψ' hψ' hcψ' hsψ']
        with x hx hv hv'
      change (B v).scalarLp x = χ x * v.scalarLp x at hx
      rw [hx, hv, hv']
      rfl
    change (∫ t, inner ℝ (J (z t)) (J v) * deriv η t.val ∂timeMeasure b c) =
      -(∫ t, e t (B v) * η t.val ∂timeMeasure b c)
    rw [pivot_pairing (hn := hn) (ho := ho) (hb := hb) hval hp ψ hψ hcψ hsψ η, hB]
    exact tensor_eq_of_source_flux (ν := ν) (Λ := Λ) hu heraw ψ' hψ' hcψ' hsψ' η hη hcη hsη)
  obtain ⟨P, ⟨hP, _, _, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hcrit hbc hz hae hV hweak
  refine ⟨P, ?_⟩
  filter_upwards [hP, hval] with t ht hvalue
  change J (z t) = P.interior t at ht
  rwa [← ht]

/-- Compact cutoffs recover the uncut pivot uniformly, since the spatial tail
has arbitrarily small measure and the raw value is essentially bounded. -/
private theorem exists_pivot_of_cutoffs (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hbc : b < c) {M : ℝ} (hM : 0 ≤ M)
    (humeas : ∀ᵐ t ∂timeMeasure b c, AEStronglyMeasurable (fun x => u (x, t.val)) (spatialMeasure D))
    (hbound : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, |u (x, t.val)| ≤ M)
    (hcutoff : ∀ χ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ D → ∃ P : HPath D b c, ∀ᵐ t ∂timeMeasure b c,
        (P.interior t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => χ x * u (x, t.val)) :
    ∃ P : HPath D b c, ∀ᵐ t ∂timeMeasure b c,
      (P.interior t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x, t.val) := by
  classical
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : LocallyCompactSpace D := ho.locallyCompactSpace
  let C := CompactExhaustion.choice D
  let K (j : ℕ) := Subtype.val '' C j
  have hk (j : ℕ) : IsCompact (K j) := (C.isCompact j).image continuous_subtype_val
  have hKD (j : ℕ) : K j ⊆ D := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hcover : ⋃ j, K j = D := by
    refine le_antisymm (iUnion_subset hKD) ?_
    intro x hx
    obtain ⟨j, hj⟩ := C.exists_mem (⟨x, hx⟩ : D)
    exact mem_iUnion.mpr ⟨j, ⟨⟨x, hx⟩, hj, rfl⟩⟩
  choose χ hχ hcχ hsχ hχ01 hχone using fun j =>
    Analysis.Internal.exists_smooth_compact_cutoff (hk j) ho (hKD j)
  choose Q hQ using fun j => hcutoff (χ j) (hχ j) (hcχ j) (hsχ j)
  let tail (j : ℕ) : ValueLp D :=
    indicatorConstLp 2 (hk j).isClosed.measurableSet.compl (measure_ne_top μ _) M
  have htend : Tendsto (fun j => ‖tail j‖) atTop (𝓝 0) := by
    have hzero : μ Dᶜ = 0 := by
      change volume.restrict D Dᶜ = 0
      rw [Measure.restrict_apply ho.measurableSet.compl, compl_inter_self, measure_empty]
    have hmeasure : Tendsto (fun j => μ (K j)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ)
        (fun j => (hk j).isClosed.measurableSet.compl.nullMeasurableSet)
        (fun i j hij => compl_subset_compl.mpr (image_mono (C.subset hij)))
        ⟨0, measure_ne_top μ _⟩
      rwa [← compl_iUnion, hcover, hzero] at h
    have hreal : Tendsto (fun j => μ.real (K j)ᶜ) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff fun j => measure_ne_top μ (K j)ᶜ).mpr hmeasure
    have hroot := (Real.continuousAt_rpow_const 0 (1 / (2 : ℝ)) (Or.inr (by norm_num))).tendsto
    have hnorm (j : ℕ) : ‖tail j‖ = ‖M‖ * (μ.real (K j)ᶜ) ^ (1 / (2 : ℝ)) := by
      dsimp only [tail]
      rw [norm_indicatorConstLp (by norm_num) (by simp)]
      norm_num [μ]
    simp only [hnorm]
    simpa [Real.zero_rpow (by norm_num : (1 / (2 : ℝ)) ≠ 0)] using
      (hroot.comp hreal).const_mul ‖M‖
  have happrox : ∀ᵐ t ∂timeMeasure b c, ∃ U : ValueLp D,
      (U : Space n → ℝ) =ᵐ[μ] (fun x => u (x, t.val)) ∧
        ∀ j, dist (Q j (Time.toClosed t)) U ≤ ‖tail j‖ := by
    filter_upwards [humeas, hbound, ae_all_iff.mpr hQ] with t hmeas hMt hQt
    have hU : MemLp (fun x => u (x, t.val)) 2 μ :=
      MemLp.of_bound hmeas M (hMt.mono fun _ hx => by rwa [Real.norm_eq_abs])
    let U := hU.toLp (fun x => u (x, t.val))
    refine ⟨U, hU.coeFn_toLp, fun j => ?_⟩
    rw [dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (Q j (Time.toClosed t)) U, hQt j, hU.coeFn_toLp,
      hMt, indicatorConstLp_coeFn (p := 2) (c := M)
        (hs := (hk j).isClosed.measurableSet.compl) (hμs := measure_ne_top μ _)]
      with x hsub hxQ hxU hxM hxTail
    change (Q j (Time.toClosed t) : Space n → ℝ) x = χ j x * u (x, t.val) at hxQ
    change (tail j : Space n → ℝ) x = _ at hxTail
    rw [hsub]
    change ‖(Q j (Time.toClosed t) : Space n → ℝ) x - U x‖ ≤ ‖tail j x‖
    rw [hxQ, show U x = u (x, t.val) from hxU, hxTail]
    by_cases hx : x ∈ K j
    · have hχx := (eventually_nhdsSet_iff_forall.mp (hχone j) x hx).self_of_nhds
      simp [Set.mem_singleton_iff.mp hχx]
    · rw [indicator_of_mem (show x ∈ (K j)ᶜ from hx), ← sub_one_mul, Real.norm_eq_abs,
        abs_mul, Real.norm_eq_abs, abs_of_nonneg hM]
      have hχx := hχ01 j x
      have hχabs : |χ j x - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hχx.1], by linarith only [hχx.2]⟩
      calc
        |χ j x - 1| * |u (x, t.val)| ≤ 1 * |u (x, t.val)| :=
          mul_le_mul_of_nonneg_right hχabs (abs_nonneg _)
        _ ≤ M := by simpa only [one_mul] using hxM
  let : (timeMeasure b c).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hdense : DenseRange (fun t : Time b c => Time.toClosed t) := by
    change DenseRange (Set.inclusion (Ioo_subset_Icc_self : Ioo b c ⊆ Icc b c))
    rw [denseRange_inclusion_iff, closure_Ioo hbc.ne]
  have hdist (i j : ℕ) : dist (Q i) (Q j) ≤ ‖tail i‖ + ‖tail j‖ := by
    apply (ContinuousMap.dist_le (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    let S := {t : ClosedTime b c | dist (Q i t) (Q j t) ≤ ‖tail i‖ + ‖tail j‖}
    have hS : IsClosed S := isClosed_le (continuous_dist.comp₂ (Q i).continuous (Q j).continuous)
      continuous_const
    have hSae : ∀ᵐ t ∂timeMeasure b c, Time.toClosed t ∈ S := by
      filter_upwards [happrox] with t ⟨U, _, hU⟩
      exact (dist_triangle _ U _).trans (add_le_add (hU i) (by rw [dist_comm]; exact hU j))
    have hSall : ∀ t : Time b c, Time.toClosed t ∈ S := by
      have hclosed := hS.preimage (FunctionSpaces.Internal.Evolution.continuous_timeToClosed b c)
      have hsubset := closure_minimal (s := {t | Time.toClosed t ∈ S}) subset_rfl hclosed
      rw [(Measure.dense_of_ae hSae).closure_eq] at hsubset
      exact fun _ => hsubset (mem_univ _)
    exact fun t => closure_minimal (range_subset_iff.mpr hSall) hS (hdense t)
  have hQ_cauchy : CauchySeq Q := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun i hi j hj => (hdist i j).trans_lt ?_⟩
    have hi' : ‖tail i‖ < ε / 2 := hN i hi
    have hj' : ‖tail j‖ < ε / 2 := hN j hj
    rw [← add_halves ε]
    exact add_lt_add hi' hj'
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete hQ_cauchy
  refine ⟨P, ?_⟩
  filter_upwards [happrox] with t ⟨U, hU, hUt⟩
  have htoP := ((continuous_eval_const (Time.toClosed t)).tendsto P).comp hP
  have htoU : Tendsto (fun j => Q j (Time.toClosed t)) atTop (𝓝 U) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hUt htend)
  change (P (Time.toClosed t) : Space n → ℝ) =ᵐ[μ] fun x => u (x, t.val)
  rw [tendsto_nhds_unique htoP htoU]
  exact hU

set_option linter.unusedVariables false in
/-- The comparison carrier together with the source-minus-flux identity of its derivative. -/
private theorem restricted_comparison_data (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a)
    (Qref : ReferenceCylinder n) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Qref) u G f)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder Qref), u z ∈ Icc 0 a)
    (hf : ∀ᵐ z ∂volume.restrict (cylinder Qref), 0 ≤ f z)
    (d : CapacityDatum n) (haD : d.height = a)
    (hsub : cylinder d.toReferenceCylinder ⊆ cylinder Qref)
    (henergy : HasEnergyOn p Qref.domain.carrier Qref.bottom Qref.top u G) :
    ∃ (P : HPath d.domain.carrier d.bottom d.top)
      (z : Time d.bottom d.top → Sobolev p d.domain.isOpen)
      (e : Time d.bottom d.top → DirichletDual hn p d.domain.isOpen d.domain.isBounded)
      (hpE : IsEnergyExponent n p),
      IsFullEnergyOn hn p _ _ hpE u G P z e ∧
        (∀ (t : ClosedTime d.bottom d.top), ∀ᵐ x ∂spatialMeasure d.domain.carrier,
          (P t : Space n → ℝ) x ∈ Icc 0 a) ∧
        (∀ᵐ t ∂timeMeasure d.bottom d.top, ∀ᵐ x ∂spatialMeasure d.domain.carrier,
          0 ≤ ((z t).val.fst : Space n → ℝ) x) ∧
        MemLp e p.dual.q (timeMeasure d.bottom d.top) ∧
        (∀ᵐ t ∂timeMeasure d.bottom d.top, ∀ v : DirichletSpace hn p d.domain.isOpen d.domain.isBounded,
          e t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure d.domain.carrier) -
            (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x)
              ∂spatialMeasure d.domain.carrier)) := by
  let D := d.domain.carrier
  let b := d.bottom
  let c := d.top
  have ho : IsOpen D := d.domain.isOpen
  have hb : Bornology.IsBounded D := d.domain.isBounded
  have hbc : b < c := d.bottom_lt_top
  have hne : (D ×ˢ Ioo b c).Nonempty :=
    d.domain.isConnected.nonempty.prod (nonempty_Ioo.mpr hbc)
  have ⟨hDsub, htsub⟩ := (prod_subset_prod_iff' hne).mp hsub
  have hE := HasEnergyOn.Internal.restrict henergy hDsub htsub
  have hu' := hu.restrict (isOpen_cylinder d.toReferenceCylinder) hsub
  have hpE : IsEnergyExponent n p := hp.isEnergyExponent hn p
  let hcrit := (isEnergyExponent_iff n p).mp hpE
  obtain ⟨e, he, heraw⟩ := exists_solution_window_dual
    (hn := hn) (ho := ho) (hb := hb) (ν := ν) (Λ := Λ) hu' hE
  have hrawBounds : ∀ᵐ y ∂cylinderMeasure D b c, u y ∈ Icc 0 a := by
    rw [cylinder_measure_reference d.toReferenceCylinder]
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hub
  have hsliceBounds : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, u (x, t.val) ∈ Icc 0 a :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp
      (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrawBounds)
  have habs : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, |u (x, t.val)| ≤ a := by
    filter_upwards [hsliceBounds] with t ht
    filter_upwards [ht] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  obtain ⟨w, hw, hwraw⟩ := HasEnergyOn.Internal.exists_profile (h := hE) ho hb
  have hwt := (ae_restrict_iff_subtype measurableSet_Ioo).mp hwraw
  have hweq : ∀ᵐ t ∂timeMeasure b c, ((w t.val).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => u (x, t.val) := hwt.mono fun _ ht => ht.1
  have humeas : ∀ᵐ t ∂timeMeasure b c, AEStronglyMeasurable (fun x => u (x, t.val)) (spatialMeasure D) :=
    hweq.mono fun t ht => (Lp.aestronglyMeasurable (w t.val).val.fst).congr ht
  have hwbound : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, |(w t.val).val.fst x| ≤ a := by
    filter_upwards [hweq, habs] with t ht hta
    filter_upwards [ht, hta] with x hx hxa
    rwa [hx]
  obtain ⟨P, hP⟩ := exists_pivot_of_cutoffs ho hb hbc ha.le humeas habs
    (exists_cutoff_pivot (ν := ν) (Λ := Λ) hpE hbc hu' (memLp_on_time hw) hweq ha.le hwbound he heraw)
  have hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hcrit P e := by
    apply weakIdentity_of_supportedSmooth hcrit (P.memLp_interior ∞) he
    intro ψ hψ hcψ hsψ η hη hcη hsη
    have hval : ∀ᵐ t ∂timeMeasure b c, (P.interior t : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => (1 : ℝ) * u (x, t.val) := by simpa only [one_mul] using hP
    rw [pivot_pairing (hn := hn) (ho := ho) (hb := hb) hval hpE ψ hψ hcψ hsψ η]
    simpa only [Pi.mul_apply, one_mul] using
      tensor_eq_of_source_flux (ν := ν) (Λ := Λ) hu' heraw ψ hψ hcψ hsψ η hη hcη hsη
  have he₀ := he
  rw [Exponent.dual_q] at he
  obtain ⟨z, hz⟩ := exists_fullEnergyOn_of_energyOn (hp := hpE) hbc hE
    (hP.mono fun _ ht => ht.symm) he hder
  refine ⟨P, z, e, hpE, hz.toIsFullEnergyOn, P.interval_of_ae hbc hb a ?_, ?_, he₀, heraw⟩
  · filter_upwards [hP, hsliceBounds] with t ht hta
    filter_upwards [ht, hta] with x hx hxa
    rwa [hx]
  · filter_upwards [hz.toIsFullEnergyOn.sobolev_slices, hsliceBounds] with t ht hta
    filter_upwards [ht.1, hta] with x hx hxa
    exact hx ▸ hxa.1

set_option linter.unusedVariables false in
/-- The restricted comparison uses the original full Sobolev slices, with the
source-minus-flux derivative tested against the embedded Dirichlet space. -/
theorem restricted_comparison_carrier (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a)
    (Qref : ReferenceCylinder n) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Qref) u G f)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder Qref), u z ∈ Icc 0 a)
    (hf : ∀ᵐ z ∂volume.restrict (cylinder Qref), 0 ≤ f z)
    (d : CapacityDatum n) (haD : d.height = a)
    (hsub : cylinder d.toReferenceCylinder ⊆ cylinder Qref)
    (henergy : HasEnergyOn p Qref.domain.carrier Qref.bottom Qref.top u G) :
    ∃ (P : HPath d.domain.carrier d.bottom d.top)
      (z : Time d.bottom d.top → Sobolev p d.domain.isOpen)
      (e : Time d.bottom d.top → DirichletDual hn p d.domain.isOpen d.domain.isBounded)
      (hpE : IsEnergyExponent n p),
      IsFullEnergyOn hn p _ _ hpE u G P z e ∧
        (∀ (t : ClosedTime d.bottom d.top), ∀ᵐ x ∂spatialMeasure d.domain.carrier,
          (P t : Space n → ℝ) x ∈ Icc 0 a) ∧
        (∀ᵐ t ∂timeMeasure d.bottom d.top, ∀ᵐ x ∂spatialMeasure d.domain.carrier,
          0 ≤ ((z t).val.fst : Space n → ℝ) x) := by
  obtain ⟨P, z, e, hpE, h₁, h₂, h₃, _⟩ := restricted_comparison_data hn p hp ν Λ ν₁ A a ha Qref
    u f G hu hub hf d haD hsub henergy
  exact ⟨P, z, e, hpE, h₁, h₂, h₃⟩

end Comparison

section RestrictedEvolution

open PParabolic.Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff)
open PParabolic.Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open PParabolic.FunctionSpaces.Evolution (initialTime)

/-- The embedded profile keeps the slab's raw value, gradient and pivot derivative. -/
private theorem mixed_slab_embedded_data_local (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) {b c : ℝ} (hbc : b < c)
    (W : Internal.CorrectionSlab p D.isOpen b c) :
    ∃ (e : MixedGraph p D.isOpen ≃L[ℝ] SobolevZero p D.isOpen)
      (j : SobolevZero p D.isOpen →L[ℝ] ValueLp D.carrier),
      (let d := fun t => (W.derivative t).comp e.symm.toContinuousLinearMap
       MemLp d p.dual.q (timeMeasure b c) ∧ Internal.HasPivotDerivative j W.path d) ∧
      HasZeroLateralProfile p D (Ioo b c) W.value W.gradient := by
  have hcrit := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  obtain ⟨e, j, he, _, _, hj, htransport⟩ :=
    Internal.mixedEmbeddedCarrier hn p hcrit D.carrier D.isOpen D.isBounded
      (smoothBoundary_hasLipschitzBoundary D)
  obtain ⟨hv, hd, hder, hpath, _⟩ := htransport b c hbc W.path W.profile W.derivative
  let w (t : ℝ) : SobolevZero p D.isOpen :=
    if ht : t ∈ Ioo b c then e (W.profile ⟨t, ht⟩) else 0
  have hw (t : Time b c) : w t.val = e (W.profile t) := dif_pos t.property
  refine ⟨e, j, ⟨hd.mp W.derivative_memLp, hder.mp W.derivative_eq.test⟩,
    w, memLp_timeMeasure_iff.mp ?_, ae_timeMeasure_iff.mp ?_⟩
  · exact (hv.mp W.profile_memLp).ae_eq (ae_of_all _ fun t => (hw t).symm)
  · filter_upwards [hpath.mp W.profile_eq, W.value_eq, W.gradient_eq] with t ht htval htgrad
    rw [hw t]
    refine ⟨(hj (e (W.profile t))).symm.trans ?_, ?_⟩
    · rw [ht]
      exact htval.symm
    · rw [(he (W.profile t)).1]
      exact htgrad.symm

theorem _root_.PParabolic.Coefficient.Internal.mixed_slab_embedded_data (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) {b c : ℝ} (hbc : b < c)
    (W : Internal.CorrectionSlab p D.isOpen b c) :
    ∃ (e : MixedGraph p D.isOpen ≃L[ℝ] SobolevZero p D.isOpen)
      (j : SobolevZero p D.isOpen →L[ℝ] ValueLp D.carrier),
      (let d := fun t => (W.derivative t).comp e.symm.toContinuousLinearMap
       MemLp d p.dual.q (timeMeasure b c) ∧ Internal.HasPivotDerivative j W.path d) ∧
      HasZeroLateralProfile p D (Ioo b c) W.value W.gradient :=
  mixed_slab_embedded_data_local hn p hp D hbc W

/-- In the unshifted slab, the flux at the zero gradient vanishes almost everywhere. -/
private theorem mixed_balance_zero_background {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {D : Set (Space n)} {ho : IsOpen D}
    {b c : ℝ} {q : Space n × ℝ → ℝ} {W : Internal.CorrectionSlab p ho b c}
    (hW : Internal.MixedSlabBalance W A 0 (fun z => A z 0 - 0) q 0) :
    Internal.MixedSlabBalance W A 0 0 q 0 := by
  have hA0 : ∀ᵐ z ∂cylinderMeasure D b c, A z 0 = 0 := by
    rw [cylinderMeasure, Measure.prod_restrict]
    exact ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)
  have hs := ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hA0)
  unfold Internal.MixedSlabBalance at hW ⊢
  filter_upwards [hW, hs] with t ht ht0
  intro ψ
  have hflux : (fun x => inner ℝ
      (A (x, t.val) (0 + W.gradient (x, t.val)) - (A (x, t.val) 0 - 0))
      (ψ.val.fst.val.snd x)) =ᵐ[spatialMeasure D]
      fun x => inner ℝ (A (x, t.val) (0 + W.gradient (x, t.val)) - 0)
        (ψ.val.fst.val.snd x) := by
    filter_upwards [ht0] with x hx
    rw [hx, sub_zero]
  obtain ⟨hI, hq, hbal⟩ := ht ψ
  exact ⟨hI.congr hflux, hq, (integral_congr_ae hflux) ▸ hbal⟩

theorem _root_.PParabolic.Coefficient.Internal.mixedBalance_zero_background {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {D : Set (Space n)} {ho : IsOpen D}
    {b c : ℝ} {q : Space n × ℝ → ℝ} {W : Internal.CorrectionSlab p ho b c}
    (hW : Internal.MixedSlabBalance W A 0 (fun z => A z 0 - 0) q 0) :
    Internal.MixedSlabBalance W A 0 0 q 0 :=
  mixed_balance_zero_background (ν := ν) (Λ := Λ) hW

/-- Integrating the zero-shift mixed balance gives the signed joint weak equation. -/
private theorem mixed_slab_weak_solution_local {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b c : ℝ} (hbc : b < c)
    {q : Space n × ℝ → ℝ} (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D.carrier b c)))
    (W : Internal.CorrectionSlab p D.isOpen b c)
    (hbal : Internal.MixedSlabBalance W A 0 0 q 0)
    (e : MixedGraph p D.isOpen ≃L[ℝ] SobolevZero p D.isOpen)
    (hd : MemLp (fun t => (W.derivative t).comp e.symm.toContinuousLinearMap)
      p.dual.q (timeMeasure b c)) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b c) W.value W.gradient q := by
  let U := spaceTimeCylinder D.carrier b c
  let : IsFiniteMeasure (spatialMeasure D.carrier) :=
    isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D.carrier b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D.carrier).prod (volume.restrict (Ioo b c))))
  have hm : cylinderMeasure D.carrier b c = volume.restrict U := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hraw := Equation.Internal.Comparison.coherentGradient_hasRawEnergy
    (hm ▸ W.energy.value_memLp.aestronglyMeasurable)
    (HasEnergyOn.Internal.toLocalEnergy W.energy).open_carriers.2
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (D.isOpen.prod isOpen_Ioo) hraw hq, ?_⟩
  intro φ
  obtain ⟨ψ, hψ, hψv, hψg, htime⟩ :=
    Internal.smooth_data_mixed_joint_test D.isBounded hbc W φ
  have hψInt : Integrable (fun t => W.derivative t (ψ t)) (timeMeasure b c) := by
    have h := FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd
      (e.toContinuousLinearMap.comp_memLp' hψ)
    exact h.congr (ae_of_all _ fun t => by
      change W.derivative t (e.symm (e (ψ t))) = W.derivative t (ψ t)
      rw [e.symm_apply_apply])
  let T (z : Space n × ℝ) := W.value z * testTimeDerivative φ.val z
  let B (z : Space n × ℝ) := inner ℝ (A z (W.gradient z)) (testSpatialGradient φ.val z)
  let L (z : Space n × ℝ) := q z * φ.val z
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hT : Integrable T (cylinderMeasure D.carrier b c) :=
    W.energy.value_memLp.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q _)
  have hF : MemLp (fun z => A z (W.gradient z)) p.dual.q (cylinderMeasure D.carrier b c) := by
    rw [hm]
    exact memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hm ▸ W.energy.gradient_memLp)
  have hB : Integrable B (cylinderMeasure D.carrier b c) :=
    Analysis.Internal.integrable_dual_inner p hF
      (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hL : Integrable L (cylinderMeasure D.carrier b c) := hm.symm ▸ integrable_source_mul_test hq φ
  have hfub (g : Space n × ℝ → ℝ) (hg : Integrable g (cylinderMeasure D.carrier b c)) :
      (∫ z, g z ∂cylinderMeasure D.carrier b c) =
        ∫ t : Time b c, ∫ x, g (x, t.val) ∂spatialMeasure D.carrier ∂timeMeasure b c := by
    rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ∫ x, g (x, t) ∂spatialMeasure D.carrier)]
    exact integral_prod_symm g hg
  have hBInt : Integrable (fun t : Time b c => ∫ x, B (x, t.val) ∂spatialMeasure D.carrier)
      (timeMeasure b c) := memLp_one_iff_integrable.mp
    (memLp_timeMeasure_iff.mpr (memLp_one_iff_integrable.mpr hB.integral_prod_right))
  have hslice : ∀ᵐ t ∂timeMeasure b c, W.derivative t (ψ t) +
      (∫ x, B (x, t.val) ∂spatialMeasure D.carrier) = ∫ x, L (x, t.val) ∂spatialMeasure D.carrier := by
    filter_upwards [hbal] with t ht
    have hb' : (∫ x, inner ℝ (A (x, t.val) (W.gradient (x, t.val))) ((ψ t).val.fst.val.snd x)
        ∂spatialMeasure D.carrier) = ∫ x, B (x, t.val) ∂spatialMeasure D.carrier :=
      integral_congr_ae ((hψg t).mono fun x hx => congrArg (inner ℝ (A (x, t.val) (W.gradient (x, t.val)))) hx)
    have hq' : (∫ x, q (x, t.val) * (ψ t).val.snd x ∂spatialMeasure D.carrier) =
        ∫ x, L (x, t.val) ∂spatialMeasure D.carrier :=
      integral_congr_ae ((hψv t).mono fun x hx => congrArg (q (x, t.val) * ·) hx)
    simpa only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero, hb', hq'] using (ht (ψ t)).2.2
  have hEq := integral_congr_ae hslice
  rw [integral_add hψInt hBInt, htime, ← hfub T hT, ← hfub B hB, ← hfub L hL] at hEq
  change (∫ z, weakIntegrand A W.value W.gradient φ.val z ∂volume.restrict U) =
    ∫ z, L z ∂volume.restrict U
  rw [← hm]
  simp only [weakIntegrand, neg_mul]
  change (∫ z, (-T) z + B z ∂cylinderMeasure D.carrier b c) = ∫ z, L z ∂cylinderMeasure D.carrier b c
  rw [integral_add hT.neg hB, integral_neg']
  exact hEq

theorem _root_.PParabolic.Coefficient.Internal.mixed_slab_weak_solution {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b c : ℝ} (hbc : b < c)
    {q : Space n × ℝ → ℝ} (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D.carrier b c)))
    (W : Internal.CorrectionSlab p D.isOpen b c)
    (hbal : Internal.MixedSlabBalance W A 0 0 q 0)
    (e : MixedGraph p D.isOpen ≃L[ℝ] SobolevZero p D.isOpen)
    (hd : MemLp (fun t => (W.derivative t).comp e.symm.toContinuousLinearMap)
      p.dual.q (timeMeasure b c)) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b c) W.value W.gradient q :=
  mixed_slab_weak_solution_local (ν := ν) (Λ := Λ) D hbc hq W hbal e hd

set_option linter.unusedVariables false in
/-- The compactly restricted source evolves on the smaller slab with zero initial and lateral data. -/
theorem exists_restricted_evolution (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a)
    (Qref : ReferenceCylinder n) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Qref) u G f)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder Qref), u z ∈ Icc 0 a)
    (hf : ∀ᵐ z ∂volume.restrict (cylinder Qref), 0 ≤ f z)
    (d : CapacityDatum n) (haD : d.height = a) (hsub : cylinder d.toReferenceCylinder ⊆ cylinder Qref)
    (henergy : HasEnergyOn p Qref.domain.carrier Qref.bottom Qref.top u G) :
    ∃ W : Internal.CorrectionSlab p d.domain.isOpen d.bottom d.top,
      Internal.MixedSlabBalance W A 0 0 (d.compactSet.indicator f) 0 ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder d.toReferenceCylinder) W.value W.gradient (d.compactSet.indicator f) ∧
      HasZeroLateralProfile p d.domain (Ioo d.bottom d.top) W.value W.gradient ∧
      W.path (initialTime d.bottom_lt_top) = 0 := by
  let D := d.domain.carrier
  let b := d.bottom
  let c := d.top
  have ho : IsOpen D := d.domain.isOpen
  have hb : Bornology.IsBounded D := d.domain.isBounded
  have hbc : b < c := d.bottom_lt_top
  let q := d.compactSet.indicator f
  have hm := Measure.restrict_mono hsub (le_refl volume)
  have hq : MemLp q ∞ (volume.restrict (cylinder d.toReferenceCylinder)) :=
    (restricted_load_carrier hn p hp ν Λ ν₁ A d f (hu.1.source_memLp.mono_measure hm)
      (ae_mono hm hf)).1
  obtain ⟨W, hW, hstart⟩ := Internal.monotone_mixed_energy_evolution
    (by omega : 1 ≤ n) p ν Λ A D ho hb b c hbc 0 0 MemLp.zero MemLp.zero q hq 0 le_rfl 0
  have hbal := mixed_balance_zero_background (ν := ν) (Λ := Λ) hW
  obtain ⟨e, _, ⟨hd, _⟩, hlat⟩ := mixed_slab_embedded_data_local hn p hp d.domain hbc W
  exact ⟨W, hbal, mixed_slab_weak_solution_local (ν := ν) (Λ := Λ) d.domain hbc hq W hbal e hd,
    hlat, hstart⟩

end RestrictedEvolution

section OrderedTraces

open PParabolic.Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff)
open PParabolic.FunctionSpaces.Evolution (initialTime timeSliceMeasure)
open PParabolic.FunctionSpaces (ZeroTraceClass)
open PParabolic.FunctionSpaces.Internal.Replacement.Order
  (positivePartClass positivePartClass_value_ae positivePartClass_gradient_ae
    positivePartClass_gradient_norm_le continuous_positivePartClass)
open PParabolic.Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative dd2_graphDerivative_sub)

variable {p : Exponent} {A : StructureOperator n} {D : Set (Space n)} {b c : ℝ}

private theorem positive_part_class_norm_le' {ho : IsOpen D} (z : Sobolev p ho) :
    ‖positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(positivePartClass z).val.fst‖ ≤ ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [positivePartClass_value_ae z] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [Sobolev.norm_eq, Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) (positivePartClass_gradient_norm_le z) p.pos.le))
    (one_div_pos.mpr p.pos).le

private theorem pos_part_norm_le' (v : ValueLp D) : ‖Lp.posPart v‖ ≤ ‖v‖ := by
  change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
    (max_eq_right le_rfl) v‖ ≤ ‖v‖
  simpa using LipschitzWith.norm_compLp_le MeasureTheory.Lp.lipschitzWith_pos_part
    (max_eq_right le_rfl) v

private theorem order_of_positive_part_energy (f : ValueLp D)
    (h : (∫ x in D, (max (f x) 0) ^ (2 : ℕ)) / 2 ≤ 0) :
    ∀ᵐ x ∂spatialMeasure D, f x ≤ 0 := by
  have hpos : (∫ x in D, (max (f x) 0) ^ (2 : ℕ)) = ∫ x in D, (Lp.posPart f x) ^ (2 : ℕ) :=
    integral_congr_ae ((Lp.coeFn_posPart f).symm.mono fun x hx =>
      congrArg (fun y : ℝ => y ^ (2 : ℕ)) hx)
  have hinner : inner ℝ (Lp.posPart f) (Lp.posPart f) =
      ∫ x in D, (Lp.posPart f x) ^ (2 : ℕ) := by
    rw [L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hpos, ← hinner] at h
  have hn := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
  rw [zero_mul] at hn
  have hz : Lp.posPart f = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm hn real_inner_self_nonneg)
  filter_upwards [Lp.ext_iff.mp hz, Lp.coeFn_posPart f,
    Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hpx hzero
  have hx' : max (f x) 0 = 0 := hpx.symm.trans (hx.trans hzero)
  exact (le_max_left _ _).trans_eq hx'

/-- A nonpositive pairing of the derivative with the positive part keeps a nonpositive
initial section nonpositive at every closed time. -/
private theorem closed_order_of_sign_local (ho : IsOpen D) (hb : Bornology.IsBounded D) (hbc : b < c)
    (d : HPath D b c) (e : Time b c → StrongDual ℝ (MixedGraph p ho))
    (he : MemLp e p.dual.q (timeMeasure b c)) (hd : HasDD2GraphDerivative p ho d e)
    (s : Time b c → MixedGraph p ho) (hs : MemLp s p.q (timeMeasure b c))
    (hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p ho (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max (d.interior t x) 0)
    (hsign : ∀ᵐ t ∂timeMeasure b c, e t (s t) ≤ 0)
    (hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, d t x ≤ 0 := by
  obtain ⟨_, Φ, _, hΦ, _, hinc⟩ :=
    Internal.mixed_positive_part_closed_energy_identity p D ho hb b c hbc d e he hd s hs hspos
  have hΦ0 : Φ b = 0 := by
    have h := hΦ (initialTime hbc)
    change Φ b = _ at h
    rw [h]
    have hz : (∫ x in D, Internal.positivePart (d (initialTime hbc) x) ^ (2 : ℕ)) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hini] with x hx
      simp only [Internal.positivePart, max_eq_right hx]
      norm_num
    rw [hz, zero_div]
  intro t
  have hinc' := hinc (initialTime hbc) t t.property.1
  change Φ t.val - Φ b = _ at hinc'
  rw [hΦ0, sub_zero] at hinc'
  have hle : Φ t.val ≤ 0 := by
    rw [hinc']
    exact integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hsign)
  exact order_of_positive_part_energy (d t) ((hΦ t).ge.trans hle)

theorem _root_.PParabolic.Coefficient.Internal.closed_order_of_sign (ho : IsOpen D) (hb : Bornology.IsBounded D) (hbc : b < c)
    (d : HPath D b c) (e : Time b c → StrongDual ℝ (MixedGraph p ho))
    (he : MemLp e p.dual.q (timeMeasure b c)) (hd : HasDD2GraphDerivative p ho d e)
    (s : Time b c → MixedGraph p ho) (hs : MemLp s p.q (timeMeasure b c))
    (hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p ho (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max (d.interior t x) 0)
    (hsign : ∀ᵐ t ∂timeMeasure b c, e t (s t) ≤ 0)
    (hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, d t x ≤ 0 :=
  closed_order_of_sign_local ho hb hbc d e he hd s hs hspos hsign hini

private theorem raw_order_of_sections_local {u v : Space n × ℝ → ℝ}
    (hum : AEStronglyMeasurable u (cylinderMeasure D b c))
    (hvm : AEStronglyMeasurable v (cylinderMeasure D b c))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂spatialMeasure D,
      u (x,t) ≤ v (x,t)) : u ≤ᵐ[cylinderMeasure D b c] v := by
  let μ := cylinderMeasure D b c
  have hmksec : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂spatialMeasure D,
      hum.mk u (x,t) ≤ hvm.mk v (x,t) := by
    filter_upwards [hsections,
      Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hum.ae_eq_mk,
      Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hvm.ae_eq_mk]
      with t ht hUt hVt
    filter_upwards [ht, hUt, hVt] with x hle hx hy
    exact hx.symm.trans_le (hle.trans_eq hy)
  have hm : MeasurableSet {z | hum.mk u z ≤ hvm.mk v z} :=
    measurableSet_le hum.stronglyMeasurable_mk.measurable hvm.stronglyMeasurable_mk.measurable
  have hmk : ∀ᵐ z ∂μ, hum.mk u z ≤ hvm.mk v z :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmksec)
  filter_upwards [hum.ae_eq_mk, hvm.ae_eq_mk, hmk] with z hz hz' hzle
  exact hz.trans_le (hzle.trans_eq hz'.symm)

theorem _root_.PParabolic.Coefficient.Internal.raw_order_of_sections {u v : Space n × ℝ → ℝ}
    (hum : AEStronglyMeasurable u (cylinderMeasure D b c))
    (hvm : AEStronglyMeasurable v (cylinderMeasure D b c))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b c), ∀ᵐ x ∂spatialMeasure D,
      u (x,t) ≤ v (x,t)) : u ≤ᵐ[cylinderMeasure D b c] v :=
  raw_order_of_sections_local hum hvm hsections

/-- The zero-trace mixed graph maps continuously into the embedded Dirichlet space. -/
private def mixedGraphToDirichlet (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    MixedGraph p hD →L[ℝ] DirichletSpace hn p hD hDb := by
  let fst : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
    (WithLp.fstL 1 ℝ (SobolevZero p hD) (ValueLp D)).comp (MixedGraph p hD).subtypeL
  let Jₗ : MixedGraph p hD →ₗ[ℝ] DirichletSpace hn p hD hDb :=
    DirichletSpace.classLinearEquiv.symm.toLinearMap.comp fst.toLinearMap
  refine Jₗ.mkContinuous 1 (fun v => ?_)
  rw [DirichletSpace.norm_eq_gradient, one_mul]
  change ‖v.val.fst.val.snd‖ ≤ ‖v.val‖
  exact (WithLp.norm_snd_le _ v.val.fst.val).trans (WithLp.norm_fst_le _ v.val)

private theorem memLp_precompose_dual' {ι X Y : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) {d : ι → StrongDual ℝ Y} {μ : Measure ι} {q : ℝ≥0∞}
    (hd : MemLp d q μ) : MemLp (fun t => (d t).comp J) q μ :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip J).comp_memLp' hd

set_option maxHeartbeats 3000000 in
/-- The zero-data evolution with a nonnegative load stays nonnegative. -/
private theorem slab_lower_order (hn1 : 1 ≤ n) {ho : IsOpen D} (hb : Bornology.IsBounded D)
    (hbc : b < c) (W : Internal.CorrectionSlab p ho b c) (q : Space n × ℝ → ℝ)
    (hW : Internal.MixedSlabBalance W A 0 0 q 0) (hW0 : W.path (initialTime hbc) = 0)
    (hq : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ q (x, t.val))
    (hA : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, A (x, t.val) 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A (x, t.val) ξ - A (x, t.val) η) (ξ - η)) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (W.path t : Space n → ℝ) x := by
  let s : Time b c → MixedGraph p ho := fun t =>
    FunctionSpaces.Internal.sourceMixedPositivePart hn1 p ho (-(W.profile t))
  have hcont := (FunctionSpaces.Internal.source_A5_positivePart_continuity hn1 p ho 1 one_pos).1
  have hs : MemLp s p.q (timeMeasure b c) :=
    W.profile_memLp.neg.of_le (hcont.comp_aestronglyMeasurable W.profile_memLp.neg.aestronglyMeasurable)
      (Eventually.of_forall fun t =>
        (FunctionSpaces.Internal.sourceMixedPositivePart_spec hn1 p ho (-(W.profile t))).2.2.2)
  have hd : HasDD2GraphDerivative p ho (-W.path) (-W.derivative) := by
    constructor
    intro v φ hφ hcφ hsφ
    have h := W.derivative_eq.test v φ hφ hcφ hsφ
    have e1 : (fun t : Time b c => inner ℝ ((-W.path).interior t) (sourceMixedInclusion p ho v) *
        deriv φ t.val) = fun t => -(inner ℝ (W.path.interior t) (sourceMixedInclusion p ho v) *
          deriv φ t.val) := by
      funext t
      change inner ℝ (-(W.path.interior t)) _ * _ = _
      rw [inner_neg_left, neg_mul]
    have e2 : (fun t : Time b c => (-W.derivative) t v * φ t.val) =
        fun t => -(W.derivative t v * φ t.val) := by
      funext t
      change (-(W.derivative t)) v * _ = _
      rw [neg_apply, neg_mul]
    rw [e1, e2, integral_neg, integral_neg, h]
  have hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p ho (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max ((-W.path).interior t x) 0 := by
    filter_upwards [W.profile_eq] with t ht
    have hneg : sourceMixedInclusion p ho (-(W.profile t)) = (-W.path).interior t := by
      rw [map_neg, ht]
      rfl
    have h1 := (FunctionSpaces.Internal.sourceMixedPositivePart_spec hn1 p ho (-(W.profile t))).1
    refine h1.trans (Eventually.of_forall fun x => ?_)
    change max ((sourceMixedInclusion p ho (-(W.profile t)) : Space n → ℝ) x) 0 = _
    rw [hneg]
  have hini : ∀ᵐ x ∂spatialMeasure D, (-W.path) (initialTime hbc) x ≤ 0 := by
    filter_upwards [Lp.coeFn_neg (W.path (initialTime hbc)), Lp.coeFn_zero ℝ 2 (spatialMeasure D)]
      with x hx h0
    change (-(W.path (initialTime hbc))) x ≤ 0
    rw [hx, Pi.neg_apply, hW0, h0, Pi.zero_apply, neg_zero]
  have hsign : ∀ᵐ t ∂timeMeasure b c, (-W.derivative) t (s t) ≤ 0 := by
    filter_upwards [hW, hq, hA, W.gradient_eq] with t hWt hqt hAt hgt
    obtain ⟨_, _, hbal⟩ := hWt (s t)
    simp only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero] at hbal
    have hspec := FunctionSpaces.Internal.sourceMixedPositivePart_spec hn1 p ho (-(W.profile t))
    have hflux : (∫ x in D, inner ℝ (A (x, t.val) (W.gradient (x, t.val)))
        ((s t).val.fst.val.snd x)) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hspec.2.2.1, Lp.coeFn_neg (W.profile t).val.fst.val.snd, hAt, hgt]
        with x hx hneg hAx hgx
      change inner ℝ (A (x, t.val) (W.gradient (x, t.val))) ((s t).val.fst.val.snd x) ≤ 0
      rw [hx]
      simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq]
      split_ifs
      · change inner ℝ _ ((-(W.profile t).val.fst.val.snd : Lp (HilbertVec n) p.q
          (spatialMeasure D)) x) ≤ 0
        rw [hneg, Pi.neg_apply, ← hgx, inner_neg_right, neg_nonpos]
        simpa only [hAx.1, sub_zero] using hAx.2 (W.gradient (x, t.val)) 0
      · rw [inner_zero_right]
    have hload : 0 ≤ ∫ x in D, q (x, t.val) * (s t).val.snd x := by
      apply integral_nonneg_of_ae
      filter_upwards [hqt, hspec.1] with x hqx hsx
      exact mul_nonneg hqx (hsx ▸ le_max_right _ _)
    change -(W.derivative t (s t)) ≤ 0
    linarith only [hbal, hflux, hload]
  have h := closed_order_of_sign_local ho hb hbc (-W.path) (-W.derivative) W.derivative_memLp.neg hd
    s hs hspos hsign hini
  intro t
  filter_upwards [h t, Lp.coeFn_neg (W.path t)] with x hx hneg
  change (-(W.path t)) x ≤ 0 at hx
  rw [hneg, Pi.neg_apply, neg_nonpos] at hx
  exact hx

set_option maxHeartbeats 4000000 in
/-- The zero-data evolution with the restricted load stays below a solution with the full
load whose initial section and Sobolev slices are nonnegative. -/
private theorem slab_upper_order (hn : 2 ≤ n) {ho : IsOpen D} (hb : Bornology.IsBounded D)
    (hbc : b < c) (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (W : Internal.CorrectionSlab p ho b c) (q f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hW : Internal.MixedSlabBalance W A 0 0 q 0) (hW0 : W.path (initialTime hbc) = 0)
    (P : HPath D b c) (z : Time b c → Sobolev p ho) (hz : MemLp z p.q (timeMeasure b c))
    (hzP : ∀ᵐ t ∂timeMeasure b c,
      ((z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (hzG : ∀ᵐ t ∂timeMeasure b c,
      (fun x => G (x, t.val)) =ᵐ[spatialMeasure D] ((z t).val.snd : Space n → HilbertVec n))
    (hznn : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ ((z t).val.fst : Space n → ℝ) x)
    (hP0 : ∀ᵐ x ∂spatialMeasure D, 0 ≤ (P (initialTime hbc) : Space n → ℝ) x)
    (e : Time b c → DirichletDual hn p ho hb) (he : MemLp e p.dual.q (timeMeasure b c))
    (hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp' P e)
    (heraw : ∀ᵐ t ∂timeMeasure b c, ∀ v : DirichletSpace hn p ho hb,
      e t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D))
    (hfs : ∀ᵐ t ∂timeMeasure b c, MemLp (fun x => f (x, t.val)) p.dual.q (spatialMeasure D))
    (hJs : ∀ᵐ t ∂timeMeasure b c,
      MemLp (fun x => A (x, t.val) (G (x, t.val))) p.dual.q (spatialMeasure D))
    (hqf : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, q (x, t.val) ≤ f (x, t.val))
    (hA : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, A (x, t.val) 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A (x, t.val) ξ - A (x, t.val) η) (ξ - η)) :
    ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D,
      (W.path t : Space n → ℝ) x ≤ (P t : Space n → ℝ) x := by
  classical
  let J := mixedGraphToDirichlet hn p ho hb
  let eu : Time b c → StrongDual ℝ (MixedGraph p ho) := fun t => (e t).comp J
  have heu : MemLp eu p.dual.q (timeMeasure b c) := memLp_precompose_dual' J he
  have hderu : HasDD2GraphDerivative p ho P eu := by
    constructor
    intro v θ hθ hcθ hsθ
    have hJ : FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (J v) =
        sourceMixedInclusion p ho v := by
      apply Lp.ext
      exact (DirichletSpace.toValueLp_ae hp' (J v)).trans v.property
    simpa only [eu, ContinuousLinearMap.comp_apply, hJ] using hder (J v) θ hθ hcθ hsθ
  let d : HPath D b c := W.path - P
  let E : Time b c → StrongDual ℝ (MixedGraph p ho) := W.derivative - eu
  have hE : MemLp E p.dual.q (timeMeasure b c) := W.derivative_memLp.sub heu
  have hd : HasDD2GraphDerivative p ho d E :=
    dd2_graphDerivative_sub p ho W.path P W.derivative eu W.derivative_memLp heu
      W.derivative_eq hderu
  let Y : Time b c → Sobolev p ho := fun t =>
    if ∀ᵐ x ∂spatialMeasure D, 0 ≤ ((z t).val.fst : Space n → ℝ) x then z t else 0
  have hYz : ∀ᵐ t ∂timeMeasure b c, Y t = z t := by
    filter_upwards [hznn] with t ht
    exact if_pos ht
  have hYnn (t : Time b c) : ∀ᵐ x ∂spatialMeasure D, 0 ≤ ((Y t).val.fst : Space n → ℝ) x := by
    by_cases h : ∀ᵐ x ∂spatialMeasure D, 0 ≤ ((z t).val.fst : Space n → ℝ) x
    · simpa only [Y, if_pos h] using h
    · simp only [Y, if_neg h]
      filter_upwards [Lp.coeFn_zero ℝ p.q (spatialMeasure D)] with x hx
      change 0 ≤ ((0 : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ) x
      rw [hx]
      exact le_rfl
  let V : Time b c → Sobolev p ho := fun t =>
    FunctionSpaces.Internal.sourceMixedGraphToSobolev p ho (W.profile t) - Y t
  have hsrc (w : MixedGraph p ho) :
      (FunctionSpaces.Internal.sourceMixedGraphToSobolev p ho w).val = w.val.fst.val := rfl
  have hmem (t : Time b c) :
      positivePartClass (V t) ∈ FunctionSpaces.Internal.zeroTraceSubspace p ho :=
    Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace (Y t) _ (hYnn t)
      (by exact (W.profile t).val.fst.property)
  let Z : Time b c → ZeroTraceClass p ho := fun t => ⟨(positivePartClass (V t)).val, hmem t⟩
  let good : Time b c → Prop := fun t =>
    ((Z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (Lp.posPart (d.interior t) : Space n → ℝ)
  let s : Time b c → MixedGraph p ho := fun t =>
    if h : good t then ⟨WithLp.toLp 1 (Z t, Lp.posPart (d.interior t)), h⟩ else 0
  have hVfst (t : Time b c) (hyt : Y t = z t) :
      ((V t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => ((W.profile t).val.fst.val.fst : Space n → ℝ) x - ((z t).val.fst : Space n → ℝ) x := by
    change (((FunctionSpaces.Internal.sourceMixedGraphToSobolev p ho (W.profile t)).val.fst -
      (Y t).val.fst : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hyt, hsrc]
    exact Lp.coeFn_sub _ _
  have hVsnd (t : Time b c) (hyt : Y t = z t) :
      ((V t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => ((W.profile t).val.fst.val.snd : Space n → HilbertVec n) x -
          ((z t).val.snd : Space n → HilbertVec n) x := by
    change (((FunctionSpaces.Internal.sourceMixedGraphToSobolev p ho (W.profile t)).val.snd -
      (Y t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) : Space n → HilbertVec n)
        =ᵐ[spatialMeasure D] _
    rw [hyt, hsrc]
    exact Lp.coeFn_sub _ _
  have hgood : ∀ᵐ t ∂timeMeasure b c, good t := by
    filter_upwards [W.profile_eq, hzP, hYz] with t hpt hzt hyt
    have hWp : ((W.profile t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (W.path.interior t : Space n → ℝ) := by
      rw [← hpt]
      exact (W.profile t).property
    change ((positivePartClass (V t)).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] _
    filter_upwards [positivePartClass_value_ae (V t), hVfst t hyt, hWp, hzt,
      Lp.coeFn_posPart (d.interior t), Lp.coeFn_sub (W.path.interior t) (P.interior t)]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h5, h2]
    change max _ 0 = max ((W.path.interior t - P.interior t : ValueLp D) x) 0
    rw [h6, Pi.sub_apply, h3, h4]
  have hst (t : Time b c) (ht : good t) :
      (s t).val = WithLp.toLp 1 (Z t, Lp.posPart (d.interior t)) := by
    simp only [s, dif_pos ht]
  have hVm : MemLp V p.q (timeMeasure b c) :=
    ((FunctionSpaces.Internal.sourceMixedGraphToSobolev p ho).comp_memLp' W.profile_memLp).sub
      (hz.ae_eq (hYz.mono fun t ht => ht.symm))
  have hZm : AEStronglyMeasurable Z (timeMeasure b c) := by
    apply (Topology.IsEmbedding.subtypeVal).aestronglyMeasurable_comp_iff.mp
    exact (continuous_subtype_val.comp continuous_positivePartClass).comp_aestronglyMeasurable
      hVm.aestronglyMeasurable
  have hdm : MemLp (fun t => d.interior t) p.q (timeMeasure b c) :=
    MemLp.of_bound d.continuous_interior.aestronglyMeasurable ‖d‖
      (Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm d (Time.toClosed t))
  have hposm : AEStronglyMeasurable (fun t => Lp.posPart (d.interior t)) (timeMeasure b c) :=
    Lp.continuous_posPart.comp_aestronglyMeasurable hdm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun t => WithLp.toLp 1 (Z t, Lp.posPart (d.interior t)))
      (timeMeasure b c) :=
    (WithLp.homeomorphProd 1 _ _).symm.continuous.comp_aestronglyMeasurable (hZm.prodMk hposm)
  have hsm : AEStronglyMeasurable s (timeMeasure b c) := by
    apply (Topology.IsEmbedding.subtypeVal).aestronglyMeasurable_comp_iff.mp
    refine hgm.congr ?_
    filter_upwards [hgood] with t ht
    exact (hst t ht).symm
  have hs : MemLp s p.q (timeMeasure b c) := by
    refine (hVm.norm.add hdm.norm).of_le hsm (Eventually.of_forall fun t => ?_)
    change ‖s t‖ ≤ ‖‖V t‖ + ‖d.interior t‖‖
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases ht : good t
    · rw [FunctionSpaces.Internal.sourceMixedGraph_norm, hst t ht]
      exact add_le_add (positive_part_class_norm_le' (V t)) (pos_part_norm_le' _)
    · have h0 : s t = 0 := dif_neg ht
      rw [FunctionSpaces.Internal.sourceMixedGraph_norm, h0]
      change ‖(0 : ZeroTraceClass p ho)‖ + ‖(0 : ValueLp D)‖ ≤ _
      rw [norm_zero, norm_zero, zero_add]
      positivity
  have hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p ho (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => max (d.interior t x) 0 := by
    filter_upwards [hgood] with t ht
    have h : sourceMixedInclusion p ho (s t) = Lp.posPart (d.interior t) := by
      change (s t).val.snd = _
      rw [hst t ht]
      rfl
    rw [h]
    exact Lp.coeFn_posPart _
  have hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hbc) x ≤ 0 := by
    filter_upwards [hP0, Lp.coeFn_sub (W.path (initialTime hbc)) (P (initialTime hbc)),
      Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x h0 hsub hz0
    change (W.path (initialTime hbc) - P (initialTime hbc) : ValueLp D) x ≤ 0
    rw [hsub, Pi.sub_apply, hW0, hz0, Pi.zero_apply]
    linarith only [h0]
  have hsign : ∀ᵐ t ∂timeMeasure b c, E t (s t) ≤ 0 := by
    filter_upwards [hW, heraw, hgood, hYz, hzG, W.gradient_eq, hfs, hJs, hqf, hA, hspos]
      with t hWt het ht hyt hzg hwg hft hJt hqt hAt hpt
    obtain ⟨hI, hqI, hbal⟩ := hWt (s t)
    simp only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero] at hI hbal
    have hu : eu t (s t) = (∫ x, f (x, t.val) * (s t).val.fst.val.fst x ∂spatialMeasure D) -
        ∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) ((s t).val.fst.val.snd x) ∂spatialMeasure D :=
      het (J (s t))
    have hsZ : (s t).val.fst = Z t := by
      rw [hst t ht]
      rfl
    have hfI : Integrable (fun x => f (x, t.val) * (s t).val.fst.val.fst x) (spatialMeasure D) := by
      have := p.holder_conjugate
      exact hft.integrable_mul (Lp.memLp _)
    have hGI : Integrable (fun x => inner ℝ (A (x, t.val) (G (x, t.val)))
        ((s t).val.fst.val.snd x)) (spatialMeasure D) :=
      Analysis.Internal.integrable_dual_inner p hJt (Lp.memLp _)
    have hload : (∫ x in D, q (x, t.val) * (s t).val.snd x) ≤
        ∫ x, f (x, t.val) * (s t).val.fst.val.fst x ∂spatialMeasure D := by
      refine integral_mono_ae hqI hfI ?_
      filter_upwards [hqt, hpt, (s t).property] with x hqx hpx hcx
      change q (x, t.val) * (s t).val.snd x ≤ f (x, t.val) * (s t).val.fst.val.fst x
      rw [hcx]
      exact mul_le_mul_of_nonneg_right hqx (hpx ▸ le_max_right _ _)
    have hflux : (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) ((s t).val.fst.val.snd x)
        ∂spatialMeasure D) ≤
        ∫ x in D, inner ℝ (A (x, t.val) (W.gradient (x, t.val))) ((s t).val.fst.val.snd x) := by
      refine integral_mono_ae hGI hI ?_
      have hgrad := positivePartClass_gradient_ae (V t)
      filter_upwards [hgrad, hVsnd t hyt, hzg, hwg, hAt] with x hgx hvx hzx hwx hAx
      change inner ℝ (A (x, t.val) (G (x, t.val))) (((s t).val.fst.val.snd : Space n → HilbertVec n) x) ≤
        inner ℝ (A (x, t.val) (W.gradient (x, t.val))) (((s t).val.fst.val.snd : Space n → HilbertVec n) x)
      rw [hsZ]
      change inner ℝ _ (((positivePartClass (V t)).val.snd : Space n → HilbertVec n) x) ≤
        inner ℝ _ (((positivePartClass (V t)).val.snd : Space n → HilbertVec n) x)
      rw [hgx]
      simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq]
      split_ifs
      · rw [hvx, ← hzx, ← hwx, ← sub_nonneg, ← inner_sub_left]
        exact hAx.2 _ _
      · rw [inner_zero_right, inner_zero_right]
    change W.derivative t (s t) - eu t (s t) ≤ 0
    rw [hu]
    linarith only [hbal, hload, hflux]
  have h := closed_order_of_sign_local ho hb hbc d E hE hd s hs hspos hsign hini
  intro t
  filter_upwards [h t, Lp.coeFn_sub (W.path t) (P t)] with x hx hsub
  change (W.path t - P t : ValueLp D) x ≤ 0 at hx
  rw [hsub, Pi.sub_apply, sub_nonpos] at hx
  exact hx

set_option linter.unusedVariables false in
/-- The restricted evolution lies between zero and the original solution, which is below its
height, on the restricted reference cylinder. -/
theorem restricted_evolution_order (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a) (Qref : ReferenceCylinder n) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Qref) u G f) (hub : ∀ᵐ z ∂volume.restrict (cylinder Qref), u z ∈ Icc 0 a) (hf : ∀ᵐ z ∂volume.restrict (cylinder Qref), 0 ≤ f z) (d : CapacityDatum n) (haD : d.height = a) (hsub : cylinder d.toReferenceCylinder ⊆ cylinder Qref) (henergy : HasEnergyOn p Qref.domain.carrier Qref.bottom Qref.top u G) (W : Internal.CorrectionSlab p d.domain.isOpen d.bottom d.top) (hw : Internal.MixedSlabBalance W A 0 0 (d.compactSet.indicator f) 0 ∧ _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder d.toReferenceCylinder) W.value W.gradient (d.compactSet.indicator f) ∧ HasZeroLateralProfile p d.domain (Ioo d.bottom d.top) W.value W.gradient ∧ W.path (initialTime d.bottom_lt_top) = 0) : ∀ᵐ z ∂volume.restrict (cylinder d.toReferenceCylinder), 0 ≤ W.value z ∧ W.value z ≤ u z ∧ u z ≤ a := by
  let D := d.domain.carrier
  let b := d.bottom
  let c := d.top
  have ho : IsOpen D := d.domain.isOpen
  have hb : Bornology.IsBounded D := d.domain.isBounded
  have hbc : b < c := d.bottom_lt_top
  let q := d.compactSet.indicator f
  have hμ : cylinderMeasure D b c = volume.restrict (cylinder d.toReferenceCylinder) :=
    cylinder_measure_reference d.toReferenceCylinder
  have hm := Measure.restrict_mono hsub (le_refl volume)
  have hμle : cylinderMeasure D b c ≤ volume := by
    rw [hμ]
    exact Measure.restrict_le_self
  obtain ⟨P, z, e, hpE, hfull, hPI, hznn, he, heraw⟩ := restricted_comparison_data hn p hp ν Λ ν₁
    A a ha Qref u f G hu hub hf d haD hsub henergy
  obtain ⟨hbal, -, -, hW0⟩ := hw
  have hne : (D ×ˢ Ioo b c).Nonempty :=
    d.domain.isConnected.nonempty.prod (nonempty_Ioo.mpr hbc)
  have ⟨hDsub, htsub⟩ := (prod_subset_prod_iff' hne).mp hsub
  have hE := HasEnergyOn.Internal.restrict henergy hDsub htsub
  have hAraw : ∀ᵐ y ∂cylinderMeasure D b c, A y 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A y ξ - A y η) (ξ - η) := by
    have hA : IsPStructure p ν Λ A := inferInstance
    refine ae_mono hμle ?_
    filter_upwards [ae_flux_zero p (ν := ν) (Λ := Λ) A, hA.strictMono] with y h0 hy
    refine ⟨h0, fun ξ η => ?_⟩
    by_cases hξη : ξ = η
    · rw [hξη, sub_self, sub_self, inner_zero_right]
    · exact (hy ξ η hξη).le
  have hAt : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, A (x, t.val) 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A (x, t.val) ξ - A (x, t.val) η) (ξ - η) :=
    ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hAraw)
  have hfc : ∀ᵐ y ∂cylinderMeasure D b c, 0 ≤ q y ∧ q y ≤ f y := by
    rw [hμ]
    filter_upwards [ae_mono hm hf] with y hy
    by_cases hK : y ∈ d.compactSet
    · simp only [q, indicator_of_mem hK]
      exact ⟨hy, le_rfl⟩
    · simp only [q, indicator_of_notMem hK]
      exact ⟨le_rfl, hy⟩
  have hqt : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ q (x, t.val) ∧ q (x, t.val) ≤ f (x, t.val) :=
    ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfc)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  have hfm : MemLp f p.dual.q (cylinderMeasure D b c) := by
    have h : MemLp f ∞ (cylinderMeasure D b c) := by
      rw [hμ]
      exact hu.1.source_memLp.mono_measure hm
    exact h.mono_exponent le_top
  have hfs : ∀ᵐ t ∂timeMeasure b c, MemLp (fun x => f (x, t.val)) p.dual.q (spatialMeasure D) :=
    ae_timeMeasure_iff.mpr (Analysis.Internal.ae_memLp_sections p.dual hfm)
  have hJ : MemLp (fun y => A y (G y)) p.dual.q (cylinderMeasure D b c) :=
    memLp_flux p (ν := ν) (Λ := Λ) A hμle hE.gradient_memLp
  have hJs : ∀ᵐ t ∂timeMeasure b c,
      MemLp (fun x => A (x, t.val) (G (x, t.val))) p.dual.q (spatialMeasure D) :=
    ae_timeMeasure_iff.mpr (Analysis.Internal.ae_memLp_sections p.dual hJ)
  have hlow := slab_lower_order (by omega) hb hbc W q hbal hW0
    (hqt.mono fun t ht => ht.mono fun x hx => hx.1) hAt
  have hup := slab_upper_order hn hb hbc ((isEnergyExponent_iff n p).mp hpE) W q f G hbal hW0
    P z hfull.full.1 hfull.full.2.2.1 (hfull.slices.mono fun t ht => ht.2) hznn
    ((hPI (initialTime hbc)).mono fun x hx => hx.1) e he hfull.full.2.2.2 heraw hfs hJs
    (hqt.mono fun t ht => ht.mono fun x hx => hx.2) hAt
  have hlowRaw : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      (fun _ : Space n × ℝ => (0 : ℝ)) (x, t.val) ≤ W.value (x, t.val) := by
    filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, hlow (Time.toClosed t)] with x h1 h2
    rw [h1]
    exact h2
  have hupRaw : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      W.value (x, t.val) ≤ u (x, t.val) := by
    filter_upwards [W.value_eq, hfull.slices] with t ht hut
    filter_upwards [ht, hut.1, hup (Time.toClosed t)] with x h1 h2 h3
    rw [h1, h2]
    exact h3
  have h1 := raw_order_of_sections_local aestronglyMeasurable_const
    W.energy.value_memLp.aestronglyMeasurable (ae_timeMeasure_iff.mp hlowRaw)
  have h2 := raw_order_of_sections_local W.energy.value_memLp.aestronglyMeasurable
    hE.value_memLp.aestronglyMeasurable (ae_timeMeasure_iff.mp hupRaw)
  rw [← hμ]
  have h3 : ∀ᵐ y ∂cylinderMeasure D b c, u y ∈ Icc 0 a := by
    rw [hμ]
    exact ae_mono hm hub
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact ⟨hy1, hy2, hy3.2⟩

end OrderedTraces


open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff memLp_timeMeasure_iff)
open FunctionSpaces.Evolution (initialTime terminalTime timeSliceMeasure timeSliceMeasure_initialTime_terminalTime)
open FunctionSpaces (ZeroTraceClass)
open FunctionSpaces.Internal.Replacement.Order
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative dd2_graphDerivative_sub source_orderedLift_positivePart_graph_export)
open Analysis.Internal.Analysis (constantThreshold coeFn_constantThreshold)

open Equation.LocalEnergy.Weak.Trace (restrictPath timeWindowInclusion)
open FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp)

private theorem restriction_memLp {E : Type*} [NormedAddCommGroup E]
    {l r b c : ℝ} (hl : b ≤ l) (hr : r ≤ c)
    {q : ℝ≥0∞} {F : Time b c → E} (hF : MemLp F q (timeMeasure b c)) :
    MemLp (fun t => F (timeWindowInclusion hl hr t)) q (timeMeasure l r) := by
  have hi := continuous_timeWindowInclusion hl hr
  have hm := map_timeWindowInclusion hl hr
  apply (memLp_map_measure_iff ?_ hi.measurable.aemeasurable).mp
  · rw [hm]
    exact hF.mono_measure Measure.restrict_le_self
  · rw [hm]
    exact hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self

/-- A time-window restriction preserves the distributional derivative on compact tests. -/
private theorem restricted_graph_derivative {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {l r b c : ℝ} (hl : b ≤ l) (hr : r ≤ c)
    (P : HPath D b c) (E : Time b c → StrongDual ℝ (MixedGraph p ho))
    (h : HasDD2GraphDerivative p ho P E) :
    HasDD2GraphDerivative p ho (restrictPath P hl hr)
      (fun t => E (timeWindowInclusion hl hr t)) := by
  classical
  constructor
  intro v φ hφ hc hs
  have hsub : Ioo l r ⊆ Ioo b c :=
    fun _ ht => ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩
  let X (s : ℝ) : ValueLp D := if ht : s ∈ Ioo b c then P.interior ⟨s, ht⟩ else 0
  let Y (s : ℝ) : ℝ := if ht : s ∈ Ioo b c then E ⟨s, ht⟩ v else 0
  let F (s : ℝ) := inner ℝ (X s) (sourceMixedInclusion p ho v) * deriv φ s
  let G (s : ℝ) := Y s * φ s
  have hI {a d : ℝ} (had : Ioo a d ⊆ Ioo b c) :
      (∫ t : Time a d, F t.val ∂timeMeasure a d) =
          ∫ t : Time a d, inner ℝ (P.interior ⟨t.val, had t.property⟩)
            (sourceMixedInclusion p ho v) * deriv φ t.val ∂timeMeasure a d := by
    apply integral_congr_ae
    exact ae_of_all _ fun t => by simp only [F, X, dif_pos (had t.property)]
  have hJ {a d : ℝ} (had : Ioo a d ⊆ Ioo b c) :
      (∫ t : Time a d, G t.val ∂timeMeasure a d) =
          ∫ t : Time a d, E ⟨t.val, had t.property⟩ v * φ t.val ∂timeMeasure a d := by
    apply integral_congr_ae
    exact ae_of_all _ fun t => by simp only [G, Y, dif_pos (had t.property)]
  have hF : (∫ t in Ioo l r, F t) = ∫ t in Ioo b c, F t := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    intro t ht
    have hz : deriv φ t = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm => ht.2 (hs (tsupport_deriv_subset hm)))
    simp only [F, hz, mul_zero]
  have hG : (∫ t in Ioo l r, G t) = ∫ t in Ioo b c, G t := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    intro t ht
    have hz : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht.2 (hs hm))
    simp only [G, hz, mul_zero]
  change (∫ t : Time l r, inner ℝ (P.interior ⟨t.val, hsub t.property⟩) _ *
      deriv φ t.val ∂timeMeasure l r) =
    -(∫ t : Time l r, E ⟨t.val, hsub t.property⟩ v * φ t.val ∂timeMeasure l r)
  calc
    _ = ∫ t in Ioo l r, F t := by rw [← hI hsub, integral_timeMeasure_comp]
    _ = ∫ t in Ioo b c, F t := hF
    _ = -(∫ t in Ioo b c, G t) := by
      rw [← integral_timeMeasure_comp F, ← integral_timeMeasure_comp G, hI (Subset.rfl),
        hJ (Subset.rfl)]
      exact h.test v φ hφ hc (hs.trans hsub)
    _ = _ := by rw [← hG, ← integral_timeMeasure_comp G, hJ hsub]

private def restrictCorrectionSlab_local {p : Exponent} {D : Set (Space n)} {ho : IsOpen D}
    {l r b c : ℝ} (hl : b ≤ l) (hr : r ≤ c)
    (W : Internal.CorrectionSlab p ho b c) : Internal.CorrectionSlab p ho l r :=
  let i := timeWindowInclusion hl hr
  let hae := (quasiMeasurePreserving_timeWindowInclusion hl hr)
  { value := W.value
    gradient := W.gradient
    path := restrictPath W.path hl hr
    profile := fun t => W.profile (i t)
    derivative := fun t => W.derivative (i t)
    profile_memLp := restriction_memLp hl hr W.profile_memLp
    derivative_memLp := restriction_memLp hl hr W.derivative_memLp
    energy := HasEnergyOn.Internal.restrict W.energy Subset.rfl
      (fun _ ht => ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩)
    derivative_eq := restricted_graph_derivative hl hr W.path W.derivative W.derivative_eq
    profile_eq := hae.ae W.profile_eq
    value_eq := hae.ae W.value_eq
    gradient_eq := hae.ae W.gradient_eq }

abbrev _root_.PParabolic.Coefficient.Internal.restrictCorrectionSlab {p : Exponent} {D : Set (Space n)} {ho : IsOpen D}
    {l r b c : ℝ} (hl : b ≤ l) (hr : r ≤ c)
    (W : Internal.CorrectionSlab p ho b c) : Internal.CorrectionSlab p ho l r :=
  let i := timeWindowInclusion hl hr
  { value := W.value
    gradient := W.gradient
    path := restrictPath W.path hl hr
    profile := fun t => W.profile (i t)
    derivative := fun t => W.derivative (i t)
    profile_memLp := by exact restriction_memLp hl hr W.profile_memLp
    derivative_memLp := by exact restriction_memLp hl hr W.derivative_memLp
    energy := by
      exact HasEnergyOn.Internal.restrict W.energy Subset.rfl
        (fun _ ht => ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩)
    derivative_eq := by exact restricted_graph_derivative hl hr W.path W.derivative W.derivative_eq
    profile_eq := by exact (quasiMeasurePreserving_timeWindowInclusion hl hr).ae W.profile_eq
    value_eq := by exact (quasiMeasurePreserving_timeWindowInclusion hl hr).ae W.value_eq
    gradient_eq := by exact (quasiMeasurePreserving_timeWindowInclusion hl hr).ae W.gradient_eq }

private theorem restrict_correction_slab_balance {p : Exponent} {D : Set (Space n)} {ho : IsOpen D}
    {l r b c : ℝ} (hl : b ≤ l) (hr : r ≤ c)
    {W : Internal.CorrectionSlab p ho b c} {A : StructureOperator n} {q : Space n × ℝ → ℝ}
    (hW : Internal.MixedSlabBalance W A 0 0 q 0) :
    Internal.MixedSlabBalance (restrictCorrectionSlab_local hl hr W) A 0 0 q 0 :=
  (quasiMeasurePreserving_timeWindowInclusion hl hr).ae hW

theorem _root_.PParabolic.Coefficient.Internal.restrictCorrectionSlab_balance {p : Exponent} {D : Set (Space n)} {ho : IsOpen D}
    {l r b c : ℝ} (hl : b ≤ l) (hr : r ≤ c)
    {W : Internal.CorrectionSlab p ho b c} {A : StructureOperator n} {q : Space n × ℝ → ℝ}
    (hW : Internal.MixedSlabBalance W A 0 0 q 0) :
    Internal.MixedSlabBalance (Internal.restrictCorrectionSlab hl hr W) A 0 0 q 0 :=
  restrict_correction_slab_balance hl hr hW

private theorem mixed_path_energy {p : Exponent} {D : Set (Space n)} {ho : IsOpen D}
    {b c : ℝ} (hbc : b < c)
    (P : HPath D b c) (S : Time b c → MixedGraph p ho)
    (E : Time b c → StrongDual ℝ (MixedGraph p ho))
    (hS : MemLp S p.q (timeMeasure b c)) (hE : MemLp E p.dual.q (timeMeasure b c))
    (hrep : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p ho (S t) = P.interior t)
    (hd : HasDD2GraphDerivative p ho P E) (t : ClosedTime b c) :
    (1/2 : ℝ) * ‖P t‖^2 - (1/2 : ℝ) * ‖P (initialTime hbc)‖^2 =
      ∫ τ, E τ (S τ) ∂timeSliceMeasure (initialTime hbc) t := by
  obtain ⟨H, rfl⟩ : ∃ H, c = b + H := ⟨c - b, by ring⟩
  have hH : 0 < H := by linarith
  have h := Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product p ho hH S S P P E E hS hS hE hE hrep hrep hd hd
    (initialTime hbc) t t.property.1
  simp only [real_inner_self_eq_norm_sq] at h
  linarith only [h]

private theorem joint_eq_of_sections {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableEq E]
    {D : Set (Space n)} {I : Set ℝ} {F G : Space n × ℝ → E}
    (hF : AEStronglyMeasurable F ((spatialMeasure D).prod (volume.restrict I)))
    (hG : AEStronglyMeasurable G ((spatialMeasure D).prod (volume.restrict I)))
    (h : ∀ᵐ t ∂volume.restrict I, (fun x => F (x,t)) =ᵐ[spatialMeasure D] fun x => G (x,t)) :
    F =ᵐ[(spatialMeasure D).prod (volume.restrict I)] G := by
  let μ := (spatialMeasure D).prod (volume.restrict I)
  have he : MeasurableSet {z | hF.mk F z = hG.mk G z} :=
    measurableSet_eq_fun hF.stronglyMeasurable_mk.measurable hG.stronglyMeasurable_mk.measurable
  have hm : ∀ᵐ z ∂μ, hF.mk F z = hG.mk G z := by
    refine (Measure.ae_prod_iff_ae_ae he).mpr ((Measure.ae_ae_comm he).mpr ?_)
    have sections {f g : Space n × ℝ → E} (heq : f =ᵐ[μ] g) :
        ∀ᵐ t ∂volume.restrict I, (fun x => f (x,t)) =ᵐ[spatialMeasure D] fun x => g (x,t) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := volume.restrict I)
          (ν := spatialMeasure D)).quasiMeasurePreserving.ae heq)
    filter_upwards [h, sections hF.ae_eq_mk, sections hG.ae_eq_mk] with t ht hFt hGt
    exact hFt.symm.trans (ht.trans hGt)
  change hF.mk F =ᵐ[μ] hG.mk G at hm
  exact hF.ae_eq_mk.trans (hm.trans hG.ae_eq_mk.symm)

private theorem field_mono_sections_local {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [hA : IsPStructure p ν Λ A] {D : Set (Space n)} {b c : ℝ} :
    ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, A (x, t.val) 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A (x, t.val) ξ - A (x, t.val) η) (ξ - η) := by
  have hm : ∀ᵐ z ∂cylinderMeasure D b c, A z 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A z ξ - A z η) (ξ - η) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    apply ae_mono Measure.restrict_le_self
    filter_upwards [ae_flux_zero p (ν := ν) (Λ := Λ) A, hA.strictMono] with y h0 hy
    refine ⟨h0, fun ξ η => ?_⟩
    by_cases h : ξ = η
    · simp only [h, sub_self, inner_zero_right, le_refl]
    · exact (hy ξ η h).le
  exact ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hm)

theorem _root_.PParabolic.Coefficient.Internal.field_mono_sections {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [hA : IsPStructure p ν Λ A] {D : Set (Space n)} {b c : ℝ} :
    ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, A (x, t.val) 0 = 0 ∧
      ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A (x, t.val) ξ - A (x, t.val) η) (ξ - η) :=
  field_mono_sections_local (p := p) (ν := ν) (Λ := Λ) (A := A) (D := D) (b := b) (c := c)

/-- The difference energy identifies the paths and both raw fields on a common slab. -/
private theorem matching_mixed_slabs_local {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {D : Set (Space n)} {ho : IsOpen D} {b c : ℝ}
    (hbc : b < c) {q : Space n × ℝ → ℝ} (U V : Internal.CorrectionSlab p ho b c)
    (hU : Internal.MixedSlabBalance U A 0 0 q 0)
    (hV : Internal.MixedSlabBalance V A 0 0 q 0)
    (h0 : U.path (initialTime hbc) = V.path (initialTime hbc)) :
    U.path = V.path ∧ U.value =ᵐ[cylinderMeasure D b c] V.value ∧
      U.gradient =ᵐ[cylinderMeasure D b c] V.gradient := by
  let Z := U.path - V.path
  let S := U.profile - V.profile
  let e := U.derivative - V.derivative
  have hS := U.profile_memLp.sub V.profile_memLp
  have he := U.derivative_memLp.sub V.derivative_memLp
  have hd := dd2_graphDerivative_sub p ho U.path V.path U.derivative V.derivative
    U.derivative_memLp V.derivative_memLp U.derivative_eq V.derivative_eq
  have hrep : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p ho (S t) = Z.interior t := by
    filter_upwards [U.profile_eq, V.profile_eq] with t hu hv
    change sourceMixedInclusion p ho (U.profile t - V.profile t) = U.path.interior t - V.path.interior t
    rw [map_sub, hu, hv]
  have hsign : ∀ᵐ t ∂timeMeasure b c, e t (S t) ≤ 0 := by
    filter_upwards [hU, hV, U.gradient_eq, V.gradient_eq,
      field_mono_sections_local (p := p) (ν := ν) (Λ := Λ) (A := A) (D := D) (b := b) (c := c)]
      with t hut hvt hug hvg hAt
    obtain ⟨hUI, _, hu⟩ := hut (S t)
    obtain ⟨hVI, _, hv⟩ := hvt (S t)
    simp only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero] at hUI hVI hu hv
    have hg : (∫ x in D, inner ℝ (A (x,t.val) (V.gradient (x,t.val)))
          ((S t).val.fst.val.snd x)) ≤
        ∫ x in D, inner ℝ (A (x,t.val) (U.gradient (x,t.val))) ((S t).val.fst.val.snd x) := by
      apply integral_mono_ae hVI hUI
      filter_upwards [hug, hvg, hAt, Lp.coeFn_sub (U.profile t).val.fst.val.snd
        (V.profile t).val.fst.val.snd] with x hx hy ha hs
      change inner ℝ _ (((U.profile t).val.fst.val.snd - (V.profile t).val.fst.val.snd) x) ≤
        inner ℝ _ (((U.profile t).val.fst.val.snd - (V.profile t).val.fst.val.snd) x)
      rw [hs, Pi.sub_apply, ← hx, ← hy, ← sub_nonneg, ← inner_sub_left]
      exact ha.2 _ _
    change U.derivative t (S t) - V.derivative t (S t) ≤ 0
    linarith only [hu, hv, hg]
  have hP : U.path = V.path := by
    ext t : 1
    have h := mixed_path_energy hbc Z S e hS he hrep hd t
    have hi : Z (initialTime hbc) = 0 := sub_eq_zero.mpr h0
    have hle := integral_nonpos_of_ae
      (ae_mono (show timeSliceMeasure (initialTime hbc) t ≤ timeMeasure b c
        from Measure.restrict_le_self) hsign)
    rw [hi, norm_zero] at h
    have hz : ‖Z t‖ = 0 := by nlinarith only [h, hle, sq_nonneg ‖Z t‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hv : ∀ᵐ t ∂timeMeasure b c, (fun x => U.value (x,t.val)) =ᵐ[spatialMeasure D]
      fun x => V.value (x,t.val) := by
    filter_upwards [U.value_eq, V.value_eq] with t hu hv
    exact hu.trans ((hP ▸ hv).symm)
  have hg : ∀ᵐ t ∂timeMeasure b c, (fun x => U.gradient (x,t.val)) =ᵐ[spatialMeasure D]
      fun x => V.gradient (x,t.val) := by
    filter_upwards [U.profile_eq, V.profile_eq, U.gradient_eq, V.gradient_eq] with t hu hv hgu hgv
    have hh : (U.profile t).val.fst = (V.profile t).val.fst := by
      apply ZeroTraceClass.value_injective p ho
      have hUv : ((U.profile t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
          (sourceMixedInclusion p ho (U.profile t) : Space n → ℝ) := (U.profile t).property
      have hVv : ((V.profile t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
          (sourceMixedInclusion p ho (V.profile t) : Space n → ℝ) := (V.profile t).property
      rw [hu] at hUv
      rw [hv, ← hP] at hVv
      exact Lp.ext (hUv.trans hVv.symm)
    rw [hh] at hgu
    exact hgu.trans hgv.symm
  exact ⟨hP, joint_eq_of_sections U.energy.value_memLp.aestronglyMeasurable
    V.energy.value_memLp.aestronglyMeasurable (ae_timeMeasure_iff.mp hv),
    joint_eq_of_sections U.energy.gradient_memLp.aestronglyMeasurable
      V.energy.gradient_memLp.aestronglyMeasurable (ae_timeMeasure_iff.mp hg)⟩

theorem _root_.PParabolic.Coefficient.Internal.matching_mixed_slabs {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {D : Set (Space n)} {ho : IsOpen D} {b c : ℝ}
    (hbc : b < c) {q : Space n × ℝ → ℝ} (U V : Internal.CorrectionSlab p ho b c)
    (hU : Internal.MixedSlabBalance U A 0 0 q 0)
    (hV : Internal.MixedSlabBalance V A 0 0 q 0)
    (h0 : U.path (initialTime hbc) = V.path (initialTime hbc)) :
    U.path = V.path ∧ U.value =ᵐ[cylinderMeasure D b c] V.value ∧
      U.gradient =ᵐ[cylinderMeasure D b c] V.gradient :=
  matching_mixed_slabs_local (ν := ν) (Λ := Λ) hbc U V hU hV h0

section HomogeneousCap

variable {p : Exponent} {A : StructureOperator n} {D : Set (Space n)}
variable {a b : ℝ} {ho : IsOpen D}

private theorem constant_reference_graph_derivative (hab : a < b) (k : ValueLp D) :
    HasDD2GraphDerivative p ho (ContinuousMap.const (ClosedTime a b) k) 0 := by
  constructor
  intro ψ η hη hc hs
  have hi := intervalIntegral.integral_deriv_eq_sub
    (a := a) (b := b) (fun x _ => hη.differentiable (by simp) x)
    ((hη.continuous_deriv (by simp)).intervalIntegrable a b)
  have ha : η a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
  have hb : η b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
  rw [ha, hb, sub_self, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hi
  change (∫ t : Time a b, inner ℝ k (sourceMixedInclusion p ho ψ) * deriv η t.val
    ∂timeMeasure a b) = -(∫ t : Time a b, (0 : StrongDual ℝ (MixedGraph p ho)) ψ * η t.val
    ∂timeMeasure a b)
  rw [integral_const_mul, integral_timeMeasure_comp (deriv η), hi]
  simp only [mul_zero, zero_apply, zero_mul, integral_zero, neg_zero]

set_option maxHeartbeats 800000 in
/-- A homogeneous zero-lateral evolution stays below each nonnegative constant
that bounds its incoming section. -/
private theorem homogeneous_slab_cap {ν Λ : ℝ} [hA : IsPStructure p ν Λ A]
    (hn : 1 ≤ n) (hb : Bornology.IsBounded D) (hab : a < b)
    (Z : HPath D a b) (S : Time a b → MixedGraph p ho) (hS : MemLp S p.q (timeMeasure a b))
    (hSZ : ∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p ho (S t) = Z.interior t)
    (e : Time a b → StrongDual ℝ (MixedGraph p ho)) (he : MemLp e p.dual.q (timeMeasure a b))
    (hder : HasDD2GraphDerivative p ho Z e)
    (hbal : ∀ᵐ t ∂timeMeasure a b, ∀ ψ : MixedGraph p ho,
      e t ψ + (∫ x in D, inner ℝ (A (x,t.val) ((S t).val.fst.val.snd x))
        (ψ.val.fst.val.snd x)) = 0)
    (k : ℝ) (hk : 0 ≤ k)
    (hinit : ∀ᵐ x ∂spatialMeasure D, Z (initialTime hab) x ≤ k) :
    ∀ t : ClosedTime a b, ∀ᵐ x ∂spatialMeasure D, Z t x ≤ k := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let K : HPath D a b := ContinuousMap.const _ (constantThreshold (-k))
  let F : Existence.Replacement.SmoothLifting D a b :=
    ⟨fun _ => -k, univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hK (t : ClosedTime a b) :
      (K t : Space n → ℝ) =ᵐ[spatialMeasure D] (fun _ => -k) :=
    coeFn_constantThreshold (-k)
  obtain ⟨s, _, hs, _, hsp, _, _, _⟩ :=
    source_orderedLift_positivePart_graph_export hn ho hb hab p F S hS
      (fun _ _ _ => neg_nonpos.mpr hk) K hK
  let d : HPath D a b := Z - (-K)
  have hKD : HasDD2GraphDerivative p ho (-K) 0 := by
    change HasDD2GraphDerivative p ho (ContinuousMap.const _ (-(constantThreshold (-k) : ValueLp D))) 0
    exact constant_reference_graph_derivative hab _
  have hzero : MemLp (0 : Time a b → StrongDual ℝ (MixedGraph p ho)) p.dual.q (timeMeasure a b) := by
    exact memLp_const 0
  have hd : HasDD2GraphDerivative p ho d e := by
    simpa only [sub_zero] using dd2_graphDerivative_sub p ho Z (-K) e 0 he hzero hder hKD
  have hdvals (t : ClosedTime a b) :
      (d t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => Z t x - k := by
    change ((Z t - -K t : ValueLp D) : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [sub_neg_eq_add]
    filter_upwards [Lp.coeFn_add (Z t) (K t), hK t] with x hx hx'
    rw [hx, Pi.add_apply, hx', sub_eq_add_neg]
  have hspos : ∀ᵐ t ∂timeMeasure a b,
      (sourceMixedInclusion p ho (s t) : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => max (d.interior t x) 0 := by
    filter_upwards [hSZ] with t ht
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hsp t, ht]
    have hde : d.interior t = Z.interior t + K.interior t := by
      change Z.interior t - -K.interior t = _
      exact sub_neg_eq_add _ _
    rw [hde]
    exact Lp.coeFn_posPart _
  have hstrict : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D,
      A (x,t.val) 0 = 0 ∧
        ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A (x,t.val) ξ - A (x,t.val) η) (ξ - η) := by
    have hm : ∀ᵐ z ∂cylinderMeasure D a b,
        A z 0 = 0 ∧ ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η) := by
      rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_mono Measure.restrict_le_self ((ae_flux_zero p (ν := ν) (Λ := Λ) A).and hA.strictMono)
    exact ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hm)
  let m : MemLp (fun _ : Space n => -k) p.q (spatialMeasure D) := memLp_const (-k)
  let l : FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (m.toLp _, 0)
  have hlval : (l.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => -k := m.coeFn_toLp
  have hlgrad : (l.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] 0 := Lp.coeFn_zero _ _ _
  have hl : l ∈ FunctionSpaces.Internal.sobolevGraph p ho := by
    apply FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := Equation.Internal.LocalEnergy.Weak.weakGradient_const D (-k)) hlval.symm
    intro i
    exact hlgrad.mono fun x hx => by simp [hx]
  have hsign : ∀ᵐ t ∂timeMeasure a b, e t (s t) ≤ 0 := by
    filter_upwards [hbal, hSZ, hspos, hstrict] with t ht hst hpos hm
    let U : Sobolev p ho := ZeroTraceClass.toSobolev p ho (S t).val.fst + ⟨l, hl⟩
    have hUval : (U.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (d.interior t : Space n → ℝ) := by
      have hmatch := (S t).property
      change ((S t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (sourceMixedInclusion p ho (S t) : Space n → ℝ) at hmatch
      rw [hst] at hmatch
      filter_upwards [Lp.coeFn_add (S t).val.fst.val.fst l.fst,
        hmatch, hlval, hdvals (Time.toClosed t)] with x hx h1 h2 h3
      change ((S t).val.fst.val.fst + l.fst) x = _
      change d.interior t x = Z.interior t x - k at h3
      rw [hx, Pi.add_apply, h1, h2, h3, sub_eq_add_neg]
    have hUgrad : (U.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        ((S t).val.fst.val.snd : Space n → HilbertVec n) := by
      filter_upwards [Lp.coeFn_add (S t).val.fst.val.snd l.snd, hlgrad] with x hx h0
      change ((S t).val.fst.val.snd + l.snd) x = _
      rw [hx, Pi.add_apply, h0, Pi.zero_apply, add_zero]
    have heq : ZeroTraceClass.toSobolev p ho (s t).val.fst = positivePartClass U := by
      apply Sobolev.value_injective p ho
      have hmatch : ((s t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
          (sourceMixedInclusion p ho (s t) : Space n → ℝ) := (s t).property
      exact Lp.ext (hmatch.trans
        (hpos.trans ((hUval.symm.fun_comp (fun r : ℝ => max r 0)).trans
          (positivePartClass_value_ae U).symm)))
    have hgrad := positivePartClass_gradient_ae U
    rw [← heq] at hgrad
    have hnonneg : 0 ≤ ∫ x in D, inner ℝ (A (x,t.val) ((S t).val.fst.val.snd x))
        ((s t).val.fst.val.snd x) := by
      apply integral_nonneg_of_ae
      filter_upwards [hgrad, hUgrad, hm] with x hx hg hmono
      change (s t).val.fst.val.snd x = _ at hx
      change 0 ≤ inner ℝ (A (x,t.val) ((S t).val.fst.val.snd x)) ((s t).val.fst.val.snd x)
      rw [hx]
      simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hg]
      split_ifs
      · let ξ := (S t).val.fst.val.snd x
        by_cases h : ξ = 0
        · simp [show (S t).val.fst.val.snd x = 0 from h]
        · simpa only [hmono.1, sub_zero] using (hmono.2 ξ 0 h).le
      · rw [inner_zero_right]
    linarith only [ht (s t), hnonneg]
  have hini : ∀ᵐ x ∂spatialMeasure D, d (initialTime hab) x ≤ 0 := by
    filter_upwards [hdvals (initialTime hab), hinit] with x hx hle
    rw [hx, sub_nonpos]
    exact hle
  have h := closed_order_of_sign_local ho hb hab d e he hd s hs hspos hsign hini
  intro t
  filter_upwards [h t, hdvals t] with x hx hv
  rw [hv, sub_nonpos] at hx
  exact hx

end HomogeneousCap

private theorem slab_bounds_of_path {p : Exponent} {D : Set (Space n)} {ho : IsOpen D}
    {b c a : ℝ} (W : Internal.CorrectionSlab p ho b c)
    (h : ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, W.path t x ∈ Icc 0 a) :
    ∀ᵐ z ∂cylinderMeasure D b c, W.value z ∈ Icc 0 a := by
  have hsec : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, W.value (x,t.val) ∈ Icc 0 a := by
    filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, h (Time.toClosed t)] with x he hx
    exact he ▸ hx
  have hm := W.energy.value_memLp.aestronglyMeasurable
  have h0 := raw_order_of_sections_local (u := 0) (v := W.value) aestronglyMeasurable_zero hm
    (ae_timeMeasure_iff.mp (hsec.mono fun _ ht => ht.mono fun _ hx => hx.1))
  have ha := raw_order_of_sections_local (u := W.value) (v := fun _ => a) hm aestronglyMeasurable_const
    (ae_timeMeasure_iff.mp (hsec.mono fun _ ht => ht.mono fun _ hx => hx.2))
  exact h0.and ha

private theorem finite_source_energy {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [hA : IsPStructure p ν Λ A] {D : Set (Space n)} {ho : IsOpen D}
    {b c a : ℝ} (hb : Bornology.IsBounded D) (hbc : b < c)
    (W : Internal.CorrectionSlab p ho b c) {q : Space n × ℝ → ℝ}
    (hW : Internal.MixedSlabBalance W A 0 0 q 0)
    (h0 : W.path (initialTime hbc) = 0)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (hq0 : 0 ≤ᵐ[volume.restrict (spaceTimeCylinder D b c)] q)
    (hWa : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), W.value z ∈ Icc 0 a) :
    (1/2 : ℝ) * ‖W.path (terminalTime hbc)‖^2 +
      ν * (∫ z in spaceTimeCylinder D b c, ‖W.gradient z‖ ^ p.val) ≤
        a * ∫ z in spaceTimeCylinder D b c, q z := by
  let μ := cylinderMeasure D b c
  have hμ : μ = volume.restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  let B (z : Space n × ℝ) := inner ℝ (A z (W.gradient z)) (W.gradient z)
  let L (z : Space n × ℝ) := q z * W.value z
  have hf : MemLp (fun z => A z (W.gradient z)) p.dual.q μ := by
    rw [hμ]
    exact memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hμ ▸ W.energy.gradient_memLp)
  have hB : Integrable B μ := Analysis.Internal.integrable_dual_inner p hf W.energy.gradient_memLp
  have hq' : MemLp q ∞ μ := hμ.symm ▸ hq
  have hqi : Integrable q μ := hq'.integrable le_top
  have hL : Integrable L μ :=
    hq'.integrable_mul (W.energy.value_memLp.integrable (Fact.out : 1 ≤ p.q) |>
      memLp_one_iff_integrable.mpr)
  have he := mixed_path_energy hbc W.path W.profile W.derivative W.profile_memLp
    W.derivative_memLp W.profile_eq W.derivative_eq (terminalTime hbc)
  rw [timeSliceMeasure_initialTime_terminalTime, h0, norm_zero] at he
  have hbal : ∀ᵐ t ∂timeMeasure b c, W.derivative t (W.profile t) =
      (∫ x, L (x,t.val) ∂spatialMeasure D) - ∫ x, B (x,t.val) ∂spatialMeasure D := by
    filter_upwards [hW, W.profile_eq, W.value_eq, W.gradient_eq] with t ht hp hv hg
    have h := (ht (W.profile t)).2.2
    simp only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero] at h
    have hx : (fun x => W.value (x,t.val)) =ᵐ[spatialMeasure D]
        ((W.profile t).val.snd : Space n → ℝ) := by
      change sourceMixedInclusion p ho (W.profile t) = _ at hp
      rw [← hp] at hv
      exact hv
    have hb' : (∫ x, B (x,t.val) ∂spatialMeasure D) =
        ∫ x, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) ((W.profile t).val.fst.val.snd x)
          ∂spatialMeasure D := integral_congr_ae (hg.mono fun x hx => congrArg
            (inner ℝ (A (x,t.val) (W.gradient (x,t.val)))) hx)
    have hl' : (∫ x, L (x,t.val) ∂spatialMeasure D) =
        ∫ x, q (x,t.val) * (W.profile t).val.snd x ∂spatialMeasure D :=
      integral_congr_ae (hx.mono fun x hx => congrArg (q (x,t.val) * ·) hx)
    rw [hb', hl']
    exact eq_sub_of_add_eq h
  have hfub (g : Space n × ℝ → ℝ) (hg : Integrable g μ) :
      (∫ t : Time b c, ∫ x, g (x,t.val) ∂spatialMeasure D ∂timeMeasure b c) =
        ∫ z, g z ∂μ := by
    rw [integral_timeMeasure_comp (fun t => ∫ x, g (x,t) ∂spatialMeasure D)]
    exact (integral_prod_symm g hg).symm
  have htInt (g : Space n × ℝ → ℝ) (hg : Integrable g μ) :
      Integrable (fun t : Time b c => ∫ x, g (x,t.val) ∂spatialMeasure D) (timeMeasure b c) :=
    memLp_one_iff_integrable.mp (memLp_timeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hg.integral_prod_right))
  rw [integral_congr_ae hbal, integral_sub (htInt L hL) (htInt B hB), hfub L hL, hfub B hB] at he
  have hGrad : Integrable (fun z => ‖W.gradient z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      (integrable_norm_rpow_iff W.energy.gradient_memLp.aestronglyMeasurable
        p.q_ne_zero p.q_lt_top.ne).mpr W.energy.gradient_memLp
  have hco : ν * (∫ z, ‖W.gradient z‖ ^ p.val ∂μ) ≤ ∫ z, B z ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hGrad.const_mul ν) hB
    rw [hμ]
    have hh : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), ∀ ξ,
        ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ := ae_mono Measure.restrict_le_self hA.coercive
    exact hh.mono fun z hz => hz (W.gradient z)
  have hload : (∫ z, L z ∂μ) ≤ a * ∫ z, q z ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hL (hqi.const_mul a)
    rw [hμ]
    filter_upwards [hq0, hWa] with z hz hza
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left hza.2 hz
  rw [← hμ]
  linarith only [he, hco, hload]

/-- A longer solve agrees with the prescribed slab through its terminal time. Its
homogeneous restriction starts at that same trace. -/
private theorem horizon_source_evolution {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (hn : 1 ≤ n) {D : Set (Space n)} {ho : IsOpen D}
    (hb : Bornology.IsBounded D) {b c a : ℝ} (hbc : b < c) (ha : 0 ≤ a)
    (W : Internal.CorrectionSlab p ho b c) {q : Space n × ℝ → ℝ}
    (hW : Internal.MixedSlabBalance W A 0 0 q 0)
    (h0 : W.path (initialTime hbc) = 0)
    (hwa : ∀ᵐ z ∂cylinderMeasure D b c, W.value z ∈ Icc 0 a)
    (hq : MemLp q ∞ volume) (hq0 : 0 ≤ᵐ[volume] q)
    (hqTail : ∀ z : Space n × ℝ, c ≤ z.2 → q z = 0)
    (T : ℝ) (hT : b < T) :
    ∃ V : Internal.CorrectionSlab p ho b T,
      Internal.MixedSlabBalance V A 0 0 q 0 ∧ V.path (initialTime hT) = 0 ∧
      (∀ᵐ z ∂cylinderMeasure D b T, V.value z ∈ Icc 0 a) := by
  by_cases hTc : T ≤ c
  · have hm : cylinderMeasure D b T ≤ cylinderMeasure D b c := by
      simp only [cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hTc))
    exact ⟨restrictCorrectionSlab_local le_rfl hTc W, restrict_correction_slab_balance le_rfl hTc hW,
      h0, ae_mono hm hwa⟩
  have hcT := lt_of_not_ge hTc
  have hqT : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b T)) :=
    hq.mono_measure Measure.restrict_le_self
  obtain ⟨V, hV, hV0⟩ := Internal.monotone_mixed_energy_evolution hn p ν Λ A D ho hb b T hT
    0 0 (MemLp.zero) (MemLp.zero) q hqT 0 le_rfl 0
  have hbal := mixed_balance_zero_background (ν := ν) (Λ := Λ) hV
  let V₁ := restrictCorrectionSlab_local (le_refl b) hcT.le V
  have hs₁ := restrict_correction_slab_balance (le_refl b) hcT.le hbal
  have hp₁ := (matching_mixed_slabs_local (ν := ν) (Λ := Λ) hbc V₁ W hs₁ hW (hV0.trans h0.symm)).1
  have hWclose : ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D, W.path t x ∈ Icc 0 a := by
    apply W.path.interval_of_ae hbc hb a
    have hrs := ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hwa)
    filter_upwards [hrs, W.value_eq] with t ht he
    filter_upwards [ht, he] with x hx hx'
    exact hx' ▸ hx
  let V₂ := restrictCorrectionSlab_local hbc.le (le_refl T) V
  have hs₂ := restrict_correction_slab_balance hbc.le (le_refl T) hbal
  have hs₂' : ∀ᵐ t ∂timeMeasure c T, ∀ ψ : MixedGraph p ho,
      V₂.derivative t ψ + (∫ x in D, inner ℝ (A (x,t.val) ((V₂.profile t).val.fst.val.snd x))
        (ψ.val.fst.val.snd x)) = 0 := by
    filter_upwards [hs₂, V₂.gradient_eq] with t ht hg
    intro ψ
    have h := (ht ψ).2.2
    have hgz : (∫ x in D, inner ℝ (A (x,t.val) ((V₂.profile t).val.fst.val.snd x))
        (ψ.val.fst.val.snd x)) = ∫ x in D, inner ℝ (A (x,t.val) (V₂.gradient (x,t.val)))
          (ψ.val.fst.val.snd x) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    rw [hgz]
    have hqz (x : Space n) : q (x,t.val) = 0 := hqTail (x,t.val) t.property.1.le
    simpa only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero, hqz, integral_zero] using h
  have hV₂0 : V₂.path (initialTime hcT) = W.path (terminalTime hbc) := by
    have h := congrArg (fun P : HPath D b c => P (terminalTime hbc)) hp₁
    exact h
  have hcap := homogeneous_slab_cap (ν := ν) (Λ := Λ) hn hb hcT V₂.path V₂.profile V₂.profile_memLp V₂.profile_eq
    V₂.derivative V₂.derivative_memLp V₂.derivative_eq hs₂' a ha
    (by rw [hV₂0]; exact (hWclose (terminalTime hbc)).mono fun _ hx => hx.2)
  have hqS : ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ q z := by
    rw [cylinderMeasure, Measure.prod_restrict]
    exact ae_mono Measure.restrict_le_self hq0
  have hlo := slab_lower_order hn hb hT V q hbal hV0
    (ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hqS))
    (field_mono_sections_local (p := p) (ν := ν) (Λ := Λ) (A := A) (D := D) (b := b) (c := T))
  refine ⟨V, hbal, hV0, slab_bounds_of_path V ?_⟩
  intro t
  refine (hlo t).and ?_
  by_cases ht : t.val ≤ c
  · let t₁ : ClosedTime b c := ⟨t.val, t.property.1, ht⟩
    have he : V.path t = W.path t₁ := congrArg (fun P : HPath D b c => P t₁) hp₁
    rw [he]
    exact (hWclose t₁).mono fun _ hx => hx.2
  · let t₂ : ClosedTime c T := ⟨t.val, (lt_of_not_ge ht).le, t.property.2⟩
    exact hcap t₂

private theorem coherent_ray_fields {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (C : ℕ → Set X) (hC : ∀ i, MeasurableSet (C i))
    (F : ℕ → X → E) (hF : ∀ i, AEStronglyMeasurable (F i) (μ.restrict (C i)))
    (hcompat : ∀ i j, F i =ᵐ[μ.restrict (C i ∩ C j)] F j) :
    ∃ V : X → E, AEStronglyMeasurable V (μ.restrict (⋃ i, C i)) ∧
      ∀ i, V =ᵐ[μ.restrict (C i)] F i := by
  classical
  let V (x : X) := if hx : ∃ i, x ∈ C i then F hx.choose x else 0
  have he (j : ℕ) : V =ᵐ[μ.restrict (C j)] F j := by
    have hh : ∀ᵐ x ∂μ, ∀ i, x ∈ C j ∩ C i → F j x = F i x :=
      ae_all_iff.mpr fun i => (ae_restrict_iff' ((hC j).inter (hC i))).mp (hcompat j i)
    apply (ae_restrict_iff' (hC j)).mpr
    filter_upwards [hh] with x hx hxj
    have hi : ∃ i, x ∈ C i := ⟨j, hxj⟩
    exact (dif_pos hi).trans (hx hi.choose ⟨hxj, hi.choose_spec⟩).symm
  exact ⟨V, aestronglyMeasurable_iUnion_iff.mpr fun i => (hF i).congr (he i).symm, he⟩

private theorem weak_on_ray_of_horizons {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) (b : ℝ)
    {w q : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : AEStronglyMeasurable w (volume.restrict (continuation D b)))
    (hG : AEStronglyMeasurable G (volume.restrict (continuation D b)))
    (hq : MemLp q ∞ (volume.restrict (continuation D b)))
    (hfinite : ∀ T, b < T → ∃ U V,
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) U V q ∧
      w =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] U ∧
      G =ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] V) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation D b) w G q := by
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (continuation D b) w G := by
    refine ⟨hw, hG, ?_⟩
    intro E hE hc s t hst hsub
    let T := max b t + 1
    have hbT : b < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have htT : t < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    obtain ⟨U, V, hUV, hu, hg⟩ := hfinite T hbT
    have hinc : closure E ×ˢ Icc s t ⊆ spaceTimeCylinder D.carrier b T :=
      fun z hz => ⟨(hsub hz).1, (hsub hz).2, hz.2.2.trans_lt htT⟩
    have hsmall : spaceTimeCylinder E s t ⊆ spaceTimeCylinder D.carrier b T :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hinc
    have hμ : cylinderMeasure E s t = volume.restrict (spaceTimeCylinder E s t) :=
      Measure.prod_restrict _ _
    have hres : cylinderMeasure E s t ≤ volume.restrict (spaceTimeCylinder D.carrier b T) :=
      hμ.symm ▸ Measure.restrict_mono_set _ hsmall
    exact HasEnergyOn.Internal.congr_ae (hUV.1.rawEnergy.2.2 E hE hc s t hst hinc)
      (ae_mono hres hu.symm) (ae_mono hres hg.symm)
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (isOpen_continuation D b) hraw hq, ?_⟩
  intro φ
  have hK := φ.property.2.1.isCompact.image continuous_snd
  obtain ⟨M, hM⟩ := hK.bddAbove
  let T := max b M + 1
  have hbT : b < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hMT : M < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  obtain ⟨U, V, hUV, hu, hg⟩ := hfinite T hbT
  let φ' : Analysis.smoothTestSubmodule (spaceTimeCylinder D.carrier b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, fun z hz => ⟨(φ.property.2.2 hz).1,
      (φ.property.2.2 hz).2, (hM ⟨z, hz, rfl⟩).trans_lt hMT⟩⟩
  have hsub : spaceTimeCylinder D.carrier b T ⊆ continuation D b :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have he : smoothTestOfSubset hsub φ' = φ := Subtype.ext rfl
  rw [← he, ← integral_weakIntegrand_of_subset hsub, ← integral_source_of_subset hsub]
  rw [← hUV.2 φ']
  apply integral_congr_ae
  filter_upwards [hu, hg] with z hz hgz
  rw [weakIntegrand, weakIntegrand, hz, hgz]

private theorem global_zero_lateral {p : Exponent} {D : ReferenceDomain n} {b : ℝ}
    (hn : 1 ≤ n) {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (volume.restrict (continuation D b)))
    (hfinite : ∀ T, b < T → HasZeroLateralProfile p D (Ioo b T) w G) :
    HasZeroLateralProfile p D (Ioi b) w G := by
  classical
  let top (k : ℕ) := b + (k : ℝ) + 1
  let I (k : ℕ) := Ioo b (top k)
  have htop (k : ℕ) : b < top k := by dsimp [top]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hcover : (⋃ k, I k) = Ioi b := by
    ext t
    simp only [mem_iUnion, I, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨i, hi, _⟩
      exact hi
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_gt (t - b)
      exact ⟨k, ht, by dsimp [top]; linarith⟩
  choose v hv hrep using fun k => hfinite (top k) (htop k)
  have hcompat (i j : ℕ) : v i =ᵐ[volume.restrict (I i ∩ I j)] v j := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ inter_subset_left) (hrep i),
      ae_mono (Measure.restrict_mono_set _ inter_subset_right) (hrep j)] with t hi hj
    exact ZeroTraceClass.value_injective p D.isOpen (Lp.ext (hi.1.trans hj.1.symm))
  obtain ⟨V, hVm, hV⟩ := coherent_ray_fields volume I (fun _ => measurableSet_Ioo) v
    (fun i => (hv i).aestronglyMeasurable) hcompat
  rw [hcover] at hVm
  have hVa : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((V t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => w (x,t)) ∧
      ((V t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] (fun x => G (x,t)) := by
    rw [← hcover, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [hV i, hrep i] with t he hr
    exact he ▸ hr
  let Gₜ (t : ℝ) := (V t).val.snd
  have hprod : (spatialMeasure D.carrier).prod (volume.restrict (Ioi b)) =
      volume.restrict (continuation D b) := Measure.prod_restrict _ _
  have hGₜ : MemLp Gₜ p.q (volume.restrict (Ioi b)) := by
    have he := Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
      (hprod.symm ▸ hG.aestronglyMeasurable) Gₜ (hVa.mono fun _ ht => ht.2)
    refine ⟨?_, he.symm ▸ (hprod.symm ▸ hG).2⟩
    have hcont : Continuous fun z : SobolevZero p D.isOpen => z.val.snd :=
      WithLp.continuous_snd p.q _ _ |>.comp continuous_subtype_val
    exact hcont.comp_aestronglyMeasurable hVm
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC, hGnorm⟩ :=
    ZeroTraceClass.exists_graph_gradient_bound p D.isOpen D.isBounded
  exact ⟨V, hGₜ.of_le_mul hVm (ae_of_all _ fun t => hGnorm (V t)), hVa⟩

private theorem initial_average_of_path {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    (u : Space n × ℝ → ℝ) (P : HPath D b c) (h0 : P (initialTime hbc) = 0)
    (hrep : ∀ᵐ t ∂timeMeasure b c, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D]
      (P.interior t : Space n → ℝ)) :
    Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D b u δ δ.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  classical
  let R (t : ℝ) : ValueLp D := if ht : t ∈ Ioo b c then P.interior ⟨t, ht⟩ else 0
  have hrep' : ∀ᵐ t ∂volume.restrict (Ioo b c),
      (fun x => u (x,t)) =ᵐ[spatialMeasure D] (R t : Space n → ℝ) := by
    apply ae_timeMeasure_iff.mp
    filter_upwards [hrep] with t ht
    simpa only [R, dif_pos t.property] using ht
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨η, _, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hη' : 0 < η := ENNReal.ofReal_pos.mp hη
  have hcont : Continuous (fun t : ClosedTime b c => ‖P t‖^2) := P.continuous.norm.pow 2
  have hball : {t : ClosedTime b c | ‖P t‖^2 < η} ∈ 𝓝 (initialTime hbc) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by
      change ‖P (initialTime hbc)‖^2 < η
      simpa only [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hη')
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hball
  let ρ := min r (c-b)
  have hρ : 0 < ρ := lt_min hr (sub_pos.mpr hbc)
  have hsmall : ∀ᶠ δ : {δ : ℝ // 0 < δ} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      δ.val < ρ := by
    apply (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hρ)).comap
  filter_upwards [hsmall] with δ hδ
  have hsub : Ioo b (b + δ.val) ⊆ Ioo b c := by
    intro t ht
    exact ⟨ht.1, ht.2.trans (by linarith [hδ.trans_le (min_le_right r (c-b))])⟩
  have hs : ∀ᵐ t ∂volume.restrict (Ioo b (b + δ.val)),
      (∫⁻ x in D, ENNReal.ofReal (u (x,t)^2)) ≤ ENNReal.ofReal η := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono_set _ hsub) hrep'] with t ht ht'
    let s : Time b c := ⟨t, hsub ht⟩
    have hts : dist (Time.toClosed s) (initialTime hbc) < r := by
      change dist t b < r
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2, hδ.trans_le (min_le_left r (c-b))]
    have hnorm : ‖P.interior s‖^2 < η := hball hts
    have hsec : (fun x => u (x,t)) =ᵐ[spatialMeasure D] (P.interior s : Space n → ℝ) := by
      simpa only [R, dif_pos (hsub ht)] using ht'
    have hsq : Integrable (fun x => (P.interior s x)^2) (spatialMeasure D) := by
      have hh := Lp.memLp (P.interior s)
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ENNReal.toReal_ofNat] using
        (integrable_norm_rpow_iff hh.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr hh
    calc
      _ = ∫⁻ x in D, ENNReal.ofReal ((P.interior s x)^2) :=
        lintegral_congr_ae (hsec.mono fun _ hx => congrArg (fun y : ℝ => ENNReal.ofReal (y ^ 2)) hx)
      _ = ENNReal.ofReal (‖P.interior s‖ ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun x => sq_nonneg _)]
        have hh := L2.inner_def (𝕜 := ℝ) (P.interior s) (P.interior s)
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hh
        exact congrArg ENNReal.ofReal hh.symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hnorm.le
  change (ENNReal.ofReal δ.val)⁻¹ *
    (∫⁻ t in Ioo b (b + δ.val), ∫⁻ x in D, ENNReal.ofReal (u (x,t)^2)) ≤ ε
  calc
    _ ≤ (ENNReal.ofReal δ.val)⁻¹ * (ENNReal.ofReal η * ENNReal.ofReal δ.val) := by
      gcongr
      calc
        _ ≤ ∫⁻ t in Ioo b (b + δ.val), ENNReal.ofReal η := lintegral_mono_ae hs
        _ = _ := by simp [lintegral_const, Real.volume_Ioo]
    _ = ENNReal.ofReal η := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr δ.2))
        ENNReal.ofReal_ne_top, mul_one]
    _ ≤ ε := hηε.le


set_option linter.unusedVariables false in
set_option maxHeartbeats 3500000 in
/-- Continue the restricted source solution along the ray with its finite-horizon
coercivity estimate and zero reference data. -/
theorem restricted_continuation_energy (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a) (Qref : ReferenceCylinder n) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Qref) u G f) (hub : ∀ᵐ z ∂volume.restrict (cylinder Qref), u z ∈ Icc 0 a) (hf : ∀ᵐ z ∂volume.restrict (cylinder Qref), 0 ≤ f z) (d : CapacityDatum n) (haD : d.height = a) (hsub : cylinder d.toReferenceCylinder ⊆ cylinder Qref) (henergy : HasEnergyOn p Qref.domain.carrier Qref.bottom Qref.top u G) (W : Internal.CorrectionSlab p d.domain.isOpen d.bottom d.top) (hw : Internal.MixedSlabBalance W A 0 0 (d.compactSet.indicator f) 0 ∧ _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder d.toReferenceCylinder) W.value W.gradient (d.compactSet.indicator f) ∧ HasZeroLateralProfile p d.domain (Ioo d.bottom d.top) W.value W.gradient ∧ W.path (initialTime d.bottom_lt_top) = 0) (hwa : ∀ᵐ z ∂volume.restrict (cylinder d.toReferenceCylinder), W.value z ∈ Icc 0 a) : ∃ (wRay : Space n × ℝ → ℝ) (GRay : Space n × ℝ → HilbertVec n), wRay =ᵐ[volume.restrict (cylinder d.toReferenceCylinder)] W.value ∧ GRay =ᵐ[volume.restrict (cylinder d.toReferenceCylinder)] W.gradient ∧ _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) wRay GRay (d.compactSet.indicator f) ∧ HasZeroReferenceValues p d.domain d.bottom wRay ∧ HasZeroLateralProfile p d.domain (Ioi d.bottom) wRay GRay ∧ (∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), wRay z ∈ Icc 0 a) ∧ (∀ (T : ℝ) (hT : d.bottom < T), ∃ Pₜ : HPath d.domain.carrier d.bottom T, HasInitialTrace Pₜ hT.le 0 ∧ (∀ᵐ t ∂timeMeasure d.bottom T, (fun x => wRay (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier] (Pₜ.interior t : Space n → ℝ)) ∧ (1/2 : ℝ) * ‖Pₜ ⟨T, right_mem_Icc.mpr hT.le⟩‖^2 + ν * (∫ z in spaceTimeCylinder d.domain.carrier d.bottom T, ‖GRay z‖ ^ p.val) ≤ a * ∫ z in d.compactSet, f z) := by
  classical
  let D := d.domain
  let b := d.bottom
  let c := d.top
  let K := d.compactSet
  let q := K.indicator f
  let Q (T : ℝ) := spaceTimeCylinder D.carrier b T
  have hbc : b < c := d.bottom_lt_top
  have hK : MeasurableSet K := d.isCompact.measurableSet
  have hKsub : K ⊆ Q c := d.subset
  have hq : MemLp q ∞ volume := by
    apply (memLp_indicator_iff_restrict hK).mpr
    exact hu.1.source_memLp.mono_measure (Measure.restrict_mono_set _ (hKsub.trans hsub))
  have hq0 : 0 ≤ᵐ[volume] q := by
    have hh := (ae_restrict_iff' hK).mp
      (ae_mono (Measure.restrict_mono_set _ (hKsub.trans hsub)) hf)
    filter_upwards [hh] with z hz
    by_cases hzK : z ∈ K
    · simpa only [q, indicator_of_mem hzK, Pi.zero_apply] using hz hzK
    · simp only [q, indicator_of_notMem hzK, Pi.zero_apply, le_rfl]
  have hqTail (z : Space n × ℝ) (hz : c ≤ z.2) : q z = 0 :=
    indicator_of_notMem (fun hzK => (not_lt_of_ge hz) (hKsub hzK).2.2) _
  have hμ (T : ℝ) : cylinderMeasure D.carrier b T = volume.restrict (Q T) :=
    Measure.prod_restrict _ _
  have hwc : ∀ᵐ z ∂cylinderMeasure D.carrier b c, W.value z ∈ Icc 0 a := (hμ c).symm ▸ hwa
  have h1n : 1 ≤ n := by omega
  choose V hV hV0 hVa using fun T hT => horizon_source_evolution (ν := ν) (Λ := Λ)
    h1n D.isBounded hbc ha.le W hw.1 hw.2.2.2 hwc hq hq0 hqTail T hT
  have hsubQ {S T : ℝ} (hST : S ≤ T) : Q S ⊆ Q T :=
    Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hST)
  have heq {S T : ℝ} (hS : b < S) (hT : b < T) (hST : S ≤ T) :
      (V S hS).value =ᵐ[volume.restrict (Q S)] (V T hT).value ∧
        (V S hS).gradient =ᵐ[volume.restrict (Q S)] (V T hT).gradient := by
    have h := matching_mixed_slabs_local (ν := ν) (Λ := Λ) hS (V S hS) (restrictCorrectionSlab_local le_rfl hST (V T hT))
      (hV S hS) (restrict_correction_slab_balance le_rfl hST (hV T hT))
      ((hV0 S hS).trans (hV0 T hT).symm)
    exact (hμ S) ▸ h.2
  let top (k : ℕ) := c + (k : ℝ) + 1
  have htop (k : ℕ) : b < top k := by dsimp [top]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hcover : (⋃ i, Q (top i)) = continuation D b := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨hi.1, hi.2.1⟩
    · intro hz
      obtain ⟨i, hi⟩ := exists_nat_gt (z.2 - c)
      exact mem_iUnion.mpr ⟨i, hz.1, hz.2, by dsimp [top]; linarith⟩
  have hcompat (i j : ℕ) :
      (V (top i) (htop i)).value =ᵐ[volume.restrict (Q (top i) ∩ Q (top j))]
        (V (top j) (htop j)).value ∧
      (V (top i) (htop i)).gradient =ᵐ[volume.restrict (Q (top i) ∩ Q (top j))]
        (V (top j) (htop j)).gradient := by
    rcases le_total (top i) (top j) with hij | hji
    · have h := heq (htop i) (htop j) hij
      exact ⟨ae_mono (Measure.restrict_mono_set _ inter_subset_left) h.1,
        ae_mono (Measure.restrict_mono_set _ inter_subset_left) h.2⟩
    · have h := heq (htop j) (htop i) hji
      exact ⟨ae_mono (Measure.restrict_mono_set _ inter_subset_right) h.1.symm,
        ae_mono (Measure.restrict_mono_set _ inter_subset_right) h.2.symm⟩
  have hQm (T : ℝ) : MeasurableSet (Q T) := D.isOpen.measurableSet.prod measurableSet_Ioo
  obtain ⟨wRay, hwm, hwe⟩ := coherent_ray_fields volume (fun i => Q (top i))
    (fun i => hQm (top i)) (fun i => (V (top i) (htop i)).value)
    (fun i => hμ (top i) ▸ (V (top i) (htop i)).energy.value_memLp.aestronglyMeasurable)
    (fun i j => (hcompat i j).1)
  obtain ⟨GRay, hgm, hge⟩ := coherent_ray_fields volume (fun i => Q (top i))
    (fun i => hQm (top i)) (fun i => (V (top i) (htop i)).gradient)
    (fun i => hμ (top i) ▸ (V (top i) (htop i)).energy.gradient_memLp.aestronglyMeasurable)
    (fun i j => (hcompat i j).2)
  rw [hcover] at hwm hgm
  have happ (T : ℝ) (hT : b < T) :
      wRay =ᵐ[volume.restrict (Q T)] (V T hT).value ∧
        GRay =ᵐ[volume.restrict (Q T)] (V T hT).gradient := by
    obtain ⟨i, hi⟩ := exists_nat_gt (T-c)
    have hTi : T ≤ top i := by dsimp [top]; linarith
    have hm := Measure.restrict_mono_set volume (hsubQ hTi)
    have h := heq hT (htop i) hTi
    exact ⟨((hwe i).filter_mono (ae_mono hm)).trans h.1.symm,
      ((hge i).filter_mono (ae_mono hm)).trans h.2.symm⟩
  have hWmatch := (matching_mixed_slabs_local (ν := ν) (Λ := Λ) hbc (V c hbc) W (hV c hbc) hw.1
    ((hV0 c hbc).trans hw.2.2.2.symm)).2
  have hwc' := (happ c hbc).1.trans (hμ c ▸ hWmatch.1)
  have hgc' := (happ c hbc).2.trans (hμ c ▸ hWmatch.2)
  have hslab (T : ℝ) (hT : b < T) :
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (Q T) (V T hT).value (V T hT).gradient q ∧
        HasZeroLateralProfile p D (Ioo b T) (V T hT).value (V T hT).gradient := by
    obtain ⟨e, j, ⟨he, _⟩, hz⟩ := mixed_slab_embedded_data_local hn p hp D hT (V T hT)
    exact ⟨mixed_slab_weak_solution_local (ν := ν) (Λ := Λ) D hT (hq.mono_measure Measure.restrict_le_self)
      (V T hT) (hV T hT) e he, hz⟩
  have hweak := weak_on_ray_of_horizons (ν := ν) (Λ := Λ) D b hwm hgm
    (hq.mono_measure Measure.restrict_le_self) (fun T hT =>
      ⟨_, _, (hslab T hT).1, (happ T hT).1, (happ T hT).2⟩)
  have hmassInt : Integrable f (volume.restrict K) := by
    let : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr d.isCompact.measure_lt_top.ne
    exact (hu.1.source_memLp.mono_measure
      (Measure.restrict_mono_set _ (hKsub.trans hsub))).integrable le_top
  have hqInt : Integrable q volume := (integrable_indicator_iff hK).mpr hmassInt
  have hmass : (∫ z, q z) = ∫ z in K, f z := integral_indicator hK
  have hbound (T : ℝ) (hT : b < T) :
      (1/2 : ℝ) * ‖(V T hT).path (terminalTime hT)‖^2 +
        ν * (∫ z in Q T, ‖GRay z‖ ^ p.val) ≤ a * ∫ z in K, f z := by
    have hh := finite_source_energy (ν := ν) (Λ := Λ) D.isBounded hT (V T hT) (hV T hT)
      (hV0 T hT) (hq.mono_measure Measure.restrict_le_self) (ae_mono Measure.restrict_le_self hq0)
      (hμ T ▸ hVa T hT)
    have he : (∫ z in Q T, ‖GRay z‖ ^ p.val) =
        ∫ z in Q T, ‖(V T hT).gradient z‖ ^ p.val :=
      integral_congr_ae ((happ T hT).2.mono fun _ hz =>
        congrArg (fun g : HilbertVec n => ‖g‖ ^ p.val) hz)
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hqInt hq0).trans_eq hmass) ha.le)
  have hν := (inferInstance : IsPStructure p ν Λ A).ν_pos
  let M := (a * ∫ z in K, f z) / ν
  have hM : 0 ≤ M := div_nonneg
    (mul_nonneg ha.le (hmass ▸ integral_nonneg_of_ae hq0)) hν.le
  have hfiniteGrad (T : ℝ) (hT : b < T) :
      Integrable (fun z => ‖GRay z‖ ^ p.val) (volume.restrict (Q T)) ∧
        (∫ z in Q T, ‖GRay z‖ ^ p.val) ≤ M := by
    have hg : MemLp GRay p.q (volume.restrict (Q T)) :=
      (hμ T ▸ (V T hT).energy.gradient_memLp).ae_eq (happ T hT).2.symm
    refine ⟨?_, ?_⟩
    · simpa only [p.q_toReal] using
        (integrable_norm_rpow_iff hg.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mpr hg
    · apply (le_div_iff₀ hν).mpr
      have hh := hbound T hT
      nlinarith only [hh, sq_nonneg ‖(V T hT).path (terminalTime hT)‖]
  have hgrad := (GeneralReference.integral_gradient_le_of_horizon_bounds
    p D.isOpen b M hM GRay hgm hfiniteGrad).1
  have hgradLp : MemLp GRay p.q (volume.restrict (continuation D b)) := by
    apply (integrable_norm_rpow_iff hgm p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal, continuation] using hgrad
  have hside : HasZeroLateralProfile p D (Ioi b) wRay GRay :=
    global_zero_lateral h1n hgradLp fun T hT => by
      obtain ⟨w, hw, hr⟩ := (hslab T hT).2
      have hu : ∀ᵐ t ∂volume.restrict (Ioo b T),
          (fun x => wRay (x,t)) =ᵐ[spatialMeasure D.carrier] fun x => (V T hT).value (x,t) :=
        Equation.Internal.LocalEnergy.Weak.ae_spatial_sections ((hμ T).symm ▸ (happ T hT).1)
      have hg : ∀ᵐ t ∂volume.restrict (Ioo b T),
          (fun x => GRay (x,t)) =ᵐ[spatialMeasure D.carrier] fun x => (V T hT).gradient (x,t) :=
        Equation.Internal.LocalEnergy.Weak.ae_spatial_sections ((hμ T).symm ▸ (happ T hT).2)
      refine ⟨w, hw, ?_⟩
      filter_upwards [hr, hu, hg] with t ht hu hg
      exact ⟨ht.1.trans hu.symm, ht.2.trans hg.symm⟩
  have hinitial : ∀ᵐ t ∂timeMeasure b c, (fun x => wRay (x,t.val)) =ᵐ[spatialMeasure D.carrier]
      (W.path.interior t : Space n → ℝ) := by
    have hs : ∀ᵐ t ∂timeMeasure b c, (fun x => wRay (x,t.val)) =ᵐ[spatialMeasure D.carrier]
        fun x => W.value (x,t.val) :=
      ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections ((hμ c).symm ▸ hwc'))
    filter_upwards [hs, W.value_eq] with t ht hr
    change (fun x => wRay (x,t.val)) =ᵐ[spatialMeasure D.carrier] (fun x => W.value (x,t.val)) at ht
    exact ht.trans hr
  have hz := hside.zeroReferenceValues hwm
    (initial_average_of_path hbc wRay W.path hw.2.2.2 hinitial)
  refine ⟨wRay, GRay, hwc', hgc', hweak, hz, hside, ?_, ?_⟩
  · rw [← hcover, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [hwe i, hμ (top i) ▸ hVa (top i) (htop i)] with z hz hr
    exact hz ▸ hr
  · intro T hT
    refine ⟨(V T hT).path, hV0 T hT, ?_, hbound T hT⟩
    have hs : ∀ᵐ t ∂timeMeasure b T, (fun x => wRay (x,t.val)) =ᵐ[spatialMeasure D.carrier]
        fun x => (V T hT).value (x,t.val) :=
      ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        ((hμ T).symm ▸ (happ T hT).1))
    filter_upwards [hs, (V T hT).value_eq] with t ht hr
    change (fun x => wRay (x,t.val)) =ᵐ[spatialMeasure D.carrier]
      (fun x => (V T hT).value (x,t.val)) at ht
    exact ht.trans hr

private theorem restricted_density_riesz {p : Exponent} {A : StructureOperator n}
    {U K : Set (Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    {w f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U w G (K.indicator f))
    (hf : Integrable f (volume.restrict K)) (hf₀ : 0 ≤ᵐ[volume.restrict K] f) :
    ∃ μ : Measure U, IsRieszMeasureWith p A U w G μ ∧
      μ.support ⊆ Subtype.val ⁻¹' K ∧
      μ (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ z in K, f z) := by
  let q := K.indicator f
  let ρ : Measure U := volume.comap Subtype.val
  let μ : Measure U := ρ.withDensity fun z => ENNReal.ofReal (q z.val)
  let S : Set U := Subtype.val ⁻¹' K
  have hU := hw.1.isOpen
  have hS : IsClosed S := hK.isClosed.preimage continuous_subtype_val
  have hq : Integrable q volume := (integrable_indicator_iff hK.measurableSet).mpr hf
  have hqU : Integrable (fun z : U => q z.val) ρ :=
    (integrableOn_iff_comap_subtypeVal hU.measurableSet).mp
      (hq.mono_measure Measure.restrict_le_self)
  have hq₀ : 0 ≤ᵐ[volume] q := by
    filter_upwards [(ae_restrict_iff' hK.measurableSet).mp hf₀] with z hz
    by_cases hzK : z ∈ K
    · simpa only [q, indicator_of_mem hzK] using hz hzK
    · simp only [q, indicator_of_notMem hzK, Pi.zero_apply, le_rfl]
  have hqU₀ : 0 ≤ᵐ[ρ] (fun z : U => q z.val) := by
    let hcoe := MeasurableEmbedding.subtype_coe hU.measurableSet
    apply (hcoe.ae_map_iff (μ := ρ) (p := fun z => 0 ≤ q z)).mp
    rw [hcoe.map_comap, Subtype.range_coe]
    exact ae_mono Measure.restrict_le_self hq₀
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    (by rw [← ofReal_integral_eq_lintegral_ofReal hqU hqU₀]; exact ENNReal.ofReal_ne_top)
  have hcompl : μ Sᶜ = 0 := by
    rw [withDensity_apply _ hS.measurableSet.compl, ← lintegral_zero]
    apply setLIntegral_congr_fun hS.measurableSet.compl
    intro z hz
    simp only [q, indicator_of_notMem (show z.val ∉ K from hz), ENNReal.ofReal_zero]
  have hmass : μ S = ENNReal.ofReal (∫ z in K, f z) := by
    calc
      μ S = μ univ := by rw [← measure_add_measure_compl hS.measurableSet, hcompl, add_zero]
      _ = ENNReal.ofReal (∫ z in K, f z) := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hqU hqU₀]
        congr 1
        rw [integral_subtype_comap hU.measurableSet q,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => indicator_of_notMem (fun hzK => hz (hKU hzK)) f),
          integral_indicator hK.measurableSet]
  refine ⟨μ, ⟨⟨hU, hw.1.localBochnerSobolev, hw.1.coherent, hw.1.integrableTests, MemLp.zero⟩,
    inferInstance, inferInstance, fun φ => ?_⟩, Measure.support_subset_of_isClosed hS hcompl, hmass⟩
  rw [hw.2 φ]
  change (∫ z in U, q z * φ.val z) = ∫ z : U, φ.val z.val ∂μ
  rw [integral_withDensity_eq_integral_toReal_smul₀ hqU.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z : U, q z.val * φ.val z.val ∂ρ :=
      (integral_subtype_comap hU.measurableSet (fun z => q z * φ.val z)).symm
    _ = _ := integral_congr_ae (hqU₀.mono fun z hz => by
      rw [smul_eq_mul, ENNReal.toReal_ofReal hz])

private theorem bounded_ray_representative (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] {a : ℝ} (ha : 0 ≤ a)
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {μ : Measure U} (hw : IsRieszMeasureWith p A U w G μ)
    (hwa : ∀ᵐ z ∂volume.restrict U, w z ∈ Icc 0 a) :
    ∃ v : Space n × ℝ → ℝ, w =ᵐ[volume.restrict U] v ∧ ∀ z ∈ U, v z ∈ Icc 0 a := by
  classical
  let w₀ (z : Space n × ℝ) := max 0 (min (w z) a)
  have hw₀ (z : Space n × ℝ) : w₀ z ∈ Icc 0 a :=
    ⟨le_max_left _ _, max_le ha (min_le_right _ _)⟩
  have he : w =ᵐ[volume.restrict U] w₀ := hwa.mono fun z hz => by
    simp only [w₀, min_eq_left hz.2, max_eq_right hz.1]
  have hb : Internal.locallyBoundedValues U w₀ := fun _ _ =>
    ⟨a, Eventually.of_forall fun z => (abs_of_nonneg (hw₀ z).1).symm ▸ (hw₀ z).2⟩
  have hU := hw.1.isOpen
  have hrep := (Internal.canonicalFullWiener hn p hp ν Λ ν₁ A U hU w₀ hb
    ⟨G, (hw.congr_value he).to_weakSupersolution⟩).2
  let v (z : Space n × ℝ) := if hz : z ∈ U then (essLiminf U w₀ ⟨z, hz⟩).toReal else 0
  have hv : w₀ =ᵐ[volume.restrict U] v := by
    filter_upwards [hrep, ae_restrict_mem hU.measurableSet] with z hz hzU
    simp only [v, dif_pos hzU, hz hzU, EReal.toReal_coe]
  refine ⟨v, he.trans hv, fun z hz => ?_⟩
  have hcanon : essLiminf U w₀ ⟨z, hz⟩ ∈ Icc 0 (a : EReal) :=
    ⟨Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae
        U w₀ ⟨z, hz⟩ 0 (ae_of_all _ fun y => (hw₀ y).1),
      Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae
        U hU w₀ ⟨z, hz⟩ a (ae_of_all _ fun y => (hw₀ y).2)⟩
  have hv' : (v z : EReal) = essLiminf U w₀ ⟨z, hz⟩ := by
    rw [show v z = (essLiminf U w₀ ⟨z, hz⟩).toReal from dif_pos hz]
    exact Internal.coe_toReal_of_mem_Icc hcanon
  exact ⟨EReal.coe_le_coe_iff.mp (hv' ▸ hcanon.1),
    EReal.coe_le_coe_iff.mp (hv' ▸ hcanon.2)⟩

/-- A nonnegative bounded source restricted to the compact set is bounded in mass by capacity. -/
theorem bounded_source_restriction (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (a : ℝ) (ha : 0 < a) (Qref : ReferenceCylinder n) (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Qref) u G f)
    (hub : ∀ᵐ z ∂volume.restrict (cylinder Qref), u z ∈ Icc 0 a)
    (hf : ∀ᵐ z ∂volume.restrict (cylinder Qref), 0 ≤ f z)
    (d : CapacityDatum n) (haD : d.height = a)
    (hsub : cylinder d.toReferenceCylinder ⊆ cylinder Qref)
    (henergy : HasEnergyOn p Qref.domain.carrier Qref.bottom Qref.top u G) :
    (∫ z in d.compactSet, f z) ≤ parabolicCapacity hn p hp ν Λ ν₁ A d := by
  obtain ⟨W, hW⟩ := exists_restricted_evolution hn p hp ν Λ ν₁ A a ha Qref u f G
    hu hub hf d haD hsub henergy
  have horder := restricted_evolution_order hn p hp ν Λ ν₁ A a ha Qref u f G
    hu hub hf d haD hsub henergy W hW
  obtain ⟨w, J, _, _, hw, hzero, _, hwa, _⟩ :=
    restricted_continuation_energy hn p hp ν Λ ν₁ A a ha Qref u f G
      hu hub hf d haD hsub henergy W hW (horder.mono fun _ hz => ⟨hz.1, hz.2.1.trans hz.2.2⟩)
  have hKsub : d.compactSet ⊆ continuation d.domain d.bottom :=
    fun z hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  have hm := Measure.restrict_mono_set volume (d.subset.trans hsub)
  have hfInt : Integrable f (volume.restrict d.compactSet) := by
    let : IsFiniteMeasure (volume.restrict d.compactSet) :=
      isFiniteMeasure_restrict.mpr d.isCompact.measure_lt_top.ne
    exact (hu.1.source_memLp.mono_measure hm).integrable le_top
  obtain ⟨μ, hμ, hsupp, hmass⟩ :=
    restricted_density_riesz d.isCompact hKsub hw hfInt (ae_mono hm hf)
  obtain ⟨v, heq, hv⟩ := bounded_ray_representative hn p hp ν Λ ν₁ A ha.le hμ hwa
  let hD := smoothBoundary_hasLipschitzBoundary d.domain
  have hlegacy := hasZeroReferenceValues_iff_legacy p d.domain hD d.bottom
  have hvzero := (hlegacy v).mpr
    (GeneralReference.HasZeroReferenceValues.congr_ae p (d.domain.toLegacy hD) d.bottom
      w v ((hlegacy w).mp hzero) heq)
  have hadm : μ ∈ admissibleSources p A d :=
    ⟨hsupp, v, fun z hz => haD.symm ▸ hv z hz, ⟨J, hμ.congr_value heq⟩, hvzero⟩
  have hcap := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
  apply (ENNReal.ofReal_le_ofReal_iff hcap.1.1).mp
  rw [← hmass, hcap.2.1]
  exact le_sSup ⟨μ, hadm, rfl⟩

end PParabolic.Coefficient.Internal
