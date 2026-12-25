/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
import PParabolic.Analysis.TestFunctions.SourceContracts
import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Riesz measures for measurable coefficient fields

The positive weak residual of `def:riesz-measure` and `eq:riesz` uses the
same value and gradient as the weak equation and determines a Radon measure.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff CompactlySupported

namespace PParabolic.Coefficient

variable {n : ℕ} {p : Exponent} {A B : StructureOperator n} {U V : Set (Space n × ℝ)}
  {u w : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}

open Equation.LocalEnergy.Weak
  (HasCoherentSpatialGradient testSpatialGradient_const_smul testTimeDerivative_const_smul)
open Analysis.Internal.PotentialTheory
open Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure

/-- The signed weak residual of the distinguished pair is linear on compact smooth tests in `eq:riesz`. -/
def weakResidual (hi : HasIntegrableTests A U u G) : Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ where
  toFun φ := ∫ z in U, weakIntegrand A u G φ z
  map_add' φ ψ := by
    change (∫ z in U, weakIntegrand A u G (φ.val + ψ.val) z) = _
    rw [weakIntegrand_add_test φ.property.1 ψ.property.1]
    exact integral_add (hi φ) (hi ψ)
  map_smul' c φ := by
    have hsmul : weakIntegrand A u G (c • φ) = c • weakIntegrand A u G φ := by
      funext z
      simp only [weakIntegrand, testSpatialGradient_const_smul c φ.val φ.property.1,
        testTimeDerivative_const_smul c φ.val φ.property.1, inner_smul_right,
        Pi.smul_apply, smul_eq_mul]
      ring
    change (∫ z in U, weakIntegrand A u G (c • φ) z) = _
    rw [hsmul]
    exact integral_smul c _

/-- A positive smooth functional on an open set determines a unique regular locally finite measure in `eq:riesz`. -/
theorem existsUnique_regularMeasure_smoothResidual (hU : IsOpen U)
    (T : Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ)
    (hT : ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ φ.val z) → 0 ≤ T φ) :
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ φ : Analysis.smoothTestSubmodule U, T φ = ∫ z : U, φ.val z.val ∂μ := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_regularMeasure_continuous_extension hU T hT
  refine ⟨μ, ⟨hμ.1, hμ.2.1, ?_⟩, ?_⟩
  · intro φ
    rw [← positiveContinuousExtension_smooth T hT hU φ]
    exact hμ.2.2 (restrictSmoothTest φ)
  · rintro η ⟨hloc, hreg, hη⟩
    let : IsLocallyFiniteMeasure η := hloc
    exact huniq η ⟨hloc, hreg, competitor_continuous_agreement_source hU T hT η hη⟩

/-- Compact smooth tests determine regular locally finite measures on the open carrier in `eq:riesz`. -/
theorem measure_eq_of_integral_smoothTest_eq (hU : IsOpen U) {μ η : Measure U}
    [IsLocallyFiniteMeasure μ] [Measure.Regular μ]
    [IsLocallyFiniteMeasure η] [Measure.Regular η]
    (heq : ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z : U, φ.val z.val ∂μ) = ∫ z : U, φ.val z.val ∂η) : μ = η := by
  let T : Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ z : U, φ.val z.val ∂μ
      map_add' := fun φ ψ => integral_add (integrable_restrictSmoothTest μ φ)
        (integrable_restrictSmoothTest μ ψ)
      map_smul' := fun c φ => integral_smul c (fun z : U => φ.val z.val) }
  have hμ (φ : Analysis.smoothTestSubmodule U) : T φ = ∫ z : U, φ.val z.val ∂μ := rfl
  have hT (φ : Analysis.smoothTestSubmodule U) (hp : ∀ z, 0 ≤ φ.val z) : 0 ≤ T φ := by
    rw [hμ]
    exact integral_nonneg (fun z => hp z.val)
  obtain ⟨_, _, huniq⟩ := existsUnique_regularMeasure_smoothResidual hU T hT
  exact (huniq μ ⟨inferInstance, inferInstance, hμ⟩).trans
    (huniq η ⟨inferInstance, inferInstance, fun φ => (hμ φ).trans (heq φ)⟩).symm

/-- The measure realizes the residual on every signed smooth test of the fixed open weak pair in `eq:riesz`. -/
def IsRieszMeasureWith (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (μ : Measure U) : Prop :=
  WeakData p A U u G 0 ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
    ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand A u G φ z) = ∫ z : U, φ.val z.val ∂μ

/-- The Riesz relation with the coherent gradient quantified existentially in `eq:riesz`. -/
def IsRieszMeasure (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (μ : Measure U) : Prop :=
  ∃ G, IsRieszMeasureWith p A U u G μ

/-- Positivity of the measure implies the weak sign with the same gradient in `eq:riesz`. -/
theorem IsRieszMeasureWith.to_weakSupersolution {μ : Measure U}
    (h : IsRieszMeasureWith p A U u G μ) : IsWeakSupersolutionWith p A U u G := by
  refine ⟨h.1, fun φ hφ => ?_⟩
  simpa only [Pi.zero_apply, zero_mul, integral_zero, h.2.2.2 φ] using
    (integral_nonneg (μ := μ) fun z : U => hφ z.val)

/-- The positive measure in `eq:riesz` implies the supersolution sign with the witnessed gradient. -/
theorem IsRieszMeasure.to_weakSupersolution {μ : Measure U}
    (h : IsRieszMeasure p A U u μ) : IsWeakSupersolution p A U u := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.to_weakSupersolution⟩

/-- Agreement of the fields on the test domain preserves the same pair and measure in `eq:riesz`. -/
theorem IsRieszMeasureWith.congr_field {μ : Measure U}
    (h : IsRieszMeasureWith p A U u G μ) (hAB : FieldsAgree U A B) :
    IsRieszMeasureWith p B U u G μ :=
  ⟨h.1.congr_field hAB, h.2.1, h.2.2.1,
    fun φ => (integral_congr_ae (hAB.pairing φ.val)).symm.trans (h.2.2.2 φ)⟩

/-- The same restricted-volume event gives symmetry of field agreement in `eq:riesz`. -/
theorem FieldsAgree.symm (hAB : FieldsAgree U A B) : FieldsAgree U B A := by
  filter_upwards [hAB] with z hz
  exact fun ξ => (hz ξ).symm

/-- The identity of `eq:riesz` depends only on the field on the equation domain. -/
theorem FieldsAgree.rieszMeasure_iff {μ : Measure U} (hAB : FieldsAgree U A B) :
    IsRieszMeasure p A U u μ ↔ IsRieszMeasure p B U u μ :=
  ⟨fun ⟨G, hG⟩ => ⟨G, hG.congr_field hAB⟩, fun ⟨G, hG⟩ => ⟨G, hG.congr_field hAB.symm⟩⟩

/-- A fixed-gradient weak supersolution determines a unique Radon measure in `def:riesz-measure`. -/
theorem existsUnique_rieszMeasureWith (hu : IsWeakSupersolutionWith p A U u G) :
    ∃! μ : Measure U, IsRieszMeasureWith p A U u G μ := by
  have ht (φ : Analysis.smoothTestSubmodule U) (hφ : ∀ z, 0 ≤ φ.val z) :
      0 ≤ weakResidual hu.1.integrableTests φ := by
    change 0 ≤ ∫ z in U, weakIntegrand A u G φ z
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hu.2 φ hφ
  obtain ⟨μ, hm, huniq⟩ :=
    existsUnique_regularMeasure_smoothResidual hu.1.isOpen (weakResidual hu.1.integrableTests) ht
  exact ⟨μ, ⟨hu.1, hm⟩, fun η hη => huniq η hη.2⟩

/-- The coherent gradient is unique almost everywhere, so any two realizations give the same measure in `eq:riesz`. -/
theorem IsRieszMeasureWith.measure_eq {μ η : Measure U}
    (hμ : IsRieszMeasureWith p A U u G μ) (hη : IsRieszMeasureWith p A U u H η) : μ = η := by
  let : IsLocallyFiniteMeasure μ := hμ.2.1
  let : IsLocallyFiniteMeasure η := hη.2.1
  let : Measure.Regular μ := hμ.2.2.1
  let : Measure.Regular η := hη.2.2.1
  have hGH := hμ.1.gradient_ae_eq hη.1.coherent
  apply measure_eq_of_integral_smoothTest_eq hμ.1.isOpen
  intro φ
  rw [← hμ.2.2.2 φ, ← hη.2.2.2 φ]
  apply integral_congr_ae
  filter_upwards [hGH] with z hz
  simp only [weakIntegrand, hz]

/-- A weak supersolution determines a unique Radon measure in `def:riesz-measure`. -/
theorem existsUnique_rieszMeasure (hu : IsWeakSupersolution p A U u) :
    ∃! μ : Measure U, IsRieszMeasure p A U u μ := by
  obtain ⟨G, hG⟩ := hu
  obtain ⟨μ, hμ, _⟩ := existsUnique_rieszMeasureWith hG
  exact ⟨μ, ⟨G, hμ⟩, fun η ⟨H, hη⟩ => hη.measure_eq hμ⟩

/-- The unique measure of `def:riesz-measure` for an open weak supersolution. -/
def rieszMeasure (hu : IsWeakSupersolution p A U u) : Measure U :=
  Classical.choose (existsUnique_rieszMeasure hu).exists

/-- The full characterization of the measure selected in `def:riesz-measure`. -/
theorem rieszMeasure_characterization (hu : IsWeakSupersolution p A U u) (μ : Measure U) :
    IsRieszMeasure p A U u μ ↔ μ = rieszMeasure hu := by
  have h := existsUnique_rieszMeasure hu
  have hselected : IsRieszMeasure p A U u (rieszMeasure hu) := Classical.choose_spec h.exists
  exact ⟨fun hμ => h.unique hμ hselected, fun he => he.symm ▸ hselected⟩

/-- A change of value representative almost everywhere preserves the same gradient and residual in `eq:riesz`. -/
theorem IsRieszMeasureWith.congr_value {μ : Measure U}
    (h : IsRieszMeasureWith p A U u G μ) (huw : u =ᵐ[volume.restrict U] w) :
    IsRieszMeasureWith p A U w G μ := by
  have he := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open h.1.rawEnergy huw
  have hpair (φ : Analysis.smoothTestSubmodule U) :
      weakIntegrand A u G φ =ᵐ[volume.restrict U] weakIntegrand A w G φ := by
    filter_upwards [huw] with z hz
    simp only [weakIntegrand, hz]
  exact ⟨⟨h.1.isOpen, he.localBochnerSobolev, he.coherent,
    fun φ => (h.1.integrableTests φ).congr (hpair φ), h.1.source_memLp⟩,
    h.2.1, h.2.2.1, fun φ => (integral_congr_ae (hpair φ).symm).trans (h.2.2.2 φ)⟩

/-- Pointwise equality on the open carrier preserves the measure relation in `eq:riesz`. -/
theorem IsRieszMeasure.congr_on {μ : Measure U} (h : IsRieszMeasure p A U u μ)
    (huw : EqOn u w U) : IsRieszMeasure p A U w μ := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, hG.congr_value ?_⟩
  filter_upwards [ae_restrict_mem hG.1.isOpen.measurableSet] with z hz
  exact huw hz

/-- A finite extended-real potential admits a real representative realizing the measure in `eq:riesz`. -/
def IsPotentialRieszMeasure (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : U → EReal) (μ : Measure U) : Prop :=
  ∃ u : Space n × ℝ → ℝ, (∀ z : U, (u z.val : EReal) = v z) ∧ IsRieszMeasure p A U u μ

/-- The measure relation holds for any chosen exact real representative on the carrier in `eq:riesz`. -/
theorem isPotentialRieszMeasure_iff {v : U → EReal}
    (hu : ∀ z : U, (u z.val : EReal) = v z) (μ : Measure U) :
    IsPotentialRieszMeasure p A U v μ ↔ IsRieszMeasure p A U u μ := by
  constructor
  · rintro ⟨w, hw, hμ⟩
    exact hμ.congr_on (fun z hz => EReal.coe_eq_coe_iff.mp
      ((hw ⟨z, hz⟩).trans (hu ⟨z, hz⟩).symm))
  · exact fun h => ⟨u, hu, h⟩

/-- The same finite extended-real potential determines the same measure in `eq:riesz`. -/
theorem IsPotentialRieszMeasure.measure_eq {v : U → EReal} {μ η : Measure U}
    (hμ : IsPotentialRieszMeasure p A U v μ) (hη : IsPotentialRieszMeasure p A U v η) :
    μ = η := by
  obtain ⟨u, hu, G, hG⟩ := hμ
  obtain ⟨H, hH⟩ := (isPotentialRieszMeasure_iff hu η).mp hη
  exact hG.measure_eq hH

/-- Restrict the equation and its measure along the open subtype inclusion in `eq:riesz`. -/
theorem IsRieszMeasureWith.restrict {μ : Measure U}
    (h : IsRieszMeasureWith p A U u G μ) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsRieszMeasureWith p A V u G (Measure.comap (Set.inclusion hVU) μ) := by
  let : IsLocallyFiniteMeasure μ := h.2.1
  let : Measure.Regular μ := h.2.2.1
  let i : V → U := Set.inclusion hVU
  have hi : Topology.IsOpenEmbedding i :=
    .inclusion hVU (hV.preimage continuous_subtype_val)
  have he := hi.measurableEmbedding
  have hloc : IsLocallyFiniteMeasure (μ.comap i) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨S, hS, hmS⟩ := μ.finiteAt_nhds (i x)
    refine ⟨i ⁻¹' S, hi.continuous.continuousAt.preimage_mem_nhds hS, ?_⟩
    rw [he.comap_apply]
    exact (measure_mono (image_preimage_subset i S)).trans_lt hmS
  refine ⟨h.1.restrict hV hVU, hloc, Measure.Regular.comap' μ hi, fun φ => ?_⟩
  have hzero (z : U) (hz : z ∉ range i) : φ.val z.val = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hz ⟨⟨z.val, φ.property.2.2 hm⟩, Subtype.ext rfl⟩
  calc
    (∫ z in V, weakIntegrand A u G φ z) =
        ∫ z in U, weakIntegrand A u G (smoothTestOfSubset hVU φ) z :=
      integral_weakIntegrand_of_subset hVU φ
    _ = ∫ z : U, φ.val z.val ∂μ := h.2.2.2 _
    _ = ∫ z in range i, φ.val z.val ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ z : U, φ.val z.val ∂(Measure.map i (μ.comap i)) := by rw [he.map_comap]
    _ = ∫ z : V, φ.val z.val ∂(μ.comap i) := he.integral_map _

/-- Restrict the measure relation along the open subtype inclusion in `eq:riesz`. -/
theorem IsRieszMeasure.restrict {μ : Measure U} (h : IsRieszMeasure p A U u μ)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    IsRieszMeasure p A V u (Measure.comap (Set.inclusion hVU) μ) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.restrict hV hVU⟩

/-- Homogeneity off a closed source carrier puts the Riesz support in that carrier in `def:parabolic-capacity`. -/
theorem IsRieszMeasureWith.support_subset_of_weakSolution {μ : Measure U}
    (h : IsRieszMeasureWith p A U u G μ) {K : Set (Space n × ℝ)} (hK : IsClosed K)
    (hoff : IsWeakSolution p A (U \ K) u) : μ.support ⊆ Subtype.val ⁻¹' K := by
  let : IsLocallyFiniteMeasure μ := h.2.1
  obtain ⟨H, hH⟩ := hoff
  let V := U \ K
  have hV : IsOpen V := h.1.isOpen.sdiff hK
  have hVU : V ⊆ U := Set.sdiff_subset
  have hGH := (h.1.restrict hV hVU).gradient_ae_eq hH.1.coherent
  intro x hx
  by_contra hxK
  have hxV : x.val ∈ V := ⟨x.property, hxK⟩
  obtain ⟨χ, hχ01, hχK⟩ :=
    exists_smoothTest_cutoff hV isCompact_singleton (singleton_subset_iff.mpr hxV)
  let φ := smoothTestOfSubset hVU χ
  have hzero : (∫ y : U, φ.val y.val ∂μ) = 0 := by
    rw [← h.2.2.2 φ, ← integral_weakIntegrand_of_subset hVU χ]
    calc
      (∫ z in V, weakIntegrand A u G χ z) = ∫ z in V, weakIntegrand A u H χ z := by
        apply integral_congr_ae
        filter_upwards [hGH] with z hz
        simp only [weakIntegrand, hz]
      _ = 0 := by simpa only [Pi.zero_apply, zero_mul, integral_zero] using hH.2 χ
  have hzeroAE : (fun y : U => φ.val y.val) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y : U => (hχ01 y.val).1)
      (integrable_restrictSmoothTest μ φ)).mp hzero
  have hone : φ.val x.val = 1 := subset_of_mem_nhdsSet hχK (mem_singleton x.val)
  have hopen : IsOpen {y : U | 0 < φ.val y.val} :=
    isOpen_lt continuous_const (φ.property.1.continuous.comp continuous_subtype_val)
  have hnull : μ {y : U | 0 < φ.val y.val} = 0 :=
    measure_mono_null (fun _ hy => ne_of_gt hy) (ae_iff.mp hzeroAE)
  have hxnhds : {y : U | 0 < φ.val y.val} ∈ 𝓝 x :=
    hopen.mem_nhds (by change 0 < φ.val x.val; rw [hone]; norm_num)
  exact (Measure.notMem_support_iff_exists.mpr ⟨_, hxnhds, hnull⟩) hx

/-- A p-flux realization gives the prototype Riesz relation in `eq:riesz`. -/
theorem IsRieszMeasure.isRieszMeasure_pLaplace {μ : Measure U}
    (h : IsRieszMeasure p (pLaplace p) U u μ) : PParabolic.IsRieszMeasure p U u μ := by
  obtain ⟨G, hG⟩ := h
  exact ⟨hG.2.1, hG.2.2.1, G, hG.1.coherent, fun φ =>
    ⟨hG.1.integrableTests φ, hG.2.2.2 φ⟩⟩

/-- Coherent cylinder energies of `eq:riesz` make the value measurable on the open domain. -/
private theorem value_aestronglyMeasurable_of_coherent (hU : IsOpen U)
    (hG : HasCoherentSpatialGradient p U u G) :
    AEStronglyMeasurable u (volume.restrict U) := by
  let C := {c : Set (Space n) × ℝ × ℝ | IsOpen c.1 ∧ c.2.1 < c.2.2 ∧
    IsCompact (closure (spaceTimeCylinder c.1 c.2.1 c.2.2)) ∧
    closure (spaceTimeCylinder c.1 c.2.1 c.2.2) ⊆ U}
  let cyl (c : C) := spaceTimeCylinder c.val.1 c.val.2.1 c.val.2.2
  have hopen (c : C) : IsOpen (cyl c) := c.property.1.prod isOpen_Ioo
  have hsub (c : C) : cyl c ⊆ U := subset_closure.trans c.property.2.2.2
  have hcover : U ⊆ ⋃ c : C, cyl c := by
    intro z hz
    obtain ⟨D, I, hD, hzD, hI, hzI, hDI⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hz)
    obtain ⟨V, hV, hzV, hVD, hVc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact ({z.1} : Set (Space n))) hD
      (singleton_subset_iff.mpr hzD)
    obtain ⟨a, b, ⟨ha, hb⟩, hIab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hzI)
    obtain ⟨s, has, hsz⟩ := exists_between ha
    obtain ⟨t, hzt, htb⟩ := exists_between hb
    have hst := hsz.trans hzt
    have hclosure : closure (spaceTimeCylinder V s t) = closure V ×ˢ Icc s t := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hc : (V, s, t) ∈ C := by
      change IsOpen V ∧ s < t ∧ IsCompact (closure (spaceTimeCylinder V s t)) ∧
        closure (spaceTimeCylinder V s t) ⊆ U
      rw [hclosure]
      exact ⟨hV, hst, hVc.prod isCompact_Icc,
        (Set.prod_mono hVD ((Icc_subset_Ioo has htb).trans hIab)).trans hDI⟩
    exact mem_iUnion.mpr ⟨⟨(V, s, t), hc⟩, hzV (mem_singleton _), hsz, hzt⟩
  obtain ⟨S, hS, hUS⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover cyl hopen hcover
  let : Countable S := hS.to_subtype
  have heq : U = ⋃ c : S, cyl c.val := by
    apply subset_antisymm
    · intro z hz
      obtain ⟨c, hc⟩ := mem_iUnion.mp (hUS hz)
      obtain ⟨hcS, hzc⟩ := mem_iUnion.mp hc
      exact mem_iUnion.mpr ⟨⟨c, hcS⟩, hzc⟩
    · exact iUnion_subset fun c => hsub c.val
  rw [heq, aestronglyMeasurable_iUnion_iff]
  intro c
  obtain ⟨hD, hst, hc, hU'⟩ := c.val.property
  have he := hG.2 _ hD _ _ hst hc hU'
  simpa only [cyl, spaceTimeCylinder, Equation.LocalEnergy.Weak.cylinderMeasure,
    Measure.prod_restrict, ← Measure.volume_eq_prod] using he.value_memLp.aestronglyMeasurable

/-- On an open domain the p-flux version of `eq:riesz` is the prototype relation. -/
theorem isRieszMeasure_pLaplace_of_isOpen (hU : IsOpen U)
    (μ : Measure U) : IsRieszMeasure p (pLaplace p) U u μ ↔ PParabolic.IsRieszMeasure p U u μ := by
  refine ⟨IsRieszMeasure.isRieszMeasure_pLaplace, fun h => ?_⟩
  obtain ⟨hl, hr, G, hG, ht⟩ := h
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨value_aestronglyMeasurable_of_coherent hU hG, hG.1, ?_⟩
    intro D hD hDc b t hbt hsub
    have he : closure (spaceTimeCylinder D b t) = closure D ×ˢ Icc b t := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbt.ne]
    exact hG.2 D hD b t hbt (he.symm ▸ hDc.prod isCompact_Icc) (he.symm ▸ hsub)
  exact ⟨G, WeakData.of_rawEnergy (ν := 1) (Λ := 1) hU hraw MemLp.zero,
    hl, hr, fun φ => (ht φ).2⟩

/-- The prototype realization of a finite representative satisfies the same `eq:riesz`. -/
theorem isPotentialRieszMeasure_pLaplace (v : U → EReal) (μ : Measure U) :
    IsPotentialRieszMeasure p (pLaplace p) U v μ ↔
      GeneralReference.IsPotentialRieszMeasure p U v μ :=
  ⟨fun ⟨v', hv', h⟩ => by
      obtain ⟨G, hG⟩ := h
      exact ⟨hG.1.isOpen, v', hv', (show IsRieszMeasure p (pLaplace p) U v' μ from
        ⟨G, hG⟩).isRieszMeasure_pLaplace⟩,
    fun ⟨hU, v', hv', h⟩ => ⟨v', hv', (isRieszMeasure_pLaplace_of_isOpen hU μ).mpr h⟩⟩

/-- The measure selected by `def:riesz-measure` agrees with the prototype selection. -/
theorem rieszMeasure_pLaplace (hU : IsOpen U) (hu : IsWeakSupersolution p (pLaplace p) U u) :
    rieszMeasure hu =
      PParabolic.rieszMeasure p U hU u ((isWeakSupersolution_pLaplace_of_isOpen hU).mp hu) :=
  (PParabolic.rieszMeasure_characterization p U hU u _ _).mp
    ((rieszMeasure_characterization hu _).mpr rfl).isRieszMeasure_pLaplace

end PParabolic.Coefficient
