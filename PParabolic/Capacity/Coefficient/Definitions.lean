/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Coefficient.Vocabulary
public import PParabolic.Capacity.Coefficient.Reference
public import PParabolic.Capacity.Coefficient.Measure
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.AdmissibleSources
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.GeneralReference.Capacity.CapacitaryMeasureOfBall
import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization

/-!
# Reductions and compact capacity graphs for coefficient fields

The reduction in `def:reduction` is formed on the full continuation. The
relations for `def:parabolic-capacity` give its finite-cylinder measure and
compact mass on those same reference data.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Analysis.Comparison (lowerRegularization lowerRegularization_mono)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)

namespace Internal

/-- The nonnegative superparabolic competitors that dominate an obstacle in `def:reduction`. -/
def pointwiseMajorants (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (ψ : Space n × ℝ → ℝ) : Set (Space n × ℝ → EReal) :=
  {v | IsSuperparabolic p A U v ∧ ∀ z ∈ U, 0 ≤ v z ∧ (ψ z : EReal) ≤ v z}

/-- The pointwise infimum of all majorants before regularization in `def:reduction`. -/
def pointwiseReduction (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (ψ : Space n × ℝ → ℝ) (z : Space n × ℝ) : EReal :=
  ⨅ v : pointwiseMajorants p A U ψ, v.val z

/-- Increasing the obstacle increases the ambient infimum in `def:reduction`. -/
theorem pointwiseReduction_mono {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {φ ψ : Space n × ℝ → ℝ} (h : ∀ z ∈ U, φ z ≤ ψ z)
    (z : Space n × ℝ) : pointwiseReduction p A U φ z ≤ pointwiseReduction p A U ψ z := by
  apply le_iInf
  intro v
  have hv : v.val ∈ pointwiseMajorants p A U φ :=
    ⟨v.property.1, fun y hy =>
      ⟨(v.property.2 y hy).1, (EReal.coe_le_coe_iff.mpr (h y hy)).trans (v.property.2 y hy).2⟩⟩
  exact iInf_le (fun w : pointwiseMajorants p A U φ => w.val z) ⟨v.val, hv⟩

/-- The ambient majorant class at the p-flux is the prototype class of `def:reduction`. -/
theorem pointwiseMajorants_pLaplace (p : Exponent) (U : Set (Space n × ℝ))
    (ψ : Space n × ℝ → ℝ) :
    pointwiseMajorants p (pLaplace p) U ψ = Supersolutions.Comparison.pointwiseMajorants p U ψ := by
  ext v
  exact and_congr_left' (isSuperparabolic_pLaplace p U v)

/-- The ambient infimum at the p-flux is the prototype infimum of `def:reduction`. -/
theorem pointwiseReduction_pLaplace (p : Exponent) (U : Set (Space n × ℝ))
    (ψ : Space n × ℝ → ℝ) :
    pointwiseReduction p (pLaplace p) U ψ = Supersolutions.Comparison.pointwiseReduction p U ψ :=
  congrArg (fun S : Set (Space n × ℝ → EReal) => fun z => ⨅ v : S, v.val z)
    (pointwiseMajorants_pLaplace p U ψ)

/-- Relative regularization for `def:reduction` on a Lipschitz prototype continuation. -/
def balayageOnLipschitz (p : Exponent) (A : StructureOperator n)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ) (ψ : GeneralReference.ObstacleDatum D b)
    (z : GeneralReference.continuation D b) : EReal :=
  lowerRegularization (GeneralReference.continuation D b)
    (pointwiseReduction p A (GeneralReference.continuation D b) ψ.function) z.val

end Internal

/-- The nonnegative superparabolic competitors on the reference ray in `def:reduction`. -/
def pointwiseMajorants (p : Exponent) (A : StructureOperator n) (D : ReferenceDomain n)
    (b : ℝ) (ψ : ObstacleDatum D b) : Set (Space n × ℝ → EReal) :=
  Internal.pointwiseMajorants p A (continuation D b) ψ.function

/-- The infimum of all majorants at an interior point of the ray in `def:reduction`. -/
def pointwiseReduction (p : Exponent) (A : StructureOperator n) (D : ReferenceDomain n)
    (b : ℝ) (ψ : ObstacleDatum D b) (z : continuation D b) : EReal :=
  ⨅ v : pointwiseMajorants p A D b ψ, v.val z.val

/-- Increasing the obstacle increases the pointwise reduction in `def:reduction`. -/
theorem pointwiseReduction_mono {p : Exponent} {A : StructureOperator n}
    {D : ReferenceDomain n} {b : ℝ} {φ ψ : ObstacleDatum D b}
    (h : ∀ z ∈ continuation D b, φ.function z ≤ ψ.function z)
    (z : continuation D b) :
    pointwiseReduction p A D b φ z ≤ pointwiseReduction p A D b ψ z :=
  Internal.pointwiseReduction_mono h z.val

/-- Agreement on the whole reference ray gives the same majorant class in `def:reduction`. -/
theorem FieldsAgree.majorants_eq {p : Exponent} {A B : StructureOperator n}
    {D : ReferenceDomain n} {b : ℝ} (hAB : FieldsAgree (continuation D b) A B) (ψ : ObstacleDatum D b) :
    pointwiseMajorants p A D b ψ = pointwiseMajorants p B D b ψ := by
  ext v
  exact and_congr_left' (Internal.FieldsAgree.superparabolic_iff hAB)

/-- Specialization to the p-flux recovers the prototype majorants on the ray in `def:reduction`. -/
theorem pointwiseMajorants_pLaplace (p : Exponent) (D : ReferenceDomain n)
    (b : ℝ) (ψ : ObstacleDatum D b) :
    pointwiseMajorants p (pLaplace p) D b ψ =
      Supersolutions.Comparison.pointwiseMajorants p (continuation D b) ψ.function :=
  Internal.pointwiseMajorants_pLaplace p (continuation D b) ψ.function

/-- Specialization to the p-flux gives the prototype pointwise reduction in `def:reduction`. -/
theorem pointwiseReduction_pLaplace (p : Exponent) (D : ReferenceDomain n)
    (b : ℝ) (ψ : ObstacleDatum D b) (z : continuation D b) :
    pointwiseReduction p (pLaplace p) D b ψ z =
      Supersolutions.Comparison.pointwiseReduction p (continuation D b) ψ.function z.val :=
  congrFun (Internal.pointwiseReduction_pLaplace p (continuation D b) ψ.function) z.val

/-- The lower semicontinuous regularization of the pointwise reduction on the continuation in `def:reduction`. -/
def balayage (p : Exponent) (A : StructureOperator n) (D : ReferenceDomain n)
    (b : ℝ) (ψ : ObstacleDatum D b) (z : continuation D b) : EReal :=
  lowerRegularization (continuation D b)
    (Internal.pointwiseReduction p A (continuation D b) ψ.function) z.val

/-- Agreement on the whole continuation preserves the balayage of `def:reduction`. -/
theorem FieldsAgree.balayage_eq {p : Exponent} {A B : StructureOperator n} {D : ReferenceDomain n}
    {b : ℝ} (hAB : FieldsAgree (continuation D b) A B) (ψ : ObstacleDatum D b) :
    balayage p A D b ψ = balayage p B D b ψ := by
  have hr : Internal.pointwiseReduction p A (continuation D b) ψ.function =
      Internal.pointwiseReduction p B (continuation D b) ψ.function := by
    change (fun z => ⨅ v : pointwiseMajorants p A D b ψ, v.val z) =
      fun z => ⨅ v : pointwiseMajorants p B D b ψ, v.val z
    rw [hAB.majorants_eq ψ]
  funext z
  exact congrArg (fun v => lowerRegularization (continuation D b) v z.val) hr

/-- The balayage of a Lipschitz obstacle agrees with the prototype in `def:reduction`. -/
theorem balayage_pLaplace (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b : ℝ) (ψ : GeneralReference.ObstacleDatum D b) :
    Internal.balayageOnLipschitz p (pLaplace p) D b ψ = GeneralReference.balayage p D b ψ := by
  unfold Internal.balayageOnLipschitz GeneralReference.balayage
  rw [Internal.pointwiseReduction_pLaplace]

/-- Pointwise ordering of obstacles on the continuation orders their balayages in `def:reduction`. -/
theorem balayage_mono {p : Exponent} {A : StructureOperator n} {D : ReferenceDomain n}
    {b : ℝ} {φ ψ : ObstacleDatum D b} (h : ∀ z ∈ continuation D b, φ.function z ≤ ψ.function z)
    (z : continuation D b) : balayage p A D b φ z ≤ balayage p A D b ψ z :=
  lowerRegularization_mono _ (isOpen_continuation D b) _ _
    (fun y hy => pointwiseReduction_mono h ⟨y, hy⟩) z.val z.property

/-- The balayage of a nonnegative reference obstacle is nonnegative in `def:reduction`. -/
theorem balayage_nonneg (p : Exponent) (A : StructureOperator n)
    {D : ReferenceDomain n} {b : ℝ} (ψ : ObstacleDatum D b)
    (z : continuation D b) : 0 ≤ balayage p A D b ψ z :=
  (lowerRegularization_is_lsc_envelope _ (isOpen_continuation D b) _).2.2
    (fun _ => 0) lowerSemicontinuousOn_const
    (fun y hy => le_iInf fun v => (v.property.2 y hy).1) z.val z.property

/-- A continuous obstacle is dominated by its balayage in `def:reduction`. -/
theorem le_balayage_of_continuousOn (p : Exponent) (A : StructureOperator n)
    {D : ReferenceDomain n} {b : ℝ} (ψ : ObstacleDatum D b)
    (hψ : ContinuousOn ψ.function (continuation D b)) (z : continuation D b) :
    (ψ.function z.val : EReal) ≤ balayage p A D b ψ z :=
  (lowerRegularization_is_lsc_envelope _ (isOpen_continuation D b) _).2.2
    (fun y => (ψ.function y : EReal)) (continuous_coe_real_ereal.comp_continuousOn hψ).lowerSemicontinuousOn
    (fun y hy => le_iInf fun v => (v.property.2 y hy).2) z.val z.property

namespace Internal

/-- The compact obstacle’s literal reduction on the full continuation in `def:reduction`. -/
def continuationReduction (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) :
    continuation d.domain d.bottom → EReal :=
  balayage p A d.domain d.bottom (compactObstacle d)

/-- The restriction of the full continuation reduction to the finite cylinder in `def:reduction`. -/
def cylinderReduction (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) :
    cylinder d.toReferenceCylinder → EReal :=
  continuationReduction p A d ∘ d.toReferenceCylinder.rayInclusion

/-- Real evaluation at a finite height-bounded point recovers its extended-real value in `def:reduction`. -/
theorem coe_toReal_of_mem_Icc {a : ℝ} {e : EReal} (h : e ∈ Icc 0 (a : EReal)) :
    (e.toReal : EReal) = e :=
  EReal.coe_toReal
    (ne_of_lt (h.2.trans_lt (EReal.coe_lt_top a)))
    (ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans_le h.1))

/-- The value of the reduction in `def:reduction` at a point with a witnessed height bound. -/
def compactPotentialRepresentative (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n)
    (z : continuation d.domain d.bottom)
    (_hz : continuationReduction p A d z ∈ Icc 0 (d.height : EReal)) : ℝ :=
  (continuationReduction p A d z).toReal

/-- Guarded real evaluation in `def:reduction` recovers the extended-real reduction. -/
theorem coe_compactPotentialRepresentative (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) (z : continuation d.domain d.bottom)
    (hz : continuationReduction p A d z ∈ Icc 0 (d.height : EReal)) :
    (compactPotentialRepresentative p A d z hz : EReal) = continuationReduction p A d z :=
  coe_toReal_of_mem_Icc hz

end Internal

/-- The Riesz relation for the compact reduction on the continuation in `def:parabolic-capacity`. -/
def IsContinuationMeasure (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n)
    (μ : Measure (continuation d.domain d.bottom)) : Prop :=
  IsPotentialRieszMeasure p A _ (Internal.continuationReduction p A d) μ

/-- The Riesz relation for the restriction of the compact reduction to the finite cylinder in `def:parabolic-capacity`. -/
def IsCapacitaryMeasure (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n)
    (μ : Measure (cylinder d.toReferenceCylinder)) : Prop :=
  IsPotentialRieszMeasure p A _ (Internal.cylinderReduction p A d) μ

/-- The mass graph evaluates a finite-cylinder measure witness on the compact set in `def:parabolic-capacity`. -/
def IsParabolicCapacity (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n)
    (m : ℝ≥0∞) : Prop :=
  ∃ μ, IsCapacitaryMeasure p A d μ ∧ m = μ (Subtype.val ⁻¹' d.compactSet)

/-- A nonnegative real mass satisfies the graph through its exact extended nonnegative value in `def:parabolic-capacity`. -/
def IsRealCapacity (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) (c : ℝ) : Prop :=
  0 ≤ c ∧ IsParabolicCapacity p A d (ENNReal.ofReal c)

/-- The compactly supported sources with a height-bounded zero-data solution on the same continuation in `def:parabolic-capacity`. -/
def admissibleSources (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) :
    Set (Measure (continuation d.domain d.bottom)) :=
  {μ | μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsRieszMeasure p A _ u μ ∧ HasZeroReferenceValues p d.domain d.bottom u}

/-- The compact masses of admissible sources in `def:parabolic-capacity`. -/
def admissibleCapacityMasses (p : Exponent) (A : StructureOperator n) (d : CapacityDatum n) :
    Set ℝ≥0∞ :=
  {m | ∃ μ ∈ admissibleSources p A d, m = μ (Subtype.val ⁻¹' d.compactSet)}

/-- The measure on the continuation for `def:parabolic-capacity` uses that entire agreement set. -/
theorem FieldsAgree.continuationMeasure_iff {p : Exponent} {A B : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (continuation d.domain d.bottom)}
    (hAB : FieldsAgree (continuation d.domain d.bottom) A B) :
    IsContinuationMeasure p A d μ ↔ IsContinuationMeasure p B d μ := by
  unfold IsContinuationMeasure IsPotentialRieszMeasure Internal.continuationReduction
  rw [hAB.balayage_eq (compactObstacle d)]
  exact exists_congr fun _ => and_congr_right' hAB.rieszMeasure_iff

/-- The finite measure graph for `def:parabolic-capacity` is local to the full continuation. -/
theorem FieldsAgree.capacitaryMeasure_iff {p : Exponent} {A B : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (cylinder d.toReferenceCylinder)}
    (hAB : FieldsAgree (continuation d.domain d.bottom) A B) :
    IsCapacitaryMeasure p A d μ ↔ IsCapacitaryMeasure p B d μ := by
  unfold IsCapacitaryMeasure IsPotentialRieszMeasure
    Internal.cylinderReduction Internal.continuationReduction
  rw [hAB.balayage_eq (compactObstacle d)]
  exact exists_congr fun _ =>
    and_congr_right' (hAB.mono (cylinder_subset_continuation _)).rieszMeasure_iff

/-- Agreement on the full continuation preserves the compact mass in `def:parabolic-capacity`. -/
theorem FieldsAgree.parabolicCapacity_iff {p : Exponent} {A B : StructureOperator n}
    {d : CapacityDatum n} {m : ℝ≥0∞}
    (hAB : FieldsAgree (continuation d.domain d.bottom) A B) :
    IsParabolicCapacity p A d m ↔ IsParabolicCapacity p B d m :=
  exists_congr fun _ => and_congr_left' hAB.capacitaryMeasure_iff

/-- The finite part of a witnessed continuation measure is a capacitary measure in `def:parabolic-capacity`. -/
theorem IsContinuationMeasure.restrict {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (continuation d.domain d.bottom)}
    (h : IsContinuationMeasure p A d μ) :
    IsCapacitaryMeasure p A d (Measure.comap d.toReferenceCylinder.rayInclusion μ) := by
  obtain ⟨u, hu, hμ⟩ := h
  exact ⟨u, fun z => hu (d.toReferenceCylinder.rayInclusion z),
    hμ.restrict (isOpen_cylinder _) (cylinder_subset_continuation _)⟩

/-- Two measures realizing the same finite-cylinder reduction agree in `def:parabolic-capacity`. -/
theorem IsCapacitaryMeasure.measure_eq {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {μ η : Measure (cylinder d.toReferenceCylinder)}
    (hμ : IsCapacitaryMeasure p A d μ) (hη : IsCapacitaryMeasure p A d η) : μ = η :=
  IsPotentialRieszMeasure.measure_eq hμ hη

/-- The finite measure in `def:parabolic-capacity` is the pullback of the ray measure. -/
theorem IsContinuationMeasure.capacitaryMeasure_eq_comap {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (continuation d.domain d.bottom)}
    (h : IsContinuationMeasure p A d μ)
    {η : Measure (cylinder d.toReferenceCylinder)} (hη : IsCapacitaryMeasure p A d η) :
    η = Measure.comap d.toReferenceCylinder.rayInclusion μ :=
  hη.measure_eq h.restrict

/-- Two mass graph values for the same data agree in `def:parabolic-capacity`. -/
theorem IsParabolicCapacity.mass_eq {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {m k : ℝ≥0∞}
    (hm : IsParabolicCapacity p A d m) (hk : IsParabolicCapacity p A d k) : m = k := by
  obtain ⟨μ, hμ, rfl⟩ := hm
  obtain ⟨η, hη, rfl⟩ := hk
  rw [hμ.measure_eq hη]

/-- The mass of a compact obstacle under a locally finite measure is finite in `def:parabolic-capacity`. -/
theorem IsParabolicCapacity.lt_top {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {m : ℝ≥0∞} (hm : IsParabolicCapacity p A d m) : m < ⊤ := by
  obtain ⟨μ, ⟨u, _, G, hG⟩, rfl⟩ := hm
  let : IsLocallyFiniteMeasure μ := hG.2.1
  exact (Topology.IsEmbedding.subtypeVal.isCompact_preimage' d.isCompact
    (by simpa only [Subtype.range_coe] using d.subset)).measure_lt_top

/-- A witnessed compact mass gives an exact real graph value in `def:parabolic-capacity`. -/
theorem IsParabolicCapacity.toReal {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {m : ℝ≥0∞} (hm : IsParabolicCapacity p A d m) :
    IsRealCapacity p A d m.toReal := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rwa [ENNReal.ofReal_toReal hm.lt_top.ne]

/-- The real mass graph is single-valued in `def:parabolic-capacity`. -/
theorem IsRealCapacity.mass_eq {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {m k : ℝ}
    (hm : IsRealCapacity p A d m) (hk : IsRealCapacity p A d k) : m = k :=
  (ENNReal.ofReal_eq_ofReal_iff hm.1 hk.1).mp (hm.2.mass_eq hk.2)

namespace Internal

/-- An exact weak realization of the literal continuation reduction determines both unique measures in `def:parabolic-capacity`. -/
theorem existsUnique_continuation_and_capacitaryMeasure_of_weak
    {p : Exponent} {A : StructureOperator n} {d : CapacityDatum n} {u : Space n × ℝ → ℝ}
    (hu : ∀ z : continuation d.domain d.bottom,
      (u z.val : EReal) = Internal.continuationReduction p A d z)
    (hweak : Coefficient.IsWeakSupersolution p A (continuation d.domain d.bottom) u) :
    (∃! μ, IsContinuationMeasure p A d μ) ∧ (∃! μ, IsCapacitaryMeasure p A d μ) := by
  obtain ⟨μ, hμ, _⟩ := existsUnique_rieszMeasure hweak
  have hcont : IsContinuationMeasure p A d μ := ⟨u, hu, hμ⟩
  exact ⟨⟨μ, hcont, fun _ h => IsPotentialRieszMeasure.measure_eq h hcont⟩,
    ⟨_, hcont.restrict, fun _ h => h.measure_eq hcont.restrict⟩⟩

end Internal

/-- A finite-cylinder measure and its continuation give the same mass to the compact datum in `def:parabolic-capacity`. -/
theorem IsContinuationMeasure.compactMass_eq {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (continuation d.domain d.bottom)}
    (h : IsContinuationMeasure p A d μ)
    {η : Measure (cylinder d.toReferenceCylinder)} (hη : IsCapacitaryMeasure p A d η) :
    η (Subtype.val ⁻¹' d.compactSet) = μ (Subtype.val ⁻¹' d.compactSet) := by
  rw [h.capacitaryMeasure_eq_comap hη,
    d.toReferenceCylinder.isOpenEmbedding_rayInclusion.measurableEmbedding.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z.val, d.subset hz⟩, hz, Subtype.ext rfl⟩

namespace Internal

/-- Homogeneity off the compact obstacle gives the source support in `def:parabolic-capacity`. -/
theorem IsContinuationMeasure.support_subset_of_weakSolution {p : Exponent}
    {A : StructureOperator n} {d : CapacityDatum n} {u : Space n × ℝ → ℝ}
    {μ : Measure (continuation d.domain d.bottom)} (h : IsContinuationMeasure p A d μ)
    (hu : ∀ z : continuation d.domain d.bottom,
      (u z.val : EReal) = Internal.continuationReduction p A d z)
    (hoff : Coefficient.IsWeakSolution p A (continuation d.domain d.bottom \ d.compactSet) u) :
    μ.support ⊆ Subtype.val ⁻¹' d.compactSet := by
  obtain ⟨G, hG⟩ := (isPotentialRieszMeasure_iff hu μ).mp h
  exact hG.support_subset_of_weakSolution d.isCompact.isClosed hoff

/-- A height-bounded zero-data realization homogeneous off the compact set gives an admissible source in `def:parabolic-capacity`. -/
theorem IsContinuationMeasure.admissible_of_properties {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {u : Space n × ℝ → ℝ} {μ : Measure (continuation d.domain d.bottom)}
    (h : IsContinuationMeasure p A d μ)
    (hu : ∀ z : continuation d.domain d.bottom,
      (u z.val : EReal) = Internal.continuationReduction p A d z)
    (hbound : ∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height)
    (hzero : HasZeroReferenceValues p d.domain d.bottom u)
    (hoff : Coefficient.IsWeakSolution p A (continuation d.domain d.bottom \ d.compactSet) u) :
    μ ∈ admissibleSources p A d := by
  exact ⟨IsContinuationMeasure.support_subset_of_weakSolution h hu hoff, u, hbound,
    (isPotentialRieszMeasure_iff hu μ).mp h, hzero⟩

/-- A continuation measure witness determines a unique compact mass in `def:parabolic-capacity`. -/
theorem IsContinuationMeasure.existsUnique_capacity {p : Exponent} {A : StructureOperator n}
    {d : CapacityDatum n} {μ : Measure (continuation d.domain d.bottom)}
    (h : IsContinuationMeasure p A d μ) : ∃! m, IsParabolicCapacity p A d m := by
  let m := μ (Subtype.val ⁻¹' d.compactSet)
  have hm : IsParabolicCapacity p A d m :=
    ⟨_, h.restrict, h.compactMass_eq h.restrict |>.symm⟩
  exact ⟨m, hm, fun _ hk => hk.mass_eq hm⟩

/-- A witnessed admissible compact reduction attains the supremum once its mass bounds the competitors in `def:parabolic-capacity`. -/
theorem IsContinuationMeasure.capacity_eq_sSup_of_upper_bound {p : Exponent}
    {A : StructureOperator n} {d : CapacityDatum n}
    {μ : Measure (continuation d.domain d.bottom)} {m : ℝ≥0∞}
    (h : IsContinuationMeasure p A d μ) (hm : IsParabolicCapacity p A d m)
    (hadm : μ ∈ admissibleSources p A d)
    (hupper : ∀ η ∈ admissibleSources p A d, η (Subtype.val ⁻¹' d.compactSet) ≤ m) :
    m = sSup (admissibleCapacityMasses p A d) := by
  obtain ⟨η, hη, rfl⟩ := hm
  refine le_antisymm (le_sSup ⟨μ, hadm, h.compactMass_eq hη⟩) ?_
  apply sSup_le
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hupper ξ hξ

end Internal

namespace Internal

/-- The compact obstacle balayage on the full Lipschitz continuation in `def:reduction`. -/
def continuationReductionOnLipschitz (p : Exponent) (A : StructureOperator n)
    (d : GeneralReference.CapacityDatum n) : GeneralReference.continuation d.domain d.bottom → EReal :=
  balayageOnLipschitz p A d.domain d.bottom (GeneralReference.compactObstacle d)

/-- Restrict the Lipschitz continuation reduction to the finite cylinder in `def:reduction`. -/
def cylinderReductionOnLipschitz (p : Exponent) (A : StructureOperator n)
    (d : GeneralReference.CapacityDatum n) (z : GeneralReference.cylinder d.toReferenceCylinder) :
    EReal :=
  continuationReductionOnLipschitz p A d ⟨z.val, z.property.1, z.property.2.1⟩

/-- The Riesz relation for the finite Lipschitz reduction in `def:parabolic-capacity`. -/
def IsCapacitaryMeasureOnLipschitz (p : Exponent) (A : StructureOperator n)
    (d : GeneralReference.CapacityDatum n)
    (μ : Measure (GeneralReference.cylinder d.toReferenceCylinder)) : Prop :=
  IsPotentialRieszMeasure p A _ (cylinderReductionOnLipschitz p A d) μ

/-- The exact compact mass of the finite Lipschitz measure in `def:parabolic-capacity`. -/
def IsParabolicCapacityOnLipschitz (p : Exponent) (A : StructureOperator n)
    (d : GeneralReference.CapacityDatum n) (m : ℝ≥0∞) : Prop :=
  ∃ μ, IsCapacitaryMeasureOnLipschitz p A d μ ∧ m = μ (Subtype.val ⁻¹' d.compactSet)

/-- The height-bounded zero-data sources on the Lipschitz continuation in `def:parabolic-capacity`. -/
def admissibleSourcesOnLipschitz (p : Exponent) (A : StructureOperator n)
    (d : GeneralReference.CapacityDatum n) :
    Set (Measure (GeneralReference.continuation d.domain d.bottom)) :=
  {μ | μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z ∈ GeneralReference.continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsRieszMeasure p A _ u μ ∧ GeneralReference.HasZeroReferenceValues p d.domain d.bottom u}

end Internal

/-- The smooth-to-Lipschitz obstacle transport preserves the whole balayage of `def:reduction`. -/
theorem balayageOnLipschitz_toSolverDomain (p : Exponent) (A : StructureOperator n)
    (D : ReferenceDomain n) (b : ℝ) (ψ : ObstacleDatum D b) :
    Internal.balayageOnLipschitz p A D.toSolverDomain b ψ.toSolverDatum = balayage p A D b ψ := rfl

/-- The solver datum preserves every full-ray value in `def:reduction`. -/
theorem continuationReductionOnLipschitz_toSolverDatum (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) :
    Internal.continuationReductionOnLipschitz p A d.toSolverDatum =
      Internal.continuationReduction p A d := rfl

/-- The solver datum preserves every finite-cylinder value in `def:reduction`. -/
theorem cylinderReductionOnLipschitz_toSolverDatum (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) :
    Internal.cylinderReductionOnLipschitz p A d.toSolverDatum = Internal.cylinderReduction p A d := rfl

/-- The solver datum preserves the exact subtype measure graph in `def:parabolic-capacity`. -/
theorem isCapacitaryMeasureOnLipschitz_toSolverDatum (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) (μ : Measure (cylinder d.toReferenceCylinder)) :
    Internal.IsCapacitaryMeasureOnLipschitz p A d.toSolverDatum μ ↔ IsCapacitaryMeasure p A d μ :=
  Iff.rfl

/-- The solver datum preserves all admissible ray measures in `def:parabolic-capacity`. -/
theorem admissibleSourcesOnLipschitz_toSolverDatum (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) :
    Internal.admissibleSourcesOnLipschitz p A d.toSolverDatum = admissibleSources p A d := by
  have htrace (u : Space n × ℝ → ℝ) :
      HasZeroReferenceValues p d.domain d.bottom u ↔
        GeneralReference.HasZeroReferenceValues p d.toSolverDatum.domain d.bottom u :=
    hasZeroReferenceValues_iff_legacy p d.domain (smoothBoundary_hasLipschitzBoundary d.domain)
      d.bottom u
  ext μ
  constructor
  · rintro ⟨hsupp, u, hb, hμ, hzero⟩
    exact ⟨hsupp, u, hb, hμ, (htrace u).mpr hzero⟩
  · rintro ⟨hsupp, u, hb, hμ, hzero⟩
    exact ⟨hsupp, u, hb, hμ, (htrace u).mp hzero⟩

/-- The solver datum preserves the exact compact mass graph in `def:parabolic-capacity`. -/
theorem isParabolicCapacityOnLipschitz_toSolverDatum (p : Exponent) (A : StructureOperator n)
    (d : CapacityDatum n) (m : ℝ≥0∞) :
    Internal.IsParabolicCapacityOnLipschitz p A d.toSolverDatum m ↔ IsParabolicCapacity p A d m :=
  Iff.rfl

section Prototype

/-- On a centered ball the obstacle in `def:reduction` gives the prototype balayage. -/
theorem balayage_pLaplace_ofBall (p : Exponent) (R b : ℝ) (hR : 0 < R)
    (ψ : ObstacleDatum (ReferenceDomain.ofBall (n := n) R hR) b)
    (z : continuation (ReferenceDomain.ofBall R hR) b) :
    balayage p (pLaplace p) (ReferenceDomain.ofBall R hR) b ψ z =
      PParabolic.balayage p R b ψ.function z.val := by
  exact congrArg (fun v => lowerRegularization (continuation (ReferenceDomain.ofBall R hR) b) v z.val)
    (Internal.pointwiseReduction_pLaplace p _ ψ.function)

/-- On a centered ball the finite reduction of `def:reduction` is the prototype potential. -/
theorem cylinderReduction_pLaplace_ofBall (p : Exponent) (d : PParabolic.CapacityDatum n)
    (z : Capacity.cylinder d) :
    Internal.cylinderReduction p (pLaplace p) (CapacityDatum.ofBall d) z =
      PParabolic.capacitaryPotential p d z := by
  exact balayage_pLaplace_ofBall p d.radius d.bottom d.radius_pos _
    ((CapacityDatum.ofBall d).toReferenceCylinder.rayInclusion z)

/-- The continuation reduction at the p-flux equals the prototype potential in `def:reduction`. -/
theorem continuationReduction_pLaplace (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (z : GeneralReference.continuation d.domain d.bottom) :
    Internal.continuationReductionOnLipschitz p (pLaplace p) d z =
      (GeneralReference.continuationPotential hn p hp d z : EReal) := by
  have heq := (GeneralReference.continuationPotential_characterization hn p hp d _).mpr rfl z
  exact (congrFun (balayage_pLaplace p d.domain d.bottom (GeneralReference.compactObstacle d)) z).trans
    heq.symm

/-- On the full Lipschitz carrier, the finite reduction at the p-flux is the prototype in `def:reduction`. -/
theorem cylinderReduction_pLaplace (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (z : GeneralReference.cylinder d.toReferenceCylinder) :
    Internal.cylinderReductionOnLipschitz p (pLaplace p) d z =
      (GeneralReference.capacitaryPotential hn p hp d z : EReal) := by
  have heq := (GeneralReference.capacitaryPotential_characterization hn p hp d _).mpr rfl z
  exact (congrFun (balayage_pLaplace p d.domain d.bottom (GeneralReference.compactObstacle d))
    ⟨z.val, z.property.1, z.property.2.1⟩).trans heq.symm

/-- The finite measure graph at the p-flux specifies the prototype measure in `def:parabolic-capacity`. -/
theorem capacitaryMeasure_pLaplace (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (μ : Measure (GeneralReference.cylinder d.toReferenceCylinder)) :
    Internal.IsCapacitaryMeasureOnLipschitz p (pLaplace p) d μ ↔
      μ = GeneralReference.capacitaryMeasure hn p hp d := by
  unfold Internal.IsCapacitaryMeasureOnLipschitz
  refine (isPotentialRieszMeasure_pLaplace _ μ).trans ?_
  unfold Internal.cylinderReductionOnLipschitz Internal.continuationReductionOnLipschitz
  rw [balayage_pLaplace]
  exact GeneralReference.capacitaryMeasure_characterization hn p hp d μ

/-- The measure in `def:parabolic-capacity` also agrees on the prototype ball cylinder. -/
theorem capacitaryMeasure_pLaplace_ofBall (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n) (μ : Measure (Capacity.cylinder d)) :
    IsCapacitaryMeasure p (pLaplace p) (CapacityDatum.ofBall d) μ ↔
      μ = PParabolic.capacitaryMeasure hn p hp d := by
  have hQ : MeasurableSet (Capacity.cylinder d) :=
    (isOpen_cylinder (CapacityDatum.ofBall d).toReferenceCylinder).measurableSet
  have hμ : GeneralReference.capacitaryMeasure hn p hp (GeneralReference.ofBall d) =
      PParabolic.capacitaryMeasure hn p hp d :=
    (MeasurableEmbedding.subtype_coe hQ).map_injective
      (GeneralReference.capacitaryMeasure_ofBall hn p hp d)
  rw [← hμ]
  exact capacitaryMeasure_pLaplace hn p hp (GeneralReference.ofBall d) μ

/-- The admissible sources at the p-flux agree on all prototype data in `def:parabolic-capacity`. -/
theorem admissibleSources_pLaplace (p : Exponent) (d : GeneralReference.CapacityDatum n) :
    Internal.admissibleSourcesOnLipschitz p (pLaplace p) d =
      GeneralReference.admissibleSources p d := by
  have hU : IsOpen (GeneralReference.continuation d.domain d.bottom) :=
    d.domain.geometry.1.prod isOpen_Ioi
  ext μ
  constructor
  · rintro ⟨hsupp, u, hb, hμ, hzero⟩
    exact ⟨hsupp, u, hb, (isWeakSupersolution_pLaplace_of_isOpen hU).mp hμ.to_weakSupersolution,
      hμ.isRieszMeasure_pLaplace, hzero⟩
  · rintro ⟨hsupp, u, hb, _, hμ, hzero⟩
    exact ⟨hsupp, u, hb, (isRieszMeasure_pLaplace_of_isOpen hU μ).mpr hμ, hzero⟩

/-- The mass graph in `def:parabolic-capacity` specifies the mass on the full Lipschitz prototype carrier. -/
theorem parabolicCapacity_pLaplace (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (m : ℝ≥0∞) :
    Internal.IsParabolicCapacityOnLipschitz p (pLaplace p) d m ↔
      m = GeneralReference.parabolicCapacity hn p hp d := by
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [(capacitaryMeasure_pLaplace hn p hp d μ).mp hμ]
    rfl
  · intro hm
    exact ⟨_, (capacitaryMeasure_pLaplace hn p hp d _).mpr rfl, hm⟩

/-- The mass graph in `def:parabolic-capacity` specifies the prototype mass on ball data. -/
theorem parabolicCapacity_pLaplace_ofBall (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) (m : ℝ≥0∞) :
    IsParabolicCapacity p (pLaplace p) (CapacityDatum.ofBall d) m ↔
      m = PParabolic.parabolicCapacity hn p hp d := by
  rw [← GeneralReference.parabolicCapacity_ofBall hn p hp d]
  exact parabolicCapacity_pLaplace hn p hp (GeneralReference.ofBall d) m

end Prototype

end PParabolic.Coefficient
