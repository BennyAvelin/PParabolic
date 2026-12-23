/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Perron.API.IsRegularBoundaryPoint
public import PParabolic.Analysis.API.Vocabulary
import PParabolic.Equation.Weak.RawCoherentAdapters

/-!
# Comparison and Perron vocabulary for measurable coefficient fields

The comparison classes of `def:superparabolic` and the full-frontier Perron
construction of `def:perron` use the same field on each test box.

`IsSuperparabolic` includes openness in `def:superparabolic`.
`PerronDomain` records the geometry of `def:perron` and restricts envelope
evaluation to the interior.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Analysis.Comparison (comparisonBox comparisonBoundary)

namespace Internal

/-- Lower semicontinuity, dense finiteness and box comparison for the supplied field in `def:superparabolic`. -/
def IsSuperparabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal) : Prop :=
  LowerSemicontinuousOn v U ∧ (∀ z ∈ U, v z ≠ ⊥) ∧
  U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
  ∀ (a b : Space n) (s t : ℝ), (∀ i, a i < b i) → s < t →
    closure (comparisonBox a b s t) ⊆ U →
    ∀ h : Space n × ℝ → ℝ,
      ContinuousOn h (closure (comparisonBox a b s t)) →
      Coefficient.IsParabolic p A (comparisonBox a b s t) h →
      (∀ z ∈ comparisonBoundary a b s t, (h z : EReal) ≤ v z) →
      ∀ z ∈ comparisonBox a b s t, (h z : EReal) ≤ v z

/-- Subparabolicity is superparabolicity of the reflected value in `def:superparabolic`. -/
def IsSubparabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal) : Prop :=
  IsSuperparabolic p A U (fun z => -v z)

/-- Upper competitors have a real lower bound and a lower limit on the full frontier in `def:perron`. -/
def upperPerronClass (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) : Set (Space n × ℝ → EReal) :=
  {v | IsSuperparabolic p A U v ∧
    (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ v z) ∧
    ∀ ζ : frontier U, (f ζ : EReal) ≤ liminf v (𝓝[U] (ζ : Space n × ℝ))}

/-- Lower competitors have a real upper bound and an upper limit on the full frontier in `def:perron`. -/
def lowerPerronClass (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) : Set (Space n × ℝ → EReal) :=
  {v | IsSubparabolic p A U v ∧
    (∃ c : ℝ, ∀ z ∈ U, v z ≤ (c : EReal)) ∧
    ∀ ζ : frontier U, limsup v (𝓝[U] (ζ : Space n × ℝ)) ≤ (f ζ : EReal)}

/-- The pointwise infimum of upper Perron competitors in `def:perron`. -/
def upperPerronEnvelope (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) (z : Space n × ℝ) : EReal :=
  ⨅ v : upperPerronClass p A U f, v.val z

/-- The pointwise supremum of lower Perron competitors in `def:perron`. -/
def lowerPerronEnvelope (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) (z : Space n × ℝ) : EReal :=
  ⨆ v : lowerPerronClass p A U f, v.val z

/-- Resolutivity is pointwise equality of the two Perron envelopes in the domain in `def:regularity`. -/
def IsResolutive (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (f : C(frontier U, ℝ)) : Prop :=
  ∀ z ∈ U, lowerPerronEnvelope p A U f z = upperPerronEnvelope p A U f z

/-- Regularity means upper Perron attainment for every continuous full-frontier datum in `def:regularity`. -/
def IsRegularBoundaryPoint (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (ζ : frontier U) : Prop :=
  ∀ f : C(frontier U, ℝ),
    Tendsto (upperPerronEnvelope p A U f) (𝓝[U] (ζ : Space n × ℝ)) (𝓝 (f ζ : EReal))

section Comparison

variable {p : Exponent} {A B : StructureOperator n} {U V : Set (Space n × ℝ)}
  {v w : Space n × ℝ → EReal}

/-- Superparabolicity restricts to open subsets in `def:superparabolic`. -/
theorem IsSuperparabolic.restrict (h : IsSuperparabolic p A U v)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsSuperparabolic p A V v := by
  refine ⟨h.1.mono hVU, fun z hz => h.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    have hc := h.2.2.1 (hVU hz)
    have hcl := (hV.mem_nhds hz)
    rw [mem_closure_iff_nhds] at hc ⊢
    intro W hW
    obtain ⟨x, ⟨hxW, hxV⟩, _, hxfin⟩ := hc (W ∩ V) (inter_mem hW hcl)
    exact ⟨x, hxW, hxV, hxfin⟩
  · intro a b s t hab hst hbox
    exact h.2.2.2 a b s t hab hst (hbox.trans hVU)

/-- The minimum of two superparabolic functions is superparabolic in `def:superparabolic`. -/
theorem IsSuperparabolic.min (hv : IsSuperparabolic p A U v)
    (hw : IsSuperparabolic p A U w) : IsSuperparabolic p A U (fun z => min (v z) (w z)) := by
  refine ⟨hv.1.inf hw.1, ?_, ?_, ?_⟩
  · intro z hz
    exact ne_of_gt (lt_min (bot_lt_iff_ne_bot.mpr (hv.2.1 z hz))
      (bot_lt_iff_ne_bot.mpr (hw.2.1 z hz)))
  · exact hv.2.2.1.trans (closure_mono fun z hz =>
      ⟨hz.1, ne_of_lt (min_le_left _ _ |>.trans_lt (lt_top_iff_ne_top.mpr hz.2))⟩)
  · intro a b s t hab hst hbox q hq hpar hbd z hz
    exact le_min (hv.2.2.2 a b s t hab hst hbox q hq hpar
      (fun y hy => (hbd y hy).trans (min_le_left _ _)) z hz)
      (hw.2.2.2 a b s t hab hst hbox q hq hpar
        (fun y hy => (hbd y hy).trans (min_le_right _ _)) z hz)

/-- Field agreement preserves the box comparisons in `def:superparabolic`. -/
theorem FieldsAgree.superparabolic_iff (hAB : FieldsAgree U A B) :
    IsSuperparabolic p A U v ↔ IsSuperparabolic p B U v := by
  constructor
  · rintro ⟨hl, hb, hd, hc⟩
    refine ⟨hl, hb, hd, ?_⟩
    intro a b s t hab hst hbox q hq hpar
    have hlocal := hAB.mono (subset_closure.trans hbox)
    exact hc a b s t hab hst hbox q hq ⟨hpar.1, hlocal.weakSolution_iff.mpr hpar.2⟩
  · rintro ⟨hl, hb, hd, hc⟩
    refine ⟨hl, hb, hd, ?_⟩
    intro a b s t hab hst hbox q hq hpar
    have hlocal := hAB.mono (subset_closure.trans hbox)
    exact hc a b s t hab hst hbox q hq ⟨hpar.1, hlocal.weakSolution_iff.mp hpar.2⟩

/-- Field agreement preserves the reflected box comparisons in `def:superparabolic`. -/
theorem FieldsAgree.subparabolic_iff (hAB : FieldsAgree U A B) :
    IsSubparabolic p A U v ↔ IsSubparabolic p B U v :=
  FieldsAgree.superparabolic_iff hAB

/-- Field agreement preserves the upper class for the same datum in `def:perron`. -/
theorem FieldsAgree.upperPerronClass_eq (hAB : FieldsAgree U A B) (f : C(frontier U, ℝ)) :
    upperPerronClass p A U f = upperPerronClass p B U f := by
  ext q
  exact and_congr_left' (FieldsAgree.superparabolic_iff hAB)

/-- Field agreement preserves the lower class for the same datum in `def:perron`. -/
theorem FieldsAgree.lowerPerronClass_eq (hAB : FieldsAgree U A B) (f : C(frontier U, ℝ)) :
    lowerPerronClass p A U f = lowerPerronClass p B U f := by
  ext q
  exact and_congr_left' (FieldsAgree.subparabolic_iff hAB)

/-- Agreement on the equation domain preserves the upper envelope of `def:perron`. -/
theorem FieldsAgree.upperPerronEnvelope_eq (hAB : FieldsAgree U A B) (f : C(frontier U, ℝ)) :
    upperPerronEnvelope p A U f = upperPerronEnvelope p B U f := by
  unfold upperPerronEnvelope
  rw [FieldsAgree.upperPerronClass_eq hAB f]

/-- Agreement on the equation domain preserves the lower envelope of `def:perron`. -/
theorem FieldsAgree.lowerPerronEnvelope_eq (hAB : FieldsAgree U A B) (f : C(frontier U, ℝ)) :
    lowerPerronEnvelope p A U f = lowerPerronEnvelope p B U f := by
  unfold lowerPerronEnvelope
  rw [FieldsAgree.lowerPerronClass_eq hAB f]

/-- Field agreement on the domain preserves resolutivity in `def:regularity`. -/
theorem FieldsAgree.isResolutive_iff (hAB : FieldsAgree U A B) (f : C(frontier U, ℝ)) :
    IsResolutive p A U f ↔ IsResolutive p B U f := by
  unfold IsResolutive
  rw [FieldsAgree.upperPerronEnvelope_eq hAB f, FieldsAgree.lowerPerronEnvelope_eq hAB f]

/-- Field agreement on the domain preserves boundary regularity in `def:regularity`. -/
theorem FieldsAgree.regularBoundaryPoint_iff (hAB : FieldsAgree U A B) (ζ : frontier U) :
    IsRegularBoundaryPoint p A U ζ ↔ IsRegularBoundaryPoint p B U ζ := by
  unfold IsRegularBoundaryPoint
  exact forall_congr' fun f => by rw [FieldsAgree.upperPerronEnvelope_eq hAB f]

end Comparison

section Perron

variable (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
  (f : C(frontier U, ℝ))

/-- Reflection exchanges the lower envelope and the negative upper envelope at the negated datum in `def:perron`. -/
theorem lowerPerronEnvelope_eq_neg_upper (y : Space n × ℝ) :
    lowerPerronEnvelope p A U f y = -upperPerronEnvelope p A U (-f) y := by
  classical
  have hLU (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ lowerPerronClass p A U f) :
      (fun z => -v z) ∈ upperPerronClass p A U (-f) := by
    rcases hv with ⟨hv,⟨c,hc⟩,hb⟩
    refine ⟨hv,⟨-c,?_⟩,?_⟩
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      change (-f ζ : ℝ) ≤ Filter.liminf (fun z => -v z) (𝓝[U] (ζ : PParabolic.Space n × ℝ))
      rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hb ζ)
  have hUL (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ upperPerronClass p A U (-f)) :
      (fun z => -v z) ∈ lowerPerronClass p A U f := by
    rcases hv with ⟨hv,⟨c,hc⟩,hb⟩
    refine ⟨?_,⟨-c,?_⟩,?_⟩
    · change IsSuperparabolic p A U (fun z => - -v z)
      simpa only [neg_neg] using hv
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      rw [show (fun z => -v z) = -v from rfl, EReal.limsup_neg]
      have hh := EReal.neg_le_neg_iff.mpr (hb ζ)
      simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using hh
  change (⨆ v : lowerPerronClass p A U f, v.1 y) =
    -(⨅ v : upperPerronClass p A U (-f), v.1 y)
  apply le_antisymm
  · apply iSup_le
    intro v
    have hv : (⨅ w : upperPerronClass p A U (-f), w.1 y) ≤ -v.1 y :=
      iInf_le (fun w : upperPerronClass p A U (-f) => w.1 y) ⟨fun z => -v.1 z,hLU v.1 v.2⟩
    have hh := EReal.neg_le_neg_iff.mpr hv
    simpa only [neg_neg] using hh
  · have hh : -(⨆ v : lowerPerronClass p A U f, v.1 y) ≤
        (⨅ w : upperPerronClass p A U (-f), w.1 y) := by
      apply le_iInf
      intro w
      have hw : -w.1 y ≤ (⨆ v : lowerPerronClass p A U f, v.1 y) :=
        le_iSup (fun v : lowerPerronClass p A U f => v.1 y) ⟨fun z => -w.1 z,hUL w.1 w.2⟩
      have ht := EReal.neg_le_neg_iff.mpr hw
      simpa only [neg_neg] using ht
    have ht := EReal.neg_le_neg_iff.mpr hh
    simpa only [neg_neg] using ht

/-- Upper and lower Perron attainment give the same regularity predicate in `def:regularity`. -/
theorem isRegularBoundaryPoint_iff_lower (ζ : frontier U) :
    IsRegularBoundaryPoint p A U ζ ↔
      ∀ g : C(frontier U, ℝ),
        Tendsto (lowerPerronEnvelope p A U g) (𝓝[U] (ζ : Space n × ℝ)) (𝓝 (g ζ : EReal)) := by
  constructor
  · intro h g
    have hu := (h (-g)).neg
    convert hu using 1
    · funext y
      exact lowerPerronEnvelope_eq_neg_upper p A U g y
    · simp
  · intro h g
    have hl := (h (-g)).neg
    convert hl using 1
    · funext y
      rw [lowerPerronEnvelope_eq_neg_upper, neg_neg, neg_neg]
    · simp

end Perron

section Prototype

variable (p : Exponent) (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal)
  (f : C(frontier U, ℝ))

/-- Box comparison at the p-flux recovers the prototype in `def:superparabolic`. -/
theorem isSuperparabolic_pLaplace :
    IsSuperparabolic p (pLaplace p) U v ↔ PParabolic.IsSuperparabolic p U v := by
  constructor
  · rintro ⟨hl, hb, hd, hc⟩
    refine ⟨hl, hb, hd, fun a b s t hab hst hbox q hq hpar => ?_⟩
    have ho : IsOpen (comparisonBox a b s t) :=
      (Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo
    exact hc a b s t hab hst hbox q hq ((isParabolic_pLaplace_of_isOpen ho).mpr hpar)
  · rintro ⟨hl, hb, hd, hc⟩
    refine ⟨hl, hb, hd, fun a b s t hab hst hbox q hq hpar => ?_⟩
    have ho : IsOpen (comparisonBox a b s t) :=
      (Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo
    exact hc a b s t hab hst hbox q hq ((isParabolic_pLaplace_of_isOpen ho).mp hpar)

/-- Reflected box comparison at the p-flux recovers the prototype in `def:superparabolic`. -/
theorem isSubparabolic_pLaplace :
    IsSubparabolic p (pLaplace p) U v ↔ PParabolic.IsSubparabolic p U v :=
  isSuperparabolic_pLaplace p U _

/-- The upper class at the p-flux equals the prototype class in `def:perron`. -/
theorem upperPerronClass_pLaplace :
    upperPerronClass p (pLaplace p) U f = PParabolic.upperPerronClass p U f := by
  ext q
  exact and_congr_left' (isSuperparabolic_pLaplace p U q)

/-- The lower class at the p-flux equals the prototype class in `def:perron`. -/
theorem lowerPerronClass_pLaplace :
    lowerPerronClass p (pLaplace p) U f = PParabolic.lowerPerronClass p U f := by
  ext q
  exact and_congr_left' (isSubparabolic_pLaplace p U q)

/-- The upper envelope at the p-flux equals the prototype envelope in `def:perron`. -/
theorem upperPerronEnvelope_pLaplace :
    upperPerronEnvelope p (pLaplace p) U f = PParabolic.upperPerronEnvelope p U f := by
  unfold upperPerronEnvelope PParabolic.upperPerronEnvelope
  rw [upperPerronClass_pLaplace]

/-- The lower envelope at the p-flux equals the prototype envelope in `def:perron`. -/
theorem lowerPerronEnvelope_pLaplace :
    lowerPerronEnvelope p (pLaplace p) U f = PParabolic.lowerPerronEnvelope p U f := by
  unfold lowerPerronEnvelope PParabolic.lowerPerronEnvelope
  rw [lowerPerronClass_pLaplace]

/-- Regularity at the p-flux is prototype boundary regularity in `def:regularity`. -/
theorem isRegularBoundaryPoint_pLaplace (ζ : frontier U) :
    IsRegularBoundaryPoint p (pLaplace p) U ζ ↔ PParabolic.IsRegularBoundaryPoint p U ζ := by
  unfold IsRegularBoundaryPoint PParabolic.IsRegularBoundaryPoint
  exact forall_congr' fun g => by rw [upperPerronEnvelope_pLaplace]

/-- Resolutivity at the p-flux is prototype resolutivity in `def:regularity`. -/
theorem isResolutive_pLaplace :
    IsResolutive p (pLaplace p) U f ↔ PParabolic.IsResolutive p U f := by
  unfold IsResolutive PParabolic.IsResolutive
  rw [upperPerronEnvelope_pLaplace, lowerPerronEnvelope_pLaplace]

end Prototype

/-- One global extension with the constants of `eq:resol-coefficient-continuity` gives
equivalent resolutivity for every datum of `def:perron` on the local domain. -/
theorem exists_globalResolutivityExtension_isResolutive_iff
    (p : Exponent) (ν Λ : ℝ) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (A : StructureOperator n) (hA : IsLocalResolutivityStructure p ν Λ U A) :
    ∃ B : StructureOperator n, IsResolutivityStructure p ν Λ B ∧ FieldsAgree U A B ∧
      ∀ f : C(frontier U, ℝ), IsResolutive p A U f ↔ IsResolutive p B U f := by
  obtain ⟨B, hB, hAB⟩ := exists_globalResolutivityExtension p ν Λ U hU hne A hA
  exact ⟨B, hB, hAB, fun f => FieldsAgree.isResolutive_iff hAB f⟩

end Internal

/-- Superparabolicity includes openness of the comparison domain in `def:superparabolic`. -/
def IsSuperparabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal) : Prop :=
  IsOpen U ∧ Internal.IsSuperparabolic p A U v

/-- Subparabolicity on an open domain is superparabolicity of the reflection in `def:superparabolic`. -/
def IsSubparabolic (p : Exponent) (A : StructureOperator n)
    (U : Set (Space n × ℝ)) (v : Space n × ℝ → EReal) : Prop :=
  IsSuperparabolic p A U (fun z => -v z)

section Comparison

variable {p : Exponent} {A B : StructureOperator n} {U V : Set (Space n × ℝ)}
  {v w : Space n × ℝ → EReal}

/-- Superparabolicity restricts to open subsets in `def:superparabolic`. -/
theorem IsSuperparabolic.restrict (h : IsSuperparabolic p A U v)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsSuperparabolic p A V v :=
  ⟨hV, Internal.IsSuperparabolic.restrict h.2 hV hVU⟩

/-- The minimum of two superparabolic functions is superparabolic in `def:superparabolic`. -/
theorem IsSuperparabolic.min (hv : IsSuperparabolic p A U v)
    (hw : IsSuperparabolic p A U w) : IsSuperparabolic p A U (fun z => min (v z) (w z)) :=
  ⟨hv.1, Internal.IsSuperparabolic.min hv.2 hw.2⟩

/-- Agreement on the open domain preserves superparabolicity in `def:superparabolic`. -/
theorem FieldsAgree.superparabolic_iff (hAB : FieldsAgree U A B) :
    IsSuperparabolic p A U v ↔ IsSuperparabolic p B U v :=
  and_congr_right' (Internal.FieldsAgree.superparabolic_iff hAB)

/-- Agreement on the open domain preserves subparabolicity in `def:superparabolic`. -/
theorem FieldsAgree.subparabolic_iff (hAB : FieldsAgree U A B) :
    IsSubparabolic p A U v ↔ IsSubparabolic p B U v :=
  hAB.superparabolic_iff

end Comparison

/-- The p-flux recovers prototype superparabolicity together with openness in `def:superparabolic`. -/
theorem isSuperparabolic_pLaplace (p : Exponent) (U : Set (Space n × ℝ))
    (v : Space n × ℝ → EReal) :
    IsSuperparabolic p (pLaplace p) U v ↔ IsOpen U ∧ PParabolic.IsSuperparabolic p U v :=
  and_congr_right' (Internal.isSuperparabolic_pLaplace p U v)

/-- The p-flux recovers prototype subparabolicity together with openness in `def:superparabolic`. -/
theorem isSubparabolic_pLaplace (p : Exponent) (U : Set (Space n × ℝ))
    (v : Space n × ℝ → EReal) :
    IsSubparabolic p (pLaplace p) U v ↔ IsOpen U ∧ PParabolic.IsSubparabolic p U v :=
  and_congr_right' (Internal.isSubparabolic_pLaplace p U v)

/-- On an open set the p-flux gives the prototype superparabolic predicate in `def:superparabolic`. -/
theorem isSuperparabolic_pLaplace_of_isOpen (p : Exponent) {U : Set (Space n × ℝ)}
    (hU : IsOpen U) (v : Space n × ℝ → EReal) :
    IsSuperparabolic p (pLaplace p) U v ↔ PParabolic.IsSuperparabolic p U v :=
  (isSuperparabolic_pLaplace p U v).trans (and_iff_right hU)

/-- On an open set the p-flux gives the prototype subparabolic predicate in `def:superparabolic`. -/
theorem isSubparabolic_pLaplace_of_isOpen (p : Exponent) {U : Set (Space n × ℝ)}
    (hU : IsOpen U) (v : Space n × ℝ → EReal) :
    IsSubparabolic p (pLaplace p) U v ↔ PParabolic.IsSubparabolic p U v :=
  (isSubparabolic_pLaplace p U v).trans (and_iff_right hU)

/-- The nonempty bounded open domain of the Perron classes in `def:perron`. -/
structure PerronDomain (n : ℕ) where
  carrier : Set (Space n × ℝ)
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  isBounded : Bornology.IsBounded carrier

section Perron

variable (p : Exponent) (A : StructureOperator n) (Ω : PerronDomain n)

/-- The upper competitors on the bounded open domain in `def:perron`. -/
def upperPerronClass (f : C(frontier Ω.carrier, ℝ)) : Set (Space n × ℝ → EReal) :=
  Internal.upperPerronClass p A Ω.carrier f

/-- The lower competitors on the bounded open domain in `def:perron`. -/
def lowerPerronClass (f : C(frontier Ω.carrier, ℝ)) : Set (Space n × ℝ → EReal) :=
  Internal.lowerPerronClass p A Ω.carrier f

/-- The pointwise infimum of upper competitors at an interior point in `def:perron`. -/
def upperPerronEnvelope (f : C(frontier Ω.carrier, ℝ)) (z : Ω.carrier) : EReal :=
  ⨅ v : upperPerronClass p A Ω f, v.val z.val

/-- The pointwise supremum of lower competitors at an interior point in `def:perron`. -/
def lowerPerronEnvelope (f : C(frontier Ω.carrier, ℝ)) (z : Ω.carrier) : EReal :=
  ⨆ v : lowerPerronClass p A Ω f, v.val z.val

/-- The two Perron envelopes agree at every interior point in `def:regularity`. -/
def IsResolutive (f : C(frontier Ω.carrier, ℝ)) : Prop :=
  ∀ z : Ω.carrier, lowerPerronEnvelope p A Ω f z = upperPerronEnvelope p A Ω f z

/-- The interior equality is exactly the equality on the fixed carrier in `def:regularity`. -/
theorem PerronDomain.isResolutive_iff (f : C(frontier Ω.carrier, ℝ)) :
    IsResolutive p A Ω f ↔ Internal.IsResolutive p A Ω.carrier f :=
  ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.val z.property⟩

/-- The upper envelope attains every continuous datum at the point in `def:regularity`. -/
def IsRegularBoundaryPoint (ζ : frontier Ω.carrier) : Prop :=
  ∀ f : C(frontier Ω.carrier, ℝ),
    Tendsto (upperPerronEnvelope p A Ω f) (comap Subtype.val (𝓝[Ω.carrier] ζ.val))
      (𝓝 (f ζ : EReal))

/-- Restricting the within-domain approach to the interior preserves the limit in `def:regularity`. -/
theorem PerronDomain.isRegularBoundaryPoint_iff (ζ : frontier Ω.carrier) :
    IsRegularBoundaryPoint p A Ω ζ ↔ Internal.IsRegularBoundaryPoint p A Ω.carrier ζ := by
  have hmem : range (Subtype.val : Ω.carrier → Space n × ℝ) ∈ 𝓝[Ω.carrier] ζ.val := by
    rw [Subtype.range_coe]
    exact self_mem_nhdsWithin
  exact forall_congr' fun f =>
    tendsto_comap'_iff (m := Internal.upperPerronEnvelope p A Ω.carrier f) hmem

/-- Reflection exchanges the interior envelopes for opposite data in `def:perron`. -/
theorem lowerPerronEnvelope_eq_neg_upper (f : C(frontier Ω.carrier, ℝ)) (z : Ω.carrier) :
    lowerPerronEnvelope p A Ω f z = -upperPerronEnvelope p A Ω (-f) z :=
  Internal.lowerPerronEnvelope_eq_neg_upper p A Ω.carrier f z.val

/-- The within-domain limits of the two typed envelopes give the same regularity in `def:regularity`. -/
theorem isRegularBoundaryPoint_iff_lower (ζ : frontier Ω.carrier) :
    IsRegularBoundaryPoint p A Ω ζ ↔
      ∀ f : C(frontier Ω.carrier, ℝ),
        Tendsto (lowerPerronEnvelope p A Ω f) (comap Subtype.val (𝓝[Ω.carrier] ζ.val))
          (𝓝 (f ζ : EReal)) := by
  constructor
  · intro h f
    have hu := (h (-f)).neg
    convert hu using 1
    · funext z
      exact lowerPerronEnvelope_eq_neg_upper p A Ω f z
    · simp
  · intro h f
    have hl := (h (-f)).neg
    convert hl using 1
    · funext z
      rw [lowerPerronEnvelope_eq_neg_upper, neg_neg, neg_neg]
    · simp

end Perron

section FieldAgreement

variable {p : Exponent} {A B : StructureOperator n} {Ω : PerronDomain n}

/-- Field agreement preserves the upper competitors on the same domain in `def:perron`. -/
theorem FieldsAgree.upperPerronClass_eq (hAB : FieldsAgree Ω.carrier A B)
    (f : C(frontier Ω.carrier, ℝ)) :
    upperPerronClass p A Ω f = upperPerronClass p B Ω f :=
  Internal.FieldsAgree.upperPerronClass_eq hAB f

/-- Field agreement preserves the lower competitors on the same domain in `def:perron`. -/
theorem FieldsAgree.lowerPerronClass_eq (hAB : FieldsAgree Ω.carrier A B)
    (f : C(frontier Ω.carrier, ℝ)) :
    lowerPerronClass p A Ω f = lowerPerronClass p B Ω f :=
  Internal.FieldsAgree.lowerPerronClass_eq hAB f

/-- Field agreement preserves the upper envelope on the interior in `def:perron`. -/
theorem FieldsAgree.upperPerronEnvelope_eq (hAB : FieldsAgree Ω.carrier A B)
    (f : C(frontier Ω.carrier, ℝ)) :
    upperPerronEnvelope p A Ω f = upperPerronEnvelope p B Ω f := by
  unfold upperPerronEnvelope
  rw [hAB.upperPerronClass_eq (Ω := Ω) f]

/-- Field agreement preserves the lower envelope on the interior in `def:perron`. -/
theorem FieldsAgree.lowerPerronEnvelope_eq (hAB : FieldsAgree Ω.carrier A B)
    (f : C(frontier Ω.carrier, ℝ)) :
    lowerPerronEnvelope p A Ω f = lowerPerronEnvelope p B Ω f := by
  unfold lowerPerronEnvelope
  rw [hAB.lowerPerronClass_eq (Ω := Ω) f]

/-- Field agreement preserves resolutivity on the Perron domain in `def:regularity`. -/
theorem FieldsAgree.isResolutive_iff (hAB : FieldsAgree Ω.carrier A B)
    (f : C(frontier Ω.carrier, ℝ)) :
    IsResolutive p A Ω f ↔ IsResolutive p B Ω f := by
  unfold IsResolutive
  rw [hAB.upperPerronEnvelope_eq (Ω := Ω) f, hAB.lowerPerronEnvelope_eq (Ω := Ω) f]

/-- Field agreement preserves regularity at every frontier point in `def:regularity`. -/
theorem FieldsAgree.regularBoundaryPoint_iff (hAB : FieldsAgree Ω.carrier A B)
    (ζ : frontier Ω.carrier) :
    IsRegularBoundaryPoint p A Ω ζ ↔ IsRegularBoundaryPoint p B Ω ζ := by
  unfold IsRegularBoundaryPoint
  exact forall_congr' fun f => by rw [hAB.upperPerronEnvelope_eq (Ω := Ω) f]

end FieldAgreement

/-- A single global field extension preserves resolutivity for every datum of `def:perron`. -/
theorem exists_globalResolutivityExtension_isResolutive_iff
    (p : Exponent) (ν Λ : ℝ) (Ω : PerronDomain n)
    (A : StructureOperator n) (hA : IsLocalResolutivityStructure p ν Λ Ω.carrier A) :
    ∃ B : StructureOperator n, IsResolutivityStructure p ν Λ B ∧ FieldsAgree Ω.carrier A B ∧
      ∀ f : C(frontier Ω.carrier, ℝ), IsResolutive p A Ω f ↔ IsResolutive p B Ω f := by
  obtain ⟨B, hB, hAB⟩ :=
    exists_globalResolutivityExtension p ν Λ Ω.carrier Ω.isOpen Ω.nonempty A hA
  exact ⟨B, hB, hAB, fun f => hAB.isResolutive_iff (Ω := Ω) f⟩

section Prototype

variable (p : Exponent) (Ω : PerronDomain n) (f : C(frontier Ω.carrier, ℝ))

/-- The p-flux upper class is the exact prototype class on the carrier in `def:perron`. -/
theorem upperPerronClass_pLaplace :
    upperPerronClass p (pLaplace p) Ω f = PParabolic.upperPerronClass p Ω.carrier f :=
  Internal.upperPerronClass_pLaplace p Ω.carrier f

/-- The p-flux lower class is the exact prototype class on the carrier in `def:perron`. -/
theorem lowerPerronClass_pLaplace :
    lowerPerronClass p (pLaplace p) Ω f = PParabolic.lowerPerronClass p Ω.carrier f :=
  Internal.lowerPerronClass_pLaplace p Ω.carrier f

/-- At each interior point the p-flux upper envelope gives the prototype value in `def:perron`. -/
theorem upperPerronEnvelope_pLaplace :
    upperPerronEnvelope p (pLaplace p) Ω f =
      fun z : Ω.carrier => PParabolic.upperPerronEnvelope p Ω.carrier f z.val := by
  unfold upperPerronEnvelope PParabolic.upperPerronEnvelope
  rw [upperPerronClass_pLaplace]

/-- At each interior point the p-flux lower envelope gives the prototype value in `def:perron`. -/
theorem lowerPerronEnvelope_pLaplace :
    lowerPerronEnvelope p (pLaplace p) Ω f =
      fun z : Ω.carrier => PParabolic.lowerPerronEnvelope p Ω.carrier f z.val := by
  unfold lowerPerronEnvelope PParabolic.lowerPerronEnvelope
  rw [lowerPerronClass_pLaplace]

/-- The p-flux gives the exact prototype boundary predicate in `def:regularity`. -/
theorem isRegularBoundaryPoint_pLaplace (ζ : frontier Ω.carrier) :
    IsRegularBoundaryPoint p (pLaplace p) Ω ζ ↔
      PParabolic.IsRegularBoundaryPoint p Ω.carrier ζ :=
  (PerronDomain.isRegularBoundaryPoint_iff p (pLaplace p) Ω ζ).trans
    (Internal.isRegularBoundaryPoint_pLaplace p Ω.carrier ζ)

/-- The p-flux gives the exact prototype resolutivity predicate in `def:regularity`. -/
theorem isResolutive_pLaplace :
    IsResolutive p (pLaplace p) Ω f ↔ PParabolic.IsResolutive p Ω.carrier f :=
  (PerronDomain.isResolutive_iff p (pLaplace p) Ω f).trans
    (Internal.isResolutive_pLaplace p Ω.carrier f)

end Prototype

end PParabolic.Coefficient
