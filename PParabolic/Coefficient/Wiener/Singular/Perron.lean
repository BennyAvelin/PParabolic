/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Singular.Definitions
import PParabolic.Coefficient.Comparison.StoppedLocalization

/-! Boundary data and past comparison for `lem:perron-irregularity`. -/

public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- On the frontier of the Perron domain, choose a continuous datum supported in the prescribed open
set, valued between zero and the height, and equal to the height near the origin. -/
theorem exists_past_boundary_datum (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (O : Set (Space n × ℝ)) (hO : IsOpen O) (h0O : (0 : Space n × ℝ) ∈ O)
    (h : ℝ) (hh : 0 < h) :
    ∃ (g : C(frontier Θ.carrier, ℝ)), tsupport g ⊆ Subtype.val ⁻¹' O ∧
      (∀ ζ, g ζ ∈ Icc 0 h) ∧ (∀ᶠ ζ in 𝓝 (⟨0,hzero⟩ : frontier Θ.carrier), g ζ = h) := by
  have h0 : ({0} : Set (Space n × ℝ)) ⊆ O := singleton_subset_iff.mpr h0O
  obtain ⟨V, hV, h0V, hVO⟩ := normal_exists_closure_subset isClosed_singleton hO h0
  obtain ⟨W, hW, h0W, hWV⟩ := normal_exists_closure_subset isClosed_singleton hV h0V
  have hdisjoint : Disjoint Vᶜ (closure W) :=
    disjoint_left.mpr fun _ hz hzw => hz (hWV hzw)
  obtain ⟨f, hfzero, hfone, hfrange⟩ :=
    exists_continuous_zero_one_of_isClosed hV.isClosed_compl isClosed_closure hdisjoint
  let g : C(frontier Θ.carrier, ℝ) :=
    ⟨fun ζ => h * f ζ.val, continuous_const.mul (f.continuous.comp continuous_subtype_val)⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · have hs : Function.support g ⊆ Subtype.val ⁻¹' closure V := by
      intro ζ hζ
      by_contra hz
      have hf : f ζ.val = 0 := hfzero (fun hzV => hz (subset_closure hzV))
      apply hζ
      change h * f ζ.val = 0
      rw [hf, mul_zero]
    exact (closure_minimal hs (isClosed_closure.preimage continuous_subtype_val)).trans
      (preimage_mono hVO)
  · intro ζ
    change 0 ≤ h * f ζ.val ∧ h * f ζ.val ≤ h
    have hζ := hfrange ζ.val
    exact ⟨mul_nonneg hh.le hζ.1, mul_le_of_le_one_right hh.le hζ.2⟩
  · have hnear : Subtype.val ⁻¹' W ∈ 𝓝 (⟨0,hzero⟩ : frontier Θ.carrier) :=
      (hW.preimage continuous_subtype_val).mem_nhds (h0W (mem_singleton 0))
    filter_upwards [hnear] with ζ hζ
    have hf : f ζ.val = 1 := hfone (subset_closure hζ)
    change h * f ζ.val = h
    rw [hf, mul_one]

set_option linter.unusedVariables false in
/-- Restrict a lower Perron competitor to the past and order its negative-time boundary
limits against the majorant. -/
theorem past_boundary_order (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (U : Space n × ℝ → ℝ)
    (hU : _root_.PParabolic.Coefficient.IsSuperparabolic p A (pastPart Θ) (fun z => (U z : EReal)))
    (hU₀ : ∀ z ∈ pastPart Θ, 0 ≤ U z) (hUb : BddAbove (U '' pastPart Θ))
    (h : ℝ) (hh : 0 < h) (O : Set (Space n × ℝ)) (hO : IsOpen O)
    (h0O : (0 : Space n × ℝ) ∈ O)
    (hcontact : ∀ ζ : frontier Θ.carrier, ζ.val ∈ O → ζ.val.2 < 0 →
      (h : EReal) ≤ Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val))
    (g : C(frontier Θ.carrier, ℝ)) (hg : tsupport g ⊆ Subtype.val ⁻¹' O)
    (hg₀ : ∀ ζ, g ζ ∈ Icc 0 h)
    (hgh : ∀ᶠ ζ in 𝓝 (⟨0,hzero⟩ : frontier Θ.carrier), g ζ = h)
    (v : Space n × ℝ → EReal) (hv : v ∈ _root_.PParabolic.Coefficient.lowerPerronClass p A Θ g) :
    _root_.PParabolic.Coefficient.IsSubparabolic p A (pastPart Θ) v ∧ (∀ ζ : frontier Θ.carrier, ζ.val.2 < 0 →
      Filter.limsup v (𝓝[pastPart Θ] ζ.val) ≤ (g ζ : EReal) ∧
      (g ζ : EReal) ≤ Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val) ∧
      ⊥ < Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val) ∧
      Filter.limsup v (𝓝[pastPart Θ] ζ.val) < ⊤) := by
  have hpast : pastPart Θ ⊆ Θ.carrier := inter_subset_left
  have hvneg : _root_.PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier (fun z => -v z) := ⟨Θ.isOpen, hv.1⟩
  refine ⟨hvneg.restrict hU.1 hpast, ?_⟩
  intro ζ hζt
  have hnegative : IsOpen {z : Space n × ℝ | z.2 < 0} :=
    isOpen_lt continuous_snd continuous_const
  have hnhds : 𝓝[pastPart Θ] ζ.val = 𝓝[Θ.carrier] ζ.val :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hnegative.mem_nhds hζt))
  have hvlim : Filter.limsup v (𝓝[pastPart Θ] ζ.val) ≤ (g ζ : EReal) := by
    rw [hnhds]
    exact hv.2.2 ζ
  have hUlim : (0 : EReal) ≤ Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val) :=
    Filter.le_liminf_of_le (h := Filter.eventually_of_mem self_mem_nhdsWithin
      (fun z hz => EReal.coe_nonneg.mpr (hU₀ z hz)))
  refine ⟨hvlim, ?_, (EReal.bot_lt_coe 0).trans_le hUlim,
    hvlim.trans_lt (EReal.coe_lt_top (g ζ))⟩
  by_cases hζO : ζ.val ∈ O
  · exact (EReal.coe_le_coe_iff.mpr (hg₀ ζ).2).trans (hcontact ζ hζO hζt)
  · have hgzero : g ζ = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hζO (hg hz))
    rw [hgzero]
    exact hUlim

set_option linter.unusedVariables false in
/-- Apply the structural stopped comparison at time zero to a lower Perron competitor
and the superparabolic majorant. -/
theorem structural_past_comparison (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (U : Space n × ℝ → ℝ)
    (hU : _root_.PParabolic.Coefficient.IsSuperparabolic p A (pastPart Θ) (fun z => (U z : EReal)))
    (hU₀ : ∀ z ∈ pastPart Θ, 0 ≤ U z) (hUb : BddAbove (U '' pastPart Θ))
    (g : C(frontier Θ.carrier, ℝ)) (v : Space n × ℝ → EReal)
    (hv : v ∈ _root_.PParabolic.Coefficient.lowerPerronClass p A Θ g)
    (horder : ∀ ζ : frontier Θ.carrier, ζ.val.2 < 0 →
      Filter.limsup v (𝓝[pastPart Θ] ζ.val) ≤
        Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val)) :
    ∀ z ∈ pastPart Θ, v z ≤ (U z : EReal) := by
  have hpast : pastPart Θ ⊆ Θ.carrier := inter_subset_left
  have hvneg : _root_.PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier (fun z => -v z) := ⟨Θ.isOpen, hv.1⟩
  have hvpast : _root_.PParabolic.Coefficient.IsSubparabolic p A (pastPart Θ) v := hvneg.restrict hU.1 hpast
  obtain ⟨c, hc⟩ := hv.2.1
  intro z hz
  refine Internal.stoppedOpenSetComparison hn p hp ν Λ ν₁ A (pastPart Θ) hU.1
    (Θ.isBounded.subset hpast) 0 (fun y => (U y : EReal)) v hU hvpast ?_ z hz hz.2
  intro ζ hζ hζt
  have hζclosure := frontier_subset_closure hζ
  let : NeBot (𝓝[pastPart Θ] ζ) := mem_closure_iff_nhdsWithin_neBot.mp hζclosure
  have hζfront : ζ ∈ frontier Θ.carrier := by
    rw [hU.1.frontier_eq] at hζ
    rw [Θ.isOpen.frontier_eq]
    exact ⟨closure_mono hpast hζclosure, fun hζΘ => hζ.2 ⟨hζΘ, hζt⟩⟩
  have hUlim : (0 : EReal) ≤ Filter.liminf (fun y => (U y : EReal)) (𝓝[pastPart Θ] ζ) :=
    Filter.le_liminf_of_le (h := eventually_of_mem self_mem_nhdsWithin
      fun y hy => EReal.coe_nonneg.mpr (hU₀ y hy))
  have hvlim : Filter.limsup v (𝓝[pastPart Θ] ζ) ≤ (c : EReal) :=
    Filter.limsup_le_of_le (h := eventually_of_mem self_mem_nhdsWithin
      fun y hy => hc y (hpast hy))
  exact ⟨(EReal.bot_lt_coe 0).trans_le hUlim, hvlim.trans_lt (EReal.coe_lt_top c),
    horder ⟨ζ, hζfront⟩ hζt⟩

/-- The whole-domain lower Perron envelope is bounded by the majorant on
the past. -/
theorem lower_envelope_le_past_majorant (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (U : Space n × ℝ → ℝ)
    (hU : _root_.PParabolic.Coefficient.IsSuperparabolic p A (pastPart Θ) (fun z => (U z : EReal)))
    (hU₀ : ∀ z ∈ pastPart Θ, 0 ≤ U z) (hUb : BddAbove (U '' pastPart Θ))
    (h : ℝ) (hh : 0 < h) (O : Set (Space n × ℝ)) (hO : IsOpen O)
    (h0O : (0 : Space n × ℝ) ∈ O)
    (hcontact : ∀ ζ : frontier Θ.carrier, ζ.val ∈ O → ζ.val.2 < 0 →
      (h : EReal) ≤ Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val))
    (g : C(frontier Θ.carrier, ℝ)) (hg : tsupport g ⊆ Subtype.val ⁻¹' O)
    (hg₀ : ∀ ζ, g ζ ∈ Icc 0 h)
    (hgh : ∀ᶠ ζ in 𝓝 (⟨0,hzero⟩ : frontier Θ.carrier), g ζ = h) :
    ∀ z : pastPart Θ, _root_.PParabolic.Coefficient.lowerPerronEnvelope p A Θ g ⟨z.val,z.property.1⟩ ≤ (U z.val : EReal) := by
  intro z
  change (⨆ v : _root_.PParabolic.Coefficient.lowerPerronClass p A Θ g, v.val z.val) ≤ (U z.val : EReal)
  refine iSup_le fun v => ?_
  have hboundary :=
    (past_boundary_order hn p hp ν Λ ν₁ A Θ hzero U hU hU₀ hUb h hh O hO h0O
      hcontact g hg hg₀ hgh v.val v.property).2
  exact structural_past_comparison hn p hp ν Λ ν₁ A Θ hzero U hU hU₀ hUb g v.val
    v.property (fun ζ hζ => ((hboundary ζ hζ).1).trans (hboundary ζ hζ).2.1)
    z.val z.property

set_option linter.unusedVariables false in
/-- The strict deficit along the past sequence obstructs lower Perron boundary attainment. -/
theorem lower_boundary_obstruction (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (U : Space n × ℝ → ℝ)
    (h : ℝ) (hh : 0 < h) (g : C(frontier Θ.carrier, ℝ)) (hg : g ⟨0,hzero⟩ = h)
    (z : ℕ → pastPart Θ) (hz : Tendsto (fun k => (z k).val) atTop (𝓝 0))
    (hgap : Filter.limsup (fun k => (U (z k).val : EReal)) atTop < (h : EReal))
    (horder : ∀ z : pastPart Θ, _root_.PParabolic.Coefficient.lowerPerronEnvelope p A Θ g ⟨z.val,z.property.1⟩ ≤ (U z.val : EReal)) :
    Filter.limsup (fun k => _root_.PParabolic.Coefficient.lowerPerronEnvelope p A Θ g ⟨(z k).val,(z k).property.1⟩) atTop <
      (g ⟨0,hzero⟩ : EReal) := by
  rw [hg]
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun k => horder (z k))).trans_lt hgap

set_option linter.unusedVariables false in
/-- A strict sequential deficit for the past majorant forces irregularity at the origin
(`lem:perron-irregularity`). -/
theorem irregular_from_past_majorant (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (U : Space n × ℝ → ℝ)
    (hU : _root_.PParabolic.Coefficient.IsSuperparabolic p A (pastPart Θ) (fun z => (U z : EReal)))
    (hU₀ : ∀ z ∈ pastPart Θ, 0 ≤ U z) (hUb : BddAbove (U '' pastPart Θ))
    (h : ℝ) (hh : 0 < h) (O : Set (Space n × ℝ)) (hO : IsOpen O)
    (h0O : (0 : Space n × ℝ) ∈ O)
    (hcontact : ∀ ζ : frontier Θ.carrier, ζ.val ∈ O → ζ.val.2 < 0 →
      (h : EReal) ≤ Filter.liminf (fun z => (U z : EReal)) (𝓝[pastPart Θ] ζ.val)) :
    (∃ (z : ℕ → pastPart Θ) (hz : Tendsto (fun k => (z k).val) atTop (𝓝 0)),
      Filter.limsup (fun k => (U (z k).val : EReal)) atTop < (h : EReal)) →
    ¬ _root_.PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0,hzero⟩ := by
  rintro ⟨z, hz, hgap⟩ hregular
  obtain ⟨g, hg, hg₀, hgh⟩ := exists_past_boundary_datum Θ hzero O hO h0O h hh
  have horder := lower_envelope_le_past_majorant hn p hp ν Λ ν₁ A Θ hzero U hU hU₀ hUb
    h hh O hO h0O hcontact g hg hg₀ hgh
  have hdeficit := lower_boundary_obstruction hn p hp ν Λ ν₁ A Θ hzero U h hh g
    hgh.self_of_nhds z hz hgap horder
  let w (k : ℕ) : Θ.carrier := ⟨(z k).val, (z k).property.1⟩
  have hw : Tendsto w atTop (comap Subtype.val (𝓝[Θ.carrier] (0 : Space n × ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨hz, Eventually.of_forall fun k => (w k).property⟩)
  have hlimit := ((_root_.PParabolic.Coefficient.isRegularBoundaryPoint_iff_lower p A Θ ⟨0,hzero⟩).mp hregular g).comp hw
  exact hdeficit.ne hlimit.limsup_eq

end PParabolic.Coefficient.Internal
