/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
import PParabolic.Supersolutions.Comparison.TranslationRestriction
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import PParabolic.Equation.Weak.RawEnergyAdapters
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import Mathlib.Tactic.Ring

/-! Finite-cylinder energy competitors and unit-height truncation. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

/-- The finite-cylinder
energy of a value and its physical spatial gradient, with the exact
`essSup (1/2 ∫ u²) + ∫ |∇u|^p` normalization. -/
def energyCost {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : ℝ≥0∞ :=
  essSup (fun t => ∫⁻ x in d.domain.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
      (volume.restrict (Ioo d.bottom d.top)) +
    ∫⁻ z in d.domain.carrier ×ˢ Ioo d.bottom d.top,
      ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume

/-- A measurable
value on the finite cylinder represented almost everywhere by a zero-trace
Sobolev profile in time `L^{p.q}`, with vanishing averaged squared value at
the bottom of the cylinder. -/
def HasZeroReferenceValuesOnCylinder {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (u : Space n × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u
      (volume.restrict (GeneralReference.cylinder d.toReferenceCylinder)) ∧
    (∃ w : ℝ → Sobolev p d.domain.geometry.1,
      MemLp w p.q (volume.restrict (Ioo d.bottom d.top)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo d.bottom d.top),
        w t ∈ FunctionSpaces.Internal.zeroTraceSubspace p d.domain.geometry.1) ∧
      ∀ᵐ t ∂volume.restrict (Ioo d.bottom d.top),
        (w t).val.fst =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
          fun x => u (x, t)) ∧
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Ioo d.bottom (d.bottom + δ),
        ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞))

/-- A
finite-window superparabolic competitor with the source's zero-trace, averaged
bottom, coherent-gradient, and nonnegativity requirements, and pointwise
majorization of the unit indicator on the compact set. -/
def IsEnergyCompetitor {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : Prop :=
  IsSuperparabolic p (GeneralReference.cylinder d.toReferenceCylinder)
      (fun z => (u z : EReal)) ∧
    HasZeroReferenceValuesOnCylinder p d u ∧
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (GeneralReference.cylinder d.toReferenceCylinder) u G ∧
    (∀ z : GeneralReference.cylinder d.toReferenceCylinder, 0 ≤ u z.val) ∧
    (∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      Set.indicator d.compactSet (fun _ => (1 : ℝ)) z.val ≤ u z.val) ∧
    energyCost p d u G < ⊤

/-- The infimum of the
finite-cylinder energies over genuine zero-reference energy competitors. -/
def energyCapacity {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) : ℝ≥0∞ :=
  sInf ((fun q : (Space n × ℝ → ℝ) × (Space n × ℝ → HilbertVec n) =>
    energyCost p d q.1 q.2) ''
      {q | IsEnergyCompetitor p d q.1 q.2})
private noncomputable def oneSobolev {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) : Sobolev p d.domain.geometry.1 := by
  let D := d.domain.carrier
  let hD := d.domain.geometry.1
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
  let w : FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun _ => 1
      grad := fun _ _ => 0
      memLp := memLp_const 1
      gradMemLp := fun _ => MemLp.zero
      hasWeakGradient := Equation.Internal.LocalEnergy.Weak.weakGradient_const D 1 }
  let hgrad : MemLp (fun x => HilbertVec.ofVec (w.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp w.gradMemLp
  let pair : FunctionSpaces.SobolevLpPair p D :=
    WithLp.toLp p.q (w.memLp.toLp w.toFun, hgrad.toLp (fun x => HilbertVec.ofVec (w.grad x)))
  refine ⟨pair, (FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p pair).2 ?_⟩
  refine ⟨w, ?_, ?_⟩
  · exact w.memLp.coeFn_toLp
  · exact hgrad.coeFn_toLp

private theorem one_sobolev_value_ae {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) :
    ((oneSobolev p d).val.fst : Space n → ℝ) =ᵐ[volume.restrict d.domain.carrier]
      fun _ => 1 := by
  classical
  let D := d.domain.carrier
  let hD := d.domain.geometry.1
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
  let w : FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun _ => 1
      grad := fun _ _ => 0
      memLp := memLp_const 1
      gradMemLp := fun _ => MemLp.zero
      hasWeakGradient := Equation.Internal.LocalEnergy.Weak.weakGradient_const D 1 }
  change (oneSobolev p d).val.fst =ᵐ[volume.restrict D] _
  have hw := w.memLp.coeFn_toLp
  have hpair : (oneSobolev p d).val.fst = w.memLp.toLp w.toFun := by
    simp [oneSobolev, D, w]
  rw [hpair]
  exact hw

private noncomputable def clipSobolev {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (z : Sobolev p d.domain.geometry.1) : Sobolev p d.domain.geometry.1 :=
  z - FunctionSpaces.Internal.Replacement.Order.positivePartClass
    (z - oneSobolev p d)

private theorem norm_positivePartClass_le {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {hD : IsOpen D} (z : Sobolev p hD) :
    ‖FunctionSpaces.Internal.Replacement.Order.positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst‖ ≤
      ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z]
      with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [Sobolev.norm_eq, Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _)
        (FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le z)
        p.pos.le))
    (one_div_pos.mpr p.pos).le

private theorem clip_sobolev_norm_le {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (z : Sobolev p d.domain.geometry.1) :
    ‖clipSobolev p d z‖ ≤ 2 * ‖z‖ + ‖oneSobolev p d‖ := by
  calc
    ‖clipSobolev p d z‖ ≤ ‖z‖ +
        ‖FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (z - oneSobolev p d)‖ := norm_sub_le _ _
    _ ≤ ‖z‖ + ‖z - oneSobolev p d‖ :=
      add_le_add le_rfl
        (norm_positivePartClass_le (n := n) (p := p)
          (D := d.domain.carrier) (hD := d.domain.geometry.1)
          (z - oneSobolev p d))
    _ ≤ ‖z‖ + (‖z‖ + ‖oneSobolev p d‖) := by
      exact add_le_add le_rfl (norm_sub_le _ _)
    _ = 2 * ‖z‖ + ‖oneSobolev p d‖ := by ring

private theorem clip_sobolev_continuous {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) :
    Continuous (clipSobolev p d) := by
  have hpos : Continuous (FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (p := p) (ho := d.domain.geometry.1)) :=
    FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass
  change Continuous (fun z => z -
    FunctionSpaces.Internal.Replacement.Order.positivePartClass (z - oneSobolev p d))
  exact continuous_id.sub (hpos.comp (continuous_id.sub continuous_const))

private theorem clip_sobolev_value_ae {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (z : Sobolev p d.domain.geometry.1) :
    ((clipSobolev p d z).val.fst : Space n → ℝ) =ᵐ[volume.restrict d.domain.carrier]
      fun x => min (z.val.fst x) 1 := by
  dsimp [clipSobolev]
  filter_upwards [Lp.coeFn_sub z.val.fst
      (FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (z - oneSobolev p d)).val.fst,
    Lp.coeFn_sub z.val.fst (oneSobolev p d).val.fst,
    one_sobolev_value_ae p d,
    FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae
      (z - oneSobolev p d)] with x hclip hsub hone hpos
  change ((z.val.fst -
      (FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (z - oneSobolev p d)).val.fst : Lp ℝ p.q
          (volume.restrict d.domain.carrier)) : Space n → ℝ) x =
    min (z.val.fst x) 1
  rw [hclip]
  change z.val.fst x -
      (FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (z - oneSobolev p d)).val.fst x = min (z.val.fst x) 1
  have hpos' :
      ((FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (z - oneSobolev p d)).val.fst : Space n → ℝ) x =
        max ((z - oneSobolev p d).val.fst x) 0 := hpos
  have hsub' : ((z - oneSobolev p d).val.fst : Space n → ℝ) x =
      z.val.fst x - (oneSobolev p d).val.fst x := hsub
  have hone' : ((oneSobolev p d).val.fst : Space n → ℝ) x = 1 := hone
  rw [hpos', hsub', hone']
  by_cases h : z.val.fst x ≤ 1
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    simp
  · have h' : 1 < z.val.fst x := lt_of_not_ge h
    rw [min_eq_right h'.le, max_eq_left (sub_nonneg.mpr h'.le)]
    linarith

private theorem clip_sobolev_preserves_zero_trace {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n)
    (z : Sobolev p d.domain.geometry.1)
    (hz : z ∈ FunctionSpaces.Internal.zeroTraceSubspace p d.domain.geometry.1) :
    clipSobolev p d z ∈
      FunctionSpaces.Internal.zeroTraceSubspace p d.domain.geometry.1 := by
  change z.val ∈ FunctionSpaces.zeroTraceGraph p d.domain.geometry.1 at hz
  obtain ⟨w, hwv, _hwg⟩ := hz
  obtain ⟨wplus, hwplus, _hgradplus⟩ :=
    FunctionSpaces.Internal.exists_w10p_positivePart p w (c := 1) (by norm_num)
  obtain ⟨wclip, hwclip, _hgradclip⟩ :=
    FunctionSpaces.Internal.exists_w10p_sub d.domain.geometry.1 p w wplus
  have hclipVal :
      ((clipSobolev p d z).val.fst : Space n → ℝ) =ᵐ[volume.restrict d.domain.carrier]
        wclip.toW1pFunction.toFun := by
    filter_upwards [clip_sobolev_value_ae p d z, hwv] with x hmin hwx
    have hiden : min (w.toFun x) 1 = wclip.toFun x := by
      rw [hwclip, hwplus]
      by_cases h : w.toFun x ≤ 1
      · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · have h' : 1 < w.toFun x := lt_of_not_ge h
        simp [min_eq_right h'.le, max_eq_left (sub_nonneg.mpr h'.le)]
    rw [hmin, hwx]
    exact hiden
  have hsobEq : clipSobolev p d z =
      FunctionSpaces.ZeroTraceClass.toSobolev (p := p)
        (hD := d.domain.geometry.1)
        (FunctionSpaces.W10pFunction.Internal.toSobolevZero (p := p)
          (hD := d.domain.geometry.1) wclip) := by
    apply Sobolev.value_injective (p := p) (hD := d.domain.geometry.1)
    apply Lp.ext
    exact hclipVal.trans
      (FunctionSpaces.W10pFunction.Internal.toSobolevZero_fst_ae (p := p)
        (hD := d.domain.geometry.1) wclip).symm
  change (clipSobolev p d z).val ∈ FunctionSpaces.zeroTraceGraph p d.domain.geometry.1
  rw [hsobEq]
  exact (FunctionSpaces.W10pFunction.Internal.toSobolevZero (p := p)
    (hD := d.domain.geometry.1) wclip).property

private theorem clipSquare_le (r : ℝ) : (min r 1) ^ 2 ≤ r ^ 2 := by
  by_cases h : r ≤ 1
  · rw [min_eq_left h]
  · have h' : 1 ≤ r := le_of_not_ge h
    rw [min_eq_right h']
    nlinarith

private theorem has_zero_reference_values_clip {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (u : Space n × ℝ → ℝ)
    (hzero : HasZeroReferenceValuesOnCylinder p d u) :
    HasZeroReferenceValuesOnCylinder p d (fun z => min (u z) 1) := by
  rcases hzero with ⟨huMeas, ⟨w, hwLp, htrace, hvalue⟩, hbottom⟩
  let μt := volume.restrict (Ioo d.bottom d.top)
  let clipProfile : ℝ → Sobolev p d.domain.geometry.1 :=
    fun t => clipSobolev p d (w t)
  have hclipAEM : AEStronglyMeasurable clipProfile μt :=
    (clip_sobolev_continuous p d).comp_aestronglyMeasurable hwLp.aestronglyMeasurable
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hnorm : MemLp (fun t => ‖clipProfile t‖) p.q μt := by
    apply ((hwLp.norm.const_mul (2 : ℝ)).add
      (memLp_const ‖oneSobolev p d‖)).mono' hclipAEM.norm
    filter_upwards with t
    change ‖‖clipSobolev p d (w t)‖‖ ≤
      (2 : ℝ) * ‖w t‖ + ‖oneSobolev p d‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact clip_sobolev_norm_le p d (w t)
  have hclipLp : MemLp clipProfile p.q μt := (memLp_norm_iff hclipAEM).mp hnorm
  have htraceClip : ∀ᵐ t ∂μt,
      clipProfile t ∈ FunctionSpaces.Internal.zeroTraceSubspace p d.domain.geometry.1 := by
    filter_upwards [htrace] with t ht
    exact clip_sobolev_preserves_zero_trace p d (w t) ht
  have hvalueClip : ∀ᵐ t ∂μt,
      (clipProfile t).val.fst =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
        fun x => min (u (x, t)) 1 := by
    filter_upwards [hvalue] with t ht
    filter_upwards [clip_sobolev_value_ae p d (w t), ht] with x hclip hvalue
    rw [hclip, hvalue]
  have hle (δ : ℝ) :
      (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo d.bottom (d.bottom + δ),
            ∫⁻ x in d.domain.carrier,
              ENNReal.ofReal ((min (u (x, t)) 1) ^ 2) ≤
        (ENNReal.ofReal δ)⁻¹ *
          ∫⁻ t in Ioo d.bottom (d.bottom + δ),
            ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2) := by
    have hinner :
        ∫⁻ t in Ioo d.bottom (d.bottom + δ),
          ∫⁻ x in d.domain.carrier,
            ENNReal.ofReal ((min (u (x, t)) 1) ^ 2) ≤
        ∫⁻ t in Ioo d.bottom (d.bottom + δ),
          ∫⁻ x in d.domain.carrier, ENNReal.ofReal ((u (x, t)) ^ 2) := by
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (clipSquare_le (u (x, t)))
    simpa only [mul_comm] using
      (mul_le_mul_left hinner ((ENNReal.ofReal δ)⁻¹))
  refine ⟨(LipschitzWith.id.min_const (1 : ℝ)).continuous.comp_aestronglyMeasurable huMeas,
    ⟨clipProfile, hclipLp, htraceClip, hvalueClip⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbottom
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hle)

/-- Every finite-cylinder energy competitor can be capped at height one without
increasing its energy. The witness carries the corresponding truncated
physical gradient, and all zero-data conditions remain on the finite window. -/
theorem exists_energyCompetitor_min_one {n : ℕ} (p : Exponent)
    (d : GeneralReference.CapacityDatum n) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (h : IsEnergyCompetitor p d u G) :
    ∃ G' : Space n × ℝ → HilbertVec n,
      IsEnergyCompetitor p d (fun z => min (u z) 1) G' ∧
      energyCost p d (fun z => min (u z) 1) G' ≤ energyCost p d u G := by
  rcases h with ⟨hsuper, hzero, hcoh, hnonneg, hcontact, hfinite⟩
  let Q := GeneralReference.cylinder d.toReferenceCylinder
  let G' : Space n × ℝ → HilbertVec n := fun z => if u z < 1 then G z else 0
  have hQopen : IsOpen Q := by
    dsimp [Q, GeneralReference.cylinder, PParabolic.spaceTimeCylinder]
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hsuperMin : IsSuperparabolic p Q
      (fun z => min (u z : EReal) (1 : EReal)) :=
    hsuper.min (IsSuperparabolic.const p Q hQopen 1)
  have hsuper' : IsSuperparabolic p Q
      (fun z => ((min (u z) 1 : ℝ) : EReal)) := by
    apply PParabolic.IsSuperparabolic.congr_on hsuperMin
    intro z hz
    rfl
  have hzero' : HasZeroReferenceValuesOnCylinder p d (fun z => min (u z) 1) :=
    has_zero_reference_values_clip p d u hzero
  have hcoh' : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
      (fun z => min (u z) 1) G' := by
    have hraw := Equation.Internal.Comparison.coherentGradient_hasRawEnergy hzero.1 hcoh
    have hraw' := hraw.min_const 1
    exact hraw'.coherent
  have hnonneg' : ∀ z : Q, 0 ≤ min (u z.val) 1 := by
    intro z
    exact le_min (hnonneg z) (by norm_num)
  have hcontact' : ∀ z : Q,
      Set.indicator d.compactSet (fun _ => (1 : ℝ)) z.val ≤ min (u z.val) 1 := by
    intro z
    by_cases hz : z.val ∈ d.compactSet
    · rw [Set.indicator_of_mem hz]
      have hu1 : 1 ≤ u z.val := by
        simpa only [Set.indicator_of_mem hz] using hcontact z
      rw [min_eq_right hu1]
    · rw [Set.indicator_of_notMem hz]
      exact le_min (hnonneg z) (by norm_num)
  have htime : essSup (fun t => ∫⁻ x in d.domain.carrier,
      ENNReal.ofReal ((1 / 2 : ℝ) * (min (u (x, t)) 1) ^ 2))
        (volume.restrict (Ioo d.bottom d.top)) ≤
      essSup (fun t => ∫⁻ x in d.domain.carrier,
        ENNReal.ofReal ((1 / 2 : ℝ) * u (x, t) ^ 2))
          (volume.restrict (Ioo d.bottom d.top)) := by
    refine essSup_mono_ae (ae_of_all _ ?_) ⟨0, fun _ _ => bot_le⟩
      ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    intro t
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (clipSquare_le (u (x, t))) (by norm_num)
  have hgradient :
      ∫⁻ z in d.domain.carrier ×ˢ Ioo d.bottom d.top,
          ENNReal.ofReal (‖G' z‖ ^ p.val) ∂volume ≤
        ∫⁻ z in d.domain.carrier ×ˢ Ioo d.bottom d.top,
          ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume := by
    apply lintegral_mono
    intro z
    dsimp [G']
    split_ifs with hz
    · rfl
    · simp [p.pos.ne']
  have hcost : energyCost p d (fun z => min (u z) 1) G' ≤
      energyCost p d u G := by
    dsimp [energyCost]
    exact add_le_add htime hgradient
  refine ⟨G', ⟨hsuper', hzero', hcoh', hnonneg', hcontact', ?_⟩, hcost⟩
  exact lt_of_le_of_lt hcost hfinite


end PParabolic.GeneralReference

end
