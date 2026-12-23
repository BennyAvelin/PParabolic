/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Coefficient.Foundations.AffineReference
import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport

/-! Intrinsic coefficient normalization in `eq:coefficient-scaling` (forthcoming revision of
arXiv:2610.26466). -/

public section

namespace PParabolic.Coefficient.Internal

open MeasureTheory
open Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeHomeomorph scaledGradient)
open Equation.Internal.LocalEnergy.Scaling (scaledValue)

variable {n : ℕ}

/-- The pointwise formula for the intrinsic coefficient field in `eq:coefficient-scaling`
(forthcoming revision of arXiv:2610.26466). -/
theorem coefficientScalingFormula (p : Exponent) (A : StructureOperator n) (z₀ : Space n × ℝ)
    (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (z : Space n × ℝ) (ξ : HilbertVec n) :
    rescaledOperator p A z₀ r q hr hq z ξ = (r / q) ^ (p.val - 1) •
      A (affineSpaceTime z₀.1 z₀.2 r (q ^ (2 - p.val) * r ^ p.val) z) ((q / r) • ξ) :=
  rfl

set_option linter.unusedVariables false in
/-- Intrinsic normalization in `eq:coefficient-scaling` (forthcoming revision of arXiv:2610.26466)
preserves the Wiener structure with the same constants. -/
theorem coefficientScalingSameStructure (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) (rescaledOperator p A z₀ r q hr hq) :=
  isWienerStructure_rescaledOperator p ν Λ (wienerMonotonicityConstant p ν₁) A z₀ r q hr hq

set_option linter.unusedVariables false in
/-- Intrinsic normalization transports the signed residual, weak supersolutions, and Riesz measures. -/
theorem coefficientScalingMassTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : (Space n × ℝ) → ℝ)
    (G : (Space n × ℝ) → HilbertVec n) (hData : WeakData p A U u G 0) :
    let s := q ^ (2 - p.val) * r ^ p.val;
    let Φ := affineSpaceTime z₀.1 z₀.2 r s;
    let B := rescaledOperator p A z₀ r q hr hq;
    let v := scaledValue z₀.1 z₀.2 r s q u;
    let H := scaledGradient z₀.1 z₀.2 r s q G;
    let hs : 0 < s := (by exact mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _));
    (∀ φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U),
      (∫ z in U, weakIntegrand A u G (affinePushTest z₀ hr hs U φ) z) =
        q * r ^ n * ∫ z in Φ ⁻¹' U, weakIntegrand B v H φ z) ∧
    (_root_.PParabolic.Coefficient.IsWeakSupersolutionWith p B (Φ ⁻¹' U) v H ↔ _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) ∧
    (_root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G → ∃ (μ : Measure U) (η : Measure (Φ ⁻¹' U)),
      IsRieszMeasureWith p A U u G μ ∧ IsRieszMeasureWith p B (Φ ⁻¹' U) v H η ∧
      μ = ENNReal.ofReal (q * r ^ n) •
        Measure.map (fun z : Φ ⁻¹' U => (⟨Φ z.val, z.property⟩ : U)) η) := by
  intro s Φ B v H hs
  have hmass : 0 < q * r ^ n := mul_pos hq (pow_pos hr n)
  have hresidual (φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U)) :
      (∫ z in U, weakIntegrand A u G (affinePushTest z₀ hr hs U φ) z) =
        q * r ^ n * ∫ z in Φ ⁻¹' U, weakIntegrand B v H φ z := by
    have h := integral_weakIntegrand_affine (p := p) (A := A) (u := u) (G := G) z₀ hr hq hs φ
    rw [timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq] at h
    change (∫ z in Φ ⁻¹' U, weakIntegrand B v H φ z) = _ at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hmass.ne', one_mul]
  have hsupersolution :
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p B (Φ ⁻¹' U) v H ↔ _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G := by
    have hzero : positiveAffineSource z₀ r q s 0 hr hq hs = 0 := by
      funext z
      simp [positiveAffineSource, affineSource]
    have h := isWeakSupersolutionWith_rescaled_iff (p := p) (A := A) (U := U)
      (u := u) (G := G) (f := 0) (ν := ν) (Λ := Λ) z₀ hr hq
    change _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p B (Φ ⁻¹' U) v H
      (positiveAffineSource z₀ r q s 0 hr hq hs) ↔ _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G at h
    rw [hzero] at h
    exact h
  refine ⟨hresidual, hsupersolution, fun hu => ?_⟩
  obtain ⟨η, hη, _⟩ := existsUnique_rieszMeasureWith (hsupersolution.mpr hu)
  let e : (Φ ⁻¹' U) ≃ₜ U := (affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).sets rfl
  let μ : Measure U := ENNReal.ofReal (q * r ^ n) • Measure.map e η
  let : Measure.Regular η := hη.2.2.1
  let : Measure.Regular (Measure.map e η) := Measure.Regular.map e
  let : Measure.Regular μ := Measure.Regular.smul ENNReal.ofReal_ne_top
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  refine ⟨μ, η, ⟨hData, inferInstance, inferInstance, ?_⟩, hη, rfl⟩
  intro ψ
  calc
    (∫ z in U, weakIntegrand A u G ψ z) =
        q * r ^ n * ∫ z in Φ ⁻¹' U,
          weakIntegrand B v H (affinePullTest z₀ hr hs U ψ) z := by
      simpa only [affine_push_pull_test] using hresidual (affinePullTest z₀ hr hs U ψ)
    _ = q * r ^ n * ∫ z : Φ ⁻¹' U, ψ.val (Φ z.val) ∂η :=
      congrArg (fun x : ℝ => q * r ^ n * x) (hη.2.2.2 (affinePullTest z₀ hr hs U ψ))
    _ = ∫ z : U, ψ.val z.val ∂μ := by
      rw [show μ = ENNReal.ofReal (q * r ^ n) • Measure.map e η from rfl,
        integral_smul_measure, ENNReal.toReal_ofReal hmass.le,
        e.measurableEmbedding.integral_map, smul_eq_mul]
      rfl

open Set
open scoped ENNReal
open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox lowerRegularization)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)
open Equation.LocalEnergy.Scaling (affineSpace affineSpaceHomeomorph affineTime)
open Equation.Internal.LocalEnergy.Scaling (affineTimeHomeomorph affineTimeHomeomorph_symm_apply)
open Regularity.Internal.LocalEnergy.Weak (intrinsic_affine_jacobian)

private theorem affine_comparison_geometry (z₀ : Space n × ℝ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (lo hi : Space n) (b c : ℝ) :
    let Φ := affineSpaceTime z₀.1 z₀.2 r s
    let l := affineSpace z₀.1 r lo
    let h := affineSpace z₀.1 r hi
    let β := affineTime z₀.2 s b
    let γ := affineTime z₀.2 s c
    Φ ⁻¹' comparisonBox l h β γ = comparisonBox lo hi b c ∧
      Φ ⁻¹' comparisonBoundary l h β γ = comparisonBoundary lo hi b c := by
  intro Φ l h β γ
  let X := affineSpaceHomeomorph z₀.1 hr
  let T := affineTimeHomeomorph z₀.2 hs
  have hx (x y : Space n) (i : Fin n) : X x i < X y i ↔ x i < y i := by
    change z₀.1 i + r * x i < z₀.1 i + r * y i ↔ _
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr]
  have ht : StrictMono T := fun a b hab =>
    add_lt_add_right (mul_lt_mul_of_pos_left hab hs) z₀.2
  have hsp : X ⁻¹' spatialBox l h = spatialBox lo hi := by
    ext x
    change (∀ i, X lo i < X x i ∧ X x i < X hi i) ↔ _
    simp only [hx, spatialBox, mem_ofPred_eq]
  constructor
  · ext z
    change ((∀ i, X lo i < X z.1 i ∧ X z.1 i < X hi i) ∧
      T b < T z.2 ∧ T z.2 < T c) ↔ _
    simp only [hx, ht.lt_iff_lt, comparisonBox, mem_ofPred_eq]
  · have hc := (X.preimage_closure (spatialBox l h)).trans (congrArg closure hsp)
    have hf := (X.preimage_frontier (spatialBox l h)).trans (congrArg frontier hsp)
    ext z
    change (z.1 ∈ X ⁻¹' closure (spatialBox l h) ∧ T z.2 = T b) ∨
      (z.1 ∈ X ⁻¹' frontier (spatialBox l h) ∧ T b ≤ T z.2 ∧ T z.2 ≤ T c) ↔ _
    simp only [hc, hf, T.injective.eq_iff, ht.le_iff_le, comparisonBoundary,
      mem_union, mem_prod, mem_singleton_iff, mem_Icc]

private theorem affine_value_measurable (z₀ : Space n × ℝ) {r q s : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) :
    AEStronglyMeasurable (scaledValue z₀.1 z₀.2 r s q u)
      (volume.restrict (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)) ↔
      AEStronglyMeasurable u (volume.restrict U) := by
  let F := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  have hm := (F.measurableEmbedding.aestronglyMeasurable_map_iff
    (μ := volume.restrict (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)) (g := u))
  change AEStronglyMeasurable u (Measure.map (affineSpaceTime z₀.1 z₀.2 r s) _) ↔ _ at hm
  rw [intrinsic_affine_jacobian U z₀.1 r s z₀.2 hr hs,
    aestronglyMeasurable_iff_aemeasurable, aemeasurable_smul_measure_iff (by positivity),
    ← aestronglyMeasurable_iff_aemeasurable] at hm
  change AEStronglyMeasurable (q⁻¹ • (u ∘ F)) _ ↔ _
  exact (aestronglyMeasurable_const_smul_iff₀ (inv_ne_zero hq.ne')).trans hm.symm

private theorem affine_reference_bottom (z₀ : Space n × ℝ) {r q s : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (d : CapacityDatum n) :
    z₀.2 + s * (d.affinePreimage z₀ hr hq hs).bottom = d.bottom := by
  change z₀.2 + s * ((d.bottom - z₀.2) / s) = d.bottom
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne', add_sub_cancel]

private theorem affine_reference_values (hn : 2 ≤ n) (p : Exponent) (z₀ : Space n × ℝ)
    {r q s : ℝ} (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (d : CapacityDatum n)
    (u : Space n × ℝ → ℝ) :
    let e := d.affinePreimage z₀ hr hq hs
    HasZeroReferenceValues p e.domain e.bottom (scaledValue z₀.1 z₀.2 r s q u) ↔
      HasZeroReferenceValues p d.domain d.bottom u := by
  intro e
  have hR := d.toReferenceCylinder.continuation_affinePreimage z₀ hr hs
  have hb : z₀.2 + s * e.bottom = d.bottom := affine_reference_bottom z₀ hr hq hs d
  unfold HasZeroReferenceValues
  refine and_congr ?_ ?_
  · rw [show continuation e.domain e.bottom = _ from hR]
    exact affine_value_measurable z₀ hr hq hs _ u
  · rw [← hb]
    exact and_congr
      (exists_zeroTraceProfile_affine_ray_iff z₀ hn hr hq hs
        d.domain.isOpen d.domain.isBounded e.domain.isOpen)
      (tendsto_initialSquareAverage_affine_iff z₀ hr hq hs)

private theorem affine_lateral_profile (hn : 2 ≤ n) (p : Exponent) (z₀ : Space n × ℝ)
    {r q s : ℝ} (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (d : CapacityDatum n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    let e := d.affinePreimage z₀ hr hq hs
    HasZeroLateralProfile p e.domain (Ioi e.bottom) (scaledValue z₀.1 z₀.2 r s q u)
      (scaledGradient z₀.1 z₀.2 r s q G) ↔ HasZeroLateralProfile p d.domain (Ioi d.bottom) u G := by
  intro e
  let X := affineSpaceHomeomorph z₀.1 hr
  let T := affineTimeHomeomorph z₀.2 hs
  let F := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  have htime : T ⁻¹' Ioi d.bottom = Ioi e.bottom := by
    ext t
    change d.bottom < z₀.2 + s * t ↔ (d.bottom - z₀.2) / s < t
    rw [div_lt_iff₀ hs, sub_lt_iff_lt_add, mul_comm t s, add_comm (s * t)]
  refine ⟨?_, fun h => ?_⟩
  · intro h
    let z₁ : Space n × ℝ := (-(r⁻¹ • z₀.1), -z₀.2 / s)
    have hx : affineSpace z₁.1 r⁻¹ = X.symm :=
      Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq z₀.1 hr
    have ht : affineTime z₁.2 s⁻¹ = T.symm := by
      funext t
      rw [show T = affineTimeHomeomorph z₀.2 hs from rfl, affineTimeHomeomorph_symm_apply]
      change -z₀.2 / s + s⁻¹ * t = (t - z₀.2) / s
      ring
    have hf : affineSpaceTime z₁.1 z₁.2 r⁻¹ s⁻¹ = F.symm := by
      funext z
      exact Prod.ext (congrFun hx z.1) (congrFun ht z.2)
    have hD : affineSpace z₁.1 r⁻¹ ⁻¹' e.domain.carrier = d.domain.carrier := by
      rw [hx]
      change X.symm ⁻¹' (X ⁻¹' d.domain.carrier) = d.domain.carrier
      ext x
      simp only [mem_preimage, X.apply_symm_apply]
    have hI : affineTime z₁.2 s⁻¹ ⁻¹' Ioi e.bottom = Ioi d.bottom := by
      rw [ht, ← htime]
      ext t
      simp only [mem_preimage, T.apply_symm_apply]
    have hu : scaledValue z₁.1 z₁.2 r⁻¹ s⁻¹ q⁻¹ (scaledValue z₀.1 z₀.2 r s q u) = u := by
      funext z
      change (q⁻¹)⁻¹ * (q⁻¹ * u (F (affineSpaceTime z₁.1 z₁.2 r⁻¹ s⁻¹ z))) = u z
      rw [hf, F.apply_symm_apply, inv_inv, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    have hG : scaledGradient z₁.1 z₁.2 r⁻¹ s⁻¹ q⁻¹
        (scaledGradient z₀.1 z₀.2 r s q G) = G := by
      funext z
      change (r⁻¹ / q⁻¹) • ((r / q) • G (F (affineSpaceTime z₁.1 z₁.2 r⁻¹ s⁻¹ z))) = G z
      rw [hf, F.apply_symm_apply, smul_smul,
        show (r⁻¹ / q⁻¹) * (r / q) = 1 by field_simp, one_smul]
    have hback := HasZeroLateralProfileOn.affine hn z₁ (inv_pos.mpr hr) (inv_pos.mpr hq)
      (inv_pos.mpr hs) e.domain.isOpen e.domain.isBounded h
    rw [hI, hu, hG] at hback
    have transfer {D E : Set (Space n)} (hDE : D = E) {hD' : IsOpen D} {hE : IsOpen E}
        (hp : HasZeroLateralProfileOn p hD' (Ioi d.bottom) u G) :
        HasZeroLateralProfileOn p hE (Ioi d.bottom) u G := by
      subst E
      exact hp
    exact transfer hD hback
  · have hforward := HasZeroLateralProfileOn.affine hn z₀ hr hq hs
      d.domain.isOpen d.domain.isBounded h
    rwa [show affineTime z₀.2 s ⁻¹' Ioi d.bottom = Ioi e.bottom from htime] at hforward

private theorem intrinsic_homogeneous_solution (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    let s := q ^ (2 - p.val) * r ^ p.val
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p (rescaledOperator p A z₀ r q hr hq)
      (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) ↔
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G := by
  intro s
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hz : positiveAffineSource z₀ r q s 0 hr hq hs = 0 := by
    funext z
    simp [positiveAffineSource, affineSource]
  have h := isWeakSolutionWith_rescaled_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
    (U := U) (u := u) (G := G) (f := 0) z₀ hr hq
  change _root_.PParabolic.Coefficient.IsWeakSolutionWith p (rescaledOperator p A z₀ r q hr hq)
    (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U) (scaledValue z₀.1 z₀.2 r s q u)
    (scaledGradient z₀.1 z₀.2 r s q G) (positiveAffineSource z₀ r q s 0 hr hq hs) ↔ _ at h
  rwa [hz] at h

private theorem intrinsic_riesz_measure_with (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    {ν Λ : ℝ} (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {U V : Set (Space n × ℝ)} (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
    ∀ (hV : V = affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U) (μ : Measure V),
    let F := (affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).sets hV
    IsRieszMeasureWith p (rescaledOperator p A z₀ r q hr hq) V
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) μ ↔
      IsRieszMeasureWith p A U u G (ENNReal.ofReal (q * r ^ n) • Measure.map F μ) := by
  intro s hs hV μ
  subst V
  intro F
  let k := ENNReal.ofReal (q * r ^ n)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hq (pow_pos hr n))).ne'
  have hinj : Function.Injective (fun μ : Measure (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U) =>
      k • Measure.map F μ) := by
    intro μ η h
    apply F.measurableEmbedding.map_injective
    have hc := congrArg (fun m : Measure U => k⁻¹ • m) h
    simpa only [smul_smul, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_smul] using hc
  have hz : positiveAffineSource z₀ r q s 0 hr hq hs = 0 := by
    funext z
    simp [positiveAffineSource, affineSource]
  have hsup := isWeakSupersolutionWith_rescaled_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
    (U := U) (u := u) (G := G) (f := 0) z₀ hr hq
  change _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p (rescaledOperator p A z₀ r q hr hq)
    (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U) (scaledValue z₀.1 z₀.2 r s q u)
    (scaledGradient z₀.1 z₀.2 r s q G) (positiveAffineSource z₀ r q s 0 hr hq hs) ↔ _ at hsup
  rw [hz] at hsup
  have transport (h : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) :=
    (coefficientScalingMassTransport hn p hp ν Λ ν₁ A z₀ r q hr hq U hU u G h.1).2.2 h
  constructor
  · intro hm
    obtain ⟨μ₀, η, hμ₀, hη, rfl⟩ := transport (hsup.mp hm.to_weakSupersolution)
    rw [hm.measure_eq hη]
    exact hμ₀
  · intro hm
    obtain ⟨μ₀, η, hμ₀, hη, rfl⟩ := transport hm.to_weakSupersolution
    have hme : μ = η := hinj (hm.measure_eq hμ₀)
    exact hme.symm ▸ hη

private theorem support_subset_iff_compl_null {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {K : Set X} (hK : IsClosed K) : μ.support ⊆ K ↔ μ Kᶜ = 0 :=
  ⟨fun h => measure_mono_null (compl_subset_compl.mpr h) μ.measure_compl_support,
    fun h => Measure.support_subset_of_isClosed hK (mem_ae_iff.mpr h)⟩

private theorem support_subset_scaled_map_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (F : X ≃ₜ Y) (μ : Measure X) {k : ℝ≥0∞} (hk : k ≠ 0)
    {K : Set Y} (hK : IsClosed K) :
    μ.support ⊆ F ⁻¹' K ↔ (k • Measure.map F μ).support ⊆ K := by
  rw [support_subset_iff_compl_null μ (hK.preimage F.continuous),
    support_subset_iff_compl_null _ hK, Measure.smul_apply, smul_eq_mul,
    F.measurableEmbedding.map_apply, mul_eq_zero, or_iff_right hk, preimage_compl]

private theorem intrinsic_admissible_sources (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    {ν Λ : ℝ} (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (d : CapacityDatum n) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
    let e := d.affinePreimage z₀ hr hq hs
    let R := continuation d.domain d.bottom
    let V := continuation e.domain e.bottom
    ∀ (hR : V = affineSpaceTime z₀.1 z₀.2 r s ⁻¹' R) (μ : Measure V),
    let F := (affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).sets hR
    μ ∈ admissibleSources p (rescaledOperator p A z₀ r q hr hq) e ↔
      (ENNReal.ofReal (q * r ^ n) • Measure.map F μ) ∈ admissibleSources p A d := by
  intro s hs e R V hR μ F
  let E := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  have hmaps : MapsTo E V R := fun _ hz => (le_of_eq hR) hz
  have hback : MapsTo E.symm R V := by
    intro z hz
    rw [hR]
    change E (E.symm z) ∈ R
    rwa [E.apply_symm_apply]
  have hsupport := support_subset_scaled_map_iff F μ
    (ENNReal.ofReal_pos.mpr (mul_pos hq (pow_pos hr n))).ne'
    (d.isCompact.isClosed.preimage (continuous_subtype_val (p := fun z => z ∈ R)))
  have hK : F ⁻¹' (Subtype.val ⁻¹' d.compactSet) = Subtype.val ⁻¹' e.compactSet := rfl
  change (_ ∧ ∃ u, _) ↔ (_ ∧ ∃ u, _)
  rw [hK] at hsupport
  refine and_congr hsupport ?_
  have transportBound (u : Space n × ℝ → ℝ) :
      (∀ z ∈ V, 0 ≤ scaledValue z₀.1 z₀.2 r s q u z ∧
        scaledValue z₀.1 z₀.2 r s q u z ≤ e.height) ↔
      (∀ z ∈ R, 0 ≤ u z ∧ u z ≤ d.height) := by
    have hpoint (z : Space n × ℝ) :
        (0 ≤ scaledValue z₀.1 z₀.2 r s q u z ∧
          scaledValue z₀.1 z₀.2 r s q u z ≤ e.height) ↔
        (0 ≤ u (E z) ∧ u (E z) ≤ d.height) := by
      change (0 ≤ q⁻¹ * u (E z) ∧ q⁻¹ * u (E z) ≤ d.height / q) ↔ _
      rw [div_eq_inv_mul, mul_nonneg_iff_of_pos_left (inv_pos.mpr hq),
        mul_le_mul_iff_right₀ (inv_pos.mpr hq)]
    refine ⟨fun h z hz => ?_, fun h z hz => (hpoint z).mpr (h (E z) (hmaps hz))⟩
    simpa only [E.apply_symm_apply] using (hpoint (E.symm z)).mp (h _ (hback hz))
  have transport (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
      IsRieszMeasureWith p (rescaledOperator p A z₀ r q hr hq) V
        (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) μ ↔
      IsRieszMeasureWith p A R u G (ENNReal.ofReal (q * r ^ n) • Measure.map F μ) :=
    intrinsic_riesz_measure_with hn p hp (ν := ν) (Λ := Λ) ν₁ A z₀ hr hq (isOpen_continuation d.domain d.bottom) u G hR μ
  constructor
  · rintro ⟨v, hv, ⟨H, hH⟩, hzero⟩
    let u : Space n × ℝ → ℝ := fun z => q * v (E.symm z)
    let G : Space n × ℝ → HilbertVec n := fun z => (q / r) • H (E.symm z)
    have hu : scaledValue z₀.1 z₀.2 r s q u = v := by
      funext z
      change q⁻¹ * (q * v (E.symm (E z))) = v z
      rw [E.symm_apply_apply, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
    have hG : scaledGradient z₀.1 z₀.2 r s q G = H := by
      funext z
      change (r / q) • ((q / r) • H (E.symm (E z))) = H z
      rw [E.symm_apply_apply, smul_smul, show (r / q) * (q / r) = 1 by field_simp, one_smul]
    refine ⟨u, (transportBound u).mp ?_, ⟨G, (transport u G).mp ?_⟩,
      (affine_reference_values hn p z₀ hr hq hs d u).mp ?_⟩
    · simpa only [hu] using hv
    · simpa only [hu, hG] using hH
    · simpa only [hu] using hzero
  · rintro ⟨u, hu, ⟨G, hG⟩, hzero⟩
    exact ⟨scaledValue z₀.1 z₀.2 r s q u, (transportBound u).mpr hu,
      ⟨scaledGradient z₀.1 z₀.2 r s q G, (transport u G).mpr hG⟩,
      (affine_reference_values hn p z₀ hr hq hs d u).mpr hzero⟩

private noncomputable def positiveERealScale (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := (c⁻¹ : ℝ) * x
  left_inv x := by
    change (↑(c⁻¹) : EReal) * ((c : EReal) * x) = x
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
  right_inv x := by
    change (c : EReal) * ((↑(c⁻¹) : EReal) * x) = x
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
  map_rel_iff' := by
    intro x y
    change (c : EReal) * x ≤ (c : EReal) * y ↔ x ≤ y
    constructor
    · intro h
      have hh := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul] using hh
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)

private theorem lowerSemicontinuousOn_scale (S : EReal ≃o EReal) {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → EReal} (h : LowerSemicontinuousOn u U) :
    LowerSemicontinuousOn (fun z => S (u z)) U := by
  intro z hz a ha
  have ha' : S.symm a < u z := by
    apply S.lt_iff_lt.mp
    simpa only [S.apply_symm_apply] using ha
  filter_upwards [h z hz (S.symm a) ha'] with y hy
  simpa only [S.apply_symm_apply] using S.strictMono hy

private theorem scale_comparator {c : ℝ} (hc : 0 < c) (x : ℝ) :
    positiveERealScale c hc (x : EReal) = ((c * x : ℝ) : EReal) :=
  (EReal.coe_mul c x).symm

private theorem affine_superparabolic_forward (p : Exponent) (A B : StructureOperator n)
    (F : (Space n × ℝ) ≃ₜ (Space n × ℝ)) {c : ℝ} (hc : 0 < c)
    (hgeom : ∀ (lo hi : Space n) (b t : ℝ), (∀ i, lo i < hi i) → b < t →
      ∃ (lo' hi' : Space n) (b' t' : ℝ), (∀ i, lo' i < hi' i) ∧ b' < t' ∧
        F ⁻¹' comparisonBox lo' hi' b' t' = comparisonBox lo hi b t ∧
        F ⁻¹' comparisonBoundary lo' hi' b' t' = comparisonBoundary lo hi b t)
    (hpar : ∀ (Q : Set (Space n × ℝ)) (h : Space n × ℝ → ℝ),
      Coefficient.IsParabolic p A Q h ↔
        Coefficient.IsParabolic p B (F ⁻¹' Q) (fun z => c * h (F z)))
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → EReal}
    (hw : Internal.IsSuperparabolic p A U w) :
    Internal.IsSuperparabolic p B (F ⁻¹' U) (fun z => (c : EReal) * w (F z)) := by
  let S := positiveERealScale c hc
  change Internal.IsSuperparabolic p B (F ⁻¹' U) (fun z => S (w (F z)))
  refine ⟨lowerSemicontinuousOn_scale S
    (hw.1.comp F.continuous.continuousOn (fun _ hz => hz)), ?_, ?_, ?_⟩
  · intro z hz hbot
    exact hw.2.1 (F z) hz (S.injective (hbot.trans S.map_bot.symm))
  · have hfin : {z | z ∈ F ⁻¹' U ∧ S (w (F z)) ≠ ⊤} =
        F ⁻¹' {z | z ∈ U ∧ w z ≠ ⊤} := by
      ext z
      change (_ ∧ S (w (F z)) ≠ ⊤) ↔ (_ ∧ w (F z) ≠ ⊤)
      exact and_congr_right' (not_congr (by rw [← S.map_top, S.injective.eq_iff, S.map_top]))
    rw [hfin, ← F.preimage_closure]
    exact preimage_mono hw.2.2.1
  · intro lo hi b t hlo ht hsub h hcont hsol hbd
    obtain ⟨lo', hi', b', t', hlo', ht', hbox, hboundary⟩ := hgeom lo hi b t hlo ht
    let Q := comparisonBox lo' hi' b' t'
    have hcl : F ⁻¹' closure Q = closure (comparisonBox lo hi b t) :=
      (F.preimage_closure Q).trans (congrArg closure hbox)
    have hsub' : closure Q ⊆ U := by
      intro z hz
      obtain ⟨y, rfl⟩ := F.surjective z
      exact hsub (hcl ▸ (show y ∈ F ⁻¹' closure Q from hz))
    let g : Space n × ℝ → ℝ := fun z => c⁻¹ * h (F.symm z)
    have hg : (fun z => c * g (F z)) = h := by
      funext z
      change c * (c⁻¹ * h (F.symm (F z))) = h z
      rw [F.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    have hgcont : ContinuousOn g (closure Q) := continuousOn_const.mul
      (hcont.comp F.symm.continuous.continuousOn fun z hz => by
        rw [← hcl]
        change F (F.symm z) ∈ closure Q
        rwa [F.apply_symm_apply])
    have hgsol : Coefficient.IsParabolic p A Q g := by
      apply (hpar Q g).mpr
      rwa [show F ⁻¹' Q = _ from hbox, hg]
    have hgbd : ∀ z ∈ comparisonBoundary lo' hi' b' t', (g z : EReal) ≤ w z := by
      intro z hz
      obtain ⟨y, rfl⟩ := F.surjective z
      have hy : y ∈ comparisonBoundary lo hi b t := hboundary ▸
        (show y ∈ F ⁻¹' comparisonBoundary lo' hi' b' t' from hz)
      apply S.le_iff_le.mp
      rw [show S (g (F y) : EReal) = (h y : EReal) by
        rw [scale_comparator, congrFun hg y]]
      exact hbd y hy
    intro y hy
    have hFy : y ∈ F ⁻¹' Q := by
      rw [show F ⁻¹' Q = _ from hbox]
      exact hy
    have hy' := S.monotone (hw.2.2.2 lo' hi' b' t' hlo' ht' hsub' g hgcont hgsol hgbd (F y) hFy)
    rwa [show S (g (F y) : EReal) = (h y : EReal) by rw [scale_comparator, congrFun hg y]] at hy'

private theorem intrinsic_parabolic (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let Φ := affineSpaceTime z₀.1 z₀.2 r s
    Coefficient.IsParabolic p A U u ↔ Coefficient.IsParabolic p (rescaledOperator p A z₀ r q hr hq)
      (Φ ⁻¹' U) (scaledValue z₀.1 z₀.2 r s q u) := by
  intro s Φ
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let F := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  have hz : positiveAffineSource z₀ r q s 0 hr hq hs = 0 := by
    funext z
    simp [positiveAffineSource, affineSource]
  have hw := isWeakSolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
    (U := U) (u := u) (f := 0) z₀ hr hq hs
  change _root_.PParabolic.Coefficient.IsWeakSolution p (positiveTimedAffineOperator p A z₀ r q
    (q ^ (2 - p.val) * r ^ p.val) hr hq hs) (Φ ⁻¹' U)
    (scaledValue z₀.1 z₀.2 r s q u) (positiveAffineSource z₀ r q s 0 hr hq hs) ↔ _ at hw
  rw [timedAffineOperator_intrinsic, hz] at hw
  unfold Coefficient.IsParabolic
  refine and_congr ?_ hw.symm
  constructor
  · intro hu
    exact continuousOn_const.mul (hu.comp F.continuous.continuousOn (fun _ hz => hz))
  · intro hu
    have hm : MapsTo F.symm U (Φ ⁻¹' U) := by
      intro z hz
      change F (F.symm z) ∈ U
      rwa [F.apply_symm_apply]
    have hcomp := hu.comp F.symm.continuous.continuousOn hm
    have hrec (z : Space n × ℝ) :
        q * scaledValue z₀.1 z₀.2 r s q u (F.symm z) = u z := by
      change q * (q⁻¹ * u (F (F.symm z))) = _
      rw [F.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    have hv : ContinuousOn (fun z => q * scaledValue z₀.1 z₀.2 r s q u (F.symm z)) U :=
      continuousOn_const.mul hcomp
    exact hv.congr (fun z _ => (hrec z).symm)

private theorem intrinsic_superparabolic (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (U : Set (Space n × ℝ)) (w : Space n × ℝ → EReal) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let Φ := affineSpaceTime z₀.1 z₀.2 r s
    Internal.IsSuperparabolic p A U w ↔
      Internal.IsSuperparabolic p (rescaledOperator p A z₀ r q hr hq)
        (Φ ⁻¹' U) (fun z => (q⁻¹ : ℝ) * w (Φ z)) := by
  intro s Φ
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let X := affineSpaceHomeomorph z₀.1 hr
  let T := affineTimeHomeomorph z₀.2 hs
  let F := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  let B := rescaledOperator p A z₀ r q hr hq
  have hx (x y : Space n) (i : Fin n) : X x i < X y i ↔ x i < y i := by
    change z₀.1 i + r * x i < z₀.1 i + r * y i ↔ _
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr]
  have ht : StrictMono T := fun a b hab =>
    add_lt_add_right (mul_lt_mul_of_pos_left hab hs) z₀.2
  have hfgeom (lo hi : Space n) (b t : ℝ) :
      F ⁻¹' comparisonBox (X lo) (X hi) (T b) (T t) = comparisonBox lo hi b t ∧
      F ⁻¹' comparisonBoundary (X lo) (X hi) (T b) (T t) = comparisonBoundary lo hi b t :=
    affine_comparison_geometry z₀ hr hs lo hi b t
  change _ ↔ Internal.IsSuperparabolic p B (F ⁻¹' U) (fun z => (q⁻¹ : ℝ) * w (F z))
  constructor
  · refine affine_superparabolic_forward p A B F (inv_pos.mpr hq) ?_
      (intrinsic_parabolic p (ν := ν) (Λ := Λ) A z₀ hr hq)
    intro lo hi b t hlo hbt
    exact ⟨X lo, X hi, T b, T t, fun i => (hx lo hi i).mpr (hlo i), ht hbt, hfgeom lo hi b t⟩
  · intro h
    have hgeom (lo hi : Space n) (b t : ℝ) (hlo : ∀ i, lo i < hi i) (hbt : b < t) :
        ∃ (lo' hi' : Space n) (b' t' : ℝ), (∀ i, lo' i < hi' i) ∧ b' < t' ∧
          F.symm ⁻¹' comparisonBox lo' hi' b' t' = comparisonBox lo hi b t ∧
          F.symm ⁻¹' comparisonBoundary lo' hi' b' t' = comparisonBoundary lo hi b t := by
      have hp := hfgeom (X.symm lo) (X.symm hi) (T.symm b) (T.symm t)
      simp only [X.apply_symm_apply, T.apply_symm_apply] at hp
      refine ⟨X.symm lo, X.symm hi, T.symm b, T.symm t, ?_, ?_, ?_, ?_⟩
      · intro i
        apply (hx _ _ i).mp
        simpa only [X.apply_symm_apply] using hlo i
      · apply ht.lt_iff_lt.mp
        simpa only [T.apply_symm_apply] using hbt
      · rw [← hp.1, ← preimage_comp]
        simp only [Function.comp_def, F.apply_symm_apply, preimage_id']
      · rw [← hp.2, ← preimage_comp]
        simp only [Function.comp_def, F.apply_symm_apply, preimage_id']
    have hpar (Q : Set (Space n × ℝ)) (g : Space n × ℝ → ℝ) :
        Coefficient.IsParabolic p B Q g ↔
          Coefficient.IsParabolic p A (F.symm ⁻¹' Q) (fun z => q * g (F.symm z)) := by
      have h' := (intrinsic_parabolic p (ν := ν) (Λ := Λ) A z₀ hr hq (F.symm ⁻¹' Q) (fun z => q * g (F.symm z))).symm
      change Coefficient.IsParabolic p B (F ⁻¹' (F.symm ⁻¹' Q))
        (fun z => q⁻¹ * (q * g (F.symm (F z)))) ↔ _ at h'
      simpa only [← preimage_comp, Function.comp_def, F.symm_apply_apply,
        preimage_id', ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] using h'
    have h' := affine_superparabolic_forward p B A F.symm hq hgeom hpar h
    simpa only [← preimage_comp, Function.comp_def, F.apply_symm_apply, preimage_id',
      ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hq.ne', EReal.coe_one, one_mul] using h'

theorem _root_.PParabolic.Coefficient.Internal.intrinsicSuperparabolic (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (U : Set (Space n × ℝ)) (w : Space n × ℝ → EReal) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let Φ := affineSpaceTime z₀.1 z₀.2 r s
    Internal.IsSuperparabolic p A U w ↔
      Internal.IsSuperparabolic p (rescaledOperator p A z₀ r q hr hq)
        (Φ ⁻¹' U) (fun z => (q⁻¹ : ℝ) * w (Φ z)) :=
  intrinsic_superparabolic p (ν := ν) (Λ := Λ) A z₀ hr hq U w

private theorem intrinsic_majorants (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (d : CapacityDatum n) (w : Space n × ℝ → EReal) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
    let e := d.affinePreimage z₀ hr hq hs
    let Φ := affineSpaceTime z₀.1 z₀.2 r s
    w ∈ Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d) ↔
      (fun z => (q⁻¹ : ℝ) * w (Φ z)) ∈ Coefficient.pointwiseMajorants p
        (rescaledOperator p A z₀ r q hr hq) e.domain e.bottom (compactObstacle e) := by
  intro s hs e Φ
  let R := continuation d.domain d.bottom
  let F := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  let S := positiveERealScale q⁻¹ (inv_pos.mpr hq)
  have hR : continuation e.domain e.bottom = F ⁻¹' R :=
    d.toReferenceCylinder.continuation_affinePreimage z₀ hr hs
  have hψ (z : Space n × ℝ) :
      ((compactObstacle e).function z : EReal) = S ((compactObstacle d).function (F z) : EReal) := by
    change ((e.compactSet.indicator (fun _ => e.height) z : ℝ) : EReal) = _
    rw [scale_comparator]
    by_cases hz : F z ∈ d.compactSet
    · have hz' : z ∈ e.compactSet := hz
      simp only [Set.indicator_of_mem hz', compactObstacle, Set.indicator_of_mem hz]
      rw [show e.height = d.height / q from rfl, div_eq_inv_mul]
    · have hz' : z ∉ e.compactSet := hz
      simp only [Set.indicator_of_notMem hz', compactObstacle, Set.indicator_of_notMem hz, mul_zero]
  unfold Coefficient.pointwiseMajorants Internal.pointwiseMajorants
  simp only [mem_ofPred_eq, hR]
  refine and_congr (intrinsic_superparabolic p (ν := ν) (Λ := Λ) A z₀ hr hq R w) ?_
  have hpt (z : Space n × ℝ) :
      (0 ≤ w (F z) ∧ ((compactObstacle d).function (F z) : EReal) ≤ w (F z)) ↔
        (0 ≤ S (w (F z)) ∧ ((compactObstacle e).function z : EReal) ≤ S (w (F z))) := by
    rw [hψ, ← S.le_iff_le (x := (compactObstacle d).function (F z))]
    have hzero : S 0 = 0 := by change (↑(q⁻¹) : EReal) * 0 = 0; exact mul_zero _
    refine and_congr_left' ?_
    calc
      0 ≤ w (F z) ↔ S 0 ≤ S (w (F z)) := S.le_iff_le.symm
      _ ↔ 0 ≤ S (w (F z)) := by rw [hzero]
  refine ⟨fun h z hz => (hpt z).mp (h (F z) hz), fun h x hx => ?_⟩
  obtain ⟨z, rfl⟩ := F.surjective x
  exact (hpt z).mpr (h z hx)

private theorem lower_regularization_affine_chart (F : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (S : EReal ≃o EReal) (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → EReal) :
    ∀ z ∈ F ⁻¹' U, lowerRegularization (F ⁻¹' U) (fun y => S (u (F y))) z =
      S (lowerRegularization U u (F z)) := by
  let V := F ⁻¹' U
  let L := lowerRegularization U u
  let L' := lowerRegularization V (fun y => S (u (F y)))
  have hL := lowerRegularization_is_lsc_envelope U hU u
  have hL' := lowerRegularization_is_lsc_envelope V (hU.preimage F.continuous)
    (fun y => S (u (F y)))
  have hforward : ∀ z ∈ V, S (L (F z)) ≤ L' z :=
    hL'.2.2 _ (lowerSemicontinuousOn_scale S
      (hL.1.comp F.continuous.continuousOn (fun _ hz => hz)))
      (fun z hz => S.monotone (hL.2.1 (F z) hz))
  have hmaps : MapsTo F.symm U V := by
    intro x hx
    change F (F.symm x) ∈ U
    rwa [F.apply_symm_apply]
  have hback : ∀ x ∈ U, S.symm (L' (F.symm x)) ≤ L x := by
    apply hL.2.2 (fun x => S.symm (L' (F.symm x))) (lowerSemicontinuousOn_scale S.symm
      (hL'.1.comp F.symm.continuous.continuousOn hmaps))
    intro x hx
    calc
      S.symm (L' (F.symm x)) ≤ S.symm (S (u (F (F.symm x)))) :=
        S.symm.monotone (hL'.2.1 (F.symm x) (hmaps hx))
      _ = u x := by rw [F.apply_symm_apply, S.symm_apply_apply]
  intro z hz
  refine le_antisymm ?_ (hforward z hz)
  simpa only [F.symm_apply_apply, S.apply_symm_apply] using S.monotone (hback (F z) hz)

private theorem affine_majorant_infimum (F : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (S : EReal ≃o EReal) (M N : Set (Space n × ℝ → EReal))
    (hM : ∀ w, w ∈ M ↔ (fun y => S (w (F y))) ∈ N) (x : Space n × ℝ) :
    (⨅ v : N, v.val x) = S (⨅ w : M, w.val (F x)) := by
  have hrec (v : Space n × ℝ → EReal) :
      (fun y => S (S.symm (v (F.symm (F y))))) = v := by
    funext y
    rw [F.symm_apply_apply, S.apply_symm_apply]
  rw [S.map_iInf]
  apply le_antisymm
  · refine le_iInf fun w => ?_
    exact iInf_le (fun v : N => v.val x) ⟨_, (hM w.val).mp w.property⟩
  · refine le_iInf fun v => ?_
    let w := fun y => S.symm (v.val (F.symm y))
    have hw : w ∈ M := (hM w).mpr (hrec v.val ▸ v.property)
    calc
      (⨅ w : M, S (w.val (F x))) ≤ S (w (F x)) :=
        iInf_le (fun w : M => S (w.val (F x))) ⟨w, hw⟩
      _ = v.val x := congrFun (hrec v.val) x

private theorem intrinsic_continuation_reduction (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (d : CapacityDatum n) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
    let e := d.affinePreimage z₀ hr hq hs
    let R := continuation d.domain d.bottom
    let V := continuation e.domain e.bottom
    ∀ (hR : V = affineSpaceTime z₀.1 z₀.2 r s ⁻¹' R) (z : V),
      Internal.continuationReduction p (rescaledOperator p A z₀ r q hr hq) e z =
        (q⁻¹ : ℝ) * Internal.continuationReduction p A d
          ⟨affineSpaceTime z₀.1 z₀.2 r s z.val, (le_of_eq hR) z.property⟩ := by
  intro s hs e R V hR z
  let B := rescaledOperator p A z₀ r q hr hq
  let F := affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs
  let S := positiveERealScale q⁻¹ (inv_pos.mpr hq)
  let M := Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d)
  let N := Coefficient.pointwiseMajorants p B e.domain e.bottom (compactObstacle e)
  have hM (w : Space n × ℝ → EReal) : w ∈ M ↔ (fun y => S (w (F y))) ∈ N :=
    intrinsic_majorants p (ν := ν) (Λ := Λ) A z₀ hr hq d w
  change lowerRegularization V (fun x => ⨅ v : N, v.val x) z.val =
    S (lowerRegularization R (fun x => ⨅ w : M, w.val x) (F z.val))
  let g : Space n × ℝ → EReal := fun y => S (⨅ w : M, w.val (F y))
  have hg : (fun y => ⨅ v : N, v.val y) = g := funext (affine_majorant_infimum F S M N hM)
  calc
    _ = lowerRegularization V g z.val :=
      congrArg (fun h => lowerRegularization V h z.val) hg
    _ = lowerRegularization (F ⁻¹' R) g z.val :=
      congrArg (fun U => lowerRegularization U g z.val) hR
    _ = _ := lower_regularization_affine_chart F S R (isOpen_continuation d.domain d.bottom)
      (fun x => ⨅ w : M, w.val x) z.val ((le_of_eq hR) z.property)

/-- Intrinsic normalization transports the reference traces, admissible sources, and reduction
in `eq:coefficient-scaling` (forthcoming revision of arXiv:2610.26466). -/
theorem coefficientScalingReferenceTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (z₀ : Space n × ℝ)
    (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (d : CapacityDatum n) :
    let s := q ^ (2 - p.val) * r ^ p.val;
    let Φ := affineSpaceTime z₀.1 z₀.2 r s;
    let B := rescaledOperator p A z₀ r q hr hq;
    let hs : 0 < s := (by exact mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _));
    let e := d.affinePreimage z₀ hr hq hs;
    let R := continuation d.domain d.bottom;
    let Rhat := continuation e.domain e.bottom;
    ∃ hR : Rhat = Φ ⁻¹' R,
      (∀ (lo hi : Space n) (b c : ℝ), (∀ i, lo i < hi i) → b < c →
        (Φ ⁻¹' comparisonBox (affineSpace z₀.1 r lo) (affineSpace z₀.1 r hi)
          (z₀.2 + s*b) (z₀.2 + s*c) = comparisonBox lo hi b c) ∧
        (Φ ⁻¹' comparisonBoundary (affineSpace z₀.1 r lo) (affineSpace z₀.1 r hi)
          (z₀.2 + s*b) (z₀.2 + s*c) = comparisonBoundary lo hi b c)) ∧
      (∀ (u : (Space n × ℝ) → ℝ) (G : (Space n × ℝ) → HilbertVec n),
        (_root_.PParabolic.Coefficient.IsWeakSolutionWith p B Rhat (scaledValue z₀.1 z₀.2 r s q u)
          (scaledGradient z₀.1 z₀.2 r s q G) ↔ _root_.PParabolic.Coefficient.IsWeakSolutionWith p A R u G) ∧
        (_root_.PParabolic.Coefficient.IsWeakSolutionWith p B (Rhat \ e.compactSet) (scaledValue z₀.1 z₀.2 r s q u)
          (scaledGradient z₀.1 z₀.2 r s q G) ↔ _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (R \ d.compactSet) u G) ∧
        (HasZeroReferenceValues p e.domain e.bottom (scaledValue z₀.1 z₀.2 r s q u) ↔
          HasZeroReferenceValues p d.domain d.bottom u) ∧
        (HasZeroLateralProfile p e.domain (Ioi e.bottom) (scaledValue z₀.1 z₀.2 r s q u)
          (scaledGradient z₀.1 z₀.2 r s q G) ↔ HasZeroLateralProfile p d.domain (Ioi d.bottom) u G)) ∧
      (∀ μ : Measure Rhat, μ ∈ admissibleSources p B e ↔
        (ENNReal.ofReal (q * r ^ n) • Measure.map
          (fun z : Rhat => (⟨Φ z.val, ((le_of_eq hR : Rhat ⊆ Φ ⁻¹' R) z.property)⟩ : R)) μ) ∈
            admissibleSources p A d) ∧
      (∀ w : (Space n × ℝ) → EReal,
        w ∈ Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d) ↔
          (fun z => (q⁻¹ : ℝ) * w (Φ z)) ∈
            Coefficient.pointwiseMajorants p B e.domain e.bottom (compactObstacle e)) ∧
      ∀ z : Rhat, Internal.continuationReduction p B e z = (q⁻¹ : ℝ) *
        Internal.continuationReduction p A d ⟨Φ z.val, ((le_of_eq hR : Rhat ⊆ Φ ⁻¹' R) z.property)⟩ := by
  intro s Φ B hs e R Rhat
  have hR : Rhat = Φ ⁻¹' R := d.toReferenceCylinder.continuation_affinePreimage z₀ hr hs
  have hK : Rhat \ e.compactSet = Φ ⁻¹' (R \ d.compactSet) := by
    rw [hR]
    rfl
  refine ⟨hR, fun lo hi b c _ _ => affine_comparison_geometry z₀ hr hs lo hi b c, ?_,
    intrinsic_admissible_sources hn p hp (ν := ν) (Λ := Λ) ν₁ A z₀ hr hq d hR,
    intrinsic_majorants p (ν := ν) (Λ := Λ) A z₀ hr hq d,
    intrinsic_continuation_reduction p (ν := ν) (Λ := Λ) A z₀ hr hq d hR⟩
  intro u G
  refine ⟨?_, ?_, affine_reference_values hn p z₀ hr hq hs d u, affine_lateral_profile hn p z₀ hr hq hs d u G⟩
  · have h := isWeakSolutionWith_rescaled_continuation_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
      (D := d.domain.carrier) (a := e.bottom) (u := u) (G := G) z₀ hr hq
    change _root_.PParabolic.Coefficient.IsWeakSolutionWith p B Rhat (scaledValue z₀.1 z₀.2 r s q u)
      (scaledGradient z₀.1 z₀.2 r s q G) ↔
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (d.domain.carrier ×ˢ Ioi (z₀.2 + s * e.bottom)) u G at h
    rwa [affine_reference_bottom z₀ hr hq hs d] at h
  · rw [hK]
    exact intrinsic_homogeneous_solution p (ν := ν) (Λ := Λ) A z₀ hr hq (R \ d.compactSet) u G

end PParabolic.Coefficient.Internal
