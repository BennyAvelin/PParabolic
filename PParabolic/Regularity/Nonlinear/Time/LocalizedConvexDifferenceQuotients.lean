/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.LocalizedConvexTest
public import PParabolic.Regularity.Nonlinear.Time.PrimitiveEnergy
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
import PParabolic.FunctionSpaces.TimeDependent.ZeroTraceDualPrimitive
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDualMaps
import PParabolic.Regularity.Nonlinear.Time.CutoffQuotients
import PParabolic.Regularity.Nonlinear.Time.PrimitiveDifferentiability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Distributional time differentiation of a localized convex primitive through real-time difference quotients. -/
public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff

namespace PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time

open FunctionSpaces FunctionSpaces.Evolution

private def zeroLift {b T : ℝ}
    (f : Time b T → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem zero_lift_coe {b T : ℝ}
    (f : Time b T → ℝ) (t : Time b T) :
    zeroLift f t.val = f t := by
  simp only [zeroLift, dif_pos t.property]

private theorem integrable_zero_lift {b T : ℝ}
    {f : Time b T → ℝ}
    (hf : Integrable f (timeMeasure b T)) :
    Integrable (zeroLift f) volume := by
  have hi : Integrable (zeroLift f) (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, zero_lift_coe, timeMeasure] using hf
  have he : (Ioo b T).indicator (zeroLift f) = zeroLift f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, zeroLift, dif_neg hx]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

private theorem integral_test_lift {b T : ℝ}
    (f : Time b T → ℝ) {ψ : ℝ → ℝ}
    (hs : support ψ ⊆ Ioo b T) :
    (∫ x, ψ x * zeroLift f x) =
      ∫ t : Time b T, ψ t.val * f t ∂timeMeasure b T := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_integral_timeMeasure_of_eq_zero_off_Ioo _ (fun x hx => by
    rw [notMem_support.mp (fun h => hx (hs h)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [zero_lift_coe]

private theorem integral_test_inner {b T ε : ℝ}
    (hε : 0 < ε) (f : Time b T → ℝ) {ψ : ℝ → ℝ}
    (hs : support ψ ⊆ Ioo (b + ε) (T - ε)) :
    (∫ t : Time (b + ε) (T - ε), ψ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hε f t
        ∂timeMeasure (b + ε) (T - ε)) =
      ∫ t : Time b T, ψ t.val * f t ∂timeMeasure b T := by
  rw [← integral_test_lift f
    (hs.trans fun x hx => by
      rcases hx with ⟨hx₁, hx₂⟩
      exact ⟨by linarith [hx₁, hε], by linarith [hx₂, hε]⟩)]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_integral_timeMeasure_of_eq_zero_off_Ioo (b := b + ε) (T := T - ε) _
    (fun x hx => by
      rw [notMem_support.mp (fun hm => hx (hs hm)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    change ψ t.val * f (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t) =
      ψ t.val * zeroLift f
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t).val
    rw [zero_lift_coe]

private def scalarQuotient {b T ε : ℝ}
    (F : C(ClosedTime b T, ℝ)) (hε : 0 < ε) {h : ℝ}
    (hh : 0 < h) (hsmall : h < ε)
    (t : Time (b + ε) (T - ε)) : ℝ :=
  (F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hε hh hsmall t) -
    F (Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t))) / h

private theorem integrable_scalar_quotient {b T ε : ℝ}
    (F : C(ClosedTime b T, ℝ)) (hε : 0 < ε) {h : ℝ}
    (hh : 0 < h) (hsmall : h < ε) :
    Integrable (scalarQuotient F hε hh hsmall)
      (timeMeasure (b + ε) (T - ε)) := by
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  have h₁ : Continuous (fun t : Time (b + ε) (T - ε) =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hε hh hsmall t)) :=
    F.continuous.comp ((continuous_subtype_val.add continuous_const).subtype_mk _)
  have h₂ : Continuous (fun t : Time (b + ε) (T - ε) =>
      F (Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t))) :=
    F.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hi₁ : Integrable (fun t : Time (b + ε) (T - ε) =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hε hh hsmall t))
      (timeMeasure (b + ε) (T - ε)) :=
    (integrable_const C).mono' h₁.aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self _))
  have hi₂ : Integrable (fun t : Time (b + ε) (T - ε) =>
      F (Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t)))
      (timeMeasure (b + ε) (T - ε)) :=
    (integrable_const C).mono' h₂.aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self _))
  exact (hi₁.sub hi₂).div_const h

private theorem integral_test_scalar_quotient {b T ε : ℝ}
    (F : C(ClosedTime b T, ℝ)) (hε : 0 < ε) {h : ℝ}
    (hh : 0 < h) (hsmall : h < ε) {ψ : ℝ → ℝ}
    (hs : support ψ ⊆ Ioo (b + ε) (T - ε)) :
    (∫ t : Time (b + ε) (T - ε), ψ t.val *
      scalarQuotient F hε hh hsmall t
        ∂timeMeasure (b + ε) (T - ε)) =
      ∫ x, ψ x *
        ((zeroLift
          (fun t : Time b T => F (Time.toClosed t)) (x + h) -
          zeroLift
            (fun t : Time b T => F (Time.toClosed t)) x) / h) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_integral_timeMeasure_of_eq_zero_off_Ioo (b := b + ε) (T := T - ε) _
    (fun x hx => by
      rw [notMem_support.mp (fun hm => hx (hs hm)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    have hm₁ : t.val + h ∈ Ioo b T :=
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t).property
    have hm₂ : t.val ∈ Ioo b T :=
      (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t).property
    change ψ t.val *
        ((F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime
            hε hh hsmall t) -
          F (Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t))) / h) = _
    simp only [zeroLift, dif_pos hm₁, dif_pos hm₂]
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime
        hε hh hsmall t = Time.toClosed ⟨t.val + h, hm₁⟩ := by
      apply Subtype.ext
      rfl
    have hb : Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t) =
        Time.toClosed ⟨t.val, hm₂⟩ := by
      apply Subtype.ext
      rfl
    rw [hs, hb]

private theorem tendsto_integral_scalar_quotient {b T ε : ℝ}
    (F : C(ClosedTime b T, ℝ)) (hε : 0 < ε)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < ε)
    (ht : Tendsto h atTop (𝓝 0)) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo (b + ε) (T - ε)) :
    Tendsto (fun j => ∫ t : Time (b + ε) (T - ε), ψ t.val *
      scalarQuotient F hε (hh j) (hsmall j) t
        ∂timeMeasure (b + ε) (T - ε)) atTop
      (𝓝 (-(∫ t : Time b T, deriv ψ t.val * F (Time.toClosed t)
        ∂timeMeasure b T))) := by
  have hright : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  have hl := (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_differenceQuotient
    (integrable_zero_lift
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar F)) hψ hc).comp hright
  have hs' : support (deriv ψ) ⊆ Ioo b T :=
    support_deriv_subset.trans (hs.trans fun x hx => by
      rcases hx with ⟨hx₁, hx₂⟩
      exact ⟨by linarith [hx₁, hε], by linarith [hx₂, hε]⟩)
  rw [integral_test_lift _ hs'] at hl
  apply hl.congr'
  exact Eventually.of_forall fun j =>
    (integral_test_scalar_quotient F hε (hh j) (hsmall j)
      ((subset_closure : support ψ ⊆ tsupport ψ).trans hs)).symm

private theorem exists_test_margin {b T : ℝ} {ψ : ℝ → ℝ}
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo b T) :
    ∃ ε : ℝ, 0 < ε ∧ tsupport ψ ⊆ Ioo (b + ε) (T - ε) := by
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn (fun x hx => sub_pos.mpr (hs hx).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_pos.mpr (hs hx).2)
  refine ⟨min a z / 2, by positivity, fun x hx => ?_⟩
  have h₁ := hla x hx
  have h₂ := hlz x hx
  change a ≤ x - b at h₁
  change z ≤ T - x at h₂
  have h₃ := min_le_left a z
  have h₄ := min_le_right a z
  have h₅ : 0 < min a z := lt_min ha hz
  constructor <;> linarith

private theorem supporting_bounds {n : ℕ} (p : Exponent)
    (hp2 : 2 < p.val) {A : ℝ}
    {D : Set (Space n)} (ho : IsOpen D) (hDb : Bornology.IsBounded D)
    (J G : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A.toNNReal G) (hGmono : Monotone G)
    (Q : W1pFunction D ⊤) (hQmeas : Measurable Q.toFun)
    (hQnonneg : ∀ x, 0 ≤ Q.toFun x) (hQle : ∀ x, Q.toFun x ≤ 1)
    (x y : ValueLp D) (wy wx : SobolevZero p ho)
    (hwy : (wy.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun z => Q.toFun z * G (y z))
    (hwx : (wx.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun z => Q.toFun z * G (x z)) :
    (PParabolic.SobolevZero.valueLpToDual p ho hDb hp2 (x - y) wy ≤
        Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
          (μ := spatialMeasure D) Q.toFun J x -
        Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
          (μ := spatialMeasure D) Q.toFun J y) ∧
      Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
          (μ := spatialMeasure D) Q.toFun J x -
        Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
          (μ := spatialMeasure D) Q.toFun J y ≤
        PParabolic.SobolevZero.valueLpToDual p ho hDb hp2 (x - y) wx := by
  let μ := spatialMeasure D
  have : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hI : Integrable (fun z => Q.toFun z * J (x z)) μ :=
    Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive
      hJ hG Q.toFun hQmeas hQnonneg hQle x
  have hJ' : Integrable (fun z => Q.toFun z * J (y z)) μ :=
    Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive
      hJ hG Q.toFun hQmeas hQnonneg hQle y
  have hvaly := PParabolic.SobolevZero.coe_toValueLp_ae_eq p ho hDb hp2 wy
  have hvalx := PParabolic.SobolevZero.coe_toValueLp_ae_eq p ho hDb hp2 wx
  have hprodYInner : Integrable
      (fun z => inner ℝ ((x - y) z)
        (PParabolic.SobolevZero.toValueLp p ho hDb hp2 wy z)) μ :=
    L2.integrable_inner (x - y) (PParabolic.SobolevZero.toValueLp p ho hDb hp2 wy)
  have hprodXInner : Integrable
      (fun z => inner ℝ ((x - y) z)
        (PParabolic.SobolevZero.toValueLp p ho hDb hp2 wx z)) μ :=
    L2.integrable_inner (x - y) (PParabolic.SobolevZero.toValueLp p ho hDb hp2 wx)
  have hprodY : Integrable (fun z => (x - y) z * wy.val.fst z) μ := by
    apply hprodYInner.congr
    filter_upwards [hvaly] with z hz
    rw [Real.inner_apply, hz]
  have hprodX : Integrable (fun z => (x - y) z * wx.val.fst z) μ := by
    apply hprodXInner.congr
    filter_upwards [hvalx] with z hz
    rw [Real.inner_apply, hz]
  have hpairY := PParabolic.SobolevZero.valueLpToDual_apply_integral p ho hDb hp2 (x - y) wy
  have hpairX := PParabolic.SobolevZero.valueLpToDual_apply_integral p ho hDb hp2 (x - y) wx
  rw [Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy,
    Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy,
    ← integral_sub hI hJ']
  constructor
  · rw [hpairY]
    apply integral_mono_ae hprodY (hI.sub hJ')
    filter_upwards [Lp.coeFn_sub x y, hwy] with z hxy hwz
    rw [hxy, hwz]
    have hh := mul_le_mul_of_nonneg_left
      (Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hGmono
        (x z) (y z)).1 (hQnonneg z)
    calc
      (x z - y z) * (Q.toFun z * G (y z)) =
          Q.toFun z * (G (y z) * (x z - y z)) := by ring
      _ ≤ Q.toFun z * (J (x z) - J (y z)) := hh
      _ = Q.toFun z * J (x z) - Q.toFun z * J (y z) := by ring
  · rw [hpairX]
    apply integral_mono_ae (hI.sub hJ') hprodX
    filter_upwards [Lp.coeFn_sub x y, hwx] with z hxy hwz
    rw [hxy, hwz]
    have hh := mul_le_mul_of_nonneg_left
      (Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hGmono
        (x z) (y z)).2 (hQnonneg z)
    calc
      Q.toFun z * J (x z) - Q.toFun z * J (y z) =
          Q.toFun z * (J (x z) - J (y z)) := by ring
      _ ≤ Q.toFun z * (G (x z) * (x z - y z)) := hh
      _ = (x z - y z) * (Q.toFun z * G (x z)) := by ring

private theorem integrable_test_mul {b T : ℝ}
    {f : Time b T → ℝ} (hf : Integrable f (timeMeasure b T))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * f t) (timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem localizedConvexTest_eq_on_slice {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {ho : IsOpen D} {δ τ : ℝ}
    (U : HPath D δ τ)
    (Q : W1pFunction D ⊤) (J G : ℝ → ℝ)
    (hJ : ∀ s, HasDerivAt J (G s) s)
    (u : Time δ τ → Sobolev p ho)
    (W : Time δ τ → SobolevZero p ho)
    (hWval : ∀ t : Time δ τ,
      (W t).val.fst =ᵐ[spatialMeasure D]
        fun x => Q.toFun x * deriv J ((u t).val.fst x))
    (t : Time δ τ)
    (htu : (u t).val.fst =ᵐ[spatialMeasure D]
      (U.interior t : Space n → ℝ)) :
    (W t).val.fst =ᵐ[spatialMeasure D]
      fun x => Q.toFun x * G ((U.interior t) x) := by
  filter_upwards [hWval t, htu] with x hw hu
  calc
    (W t).val.fst x = Q.toFun x * deriv J ((u t).val.fst x) := hw
    _ = Q.toFun x * G ((u t).val.fst x) := by rw [(hJ _).deriv]
    _ = Q.toFun x * G ((U.interior t) x) := by
      rw [hu]

private theorem ae_localizedConvexTest_eq {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {ho : IsOpen D} {δ τ ε : ℝ}
    (U : HPath D δ τ) (Q : W1pFunction D ⊤) (J G : ℝ → ℝ)
    (hJ : ∀ s, HasDerivAt J (G s) s)
    (u : Time δ τ → Sobolev p ho) (W : Time δ τ → SobolevZero p ho)
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hWval : ∀ t : Time δ τ,
      (W t).val.fst =ᵐ[spatialMeasure D]
        fun x => Q.toFun x * deriv J ((u t).val.fst x))
    (hε : 0 < ε) {h : ℝ} (hh : 0 < h) (hsmall : h < ε) :
    ∀ᵐ t : Time (δ + ε) (τ - ε) ∂timeMeasure (δ + ε) (τ - ε),
      ((W (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t)).val.fst =ᵐ[
          spatialMeasure D]
        fun x => Q.toFun x * G (U.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t) x)) ∧
      ((W (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t)).val.fst =ᵐ[
          spatialMeasure D]
        fun x => Q.toFun x * G (U.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t) x)) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo δ τ,
    (W ⟨x, hx⟩).val.fst =ᵐ[spatialMeasure D]
      fun z => Q.toFun z * G (U.interior ⟨x, hx⟩ z)
  have hP : ∀ᵐ t : Time δ τ ∂timeMeasure δ τ, P t.val := by
    filter_upwards [huU] with t htu
    intro ht
    exact localizedConvexTest_eq_on_slice p U Q J G hJ u W hWval t htu
  have hreal := PParabolic.FunctionSpaces.Internal.Evolution.ae_mem_Ioo_imp_of_ae_timeMeasure hP
  have hshift : ∀ᵐ x ∂(volume : Measure ℝ),
      x + h ∈ Ioo δ τ → P (x + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  have hbase' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := δ + ε) (c := τ - ε) hreal
  have hshift' := PParabolic.FunctionSpaces.Evolution.ae_timeMeasure_of_ae_volume
    (a := δ + ε) (c := τ - ε) hshift
  filter_upwards [hbase', hshift'] with t ht hs
  constructor
  · exact ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t).property
      (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t).property
  · exact hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t).property
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t).property

private theorem dual_difference_quotient_apply {n : ℕ} (p : Exponent)
    (hp2 : 2 < p.val) {D : Set (Space n)} {ho : IsOpen D}
    (hb : Bornology.IsBounded D) {δ τ ε : ℝ} (hδτ : δ < τ)
    (U : HPath D δ τ)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hprimitive : ∀ s : ClosedTime δ τ,
      PParabolic.SobolevZero.valueLpToDual p ho hb hp2 (U s) =
        PParabolic.SobolevZero.valueLpToDual p ho hb hp2 (U (initialTime hδτ)) +
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s)
    (hε : 0 < ε) {h : ℝ} (hh : 0 < h) (hsmall : h < ε)
    (t : Time (δ + ε) (τ - ε)) (w : SobolevZero p ho) :
    PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
        hδτ hε hh hsmall d t w =
      PParabolic.SobolevZero.valueLpToDual p ho hb hp2
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hε hh hsmall t) -
            U (Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t))) w / h := by
  let j := PParabolic.SobolevZero.valueLpToDual p ho hb hp2
  let s₁ := PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hε hh hsmall t
  let s₀ := Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t)
  have hprim₁ :
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s₁ =
        j (U s₁) - j (U (initialTime hδτ)) := by
    rw [hprimitive s₁]
    abel
  have hprim₀ :
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s₀ =
        j (U s₀) - j (U (initialTime hδτ)) := by
    rw [hprimitive s₀]
    abel
  have hprim :
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s₁ -
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s₀ =
        j (U s₁) - j (U s₀) := by
    rw [hprim₁, hprim₀]
    abel
  rw [PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient]
  change (h⁻¹ •
      (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s₁ -
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s₀)) w = _
  rw [hprim]
  simp only [smul_apply, smul_eq_mul,
    ← ContinuousLinearMap.map_sub, div_eq_mul_inv]
  ring

private theorem ae_dual_quotient_bounds {n : ℕ} (p : Exponent)
    (hp2 : 2 < p.val) {D : Set (Space n)} {ho : IsOpen D}
    (hb : Bornology.IsBounded D) {δ τ ε : ℝ} (hδτ : δ < τ)
    (U : HPath D δ τ) (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (Q : W1pFunction D ⊤) (hQmeas : Measurable Q.toFun)
    (hQnonneg : ∀ x, 0 ≤ Q.toFun x) (hQle : ∀ x, Q.toFun x ≤ 1)
    (J G : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (G s) s) {A : ℝ}
    (hG : LipschitzWith A.toNNReal G) (hGmono : Monotone G)
    (F : C(ClosedTime δ τ, ℝ))
    (hF : ∀ s, F s =
      Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
        (μ := spatialMeasure D) Q.toFun J (U s))
    (W : Time δ τ → SobolevZero p ho)
    (hprimitive : ∀ s : ClosedTime δ τ,
      PParabolic.SobolevZero.valueLpToDual p ho hb hp2 (U s) =
        PParabolic.SobolevZero.valueLpToDual p ho hb hp2 (U (initialTime hδτ)) +
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s)
    (hε : 0 < ε) {h : ℝ} (hh : 0 < h) (hsmall : h < ε)
    (hmatches : ∀ᵐ t : Time (δ + ε) (τ - ε)
        ∂timeMeasure (δ + ε) (τ - ε),
      ((W (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t)).val.fst =ᵐ[
          spatialMeasure D]
        fun x => Q.toFun x * G (U.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t) x)) ∧
      ((W (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t)).val.fst =ᵐ[
          spatialMeasure D]
        fun x => Q.toFun x * G (U.interior
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t) x))) :
    ∀ᵐ t : Time (δ + ε) (τ - ε) ∂timeMeasure (δ + ε) (τ - ε),
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
          hδτ hε hh hsmall d t
        (W (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t)) ≤
          scalarQuotient F hε hh hsmall t ∧
      scalarQuotient F hε hh hsmall t ≤
        PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
          hδτ hε hh hsmall d t
        (W (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t)) := by
  filter_upwards [hmatches] with t ht
  let s₁ := PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hε hh hsmall t
  let s₀ := Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t)
  have hbnd := supporting_bounds p hp2 (A := A) ho hb J G hJ hG hGmono
    Q hQmeas hQnonneg hQle (U s₁) (U s₀)
    (W (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t))
    (W (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t))
    ht.1 ht.2
  have hlow := dual_difference_quotient_apply p hp2 hb hδτ U d
    hprimitive hε hh hsmall t
    (W (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hε t))
  have hupp := dual_difference_quotient_apply p hp2 hb hδτ U d
    hprimitive hε hh hsmall t
    (W (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hε hh hsmall t))
  have hdiv₁ := div_le_div_of_nonneg_right hbnd.1 hh.le
  have hdiv₂ := div_le_div_of_nonneg_right hbnd.2 hh.le
  constructor
  · rw [hlow]
    simpa only [scalarQuotient, hF, s₁, s₀] using hdiv₁
  · rw [hupp]
    simpa only [scalarQuotient, hF, s₁, s₀] using hdiv₂

private theorem nonnegative_decomposition {b T : ℝ}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo b T) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ₁ ∧ HasCompactSupport ψ₁ ∧
        tsupport ψ₁ ⊆ Ioo b T ∧ (∀ x, 0 ≤ ψ₁ x) ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ₂ ∧ HasCompactSupport ψ₂ ∧
        tsupport ψ₂ ⊆ Ioo b T ∧ (∀ x, 0 ≤ ψ₂ x) ∧
      (∀ x, ψ x = ψ₁ x - ψ₂ x) := by
  by_cases hKempty : tsupport ψ = ∅
  · have hψzero : ∀ x, ψ x = 0 := by
      intro x
      have hx : x ∉ support ψ := by
        intro hx
        have : x ∈ tsupport ψ := subset_closure hx
        rw [hKempty] at this
        exact this
      exact notMem_support.mp hx
    refine ⟨0, 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, contDiff_const,
      HasCompactSupport.zero, ?_, ?_, ?_⟩
    · simp
    · intro x
      simp
    · simp
    · intro x
      simp
    · intro x
      simp [hψzero x]
  · have hKne : (tsupport ψ).Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
      (continuous_id.sub continuous_const).continuousOn
      (fun x hx => sub_pos.mpr (hs hx).1)
    obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
      (continuous_const.sub continuous_id).continuousOn
      (fun x hx => sub_pos.mpr (hs hx).2)
    let m : ℝ := min a z
    let c : ℝ := (b + T) / 2
    let rIn : ℝ := (T - b) / 2 - m / 2
    let rOut : ℝ := (T - b) / 2 - m / 4
    have hmpos : 0 < m := lt_min ha hz
    rcases hKne with ⟨x₀, hx₀⟩
    have hla₀ := hla x₀ hx₀
    have hlz₀ := hlz x₀ hx₀
    change a ≤ x₀ - b at hla₀
    change z ≤ T - x₀ at hlz₀
    have hmlt : m < T - b := by
      dsimp [m]
      have hma : min a z ≤ a := min_le_left a z
      linarith [(hs hx₀).2, hla₀, hma]
    have hrIn : 0 < rIn := by dsimp [rIn]; linarith
    have hrLt : rIn < rOut := by dsimp [rIn, rOut]; linarith
    let B : ContDiffBump c := ⟨rIn, rOut, hrIn, hrLt⟩
    have hBcont : ContDiff ℝ (⊤ : ℕ∞) (B : ℝ → ℝ) := B.contDiff
    have hBcompact : HasCompactSupport (B : ℝ → ℝ) := B.hasCompactSupport
    have hBnonneg : ∀ x, 0 ≤ B x := fun x => B.nonneg
    have hBts : tsupport (B : ℝ → ℝ) ⊆ Ioo b T := by
      rw [B.tsupport_eq]
      intro x hx
      have hdist : dist x c ≤ rOut := Metric.mem_closedBall.mp hx
      rw [Real.dist_eq] at hdist
      have hdist' := abs_le.mp hdist
      constructor <;> dsimp [c, rOut] at * <;> linarith [hmpos]
    have hBone : ∀ x ∈ tsupport ψ, B x = 1 := by
      intro x hx
      have hla' := hla x hx
      have hlz' := hlz x hx
      change a ≤ x - b at hla'
      change z ≤ T - x at hlz'
      have hxleft : b + m ≤ x := by dsimp [m]; linarith [min_le_left a z, hla']
      have hxright : x ≤ T - m := by dsimp [m]; linarith [min_le_right a z, hlz']
      have hdist : |x - c| ≤ rIn := by
        apply abs_le.mpr
        constructor <;> dsimp [c, rIn] <;> linarith [hmpos, hxleft, hxright]
      have hclosed : x ∈ Metric.closedBall c rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact hdist
      exact B.one_of_mem_closedBall hclosed
    obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuous hψ.continuous
    let C : ℝ := max C₀ 0
    have hCnonneg : 0 ≤ C := le_max_right _ _
    have hψbound : ∀ x, |ψ x| ≤ C := by
      intro x
      have hx := hC₀ x
      rw [Real.norm_eq_abs] at hx
      exact hx.trans (le_max_left _ _)
    let ψ₁ : ℝ → ℝ := fun x => ψ x + C * B x
    let ψ₂ : ℝ → ℝ := fun x => C * B x
    have hψ₁cont : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := by
      exact hψ.add (contDiff_const.mul hBcont)
    have hψ₂cont : ContDiff ℝ (⊤ : ℕ∞) ψ₂ := contDiff_const.mul hBcont
    have hψ₁support : support ψ₁ ⊆ tsupport ψ ∪ tsupport (B : ℝ → ℝ) := by
      intro x hx
      by_contra hxnot
      have hxψnot : x ∉ support ψ := fun h => hxnot (Or.inl (subset_closure h))
      have hxBnot : x ∉ support (B : ℝ → ℝ) := fun h => hxnot (Or.inr (subset_closure h))
      have hxψ := notMem_support.mp hxψnot
      have hxB := notMem_support.mp hxBnot
      simp [ψ₁, hxψ, hxB] at hx
    have hψ₁tsupport : tsupport ψ₁ ⊆ tsupport ψ ∪ tsupport (B : ℝ → ℝ) := by
      change closure (support ψ₁) ⊆ _
      apply closure_minimal hψ₁support
      exact (isClosed_tsupport ψ).union (isClosed_tsupport (B : ℝ → ℝ))
    have hψ₁compact : HasCompactSupport ψ₁ := by
      change IsCompact (tsupport ψ₁)
      exact (hc.union hBcompact).of_isClosed_subset (isClosed_tsupport ψ₁) hψ₁tsupport
    have hψ₂tsupport : tsupport ψ₂ ⊆ tsupport (B : ℝ → ℝ) := by
      change closure (support ψ₂) ⊆ _
      apply closure_minimal ?_ (isClosed_tsupport (B : ℝ → ℝ))
      intro x hx
      by_contra hxnot
      have hxBnot : x ∉ support (B : ℝ → ℝ) := fun h => hxnot (subset_closure h)
      have hxB := notMem_support.mp hxBnot
      simp [ψ₂, hxB] at hx
    have hψ₂compact : HasCompactSupport ψ₂ := by
      change IsCompact (tsupport ψ₂)
      exact hBcompact.of_isClosed_subset (isClosed_tsupport ψ₂) hψ₂tsupport
    have hψ₁ts : tsupport ψ₁ ⊆ Ioo b T := hψ₁tsupport.trans <|
      union_subset hs hBts
    have hψ₂ts : tsupport ψ₂ ⊆ Ioo b T := hψ₂tsupport.trans hBts
    have hψ₁nonneg : ∀ x, 0 ≤ ψ₁ x := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have hone := hBone x hx
        dsimp [ψ₁]
        rw [hone, mul_one]
        have := hψbound x
        linarith [abs_le.mp this]
      · have hψx : ψ x = 0 := by
          apply notMem_support.mp
          intro h
          exact hx (subset_closure h)
        change 0 ≤ ψ x + C * B x
        rw [hψx, zero_add]
        exact mul_nonneg hCnonneg (hBnonneg x)
    have hψ₂nonneg : ∀ x, 0 ≤ ψ₂ x := by
      intro x
      exact mul_nonneg hCnonneg (hBnonneg x)
    refine ⟨ψ₁, ψ₂, hψ₁cont, hψ₁compact, hψ₁ts, hψ₁nonneg,
      hψ₂cont, hψ₂compact, hψ₂ts, hψ₂nonneg, ?_⟩
    intro x
    simp [ψ₁, ψ₂]


/-- The two tested dual pairings in the convex squeeze are integrable and
converge to the same pairing. -/
private theorem localized_quotient_pairing_limits {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : Exponent)
    {b T ε : ℝ} (hbt : b < T) (hε : 0 < ε)
    {d : Time b T → StrongDual ℝ X} {w : Time b T → X}
    (hd : MemLp d p.dual.q (timeMeasure b T)) (hw : MemLp w p.q (timeMeasure b T))
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < ε)
    (ht : Tendsto h atTop (𝓝 0)) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    let μ := timeMeasure (b + ε) (T - ε)
    let q (j : ℕ) := FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
      hbt hε (hh j) (hsmall j) d
    let d₀ := FunctionSpaces.Internal.Evolution.innerTimeProfile hε d
    let w₀ := FunctionSpaces.Internal.Evolution.innerTimeProfile hε w
    let w₁ (j : ℕ) := FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile
      hε (hh j) (hsmall j) w
    (∀ j, Integrable (fun t => ψ t.val * q j t (w₀ t)) μ ∧
      Integrable (fun t => ψ t.val * q j t (w₁ j t)) μ) ∧
    Tendsto (fun j => ∫ t, ψ t.val * q j t (w₀ t) ∂μ) atTop
      (𝓝 (∫ t, ψ t.val * d₀ t (w₀ t) ∂μ)) ∧
    Tendsto (fun j => ∫ t, ψ t.val * q j t (w₁ j t) ∂μ) atTop
      (𝓝 (∫ t, ψ t.val * d₀ t (w₀ t) ∂μ)) := by
  intro μ q d₀ w₀ w₁
  have hd₀ : MemLp d₀ p.dual.q μ := FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hε hd
  have hw₀ : MemLp w₀ p.q μ := FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hε hw
  have hq (j : ℕ) : MemLp (q j) p.dual.q μ :=
    FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hbt hε hd (hh j) (hsmall j)
  have hw₁ (j : ℕ) : MemLp (w₁ j) p.q μ :=
    FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hε hw (hh j) (hsmall j)
  have hqconv : Tendsto (fun j => eLpNorm (q j - d₀) p.dual.q μ) atTop (𝓝 0) :=
    FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_primitiveDifferenceQuotient_sub
      p.dual hbt hε hd hh hsmall ht
  have hw₁conv : Tendsto (fun j => eLpNorm (w₁ j - w₀) p.q μ) atTop (𝓝 0) :=
    FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub p hε hw hh hsmall ht
  have hw₀conv : Tendsto (fun _ : ℕ => eLpNorm (w₀ - w₀) p.q μ) atTop (𝓝 0) := by
    simpa only [sub_self, eLpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact ⟨integrable_test_mul (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time
        p (hq j) hw₀) hψ,
      integrable_test_mul (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time
        p (hq j) (hw₁ j)) hψ⟩
  · exact FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong
      p hd₀ hw₀ (fun _ => hw₀) hq hw₀conv hqconv hψ
  · exact FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong
      p hd₀ hw₀ hw₁ hq hw₁conv hqconv hψ

/-- On the original compactly supported tests, the
localized primitive has the distributional time derivative given by the original dual derivative
paired with the canonical nonlinear zero-trace test. -/
theorem integral_primitiveEnergy_mul_deriv_eq_neg {n : ℕ} (p : Exponent) (hp2 : 2 < p.val)
    (_hn : 1 ≤ n) {D : Set (Space n)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {δ τ : ℝ} (hδτ : δ < τ)
    (U : HPath D δ τ)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (J G : ℝ → ℝ) (A : ℝ)
    (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : ContDiff ℝ 1 G) (hJ2 : ContDiff ℝ 2 J)
    (hJconvex : ConvexOn ℝ univ J)
    (hA : 0 ≤ A) (hGbound : ∀ s, |deriv G s| ≤ A)
    (Q : W1pFunction D ⊤)
    (hQval : Q.toFun = FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p η)
    (hK : IsCompact (tsupport η)) (hKD : tsupport η ⊆ D)
    (hQzero : ∀ x, x ∉ tsupport η → Q.toFun x = 0)
    (u : Time δ τ → Sobolev p ho)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ)) :
    let F : ClosedTime δ τ → ℝ := fun s =>
      Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
        (μ := spatialMeasure D) Q.toFun J (U s)
    let W := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexTest p ho hb Q
      (fun x => by
        rw [hQval]
        exact FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p η
          (fun x => (hη01 x).1) x)
      hK hKD hQzero J G A hJ hJ2 hJconvex hGbound u
    Integrable (fun t => d t (W t)) (timeMeasure δ τ) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo δ τ →
        (∫ t, F (Time.toClosed t) * deriv ψ t.val ∂timeMeasure δ τ) =
          -(∫ t, d t (W t) * ψ t.val ∂timeMeasure δ τ) := by
  have hQmeas : Measurable Q.toFun := by
    rw [hQval]
    exact (FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hη).continuous.measurable
  have hQnonneg : ∀ x, 0 ≤ Q.toFun x := by
    intro x
    rw [hQval]
    exact FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p η
      (fun x => (hη01 x).1) x
  have hQle : ∀ x, Q.toFun x ≤ 1 := by
    intro x
    rw [hQval]
    exact FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_le_one p η
      (fun x => (hη01 x).1) (fun x => (hη01 x).2) x
  have hGlip : LipschitzWith A.toNNReal G :=
    FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hGbound
  have hGmonoOn : MonotoneOn (deriv J) univ :=
    hJconvex.monotoneOn_deriv (fun s _ => (hJ s).differentiableAt)
  have hGmono : Monotone G := by
    intro x y hxy
    rw [← (hJ x).deriv, ← (hJ y).deriv]
    exact hGmonoOn (mem_univ x) (mem_univ y) hxy
  obtain ⟨dPhi, _hdPhi, _hprimitiveContinuous, _hdata, _hformula,
      _hremainder, hFpathCont⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_and_derivative_bound p hb δ τ U η hη hη01 J G A hJ hG hJconvex hA hGbound Q hQval
  let Fcont : C(ClosedTime δ τ, ℝ) :=
    ⟨fun s => Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
        (μ := spatialMeasure D) Q.toFun J (U s), hFpathCont⟩
  have hFcont : ∀ s, Fcont s =
      Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
        (μ := spatialMeasure D) Q.toFun J (U s) := fun _ => rfl
  have hprimitive := PParabolic.FunctionSpaces.Internal.Evolution.sobolevZero_dual_path_eq_add_bochnerPrimitive p hp2 _hn ho hb δ τ hδτ U d hd hderiv
  let W := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexTest p ho hb Q hQnonneg hK hKD hQzero
    J G A hJ hJ2 hJconvex hGbound u
  have htest := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.memLp_localizedConvexTest_and_integrable_pairing p ho hb Q hQnonneg hK hKD hQzero
    J G A hJ hJ2 hJconvex hGbound u hu d hd
  rcases htest with ⟨hWval, _hWgrad, hWlp, hWpair, _hWabs⟩
  change Integrable (fun t => d t (W t)) (timeMeasure δ τ) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo δ τ →
      (∫ t, Fcont (Time.toClosed t) * deriv ψ t.val ∂timeMeasure δ τ) =
        -(∫ t, d t (W t) * ψ t.val ∂timeMeasure δ τ)
  refine ⟨hWpair, ?_⟩
  have hidentity_nonneg : ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo δ τ → (∀ x, 0 ≤ ψ x) →
      (∫ t, Fcont (Time.toClosed t) * deriv ψ t.val ∂timeMeasure δ τ) =
        -(∫ t, d t (W t) * ψ t.val ∂timeMeasure δ τ) := by
    intro ψ hψ hc hs hψnonneg
    obtain ⟨ε, hε, hsε⟩ := exists_test_margin hc hs
    let hseq : ℕ → ℝ := fun j => (ε / 2) * (1 / ((j : ℝ) + 1))
    have hh : ∀ j, 0 < hseq j := by
      intro j
      dsimp [hseq]
      positivity
    have hsmall : ∀ j, hseq j < ε := by
      intro j
      have hden : 1 ≤ (j : ℝ) + 1 := by
        exact_mod_cast (Nat.le_add_left 1 j)
      have hj : 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := by
        constructor
        · positivity
        · calc
            1 / ((j : ℝ) + 1) ≤ 1 / 1 :=
              one_div_le_one_div_of_le (by norm_num) hden
            _ = 1 := by norm_num
      dsimp [hseq]
      nlinarith [hε]
    have ht : Tendsto hseq atTop (𝓝 0) := by
      simpa only [hseq, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 2))
    have hscalar := tendsto_integral_scalar_quotient Fcont hε hh hsmall ht hψ hc hsε
    have hmatches (j : ℕ) := ae_localizedConvexTest_eq p U Q J G hJ u W
      huU hWval hε (hh j) (hsmall j)
    let qj := fun (j : ℕ) (t : Time (δ + ε) (τ - ε)) =>
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
        hδτ hε (hh j) (hsmall j) d t
    let w₀ := fun t : Time (δ + ε) (τ - ε) =>
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hε W t
    let w₁ := fun (j : ℕ) (t : Time (δ + ε) (τ - ε)) =>
      PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile
        hε (hh j) (hsmall j) W t
    let m := fun (j : ℕ) (t : Time (δ + ε) (τ - ε)) =>
      scalarQuotient Fcont hε (hh j) (hsmall j) t
    have hpairings :=
      localized_quotient_pairing_limits (d := d) (w := W) (h := hseq)
        p hδτ hε hd hWlp hh hsmall ht hψ.continuous
    have hbounds (j : ℕ) :
        ∀ᵐ t ∂timeMeasure (δ + ε) (τ - ε),
          qj j t (w₀ t) ≤ m j t ∧ m j t ≤ qj j t (w₁ j t) :=
      ae_dual_quotient_bounds p hp2 hb hδτ U d Q
        hQmeas hQnonneg hQle J G hJ hGlip hGmono Fcont hFcont W hprimitive hε
        (hh j) (hsmall j) (hmatches j)
    have hlowBound (j : ℕ) :
        (∫ t, ψ t.val * qj j t (w₀ t) ∂timeMeasure (δ + ε) (τ - ε)) ≤
          ∫ t, ψ t.val * m j t ∂timeMeasure (δ + ε) (τ - ε) := by
      have hmint := integrable_scalar_quotient Fcont hε (hh j) (hsmall j)
      exact integral_mono_ae (hpairings.1 j).1 (integrable_test_mul hmint hψ.continuous)
        ((hbounds j).mono fun t hbound => mul_le_mul_of_nonneg_left hbound.1 (hψnonneg t.val))
    have hhighBound (j : ℕ) :
        (∫ t, ψ t.val * m j t ∂timeMeasure (δ + ε) (τ - ε)) ≤
          ∫ t, ψ t.val * qj j t (w₁ j t) ∂timeMeasure (δ + ε) (τ - ε) := by
      have hmint := integrable_scalar_quotient Fcont hε (hh j) (hsmall j)
      exact integral_mono_ae (integrable_test_mul hmint hψ.continuous) (hpairings.1 j).2
        ((hbounds j).mono fun t hbound => mul_le_mul_of_nonneg_left hbound.2 (hψnonneg t.val))
    have hmidlim : Tendsto
        (fun j => ∫ t, ψ t.val * m j t ∂timeMeasure (δ + ε) (τ - ε))
        atTop (𝓝 (∫ t, ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile
          hε d t (w₀ t) ∂timeMeasure (δ + ε) (τ - ε))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hpairings.2.1 hpairings.2.2
        hlowBound hhighBound
    have hmidlimScalar : Tendsto
        (fun j => ∫ t, ψ t.val * m j t ∂timeMeasure (δ + ε) (τ - ε)) atTop
          (𝓝 (-(∫ t, deriv ψ t.val * Fcont (Time.toClosed t)
            ∂timeMeasure δ τ))) := by
      exact hscalar
    have hpairScalar := tendsto_nhds_unique hmidlim hmidlimScalar
    have hpairFull := integral_test_inner hε
      (fun t => d t (W t))
      ((subset_closure : support ψ ⊆ tsupport ψ).trans hsε)
    have hpairInner :
        (∫ t : Time (δ + ε) (τ - ε), ψ t.val *
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hε d t (w₀ t)
            ∂timeMeasure (δ + ε) (τ - ε)) =
          ∫ t : Time (δ + ε) (τ - ε), ψ t.val *
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hε
              (fun t => d t (W t)) t ∂timeMeasure (δ + ε) (τ - ε) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => rfl
    have hpairReorder :
        (∫ t : Time δ τ, d t (W t) * ψ t.val ∂timeMeasure δ τ) =
          ∫ t : Time δ τ, ψ t.val * d t (W t) ∂timeMeasure δ τ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => mul_comm _ _
    have hFReorder :
        (∫ t : Time δ τ, deriv ψ t.val * Fcont (Time.toClosed t)
          ∂timeMeasure δ τ) =
          ∫ t : Time δ τ, Fcont (Time.toClosed t) * deriv ψ t.val
            ∂timeMeasure δ τ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => mul_comm _ _
    rw [hpairInner, hpairFull, ← hpairReorder, hFReorder] at hpairScalar
    exact neg_eq_iff_eq_neg.mp hpairScalar.symm
  have hidentity : ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo δ τ →
      (∫ t, Fcont (Time.toClosed t) * deriv ψ t.val ∂timeMeasure δ τ) =
        -(∫ t, d t (W t) * ψ t.val ∂timeMeasure δ τ) := by
    intro ψ hψ hc hs
    obtain ⟨ψ₁, ψ₂, hψ₁, hc₁, hs₁, hnonneg₁, hψ₂, hc₂, hs₂, hnonneg₂, hrep⟩ :=
      nonnegative_decomposition hψ hc hs
    have hfirst := hidentity_nonneg ψ₁ hψ₁ hc₁ hs₁ hnonneg₁
    have hsecond := hidentity_nonneg ψ₂ hψ₂ hc₂ hs₂ hnonneg₂
    have hfun : ψ = ψ₁ - ψ₂ := funext hrep
    have hderivrep : ∀ x, deriv ψ x = deriv ψ₁ x - deriv ψ₂ x := by
      intro x
      have hdiff₁ : DifferentiableAt ℝ ψ₁ x :=
        (hψ₁.contDiffAt (x := x)).differentiableAt (by norm_num)
      have hdiff₂ : DifferentiableAt ℝ ψ₂ x :=
        (hψ₂.contDiffAt (x := x)).differentiableAt (by norm_num)
      calc
        deriv ψ x = deriv (ψ₁ - ψ₂) x := by rw [hfun]
        _ = deriv ψ₁ x - deriv ψ₂ x := deriv_sub hdiff₁ hdiff₂
    have hFint := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar Fcont
    have hFtest₁ := integrable_test_mul hFint
      (hψ₁.continuous_deriv (by norm_num))
    have hFtest₂ := integrable_test_mul hFint
      (hψ₂.continuous_deriv (by norm_num))
    have hWtest₁ := integrable_test_mul hWpair hψ₁.continuous
    have hWtest₂ := integrable_test_mul hWpair hψ₂.continuous
    have hFtest₁' : Integrable (fun t => Fcont (Time.toClosed t) * deriv ψ₁ t.val)
        (timeMeasure δ τ) := hFtest₁.congr (Eventually.of_forall fun t => mul_comm _ _)
    have hFtest₂' : Integrable (fun t => Fcont (Time.toClosed t) * deriv ψ₂ t.val)
        (timeMeasure δ τ) := hFtest₂.congr (Eventually.of_forall fun t => mul_comm _ _)
    have hWtest₁' : Integrable (fun t => d t (W t) * ψ₁ t.val)
        (timeMeasure δ τ) := hWtest₁.congr (Eventually.of_forall fun t => mul_comm _ _)
    have hWtest₂' : Integrable (fun t => d t (W t) * ψ₂ t.val)
        (timeMeasure δ τ) := hWtest₂.congr (Eventually.of_forall fun t => mul_comm _ _)
    have hFsub :
        (∫ t, Fcont (Time.toClosed t) * deriv ψ t.val ∂timeMeasure δ τ) =
          (∫ t, Fcont (Time.toClosed t) * deriv ψ₁ t.val ∂timeMeasure δ τ) -
          ∫ t, Fcont (Time.toClosed t) * deriv ψ₂ t.val ∂timeMeasure δ τ := by
      rw [← integral_sub hFtest₁' hFtest₂']
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        change Fcont (Time.toClosed t) * deriv ψ t.val =
          Fcont (Time.toClosed t) * deriv ψ₁ t.val -
            Fcont (Time.toClosed t) * deriv ψ₂ t.val
        rw [hderivrep t.val]
        ring
    have hWsub :
        (∫ t, d t (W t) * ψ t.val ∂timeMeasure δ τ) =
          (∫ t, d t (W t) * ψ₁ t.val ∂timeMeasure δ τ) -
          ∫ t, d t (W t) * ψ₂ t.val ∂timeMeasure δ τ := by
      rw [← integral_sub hWtest₁' hWtest₂']
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        change d t (W t) * ψ t.val = d t (W t) * ψ₁ t.val -
          d t (W t) * ψ₂ t.val
        rw [hrep t.val]
        ring
    rw [hFsub, hWsub, hfirst, hsecond]
    ring
  exact hidentity

end PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time
end
