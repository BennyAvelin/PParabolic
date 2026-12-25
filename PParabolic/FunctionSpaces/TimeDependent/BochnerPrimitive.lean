/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The literal Banach primitive on the closed source time interval.
This constructs a primitive of an integrable derivative. It does not identify an
arbitrary weak profile or assert an H-valued representative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.Evolution
variable {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- The source Bochner primitive, defined at every closed time by its literal slice integral. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : X :=
  ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t

private def realLift (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then d ⟨x, hx⟩ else 0

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem realLift_coe (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    realLift d t.val = d t := by
  simp only [realLift, dif_pos t.property]

omit [CompleteSpace X] in
private theorem integral_comp (f : ℝ → X) :
    (∫ t, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ x in Ioo b T, f x :=
  integral_subtype_comap measurableSet_Ioo f

omit [CompleteSpace X] in
private theorem integral_slice (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val)
    (f : ℝ → X) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  rw [hi, integral_comp, setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  constructor
  · exact And.right
  · intro h
    have h' := hx.mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem integrableOn_realLift {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : IntegrableOn (realLift d) (Ioo b T) := by
  change Integrable (realLift d) (volume.restrict (Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, realLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hd

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem intervalIntegrable_realLift {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hbt : b < T) :
    IntervalIntegrable (realLift d) volume b T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_realLift hd

omit [CompleteSpace X] in
private theorem primitive_eq_intervalIntegral (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t = ∫ x in b..t.val, realLift d x := by
  change _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..t.val, realLift d x
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, ← integral_slice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => (realLift_coe d τ).symm

omit [CompleteSpace X] in
@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_initial (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
  rw [Wiener.Evolution.primitive_eq_intervalIntegral, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, intervalIntegral.integral_same]

omit [CompleteSpace X] in
@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_terminal (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [Wiener.Evolution.primitive_eq_intervalIntegral, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val, intervalIntegral.integral_of_le hbt.le,
    integral_Ioc_eq_integral_Ioo, ← Wiener.Evolution.integral_comp]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => Wiener.Evolution.realLift_coe d τ

omit [CompleteSpace X] in
/-- Ordered increments hold also when either closed time is an endpoint. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub (hbt : b < T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t - PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hi := Wiener.Evolution.intervalIntegrable_realLift hd hbt
  have hs : s.val ∈ uIcc b T := by simpa only [uIcc_of_le hbt.le] using s.property
  have ht : t.val ∈ uIcc b T := by simpa only [uIcc_of_le hbt.le] using t.property
  rw [Wiener.Evolution.primitive_eq_intervalIntegral, Wiener.Evolution.primitive_eq_intervalIntegral,
    intervalIntegral.integral_interval_sub_left
      (hi.mono_set (uIcc_subset_uIcc_left ht)) (hi.mono_set (uIcc_subset_uIcc_left hs)),
    ← Wiener.Evolution.integral_slice s t hst]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => Wiener.Evolution.realLift_coe d τ

omit [CompleteSpace X] in
/-- L¹ data produce a continuous Banach-valued path on the whole closed time interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive (hbt : b < T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Continuous (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d) := by
  have hi := intervalIntegral.continuousOn_primitive_interval' (Wiener.Evolution.intervalIntegrable_realLift hd hbt)
    (left_mem_uIcc : b ∈ uIcc b T)
  rw [uIcc_of_le hbt.le] at hi
  have hc := continuousOn_iff_continuous_domRestrict.mp hi
  exact hc.congr (fun t => (Wiener.Evolution.primitive_eq_intervalIntegral hbt d t).symm)

/-- Continuous linear scalar observations commute with the literal source primitive. -/
private theorem map_bochnerPrimitive (hbt : b < T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (L : X →L[ℝ] ℝ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    L (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t) = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (fun τ => L (d τ)) t := by
  exact (L.integral_comp_comm hd.integrableOn).symm

private theorem scalar_primitive_test {f φ : ℝ → ℝ}
    (hf : IntervalIntegrable f volume b T) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφb : φ b = 0) (hφT : φ T = 0) :
    (∫ x in b..T, (∫ s in b..x, f s) * deriv φ x) =
      -(∫ x in b..T, f x * φ x) := by
  have hP := hf.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc : b ∈ uIcc b T)
  have hφac := (hφ.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
    (a := b) (b := T)
  rw [hP.integral_mul_deriv_eq_deriv_mul hφac, hφT, hφb, mul_zero, mul_zero,
    sub_self, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with x hx hxmem
  rw [(hx (uIoc_subset_uIcc hxmem) b left_mem_uIcc).deriv]

private theorem integrable_comp_iff (f : ℝ → ℝ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ↔
      IntegrableOn f (Ioo b T) := by
  change Integrable (f ∘ Subtype.val) (volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)) ↔ _
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff,
    map_comap_subtype_coe measurableSet_Ioo]
  rfl

private theorem integrable_closed (f : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ) (hf : Continuous f) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (hf.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

omit [CompleteSpace X] in
/-- Both scalar test integrands are integrable, from L¹ data and smoothness alone. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_integrable (hbt : b < T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (L : X →L[ℝ] ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      L (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (d t) * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  constructor
  · exact Wiener.Evolution.integrable_closed
      (fun t => L (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t) * deriv φ t.val)
      ((L.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hd)).mul
        ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
  · have hi := (Wiener.Evolution.intervalIntegrable_realLift (L.integrable_comp hd) hbt).mul_continuousOn
      hφ.continuous.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hi
    have hh := (Wiener.Evolution.integrable_comp_iff (fun x => Wiener.Evolution.realLift (fun τ => L (d τ)) x * φ x)).mpr hi
    simpa only [Wiener.Evolution.realLift_coe] using hh

/-- Every continuous linear scalar observation satisfies the actual compact-time-test identity.
The primitive is the literal Banach integral on all closed times; no weak profile is identified. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_identity (hbt : b < T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (L : X →L[ℝ] ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hcompact : HasCompactSupport φ)
    (hsupport : tsupport φ ⊆ Ioo b T) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun hb => (hsupport hb).1.false)
  have hφT : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun hT => (hsupport hT).2.false)
  let f := Wiener.Evolution.realLift (fun τ => L (d τ))
  have hleft : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      L (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val) =
      fun t => (∫ s in b..t.val, f s) * deriv φ t.val := by
    funext t
    rw [Wiener.Evolution.map_bochnerPrimitive hbt hd L, Wiener.Evolution.primitive_eq_intervalIntegral]
    rfl
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (d t) * φ t.val) =
      fun t => f t.val * φ t.val := by
    funext t
    exact congrArg (fun z => z * φ t.val) (Wiener.Evolution.realLift_coe (fun τ => L (d τ)) t).symm
  rw [hleft, hright,
    Wiener.Evolution.integral_comp (fun x : ℝ => (∫ s in b..x, f s) * deriv φ x),
    Wiener.Evolution.integral_comp (fun x : ℝ => f x * φ x),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hbt.le, ← intervalIntegral.integral_of_le hbt.le]
  exact Wiener.Evolution.scalar_primitive_test (Wiener.Evolution.intervalIntegrable_realLift (L.integrable_comp hd) hbt)
    hφ hφb hφT

end Wiener.Evolution
end
