/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.MovingTimeAverages
public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Strong inner-window difference quotients of the literal Bochner primitive.
only to apply global Lp translation continuity. No derivative across its boundary
is asserted. Private measure transport follows the local GelfandSmoothApproximation
and BochnerPrimitive proofs, without importing any energy or chain-rule module.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution
variable {b T δ : ℝ} {X : Type*} [NormedAddCommGroup X]

private def zeroLift (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem zeroLift_coe (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    zeroLift f t.val = f t := by
  simp only [zeroLift, dif_pos t.property]

private theorem zeroLift_zero (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) {x : ℝ} (hx : x ∉ Ioo b T) :
    zeroLift f x = 0 := dif_neg hx

private theorem memLp_zeroLift {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : MemLp (zeroLift f) q volume := by
  have hi : MemLp (zeroLift f) q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, zeroLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo b T).indicator (zeroLift f) = zeroLift f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, zeroLift_zero _ hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hi

private theorem memLp_real_restriction {f : ℝ → X} {q : ℝ≥0∞}
    (hf : MemLp f q volume) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := hf.mono_measure (Measure.restrict_le_self (s := Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hi
  exact hi

private theorem eLpNorm_real_restriction_le (f : ℝ → X) (q : ℝ≥0∞) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ eLpNorm f q volume := by
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm f q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [he]
  exact eLpNorm_mono_measure f Measure.restrict_le_self


/-- Literal inclusion of a time in the strict inner interval into the original interval.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.innerTime (hδ : 0 < δ) (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val, by linarith only [t.property.1, hδ],
    by linarith only [t.property.2, hδ]⟩

/-- Literal shifted time, with both original endpoint bounds proved from the inner margin.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨t.val+h, by linarith only [t.property.1, hδ, hh],
    by linarith only [t.property.2, hsmall]⟩

/-- The raw derivative restricted to the genuine inner time carrier.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile (hδ : 0 < δ) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → X :=
  fun t => d (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)

private theorem zeroLift_inner (hδ : 0 < δ) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : zeroLift d t.val = PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t :=
  zeroLift_coe d (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)

/-- Restriction preserves the actual Lp hypothesis under the original comap time measures.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile (hδ : 0 < δ) {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hd : MemLp d q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d) q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  have hi := Wiener.Evolution.memLp_real_restriction (b := b+δ) (T := T-δ) (Wiener.Evolution.memLp_zeroLift hd)
  simpa only [Wiener.Evolution.zeroLift_inner hδ] using hi

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- The actual forward quotient of the source primitive at two safely typed closed times.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient (hbt : b < T) (hδ : 0 < δ)
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : X :=
  h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))

omit [CompleteSpace X] in
private theorem integral_comp (f : ℝ → X) :
    (∫ t, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ x in Ioo b T, f x :=
  integral_subtype_comap measurableSet_Ioo f

omit [CompleteSpace X] in
private theorem integral_slice_real (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val)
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
  apply propext
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  constructor
  · exact And.right
  · intro h
    have h' := (Iff.of_eq hx).mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩


omit [CompleteSpace X] in
/-- A real profile restricted to the source carrier has its literal interval-integral primitive.
-/
private theorem bochnerPrimitive_comp_real_eq (hbt : b < T) (f : ℝ → X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (fun τ => f τ.val) t = ∫ x in b..t.val, f x := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, integral_slice_real _ _ t.property.1]
  rfl

omit [CompleteSpace X] in
/-- The primitive increment is derived internally from its actual integral definition.
-/
private theorem primitiveDifferenceQuotient_eq_slice (hbt : b < T) (hδ : 0 < δ)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) :
    PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ hh hsmall d t =
      h⁻¹ • ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hd]
  change t.val ≤ t.val+h
  exact le_add_of_nonneg_right hh.le

omit [CompleteSpace X] in
private theorem quotient_eq_average (p : PParabolic.Exponent) (hbt : b < T) (hδ : 0 < δ)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : MemLp d p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) :
    PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ hh hsmall d t =
      PParabolic.Analysis.Internal.movingTimeAverage h (zeroLift d) t.val := by
  have hst : (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)).val ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t).val :=
    le_add_of_nonneg_right hh.le
  rw [primitiveDifferenceQuotient_eq_slice hbt hδ (hd.integrable Fact.out) hh hsmall]
  have he : (∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) =
      ∫ τ, zeroLift d τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun τ => (zeroLift_coe d τ).symm
  rw [he, integral_slice_real _ _ hst]
  change h⁻¹ • (∫ x in t.val..t.val+h, zeroLift d x) = _
  rw [PParabolic.Analysis.Internal.movingTimeAverage, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_add_left, add_zero]

omit [CompleteSpace X] in
/-- Every inner quotient belongs to the actual Banach-valued Lp space.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient (p : PParabolic.Exponent) (hbt : b < T) (hδ : 0 < δ)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : MemLp d p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ hh hsmall d) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  have hm := Wiener.Evolution.memLp_real_restriction (b := b+δ) (T := T-δ)
    (PParabolic.Analysis.Internal.memLp_movingTimeAverage p (Wiener.Evolution.memLp_zeroLift hd) hh)
  simpa only [← Wiener.Evolution.quotient_eq_average p hbt hδ hd hh hsmall] using hm

/-- Actual strong inner Lp convergence for every positive family of steps tending to zero.
This is valid for all finite source exponents greater than one, including 3/2,
without a spatial finite-dimensional, separability, reflexivity or boundedness premise.
If `2*δ < T-b`, the inner carrier is nonempty; the theorem also covers empty windows.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_primitiveDifferenceQuotient_sub {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) (hbt : b < T) (hδ : 0 < δ)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : MemLp d p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
    (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ (hh i) (hsmall i) d t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ha := ENNReal.tendsto_nhds_zero.1
    (PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p (Wiener.Evolution.memLp_zeroLift hd) hh ht) ε hε
  filter_upwards [ha] with i hi
  have hb := Wiener.Evolution.eLpNorm_real_restriction_le (b := b+δ) (T := T-δ)
    (fun t => PParabolic.Analysis.Internal.movingTimeAverage (h i) (Wiener.Evolution.zeroLift d) t - Wiener.Evolution.zeroLift d t) p.q
  have hb' : eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ (hh i) (hsmall i) d t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) ≤
      eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (h i) (Wiener.Evolution.zeroLift d) t - Wiener.Evolution.zeroLift d t)
        p.q volume := by
    simpa only [← Wiener.Evolution.quotient_eq_average p hbt hδ hd (hh i) (hsmall i),
      Wiener.Evolution.zeroLift_inner hδ] using hb
  exact hb'.trans hi

/-- The same strong convergence in the actual inner Banach space of Lp classes.
-/
private theorem tendsto_primitiveDifferenceQuotient_toLp {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) (hbt : b < T) (hδ : 0 < δ)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : MemLp d p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
    (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p hbt hδ hd (hh i) (hsmall i)).toLp
      (PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ (hh i) (hsmall i) d)) l
      (𝓝 ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd).toLp (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d))) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [Lp.edist_toLp_toLp]
  exact PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_primitiveDifferenceQuotient_sub p hbt hδ hd hh hsmall ht

end Wiener.Evolution
