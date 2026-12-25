/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalPrimitive
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Banach-valued fundamental theorem on the source time interval

The original scalar weak-test identity identifies the profile with a constant plus
its Bochner primitive. Its literal zero-extended derivative supplies an absolutely
continuous representative, its AE derivative, and every closed-time increment.
The private interval/subtype integral bridges are adapted from
`PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive` (Benny Avelin, 2026).
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations

open Evolution
variable {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def zeroExtension (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then d ⟨x, hx⟩ else 0

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem zeroExtension_coe (d : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    zeroExtension d t.val = d t := by
  simp only [zeroExtension, dif_pos t.property]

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
private theorem integrableOn_zeroExtension {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : IntegrableOn (zeroExtension d) (Ioo b T) := by
  change Integrable (zeroExtension d) (volume.restrict (Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, zeroExtension_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hd

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem intervalIntegrable_zeroExtension {d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hbt : b < T) :
    IntervalIntegrable (zeroExtension d) volume b T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_zeroExtension hd

omit [CompleteSpace X] in
private theorem primitive_eq_integral (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t = ∫ x in b..t.val, zeroExtension d x := by
  change _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..t.val, zeroExtension d x
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, ← integral_slice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => (zeroExtension_coe d τ).symm

omit [CompleteSpace X] in
private theorem primitive_dist_le {f : ℝ → X} (hi : IntervalIntegrable f volume b T)
    (c : X) {s t : ℝ} (hs : s ∈ uIcc b T) (ht : t ∈ uIcc b T) :
    dist (c + ∫ x in b..s, f x) (c + ∫ x in b..t, f x) ≤
      dist (∫ x in b..s, ‖f x‖) (∫ x in b..t, ‖f x‖) := by
  have his := hi.mono_set (uIcc_subset_uIcc_left hs)
  have hit := hi.mono_set (uIcc_subset_uIcc_left ht)
  rw [dist_eq_norm, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left his hit, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left his.norm hit.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

omit [CompleteSpace X] in
private theorem primitive_ac {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hbt : b < T)
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (c : X) :
    AbsolutelyContinuousOnInterval (fun t => c + ∫ x in b..t, zeroExtension d x) b T := by
  have hi := intervalIntegrable_zeroExtension hd hbt
  have hnorm := hi.norm.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc : b ∈ uIcc b T)
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hnorm ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE hlen
  apply lt_of_le_of_lt _ (hbound E hE hlen)
  apply Finset.sum_le_sum
  intro i hiE
  exact primitive_dist_le hi c (hE.1 i hiE).1 (hE.1 i hiE).2

private theorem primitive_deriv {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hbt : b < T)
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (c : X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      HasDerivAt (fun t => c + ∫ x in b..t, zeroExtension d x) (d t) t.val := by
  have hi := intervalIntegrable_zeroExtension hd hbt
  have ha : ∀ᵐ x ∂volume.restrict (Ioo b T),
      HasDerivAt (fun t => c + ∫ y in b..t, zeroExtension d y) (zeroExtension d x) x := by
    filter_upwards [ae_restrict_of_ae (IntervalIntegrable.ae_hasDerivAt_integral hi),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    exact (hx (by simpa only [uIcc_of_le hbt.le] using Ioo_subset_Icc_self hxI)
      b left_mem_uIcc).const_add c
  rw [← map_comap_subtype_coe measurableSet_Ioo] at ha
  have ht := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp ha
  simpa only [zeroExtension_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using ht

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) {u d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hu : Integrable u (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : StrongDual ℝ X) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u t)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t)*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : ℝ → X, AbsolutelyContinuousOnInterval U b T ∧
      u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U t.val) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, HasDerivAt U (d t) t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t.val-U s.val = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨c, hc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_ae_eq_add_bochnerPrimitive hbt hu hd hweak
  let f : ℝ → X := Wiener.BochnerFoundations.zeroExtension d
  let U : ℝ → X := fun t => c + ∫ x in b..t, f x
  have hU : AbsolutelyContinuousOnInterval U b T := Wiener.BochnerFoundations.primitive_ac hbt hd c
  have heq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      U t.val = c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t := by
    rw [Wiener.BochnerFoundations.primitive_eq_integral]
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · filter_upwards [hc] with t ht
    exact ht.trans (heq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  · exact Wiener.BochnerFoundations.primitive_deriv hbt hd c
  · intro s t hst
    rw [heq t, heq s, add_sub_add_left_eq_sub,
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hd s t hst]

end Wiener.BochnerFoundations
end

noncomputable section
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
theorem integrable_time_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b T : ℝ} {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val • f t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact hf.bdd_smul C (hg.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- Derive a closed-time absolutely
continuous representative from the vector-valued compact-test derivative,
retaining its almost-everywhere agreement and every ordered closed-time
increment. -/
theorem exists_absolutelyContinuous_representative_of_vector_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : PParabolic.Exponent) {b T : ℝ} (hbt : b < T)
    (v vprime : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hv : MemLp v r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvprime : MemLp vprime r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hder : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        deriv φ t.val • v t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          φ t.val • vprime t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : ℝ → E,
      AbsolutelyContinuousOnInterval U b T ∧
      v =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t.val - U s.val =
          ∫ τ, vprime τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hvInt : Integrable v (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.integrable r.q_one_lt.le hv
  have hvprimeInt : Integrable vprime (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.integrable r.q_one_lt.le hvprime
  have hweak : ∀ (L : StrongDual ℝ E) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        L (v t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          L (vprime t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro L φ hφ hcompact hsupport
    have hleft := integrable_time_smul hvInt (hφ.continuous_deriv (by simp))
    have hright := integrable_time_smul hvprimeInt hφ.continuous
    have hscalar := congrArg L (hder φ hφ hcompact hsupport)
    rw [map_neg, ← L.integral_comp_comm hleft, ← L.integral_comp_comm hright] at hscalar
    simpa only [map_smul, smul_eq_mul, mul_comm] using hscalar
  obtain ⟨U, hU, hae, _, hincrement⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative
      hbt hvInt hvprimeInt hweak
  exact ⟨U, hU, hae, hincrement⟩

end PParabolic.FunctionSpaces.Internal.Evolution
end
end
