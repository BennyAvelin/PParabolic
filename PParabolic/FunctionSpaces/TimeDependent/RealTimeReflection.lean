/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.TimeReflection
end Wiener.Evolution.TimeReflection


/-! Literal three-piece time reflection and its measure transport. Join values of
raw profiles are zero patches only; no endpoint trace in the raw space is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
namespace TimeReflection
variable {b T : ℝ} {X : Type*} [NormedAddCommGroup X]

private def lift (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem lift_coe (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : lift f t.val = f t := by
  simp only [lift, dif_pos t.property]

private theorem lift_zero (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) {x : ℝ} (hx : x ∉ Ioo b T) :
    lift f x = 0 := dif_neg hx

private theorem lift_ae {f g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (h : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] g) :
    lift f =ᵐ[volume] lift g := by
  have hi : lift f =ᵐ[volume.restrict (Ioo b T)] lift g := by
    change ∀ᵐ x ∂volume.restrict (Ioo b T), lift f x = lift g x
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [h] with t ht
    simpa only [lift_coe] using ht
  have hi' := (ae_restrict_iff' measurableSet_Ioo).mp hi
  filter_upwards [hi'] with x hx
  by_cases hxI : x ∈ Ioo b T
  · exact hx hxI
  · rw [lift_zero _ hxI, lift_zero _ hxI]

private theorem memLp_lift {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : MemLp (lift f) q volume := by
  have hi : MemLp (lift f) q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, lift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo b T).indicator (lift f) = lift f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, lift_zero _ hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hi

private theorem memLp_restrict_real {f : ℝ → X} {q : ℝ≥0∞}
    (hf : MemLp f q volume) {a c : ℝ} :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  have hi := hf.mono_measure (Measure.restrict_le_self (s := Ioo a c))
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hi
  exact hi

private def raw (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  lift f (2*b-x) + lift f x + lift f (2*T-x)

private def signed (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  -lift f (2*b-x) + lift f x - lift f (2*T-x)

/-- The three literal copies, patched by zero at the two joining times. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) : X :=
  let z := fun x : ℝ => if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0
  z (2*b-t.val) + z t.val + z (2*T-t.val)

/-- The derivative copies have the negative sign on both reflected pieces. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) : X :=
  let z := fun x : ℝ => if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0;
  -z (2*b-t.val) + z t.val - z (2*T-t.val)

private theorem other_left {x : ℝ} (hx : x ∈ Ioo b T) :
    2*b-x ∉ Ioo b T ∧ 2*T-x ∉ Ioo b T := by
  constructor <;> intro h <;> linarith only [hx.1, hx.2, h.1, h.2]

private theorem raw_middle (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : raw f t.val = f t := by
  obtain ⟨hl, hr⟩ := other_left t.property
  rw [raw, lift_zero _ hl, lift_zero _ hr, zero_add, add_zero, lift_coe]

private theorem signed_middle (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : signed f t.val = f t := by
  obtain ⟨hl, hr⟩ := other_left t.property
  rw [signed, lift_zero _ hl, lift_zero _ hr, neg_zero, zero_add, sub_zero, lift_coe]

/-- Original interior values are preserved pointwise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f ⟨t.val, by constructor <;> linarith only [hbt, t.property.1, t.property.2]⟩ = f t :=
  Wiener.Evolution.TimeReflection.raw_middle f t

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative_middle (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f ⟨t.val, by constructor <;> linarith only [hbt, t.property.1, t.property.2]⟩ = f t :=
  Wiener.Evolution.TimeReflection.signed_middle f t

private theorem left_facts (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : t.val < b) :
    2*b-t.val ∈ Ioo b T ∧ t.val ∉ Ioo b T ∧ 2*T-t.val ∉ Ioo b T := by
  have hbT : b < T := by linarith only [t.property.1, ht]
  refine ⟨⟨by linarith only [ht], by linarith only [t.property.1]⟩, ?_, ?_⟩
  · intro h; exact (ht.trans h.1).false
  · intro h; linarith only [h.2, ht, hbT]

private theorem right_facts (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : T < t.val) :
    2*T-t.val ∈ Ioo b T ∧ t.val ∉ Ioo b T ∧ 2*b-t.val ∉ Ioo b T := by
  have hbT : b < T := by linarith only [t.property.2, ht]
  refine ⟨⟨by linarith only [t.property.2], by linarith only [ht]⟩, ?_, ?_⟩
  · intro h; exact (ht.trans h.2).false
  · intro h; linarith only [h.1, ht, hbT]

private theorem profile_left (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : t.val < b) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t = f ⟨2*b-t.val, by constructor <;> linarith only [ht, t.property.1]⟩ := by
  obtain ⟨hl, hm, hr⟩ := left_facts t ht
  change raw f t.val = _
  simp only [raw, lift, dif_pos hl, dif_neg hm, dif_neg hr, add_zero]

private theorem derivative_left (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : t.val < b) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t = -f ⟨2*b-t.val, by constructor <;> linarith only [ht, t.property.1]⟩ := by
  obtain ⟨hl, hm, hr⟩ := left_facts t ht
  change signed f t.val = _
  simp only [signed, lift, dif_pos hl, dif_neg hm, dif_neg hr, add_zero, sub_zero]

private theorem profile_right (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : T < t.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t = f ⟨2*T-t.val, by constructor <;> linarith only [ht, t.property.2]⟩ := by
  obtain ⟨hr, hm, hl⟩ := right_facts t ht
  change raw f t.val = _
  simp only [raw, lift, dif_pos hr, dif_neg hm, dif_neg hl, zero_add]

private theorem derivative_right (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : T < t.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t = -f ⟨2*T-t.val, by constructor <;> linarith only [ht, t.property.2]⟩ := by
  obtain ⟨hr, hm, hl⟩ := right_facts t ht
  change signed f t.val = _
  simp only [signed, lift, dif_pos hr, dif_neg hm, dif_neg hl, neg_zero, zero_add, zero_sub]


/-- The raw profile uses zero at each null joining time. -/
private theorem profile_join (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : t.val = b ∨ t.val = T) : PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t = 0 := by
  have h0 : t.val ∉ Ioo b T := by rcases ht with h | h <;> rw [h] <;> intro hx <;> linarith only [hx.1, hx.2]
  have hl : 2*b-t.val ∉ Ioo b T := by rcases ht with h | h <;> rw [h] <;> intro hx <;> linarith only [hbt, hx.1, hx.2]
  have hr : 2*T-t.val ∉ Ioo b T := by rcases ht with h | h <;> rw [h] <;> intro hx <;> linarith only [hbt, hx.1, hx.2]
  change raw f t.val = 0
  simp only [raw, lift_zero f h0, lift_zero f hl, lift_zero f hr, add_zero]

/-- The derivative zero patches at the joins have no effect on any integral. -/
private theorem derivative_join (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) (ht : t.val = b ∨ t.val = T) : PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t = 0 := by
  have h0 : t.val ∉ Ioo b T := by rcases ht with h | h <;> rw [h] <;> intro hx <;> linarith only [hx.1, hx.2]
  have hl : 2*b-t.val ∉ Ioo b T := by rcases ht with h | h <;> rw [h] <;> intro hx <;> linarith only [hbt, hx.1, hx.2]
  have hr : 2*T-t.val ∉ Ioo b T := by rcases ht with h | h <;> rw [h] <;> intro hx <;> linarith only [hbt, hx.1, hx.2]
  change signed f t.val = 0
  simp only [signed, lift_zero f h0, lift_zero f hl, lift_zero f hr, neg_zero, add_zero, sub_zero]

/-- Finite Lq membership is transported from the actual source comap measure. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f) q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) := by
  have hi := Wiener.Evolution.TimeReflection.memLp_lift hf
  exact Wiener.Evolution.TimeReflection.memLp_restrict_real (((hi.comp_measurePreserving (volume.measurePreserving_sub_left (2*b))).add hi).add
    (hi.comp_measurePreserving (volume.measurePreserving_sub_left (2*T))))

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f) q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) := by
  have hi := Wiener.Evolution.TimeReflection.memLp_lift hf
  exact Wiener.Evolution.TimeReflection.memLp_restrict_real (((hi.comp_measurePreserving (volume.measurePreserving_sub_left (2*b))).neg.add hi).sub
    (hi.comp_measurePreserving (volume.measurePreserving_sub_left (2*T))))


private theorem ae_restrict_real {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) {a c : ℝ} :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a c ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, P t.val := by
  exact (ae_restrict_iff_subtype measurableSet_Ioo).mp (h.filter_mono (ae_mono Measure.restrict_le_self))

/-- AE equality transports through all three source copies. -/
private theorem profile_ae {f g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (h : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] g) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)] PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile g := by
  have h0 := lift_ae h
  have hl := (volume.measurePreserving_sub_left (2*b)).quasiMeasurePreserving.ae h0
  have hr := (volume.measurePreserving_sub_left (2*T)).quasiMeasurePreserving.ae h0
  change ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b), raw f t.val = raw g t.val
  apply ae_restrict_real (P := fun x => raw f x = raw g x)
  filter_upwards [hl, h0, hr] with x hxl hxm hxr
  change lift f (2*b-x) + lift f x + lift f (2*T-x) = _
  rw [hxl, hxm, hxr]
  rfl

private theorem lift_disjoint (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) :
    (lift f (2*b-x) = 0 ∧ lift f x = 0) ∨
    (lift f (2*b-x) = 0 ∧ lift f (2*T-x) = 0) ∨
    (lift f x = 0 ∧ lift f (2*T-x) = 0) := by
  by_cases hm : x ∈ Ioo b T
  · exact Or.inr (Or.inl ⟨lift_zero f (other_left hm).1, lift_zero f (other_left hm).2⟩)
  · by_cases hl : 2*b-x ∈ Ioo b T
    · refine Or.inr (Or.inr ⟨lift_zero f hm, lift_zero f ?_⟩)
      intro hr
      linarith only [hl.1, hr.2, hbt]
    · exact Or.inl ⟨lift_zero f hl, lift_zero f hm⟩

private theorem lift_observe {Y : Type*} [NormedAddCommGroup Y] (F : X → Y) (hF : F 0 = 0)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : lift (fun t => F (f t)) x = F (lift f x) := by
  by_cases hx : x ∈ Ioo b T
  · simp only [lift, dif_pos hx]
  · simp only [lift, dif_neg hx, hF]

private theorem raw_observe {Y : Type*} [NormedAddCommGroup Y]
    (hbt : b < T) (F : X → Y) (hF : F 0 = 0) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) :
    F (raw f x) = raw (fun t => F (f t)) x := by
  simp only [raw, lift_observe F hF]
  rcases lift_disjoint hbt f x with h | h | h <;>
    simp only [h.1, h.2, zero_add, add_zero, hF]

private theorem signed_observe {Y : Type*} [NormedAddCommGroup Y]
    (hbt : b < T) (F : X → Y) (hF : F 0 = 0) (hneg : ∀ v, F (-v) = F v)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) :
    F (signed f x) = raw (fun t => F (f t)) x := by
  simp only [signed, raw, lift_observe F hF]
  rcases lift_disjoint hbt f x with h | h | h <;>
    simp only [h.1, h.2, neg_zero, zero_add, add_zero, sub_zero, zero_sub, hF, hneg]

private theorem raw_zero_outside (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) {x : ℝ}
    (hx : x ∉ Ioo (2*b-T) (2*T-b)) : raw f x = 0 := by
  have hm : x ∉ Ioo b T := by
    intro h; apply hx; constructor <;> linarith only [hbt, h.1, h.2]
  have hl : 2*b-x ∉ Ioo b T := by
    intro h; apply hx; constructor <;> linarith only [hbt, h.1, h.2]
  have hr : 2*T-x ∉ Ioo b T := by
    intro h; apply hx; constructor <;> linarith only [hbt, h.1, h.2]
  simp only [raw, lift_zero f hm, lift_zero f hl, lift_zero f hr, add_zero]

/-- Transport an arbitrary source AE property through each active reflected copy.
There is no required property at zero patches, since the joins are null. -/
private theorem ae_profile_property {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {P : X → Prop}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P (f t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b), P (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t) := by
  have hi : ∀ᵐ x ∂volume, x ∈ Ioo b T → P (lift f x) := by
    apply (ae_restrict_iff' measurableSet_Ioo).mp
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [hP] with t ht
    simpa only [lift_coe] using ht
  have hl := (volume.measurePreserving_sub_left (2*b)).quasiMeasurePreserving.ae hi
  have hr := (volume.measurePreserving_sub_left (2*T)).quasiMeasurePreserving.ae hi
  have hb := ae_restrict_real (a := 2*b-T) (c := 2*T-b) (volume.ae_ne b)
  have hT := ae_restrict_real (a := 2*b-T) (c := 2*T-b) (volume.ae_ne T)
  have hli := ae_restrict_real (a := 2*b-T) (c := 2*T-b) hl
  have hmi := ae_restrict_real (a := 2*b-T) (c := 2*T-b) hi
  have hri := ae_restrict_real (a := 2*b-T) (c := 2*T-b) hr
  filter_upwards [hb, hT, hli, hmi, hri] with t htb htT htl htm htr
  by_cases hleft : t.val < b
  · rw [profile_left _ t hleft]
    simpa only [lift, dif_pos (left_facts t hleft).1] using htl (left_facts t hleft).1
  · have hbl : b < t.val := lt_of_le_of_ne (not_lt.mp hleft) (Ne.symm htb)
    by_cases hright : T < t.val
    · rw [profile_right _ t hright]
      simpa only [lift, dif_pos (right_facts t hright).1] using htr (right_facts t hright).1
    · have ht : t.val ∈ Ioo b T := ⟨hbl, lt_of_le_of_ne (not_lt.mp hright) htT⟩
      change P (raw f t.val)
      rw [raw_middle f ⟨t.val, ht⟩]
      simpa only [lift, dif_pos ht] using htm ht

/-- The identical essential norm bound, for arbitrary real bounds. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.ae_norm_profile_le {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {M : ℝ}
    (hM : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ M) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b), ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t‖ ≤ M :=
  Wiener.Evolution.TimeReflection.ae_profile_property (P := fun x => ‖x‖ ≤ M) hM

variable [NormedSpace ℝ X]

/-- Continuous linear observations commute with the literal raw reflection. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :
    A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t) = PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun s => A (f s)) t := by
  have hm : ∀ x : ℝ, A (Wiener.Evolution.TimeReflection.lift f x) = Wiener.Evolution.TimeReflection.lift (fun s => A (f s)) x := by
    intro x
    by_cases hx : x ∈ Ioo b T
    · simp only [Wiener.Evolution.TimeReflection.lift, dif_pos hx]
    · simp only [Wiener.Evolution.TimeReflection.lift, dif_neg hx, map_zero]
  change A (Wiener.Evolution.TimeReflection.lift f (2*b-t.val) + Wiener.Evolution.TimeReflection.lift f t.val + Wiener.Evolution.TimeReflection.lift f (2*T-t.val)) = _
  rw [map_add, map_add, hm, hm, hm]
  rfl

variable [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem integrable_lift {f : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Integrable (lift f) volume := by
  exact memLp_one_iff_integrable.mp (memLp_lift (memLp_one_iff_integrable.mpr hf))

omit [CompleteSpace X] in
private theorem integral_lift (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) :
    (∫ x, lift f x) = ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo b T) (fun x hx => lift_zero f hx),
    ← integral_subtype_comap measurableSet_Ioo (lift f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => lift_coe f t

omit [CompleteSpace X] in
private theorem integral_profile (hbt : b < T) {f : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
      (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := integrable_lift hf
  have hl := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (volume.measurePreserving_sub_left (2*b)))
  have hr := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (volume.measurePreserving_sub_left (2*T)))
  change (∫ t : Ioo (2*b-T) (2*T-b), raw f t.val ∂volume.comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ioo (raw f),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => raw_zero_outside hbt f hx)]
  change (∫ x, lift f (2*b-x) + lift f x + lift f (2*T-x)) = _
  rw [integral_add (f := fun x => lift f (2*b-x) + lift f x) (g := fun x => lift f (2*T-x)) (hl.add hi) hr,
    integral_add (f := fun x => lift f (2*b-x)) (g := lift f) hl hi,
    integral_sub_left_eq_self, integral_sub_left_eq_self, integral_lift]

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Exactly three source copies of the physical norm power, with no restriction
p >= 2 and no change of the source norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.integral_norm_rpow_profile (hbt : b < T) {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hq0 : q ≠ 0) (hqtop : q ≠ (∞ : ℝ≥0∞)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
      3 * ∫ t, ‖f t‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hzero : (‖(0 : X)‖ ^ q.toReal : ℝ) = 0 := by rw [norm_zero, Real.zero_rpow hq.ne']
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile f t‖ ^ q.toReal) =
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun t => ‖f t‖ ^ q.toReal) := by
    funext t
    exact Wiener.Evolution.TimeReflection.raw_observe hbt (fun v : X => ‖v‖ ^ q.toReal) hzero f t.val
  rw [he, Wiener.Evolution.TimeReflection.integral_profile hbt (hf.integrable_norm_rpow hq0 hqtop)]
  ring

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- The sign changes preserve the same exact three-copy norm-power identity. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.integral_norm_rpow_derivative (hbt : b < T) {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hq0 : q ≠ 0) (hqtop : q ≠ (∞ : ℝ≥0∞)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
      3 * ∫ t, ‖f t‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hzero : (‖(0 : X)‖ ^ q.toReal : ℝ) = 0 := by rw [norm_zero, Real.zero_rpow hq.ne']
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t‖ ^ q.toReal) =
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun t => ‖f t‖ ^ q.toReal) := by
    funext t
    exact Wiener.Evolution.TimeReflection.signed_observe hbt (fun v : X => ‖v‖ ^ q.toReal) hzero (fun v => by rw [norm_neg]) f t.val
  rw [he, Wiener.Evolution.TimeReflection.integral_profile hbt (hf.integrable_norm_rpow hq0 hqtop)]
  ring

omit [CompleteSpace X] in
private theorem slice_integral_eq_intervalIntegral
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) (f : ℝ → X) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  rw [hi]
  change (∫ τ : Ioo b T, (Ioc s.val t.val).indicator f τ.val
    ∂volume.comap (Subtype.val : Ioo b T → ℝ)) = _
  rw [integral_subtype_comap measurableSet_Ioo, setIntegral_indicator measurableSet_Ioc,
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


omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem memLp_continuous {f : ℝ → X} (hf : Continuous f) (q : ℝ≥0∞) {a c : ℝ} :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a c) hf.continuousOn
  exact MemLp.of_bound (hf.comp continuous_subtype_val).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private def primitive (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X := ∫ s in b..x, lift f s

omit [CompleteSpace X] in
private theorem primitive_sub {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (x y : ℝ) :
    primitive f y - primitive f x = ∫ s in x..y, lift f s := by
  exact intervalIntegral.integral_interval_sub_left
    (integrable_lift hf).intervalIntegrable (integrable_lift hf).intervalIntegrable

omit [CompleteSpace X] in
private theorem primitive_left (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) {x : ℝ} (hx : x ≤ b) :
    primitive f x = 0 := by
  rw [primitive, intervalIntegral.integral_symm]
  have he : (∫ s in x..b, lift f s) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr_Ioo_of_le hx
    intro s hs
    exact lift_zero f (fun h => (hs.2.trans h.1).false)
  rw [he, neg_zero]

omit [CompleteSpace X] in
private theorem primitive_right {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {x : ℝ} (hx : T ≤ x) : primitive f x = primitive f T := by
  apply sub_eq_zero.mp
  rw [primitive_sub hf]
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr_Ioo_of_le hx
  intro s hs
  exact lift_zero f (fun h => (h.2.trans hs.1).false)

omit [CompleteSpace X] in
private theorem primitive_closed (hbt : b < T) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    primitive f t.val = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt f t := by
  have he := slice_integral_eq_intervalIntegral (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1 (lift f)
  change (∫ τ, lift f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) = ∫ x in b..t.val, lift f x at he
  rw [primitive, ← he, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => lift_coe f s

omit [CompleteSpace X] in
private theorem continuous_primitive {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Continuous (primitive f) := by
  exact intervalIntegral.continuous_primitive (fun _ _ => (integrable_lift hf).intervalIntegrable) b

/-- An explicit reflected continuous path. Its values at the joins are the actual
closed trace values; the raw profile is not identified there. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) : X :=
  let f := fun x : ℝ => if hx : x ∈ Ioo b T then d ⟨x, hx⟩ else 0
  U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + (∫ s in b..(2*b-t.val), f s) +
    (∫ s in b..t.val, f s) + (∫ s in b..(2*T-t.val), f s) - (∫ s in b..T, f s)

omit [CompleteSpace X] in
private theorem path_formula (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t = U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + primitive d (2*b-t.val) +
      primitive d t.val + primitive d (2*T-t.val) - primitive d T := rfl

omit [CompleteSpace X] in
/-- Continuity includes both joins and both outer endpoints. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.continuous_path (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Continuous (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d) := by
  have hc := Wiener.Evolution.TimeReflection.continuous_primitive hd
  exact (((continuous_const.add (hc.comp (continuous_const.sub continuous_subtype_val))).add
    (hc.comp continuous_subtype_val)).add
    (hc.comp (continuous_const.sub continuous_subtype_val))).sub continuous_const

omit [CompleteSpace X] in
private theorem integral_signed {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (x y : ℝ) :
    (∫ s in x..y, signed d s) =
      (primitive d (2*b-y) - primitive d (2*b-x)) +
      (primitive d y - primitive d x) +
      (primitive d (2*T-y) - primitive d (2*T-x)) := by
  have hi := integrable_lift hd
  have hl := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (volume.measurePreserving_sub_left (2*b)))
  have hr := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (volume.measurePreserving_sub_left (2*T)))
  change Integrable (fun s => lift d (2*b-s)) volume at hl
  change Integrable (fun s => lift d (2*T-s)) volume at hr
  change (∫ s in x..y, -lift d (2*b-s) + lift d s - lift d (2*T-s)) = _
  rw [intervalIntegral.integral_sub (f := fun s => -lift d (2*b-s) + lift d s)
      (g := fun s => lift d (2*T-s)) (hl.neg.add hi).intervalIntegrable hr.intervalIntegrable,
    intervalIntegral.integral_add (f := fun s => -lift d (2*b-s)) (g := lift d)
      hl.neg.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    ← primitive_sub hd, ← primitive_sub hd, ← primitive_sub hd]
  abel

omit [CompleteSpace X] in
/-- All ordered vector increments, across either or both joins, have the signed
reflected derivative. The statement concerns the enlarged interval only. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_sub (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (hst : s.val ≤ t.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t - PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d s =
      ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have he : (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, Wiener.Evolution.TimeReflection.signed d x :=
    Wiener.Evolution.TimeReflection.slice_integral_eq_intervalIntegral s t hst (Wiener.Evolution.TimeReflection.signed d)
  rw [he, Wiener.Evolution.TimeReflection.integral_signed hd, Wiener.Evolution.TimeReflection.path_formula, Wiener.Evolution.TimeReflection.path_formula]
  abel


omit [CompleteSpace X] in
/-- The reflected path has the actual source trace on each closed piece. In
particular the formulas agree at both joins. Only V*-type trace data are used. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_values (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (ht : t.val ≤ b),
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t = U ⟨2*b-t.val, by constructor <;> linarith only [ht, t.property.1]⟩) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (ht : t.val ∈ Icc b T),
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t = U ⟨t.val, ht⟩) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (ht : T ≤ t.val),
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t = U ⟨2*T-t.val, by constructor <;> linarith only [ht, t.property.2]⟩) := by
  have hU (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : U t = U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + Wiener.Evolution.TimeReflection.primitive d t.val := by
    have he := hinc (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
    change U t - U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t at he
    rw [← Wiener.Evolution.TimeReflection.primitive_closed] at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hx : 2*b-t.val ∈ Icc b T := by constructor <;> linarith only [ht, t.property.1]
    rw [Wiener.Evolution.TimeReflection.path_formula, Wiener.Evolution.TimeReflection.primitive_left d ht,
      Wiener.Evolution.TimeReflection.primitive_right hd (x := 2*T-t.val) (by linarith only [ht, hbt]), hU ⟨2*b-t.val, hx⟩]
    abel
  · intro t ht
    rw [Wiener.Evolution.TimeReflection.path_formula, Wiener.Evolution.TimeReflection.primitive_left d (x := 2*b-t.val) (by linarith only [ht.1]),
      Wiener.Evolution.TimeReflection.primitive_right hd (x := 2*T-t.val) (by linarith only [ht.2]), hU ⟨t.val, ht⟩]
    abel
  · intro t ht
    have hx : 2*T-t.val ∈ Icc b T := by constructor <;> linarith only [ht, t.property.2]
    rw [Wiener.Evolution.TimeReflection.path_formula, Wiener.Evolution.TimeReflection.primitive_left d (x := 2*b-t.val) (by linarith only [ht, hbt]),
      Wiener.Evolution.TimeReflection.primitive_right hd ht, hU ⟨2*T-t.val, hx⟩]
    abel

omit [CompleteSpace X] in
/-- A raw profile and a continuous source representative need agree only AE.
The reflected raw profile agrees AE with the continuous path, including when
the source has no raw-space endpoint trace. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_ae_path (hbt : b < T) {u d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hu : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  apply (Wiener.Evolution.TimeReflection.profile_ae hu).trans
  have hb : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b), t.val ≠ b :=
    Wiener.Evolution.TimeReflection.ae_restrict_real (volume.ae_ne b)
  have hT : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b), t.val ≠ T :=
    Wiener.Evolution.TimeReflection.ae_restrict_real (volume.ae_ne T)
  obtain ⟨hl, hm, hr⟩ := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_values hbt U hd hinc
  filter_upwards [hb, hT] with t htb htT
  by_cases hleft : t.val < b
  · rw [Wiener.Evolution.TimeReflection.profile_left _ t hleft, hl (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hleft.le]
    rfl
  · have hbl : b < t.val := lt_of_le_of_ne (not_lt.mp hleft) (Ne.symm htb)
    by_cases hright : T < t.val
    · rw [Wiener.Evolution.TimeReflection.profile_right _ t hright, hr (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hright.le]
      rfl
    · have ht : t.val ∈ Ioo b T := ⟨hbl, lt_of_le_of_ne (not_lt.mp hright) htT⟩
      change Wiener.Evolution.TimeReflection.raw (fun τ => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) t.val = _
      rw [Wiener.Evolution.TimeReflection.raw_middle _ ⟨t.val, ht⟩, hm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ⟨ht.1.le, ht.2.le⟩]
      rfl

private theorem constant_test {a c : ℝ} (hac : a < c) (C : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : tsupport φ ⊆ Ioo a c) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, C * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = 0 := by
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
  have hc : φ c = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
  change (∫ t : Ioo a c, (fun x : ℝ => C * deriv φ x) t.val
    ∂volume.comap (Subtype.val : Ioo a c → ℝ)) = 0
  rw [integral_subtype_comap measurableSet_Ioo (fun x : ℝ => C * deriv φ x), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hac.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub
      (fun _ _ => hφ.differentiable (by simp) _)
      ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _), ha, hc, sub_self, mul_zero]

/-- Compact tests on the enlarged open interval see no masses at either join.
No identity for a zero extension past the outer endpoints is asserted. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_test_identity (hbt : b < T) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (L : X →L[ℝ] ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (2*b-T) (2*T-b)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b), L (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b), L (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d t) * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) := by
  have hext : 2*b-T < 2*T-b := by linarith only [hbt]
  have hdi := memLp_one_iff_integrable.mp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative (memLp_one_iff_integrable.mpr hd))
  let c := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d (PParabolic.FunctionSpaces.Evolution.initialTime hext)
  have hp (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) :
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t = c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t := by
    have hh := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_sub hbt U hd (PParabolic.FunctionSpaces.Evolution.initialTime hext) t t.property.1
    change PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d t - c = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t at hh
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  have hscalar : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => L c * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) :=
    (Wiener.Evolution.TimeReflection.memLp_continuous (continuous_const.mul (hφ.continuous_deriv (by simp))) 1).integrable le_rfl
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) => L (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val) =
      fun t => L c * deriv φ t.val +
        L (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val := by
    funext t
    rw [hp, map_add, add_mul]
  rw [heq, integral_add hscalar (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_integrable hext hdi L hφ).1,
    Wiener.Evolution.TimeReflection.constant_test hext _ hφ hφs, zero_add,
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_identity hext hdi L hφ hφc hφs]

end TimeReflection
end Wiener.Evolution
end
