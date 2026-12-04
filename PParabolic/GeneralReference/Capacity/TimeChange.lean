/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Equation.Scaling.AmplitudeTime

/-! Geometry and datum transport for positive affine amplitude time changes. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped Topology

namespace PParabolic.GeneralReference

/-- The image of a reference cylinder under the positive affine amplitude
time change has bottom zero and the rescaled height. -/
theorem amplitudeSpaceTimeHomeomorph_image_cylinder {n : ℕ} (p : Exponent)
    (d : ReferenceCylinder n) (a : ℝ) (ha : 0 < a) :
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph
      p a d.bottom ha '' cylinder d =
      cylinder
        { domain := d.domain
          bottom := 0
          top := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a *
            (d.top - d.bottom)
          bottom_lt_top := mul_pos
            (Real.rpow_pos_of_pos ha _)
            (sub_pos.mpr d.bottom_lt_top) } := by
  let T := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph p a d.bottom ha
  have htime : T '' Ioo d.bottom d.top =
      Ioo 0 (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a *
        (d.top - d.bottom)) :=
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph_image_Ioo
      p a d.bottom d.top ha
  ext z
  rcases z with ⟨x, t⟩
  constructor
  · rintro ⟨⟨x', s⟩, hs, hst⟩
    change x' ∈ d.domain.carrier ∧ s ∈ Ioo d.bottom d.top at hs
    change (x', T s) = (x, t) at hst
    injection hst with hxs hts
    subst x'
    subst t
    have hts' : T s ∈ Ioo 0
        (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a *
          (d.top - d.bottom)) := by
      rw [← htime]
      exact ⟨s, hs.2, rfl⟩
    exact ⟨hs.1, hts'⟩
  · rintro ⟨hx, ht⟩
    have ht' : t ∈ T '' Ioo d.bottom d.top := by
      rw [htime]
      exact ht
    rcases ht' with ⟨s, hs, hst⟩
    refine ⟨(x, s), ⟨hx, hs⟩, ?_⟩
    change (x, T s) = (x, t)
    exact congrArg (fun q : ℝ => (x, q)) hst

/-- The image of a reference continuation under the positive affine amplitude
time change is the continuation based at time zero. -/
theorem amplitudeSpaceTimeHomeomorph_image_continuation {n : ℕ} (p : Exponent)
    (D : ReferenceDomain n) (b a : ℝ) (ha : 0 < a) :
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph
      p a b ha '' continuation D b = continuation D 0 := by
  let T := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph p a b ha
  have htime : T '' Ioi b = Ioi 0 :=
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph_image_Ioi
      p a b ha
  ext z
  rcases z with ⟨x, t⟩
  constructor
  · rintro ⟨⟨x', s⟩, hs, hst⟩
    change x' ∈ D.carrier ∧ s ∈ Ioi b at hs
    change (x', T s) = (x, t) at hst
    injection hst with hxs hts
    subst x'
    subst t
    have hts' : T s ∈ Ioi 0 := by
      rw [← htime]
      exact ⟨s, hs.2, rfl⟩
    exact ⟨hs.1, hts'⟩
  · rintro ⟨hx, ht⟩
    have ht' : t ∈ T '' Ioi b := by rw [htime]; exact ht
    rcases ht' with ⟨s, hs, hst⟩
    refine ⟨(x, s), ⟨hx, hs⟩, ?_⟩
    change (x, T s) = (x, t)
    exact congrArg (fun q : ℝ => (x, q)) hst

namespace CapacityDatum

/-- The capacity datum obtained by applying a positive affine amplitude time change to its compact set and normalizing the lower endpoint to zero. (manuscript, `lem:height-capacity`) (manuscript, `ext:height`) -/
def amplitudeTimeChange {n : ℕ} (p : Exponent) (a : ℝ)
    (d : CapacityDatum n) (height : ℝ) (ha : 0 < a) (hheight : 0 < height) :
    CapacityDatum n where
  domain := d.domain
  bottom := 0
  top := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a *
    (d.top - d.bottom)
  bottom_lt_top := mul_pos
    (Real.rpow_pos_of_pos ha _)
    (sub_pos.mpr d.bottom_lt_top)
  height := height
  compactSet := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph
    p a d.bottom ha '' d.compactSet
  height_pos := hheight
  isCompact := d.isCompact.image
    (PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph
      p a d.bottom ha).continuous
  subset := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    rw [← amplitudeSpaceTimeHomeomorph_image_cylinder p d.toReferenceCylinder a ha]
    exact ⟨w, d.subset hw, rfl⟩

/-- The unit-height and ratio-height data retain the spatial domain and have compact set equal to the affine image of the original compact set. The same map sends the original cylinder and continuation to those of each transformed datum. (manuscript, `lem:height-capacity`) (manuscript, `ext:height`) -/
theorem amplitudeTimeChange_spec {n : ℕ} (p : Exponent)
    (d : CapacityDatum n) (a h : ℝ)
    (ha : 0 < a) (hh : 0 < h) (hha : h ≤ a) :
    let S := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph
      p a d.bottom ha
    let d₁ := amplitudeTimeChange p a d 1 ha (by norm_num)
    let dη := amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)
    (0 < PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a) ∧
    (0 < h / a ∧ h / a ≤ 1) ∧
    (d₁.domain = d.domain ∧ dη.domain = d.domain) ∧
    (d₁.height = 1 ∧ dη.height = h / a) ∧
    (d₁.bottom = 0 ∧ dη.bottom = 0) ∧
    (d₁.top = PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a *
      (d.top - d.bottom) ∧
      dη.top = PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a *
        (d.top - d.bottom)) ∧
    (d₁.compactSet = S '' d.compactSet ∧ dη.compactSet = S '' d.compactSet) ∧
    (IsCompact d₁.compactSet ∧
      d₁.compactSet ⊆ cylinder d₁.toReferenceCylinder) ∧
    (IsCompact dη.compactSet ∧
      dη.compactSet ⊆ cylinder dη.toReferenceCylinder) ∧
    (S '' cylinder d.toReferenceCylinder = cylinder d₁.toReferenceCylinder ∧
      S '' continuation d.domain d.bottom = continuation d₁.domain d₁.bottom) ∧
    (S '' cylinder d.toReferenceCylinder = cylinder dη.toReferenceCylinder ∧
      S '' continuation d.domain d.bottom = continuation dη.domain dη.bottom) := by
  dsimp only
  refine ⟨PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale_pos p a ha,
    ⟨div_pos hh ha, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ ha).2 (by simpa using hha)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(amplitudeTimeChange p a d 1 ha (by norm_num)).isCompact,
      (amplitudeTimeChange p a d 1 ha (by norm_num)).subset⟩
  · exact ⟨(amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)).isCompact,
      (amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)).subset⟩
  · exact ⟨amplitudeSpaceTimeHomeomorph_image_cylinder p d.toReferenceCylinder a ha,
      amplitudeSpaceTimeHomeomorph_image_continuation p d.domain d.bottom a ha⟩
  · exact ⟨amplitudeSpaceTimeHomeomorph_image_cylinder p d.toReferenceCylinder a ha,
      amplitudeSpaceTimeHomeomorph_image_continuation p d.domain d.bottom a ha⟩

/-- Equal positive requested heights give equal transformed capacity data. -/
theorem amplitudeTimeChange_height_congr {n : ℕ} (p : Exponent) (a : ℝ)
    (d : CapacityDatum n) (ha : 0 < a) {r s : ℝ} (hrs : r = s)
    (hr : 0 < r) (hs : 0 < s) :
    amplitudeTimeChange p a d r ha hr = amplitudeTimeChange p a d s ha hs := by
  cases hrs
  rfl

end CapacityDatum

/-- If a space-time homeomorphism maps `U` onto `V`, the preimage of `U` under
its two-sided inverse is `V`. -/
theorem preimage_inverse_eq_of_image_eq {n : ℕ}
    (S : (Space n × ℝ) ≃ₜ (Space n × ℝ))
    (T : Space n × ℝ → Space n × ℝ)
    (hleft : ∀ x, T (S x) = x) (hright : ∀ z, S (T z) = z)
    (U V : Set (Space n × ℝ)) (himage : S '' U = V) : T ⁻¹' U = V := by
  ext z
  constructor
  · intro hz
    rw [← himage]
    exact ⟨T z, hz, hright z⟩
  · intro hz
    rw [← himage] at hz
    rcases hz with ⟨x, hx, hxz⟩
    have hEq : T z = x := by
      calc
        T z = T (S x) := congrArg T hxz.symm
        _ = x := hleft x
    simpa [hEq] using hx

end PParabolic.GeneralReference
