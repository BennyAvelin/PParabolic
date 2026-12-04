/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Weighted convex chain rule from the source inclusion and the original time
   derivative. -/
module
public import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartConvexSqueeze
public import PParabolic.Regularity.Nonlinear.Time.ConvexSqueeze
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.LocalizedChainRuleSource
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology ContDiff

namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution
open Wiener.LocalEnergy.Nonlinear.Spatial

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {a b : ℝ}
  {Prim G : ℝ → ℝ} {A : ℝ≥0} {δ : ℝ}

private theorem source_ae_real_of_time_localized {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo a b → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo a b), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

private theorem source_ae_real_restriction_localized {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) {c d : ℝ} :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time c d ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c d, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo c d), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private def source_identityZeroLift (f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo a b then f ⟨x, hx⟩ else 0

private theorem source_identityZeroLift_coe (f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    source_identityZeroLift f t.val = f t := by
  simp only [source_identityZeroLift, dif_pos t.property]

private theorem source_integrable_identityZeroLift {f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Integrable (source_identityZeroLift f) volume := by
  have hi : Integrable (source_identityZeroLift f) (volume.restrict (Ioo a b)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, source_identityZeroLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo a b).indicator (source_identityZeroLift f) = source_identityZeroLift f := by
    funext x
    by_cases hx : x ∈ Ioo a b
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, source_identityZeroLift, dif_neg hx]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

private theorem source_integral_real_eq_time (g : ℝ → ℝ)
    (hg : ∀ x, x ∉ Ioo a b → g x = 0) :
    (∫ x, g x) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  calc
    _ = ∫ x in Ioo a b, g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = _ := (integral_subtype_comap measurableSet_Ioo g).symm

private theorem source_integral_test_lift (f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    {ψ : ℝ → ℝ} (hs : support ψ ⊆ Ioo a b) :
    (∫ x, ψ x * source_identityZeroLift f x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ψ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  rw [source_integral_real_eq_time (fun x => ψ x * source_identityZeroLift f x)
    (fun x hx => by rw [notMem_support.mp (fun h => hx (hs h)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [source_identityZeroLift_coe]

private theorem source_integrable_closed_scalar (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (F.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

private def source_scalarInnerQuotient (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ)) (hδ : 0 < δ)
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) (t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ)) : ℝ :=
  (F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
    F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h

private theorem source_integrable_scalarInnerQuotient (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ))
    (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ) :
    Integrable (source_scalarInnerQuotient F hδ hh hsmall)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) := by
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  have h₁ : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) :=
    F.continuous.comp ((continuous_subtype_val.add continuous_const).subtype_mk _)
  have h₂ : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) =>
      F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) :=
    F.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hi₁ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) :=
    (integrable_const C).mono' h₁.aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self _))
  have hi₂ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) =>
      F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) :=
    (integrable_const C).mono' h₂.aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self _))
  exact (hi₁.sub hi₂).div_const h

private theorem source_integral_test_scalarInnerQuotient (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ))
    (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    {φ : ℝ → ℝ} (hs : support φ ⊆ Ioo (a+δ) (b-δ)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), φ t.val *
      source_scalarInnerQuotient F hδ hh hsmall t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) =
      ∫ x, φ x * ((source_identityZeroLift (fun t => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (x+h) -
        source_identityZeroLift (fun t => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x) / h) := by
  rw [source_integral_real_eq_time (a := a+δ) (b := b-δ) _ (fun x hx => by
    rw [notMem_support.mp (fun hm => hx (hs hm)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    have hm₁ : t.val+h ∈ Ioo a b := (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
    have hm₂ : t.val ∈ Ioo a b := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
    simp only [source_identityZeroLift, dif_pos hm₁, dif_pos hm₂]
    rfl

private theorem source_integral_test_inner (hδ : 0 < δ) (f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    {ψ : ℝ → ℝ} (hs : support ψ ⊆ Ioo (a+δ) (b-δ)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ψ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  rw [← source_integral_test_lift f (hs.trans (fun x hx =>
    ⟨by linarith only [hx.1, hδ], by linarith only [hx.2, hδ]⟩))]
  rw [source_integral_real_eq_time (a := a+δ) (b := b-δ)
    (fun x => ψ x * source_identityZeroLift f x)
    (fun x hx => by rw [notMem_support.mp (fun hm => hx (hs hm)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    change ψ t.val * f (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) =
      ψ t.val * source_identityZeroLift f (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).val
    rw [source_identityZeroLift_coe]

private theorem source_tendsto_integral_test_scalarInnerQuotient
    (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ)) (hδ : 0 < δ)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0)) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo (a+δ) (b-δ)) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ),
      φ t.val * source_scalarInnerQuotient F hδ (hh j) (hsmall j) t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) atTop
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv φ t.val * F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) := by
  have hright : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  have hl := (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_differenceQuotient
    (source_integrable_identityZeroLift (source_integrable_closed_scalar F)) hφ hc).comp hright
  have hs' : support (deriv φ) ⊆ Ioo a b :=
    support_deriv_subset.trans (hs.trans (fun x hx =>
      ⟨by linarith only [hx.1, hδ], by linarith only [hx.2, hδ]⟩))
  rw [source_integral_test_lift (fun t => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hs'] at hl
  apply hl.congr'
  exact Eventually.of_forall fun j =>
    (source_integral_test_scalarInnerQuotient F hδ (hh j) (hsmall j)
      ((subset_closure : support φ ⊆ tsupport φ).trans hs)).symm

private theorem source_exists_test_margin (hbt : a < b) {φ : ℝ → ℝ}
    (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo a b) :
    ∃ δ : ℝ, 0 < δ ∧ a+δ ≤ b-δ ∧ tsupport φ ⊆ Ioo (a+δ) (b-δ) := by
  obtain ⟨x, hx, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn (fun y hy => sub_pos.mpr (hs hy).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn (fun y hy => sub_pos.mpr (hs hy).2)
  have h5 : 0 < min x z := lt_min hx hz
  have hlen : 0 < (b-a)/4 := by linarith
  let δ := min (min x z / 2) ((b-a)/4)
  have hδ : 0 < δ := lt_min (by positivity) hlen
  refine ⟨δ, hδ, ?_, fun y hy => ?_⟩
  · dsimp [δ]
    have hle := min_le_right (min x z / 2) ((b-a)/4)
    linarith
  have h₁ := hla y hy
  have h₂ := hlz y hy
  change x ≤ y-a at h₁
  change z ≤ b-y at h₂
  have hδx : δ < x := by
    dsimp [δ]
    have hhalf : min x z / 2 ≤ min x z := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le h5 (min_le_left x z)
    have hle : min x z / 2 ≤ x / 2 := by nlinarith [min_le_left x z]
    have hsmall : δ ≤ x / 2 := le_trans (min_le_left _ _) hle
    linarith
  have hδz : δ < z := by
    dsimp [δ]
    have hhalf : min x z / 2 ≤ min x z := by linarith
    have hz0 : 0 < z := lt_of_lt_of_le h5 (min_le_right x z)
    have hle : min x z / 2 ≤ z / 2 := by nlinarith [min_le_right x z]
    have hsmall : δ ≤ z / 2 := le_trans (min_le_left _ _) hle
    linarith
  constructor <;> linarith only [h₁, h₂, hδx, hδz]

private theorem source_integrable_test_mul {f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem source_integrable_primitiveEnergyQuotient
    (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ)) (hδ : 0 < δ) {h : ℝ}
    (hh : 0 < h) (hsmall : h < δ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) => ψ t.val *
      source_scalarInnerQuotient F hδ hh hsmall t) (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) := by
  let sc : Set.Icc (a+δ) (b-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime a b := fun t =>
    ⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hδ, hh, hsmall]⟩
  let bc : Set.Icc (a+δ) (b-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime a b := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hδ]⟩
  have hsc : Continuous sc := (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbc : Continuous bc := continuous_subtype_val.subtype_mk _
  let G : C(Set.Icc (a+δ) (b-δ), ℝ) :=
    ⟨fun t => ψ t.val * ((F (sc t)-F (bc t))/h),
      (hψ.comp continuous_subtype_val).mul
        (((F.continuous.comp hsc).sub (F.continuous.comp hbc)).div_const h)⟩
  let proj : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) → Set.Icc (a+δ) (b-δ) :=
    fun t => ⟨t.val, t.property.1.le, t.property.2.le⟩
  have hproj : Continuous proj := continuous_subtype_val.subtype_mk _
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) => ψ t.val *
      source_scalarInnerQuotient F hδ hh hsmall t) = fun t => G (proj t) := by
    funext t
    have hs : sc (proj t) = PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t := by
      apply Subtype.ext
      rfl
    have hb : bc (proj t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) := by
      apply Subtype.ext
      rfl
    change ψ t.val * ((F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)-
      F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h) =
        ψ t.val * ((F (sc (proj t))-F (bc (proj t))) / h)
    rw [hs, hb]
  obtain ⟨C, hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  rw [heq]
  exact (integrable_const C).mono' (G.continuous.comp hproj).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (proj t)))

/-- The original nonlinear profiles at both ends of an inner source window
share the literal value of the source Dirichlet inclusion. -/
private theorem source_ae_weightedPrimitive_shared_innerTimeProfiles
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (q : PParabolic.Space n → ℝ) (G : ℝ → ℝ)
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      J.toValue (w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ),
      (J.toValue (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => q x * G (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)) x))) ∧
      (J.toValue (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => q x * G (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) x))) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo a b,
    J.toValue (w ⟨x, hx⟩) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun y => q y * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U ⟨x, hx⟩ y)
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [source_ae_real_of_time_localized hP] with x hx
    by_cases hmem : x ∈ Ioo a b
    · exact hx hmem
    · intro htest
      exact False.elim (hmem htest)
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  filter_upwards
    [source_ae_real_restriction_localized (c := a+δ) (d := b-δ) hreal,
      source_ae_real_restriction_localized (c := a+δ) (d := b-δ) hshift]
    with t ht hs
  constructor
  · simpa only [PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile, PParabolic.FunctionSpaces.Internal.Evolution.innerTime, PParabolic.FunctionSpaces.Evolution.HPath.interior] using
      ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
  · have htime : PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t) =
        PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t := by
      apply Subtype.ext
      rfl
    have hs' := hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
    change J.toValue (w (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun y => q y * G (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t)) y)) at hs'
    rw [htime] at hs'
    exact hs'

/-- Weighted convex support bounds for forward differences of the actual
continuous H path, with no exponent threshold on the source inclusion. -/
private theorem source_ae_weightedPrimitive_differenceQuotient_bounds
    (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hPrim : ∀ s, HasDerivAt Prim (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ),
      PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient Incl U hδ hh hsmall t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
        (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) -
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) / h ∧
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) -
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) / h ≤
      PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient Incl U hδ hh hsmall t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  filter_upwards [source_ae_weightedPrimitive_shared_innerTimeProfiles
    Incl U q G hshared hδ hh hsmall] with t ht
  have hbound := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_sub_bounds hPrim hG hm q hq hq0 hq1
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
    (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
    (Incl.toValue (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t))
    (Incl.toValue (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) ht.2 ht.1
  have hdiv := And.intro
    (div_le_div_of_nonneg_right hbound.1 hh.le)
    (div_le_div_of_nonneg_right hbound.2 hh.le)
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
    map_smul, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hdiv

private theorem source_tendsto_integral_nonneg_test_energyQuotient
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hPrim : ∀ s, HasDerivAt Prim (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    (hδ : 0 < δ) (hinner : a+δ ≤ b-δ)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), ψ t.val *
      source_scalarInnerQuotient
        ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t),
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_path U hPrim hG hm q hq hq0 hq1⟩
        hδ (hh j) (hsmall j) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), ψ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ))) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) := ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t),
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_path U hPrim hG hm q hq hq0 hq1⟩
  have hlimits := PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_outer_pairing_limits
    hbt Incl U hd hw hweak hδ hinner hh hsmall ht hψ
  have hAE (j : ℕ) := source_ae_weightedPrimitive_differenceQuotient_bounds
    Incl U hPrim hG hm q hq hq0 hq1 hshared hδ (hh j) (hsmall j)
  have hGmem (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient_memLp
    Incl U hδ (hh j) (hsmall j)
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hleft (j : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) =>
      ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient Incl U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) :=
    source_integrable_test_mul
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing (hGmem j) hwi) hψ
  have hright (j : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) =>
      ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient Incl U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh j) (hsmall j) w t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) :=
    source_integrable_test_mul
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing (hGmem j)
        (PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hh j) (hsmall j))) hψ
  have hmid (j : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) => ψ t.val *
      source_scalarInnerQuotient F hδ (hh j) (hsmall j) t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) :=
    source_integrable_primitiveEnergyQuotient F hδ (hh j) (hsmall j) hψ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlimits.1 hlimits.2
  · intro j
    apply integral_mono_ae (hleft j) (hmid j)
    filter_upwards [hAE j] with t ht
    exact mul_le_mul_of_nonneg_left ht.1 (hψpos t.val)
  · intro j
    apply integral_mono_ae (hmid j) (hright j)
    filter_upwards [hAE j] with t ht
    exact mul_le_mul_of_nonneg_left ht.2 (hψpos t.val)

private theorem source_tendsto_integral_signed_test_energyQuotient
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hPrim : ∀ s, HasDerivAt Prim (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    (hδ : 0 < δ) (hinner : a+δ ≤ b-δ)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), φ t.val *
      source_scalarInnerQuotient
        ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t),
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_path U hPrim hG hm q hq hq0 hq1⟩
        hδ (hh j) (hsmall j) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ))) := by
  let ψ₁ : ℝ → ℝ := fun x => max (φ x) 0
  let ψ₂ : ℝ → ℝ := fun x => max (-φ x) 0
  have h₁ : Continuous ψ₁ := hφ.max continuous_const
  have h₂ : Continuous ψ₂ := hφ.neg.max continuous_const
  have he (x : ℝ) : φ x = ψ₁ x - ψ₂ x := by
    dsimp only [ψ₁, ψ₂]
    exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm
  have hl₁ := source_tendsto_integral_nonneg_test_energyQuotient hbt Incl U
    hPrim hG hm q hq hq0 hq1 hd hw hweak hshared hδ hinner hh hsmall ht h₁
    (fun x => le_max_right _ _)
  have hl₂ := source_tendsto_integral_nonneg_test_energyQuotient hbt Incl U
    hPrim hG hm q hq hq0 hq1 hd hw hweak hshared hδ hinner hh hsmall ht h₂
    (fun x => le_max_right _ _)
  have hsplit {f : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ) → ℝ}
      (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ))) :
      (∫ t, ψ₁ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) -
        (∫ t, ψ₂ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) =
        ∫ t, φ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ) := by
    rw [← integral_sub (source_integrable_test_mul hf h₁)
      (source_integrable_test_mul hf h₂)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [he t.val, sub_mul]
  let F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) := ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t),
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_path U hPrim hG hm q hq hq0 hq1⟩
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw)
  have hconv : Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), φ t.val *
      source_scalarInnerQuotient F hδ (hh j) (hsmall j) t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ))) := by
    convert hl₁.sub hl₂ using 1
    · funext j
      exact (hsplit (source_integrable_scalarInnerQuotient F hδ
        (hh j) (hsmall j))).symm
    · exact congrArg (fun x : ℝ => 𝓝 x) (hsplit hi).symm
  exact hconv

/-- The weighted convex primitive satisfies the original scalar test identity
for the literal (V\to H) inclusion, with no numerical exponent threshold. -/
private theorem source_integral_primitiveEnergy_mul_deriv
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hPrim : ∀ s, HasDerivAt Prim (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨δ, hδ, hinner, hsδ⟩ := source_exists_test_margin hbt hc hs
  let h : ℕ → ℝ := fun j => (δ/2) * (1 / ((j : ℝ)+1))
  have hh (j) : 0 < h j := by dsimp only [h]; positivity
  have hsmall (j) : h j < δ := by
    have hden : (1 : ℝ) ≤ (j : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hi : 1 / ((j : ℝ)+1) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr hden
    have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ δ/2)
    dsimp only [h]
    linarith only [hm, hδ]
  have ht : Tendsto h atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)
  have hscalar := source_tendsto_integral_test_scalarInnerQuotient
    ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t),
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_path U hPrim hG hm q hq hq0 hq1⟩
    hδ hh hsmall ht hφ hc hsδ
  have hpair := source_tendsto_integral_signed_test_energyQuotient
    hbt Incl U hPrim hG hm q hq hq0 hq1 hd hw hweak hshared
    hδ hinner hh hsmall ht hφ.continuous
  have he := tendsto_nhds_unique hscalar hpair
  change -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv φ t.val *
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time (a+δ) (b-δ), φ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ (fun τ => d τ (w τ)) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (a+δ) (b-δ) at he
  rw [source_integral_test_inner hδ (fun t => d t (w t))
    ((subset_closure : support φ ⊆ tsupport φ).trans hsδ)] at he
  simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, mul_comm] at he ⊢
  exact neg_eq_iff_eq_neg.mp he

/-- The weighted convex primitive has its absolutely continuous representative,
derivative, and every closed-time increment from the original source data. -/
private theorem source_primitiveEnergy_time_identity
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hPrim : ∀ s, HasDerivAt Prim (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (w t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)) :
    ∃ E : ℝ → ℝ,
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (w t)) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AbsolutelyContinuousOnInterval E a b ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => E t.val) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt E (d t (w t)) t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, E t.val = PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let energyPath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) :=
    ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U t),
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_path U hPrim hG hm q hq hq0 hq1⟩
  let energy : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q Prim (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have henergy : Integrable energy (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    source_integrable_closed_scalar energyPath
  have hpair : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (w t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hw
  have htest (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :=
    source_integral_primitiveEnergy_mul_deriv hbt Incl U
      hPrim hG hm q hq hq0 hq1 hd hw hweak hshared hφ hc hs
  have hscalar : ∀ (L : StrongDual ℝ ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, L (energy t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, L (d t (w t)) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    intro L φ hφ hc hs
    have hL (x : ℝ) : L x = L 1 * x := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul x 1
    have h₁ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => L (energy t) * deriv φ t.val) =
        fun t => L 1 * (energy t * deriv φ t.val) := by
      funext t
      rw [hL]
      ring
    have h₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => L (d t (w t)) * φ t.val) =
        fun t => L 1 * (d t (w t) * φ t.val) := by
      funext t
      rw [hL]
      ring
    have hid : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, energy t * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      simpa only [energy, energyPath, PParabolic.FunctionSpaces.Evolution.HPath.interior] using
        htest φ hφ hc hs
    rw [h₁, h₂, integral_const_mul, integral_const_mul, hid, mul_neg]
  obtain ⟨E, hEac, hEae, hEderiv, hEincrements⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative
      hbt henergy hpair hscalar
  have hEcontinuous : ContinuousOn E (Icc a b) := by
    simpa only [uIcc_of_le hbt.le] using hEac.continuousOn
  let Epath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) :=
    ⟨fun t => E t.val, hEcontinuous.domRestrict⟩
  have hclosed : energyPath = Epath := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt energyPath Epath
    filter_upwards [hEae] with t ht
    change energy t = E t.val
    exact ht
  refine ⟨E, memLp_one_iff_integrable.mpr henergy,
    memLp_one_iff_integrable.mpr hpair, hEac, hEae, hEderiv, hEincrements, ?_⟩
  intro t
  have ht := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) => f t) hclosed
  change energyPath t = E t.val at ht
  change E t.val = energyPath t
  exact ht.symm

private theorem source_normalize_nonnegative_W1infty
    {q : PParabolic.FunctionSpaces.W1pFunction D ∞} (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x) :
    ∃ B : ℝ, 0 < B ∧ ∃ r : PParabolic.Space n → ℝ,
      Measurable r ∧ (∀ x, 0 ≤ r x ∧ r x ≤ 1) ∧
      q.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B * r x := by
  obtain ⟨C, _hC0, hC⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top q.memLp
  let B := C+1
  let qm := q.memLp.aestronglyMeasurable.mk q.toFun
  have hqm : Measurable qm := q.memLp.aestronglyMeasurable.measurable_mk
  have hqae : q.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] qm :=
    q.memLp.aestronglyMeasurable.ae_eq_mk
  have hB : 0 < B := by dsimp [B]; linarith
  let r : PParabolic.Space n → ℝ := fun x => max 0 (min 1 (qm x / B))
  have hrmeas : Measurable r := by
    dsimp [r]
    exact measurable_const.max (measurable_const.min (hqm.div_const B))
  have hrbounds (x : PParabolic.Space n) : 0 ≤ r x ∧ r x ≤ 1 := by
    constructor
    · exact le_max_left _ _
    · dsimp [r]
      exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩
  refine ⟨B, hB, r, hrmeas, hrbounds, ?_⟩
  filter_upwards [hC, hq0, hqae] with x hbound hnonneg hrep
  have hqm0 : 0 ≤ qm x := by rw [← hrep]; exact hnonneg
  have hqabs : |qm x| ≤ C := by
    simpa only [hrep, Real.norm_eq_abs] using hbound
  have hqmC : qm x ≤ C := (le_abs_self _).trans hqabs
  have hratio0 : 0 ≤ qm x / B := div_nonneg hqm0 (le_of_lt hB)
  have hratio1 : qm x / B ≤ 1 := (div_le_one hB).mpr (by dsimp [B]; linarith)
  have hclip : r x = qm x / B := by
    dsimp [r]
    have hmin0 : 0 ≤ min 1 (qm x / B) := le_min (by norm_num) hratio0
    rw [max_eq_right hmin0, min_eq_right hratio1]
  calc
    q.toFun x = qm x := hrep
    _ = B * (qm x / B) := by field_simp [ne_of_gt hB]
    _ = B * r x := by rw [hclip]

private theorem source_localized_profile_value_ae
    (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (z : PParabolic.Sobolev p ho) :
    Incl.toValue (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0
      hK hKD hqK j hj hconv hM z) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q.toFun x * deriv j (z.val.fst x) := by
  have hlocal := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_value_ae hn p ho hb q hq0
    hK hKD hqK j hj hconv hM z
  have hclass :
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM z).scalarLp
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q.toFun x * deriv j (z.val.fst x) := by
    change (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM z))).val.fst
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap_class,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev]
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_value_ae p ho hb q j hj hM z
  exact (Incl.value_ae _).trans hclass

private theorem source_localized_profile_hpath_ae
    (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Evolution.HPath.interior U t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (z t).val.fst x)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0
        hK hKD hqK j hj hconv hM (z t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => q.toFun x * deriv j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
  filter_upwards [hU] with t ht
  have hp := source_localized_profile_value_ae Incl q hq0 hK hKD hqK
    j hj hconv hM (z t)
  filter_upwards [hp, ht] with x hp hx
  calc
    _ = q.toFun x * deriv j ((z t).val.fst x) := hp
    _ = q.toFun x * deriv j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by rw [← hx]

private theorem source_normalized_localized_profile_hpath_ae
    (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Evolution.HPath.interior U t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (z t).val.fst x)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (B : ℝ) (hB : 0 < B) (r : PParabolic.Space n → ℝ)
    (hqscale : q.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B * r x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue ((B⁻¹) • PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0
        hK hKD hqK j hj hconv hM (z t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => r x * deriv j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
  filter_upwards [source_localized_profile_hpath_ae Incl U z hU q hq0
    hK hKD hqK j hj hconv hM] with t ht
  let v := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)
  have hmap : Incl.toValue (B⁻¹ • v) = B⁻¹ • Incl.toValue v := Incl.toValue.map_smul B⁻¹ v
  have hsmul := Lp.coeFn_smul B⁻¹ (Incl.toValue v)
  filter_upwards [ht, hqscale, hsmul] with x hx hq hs
  have hmapx := congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D => f x) hmap
  have hs' := hs
  simp only [Pi.smul_apply, smul_eq_mul] at hs'
  calc
    (Incl.toValue (B⁻¹ • v) : PParabolic.Space n → ℝ) x =
        (B⁻¹ • Incl.toValue v : PParabolic.FunctionSpaces.ValueLp D) x := hmapx
    _ = B⁻¹ * (Incl.toValue v : PParabolic.Space n → ℝ) x := hs'
    _ = r x * deriv j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
      rw [hx, hq]
      field_simp [ne_of_gt hB]

private theorem source_primitiveEnergy_scale
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    (q r : PParabolic.Space n → ℝ) (B : ℝ)
    (hqr : q =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B * r x)
    (j : ℝ → ℝ) (v : PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q j v = B * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy r j v := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hqr] with x hx
  rw [hx]
  ring

/-! Assuming the source inclusion `Incl`, path identification `hU`, and weak
time-derivative identity `hweak`, the original Sobolev path, continuous H
representative, and V-star derivative satisfy the weighted convex chain rule
for the stated convex function and spatial cutoff. -/

/-- Assuming the source inclusion `Incl`, path identification `hU`, and weak
time-derivative identity `hweak`, the original localized Sobolev data satisfy
the weighted convex chain rule for the stated convex function and spatial
cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_originalData
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (_hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Evolution.HPath.interior U t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (z t).val.fst x)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ E : ℝ → ℝ,
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
        1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AbsolutelyContinuousOnInterval E a b ∧
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => E t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt E
        (d t (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)))
        t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z τ))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, E t.val = PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t)) ∧
      (AEStronglyMeasurable
          (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        MemLp
          (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        Integrable (fun t => |d t
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))|)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, |d t
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))|
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
          (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal *
            (eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK
              j hj hconv hM (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B, hB, r, hrmeas, hrbounds, hqscale⟩ :=
    Wiener.LocalEnergy.Nonlinear.Time.source_normalize_nonnegative_W1infty (D := D) hq0
  let w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)
  let wbar : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => B⁻¹ • w t
  have hwout := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRule_originalData_outputs hn p ho _hDlip hb z hz q hq0
    hK hKD hqK j hj hconv hM d hd
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    simpa only [w] using hwout.2.1
  have hwbar : MemLp wbar p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    change MemLp (fun t => B⁻¹ • w t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    exact hw.const_smul B⁻¹
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      Incl.toValue (wbar t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => r x * deriv j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
    simpa only [wbar, w] using Wiener.LocalEnergy.Nonlinear.Time.source_normalized_localized_profile_hpath_ae
      Incl U z hU q hq0 hK hKD hqK j hj hconv hM B hB r hqscale
  have hdweak (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Ioo a b) := hweak v φ hφ hc hs
  have hJd : Differentiable ℝ j := hj.differentiable (by norm_num)
  have hJ (s : ℝ) : HasDerivAt j (deriv j s) s := (hJd s).hasDerivAt
  have hJ' : ContDiff ℝ 1 (deriv j) := hj.deriv'
  have hJ'd : Differentiable ℝ (deriv j) := hJ'.differentiable (by norm_num)
  have hJ'' (s : ℝ) : HasDerivAt (deriv j) (deriv (deriv j) s) s :=
    (hJ'd s).hasDerivAt
  let A : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hG : LipschitzWith A (deriv j) :=
    lipschitzWith_of_nnnorm_deriv_le
      (fun s => (hJ'' s).differentiableAt)
      (fun s => by
        rw [(hJ'' s).deriv]
        change ‖deriv (deriv j) s‖ ≤ max M 0
        rw [Real.norm_eq_abs]
        exact (hM s).trans (le_max_left M 0))
  have hm : Monotone (deriv j) := by
    intro x y hxy
    exact hconv.monotoneOn_deriv (fun s _ => hJd s)
      (mem_univ x) (mem_univ y) hxy
  obtain ⟨E0, hE0mem, hpair0, hE0ac, hE0ae, hE0deriv, hE0inc, hE0end⟩ :=
    Wiener.LocalEnergy.Nonlinear.Time.source_primitiveEnergy_time_identity hbt Incl U hJ hG hm r hrmeas
      (fun x => (hrbounds x).1) (fun x => (hrbounds x).2)
      hd hwbar hdweak hshared
  let E : ℝ → ℝ := fun t => B * E0 t
  have hscale (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t) = B * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy r j (U t) :=
    Wiener.LocalEnergy.Nonlinear.Time.source_primitiveEnergy_scale q.toFun r B hqscale j (U t)
  have hFnorm : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      fun t => B • PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy r j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) := by
    filter_upwards with t
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, smul_eq_mul] using hscale (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hFae : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      fun t => E t.val := by
    filter_upwards [hFnorm, hE0ae] with t hnorm hE0
    simpa only [E] using hnorm.trans (congrArg (fun x => B * x) hE0)
  have hscaledMem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      B • PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy r j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    change MemLp (B • fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy r j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
      1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    exact hE0mem.const_smul B
  have hpair : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hw
  have hpair_eq (t : PParabolic.FunctionSpaces.Evolution.Time a b) : d t (w t) = B * d t (wbar t) := by
    have hv : B • wbar t = w t := by
      change B • (B⁻¹ • w t) = w t
      simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hB)]
    calc
      d t (w t) = d t (B • wbar t) := by rw [hv]
      _ = B * d t (wbar t) := by simp [map_smul, smul_eq_mul]
  refine ⟨E, hscaledMem.ae_eq hFnorm.symm, hpair, hE0ac.const_mul B, hFae, ?_, ?_, ?_, hwout⟩
  · filter_upwards [hE0deriv] with t ht
    have hd' := ht.const_mul B
    change HasDerivAt E (d t (w t)) t.val
    rw [hpair_eq]
    simpa only [E, mul_comm] using hd'
  · intro s t hst
    have hi := hE0inc s t hst
    calc
      E t.val - E s.val = B * (E0 t.val - E0 s.val) := by simp [E]; ring
      _ = B * ∫ τ, d τ (wbar τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := congrArg (fun x => B * x) hi
      _ = ∫ τ, B * d τ (wbar τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by rw [← integral_const_mul]
      _ = ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        apply integral_congr_ae
        exact Eventually.of_forall fun τ => (hpair_eq τ).symm
  · intro t
    calc
      E t.val = B * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy r j (U t) := by
        dsimp [E]
        exact congrArg (fun x => B * x) (hE0end t)
      _ = PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t) := (hscale t).symm

private theorem source_AC_weighted_interval_product_rule
    (hbt : a < b) (E : ℝ → ℝ) (F : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → ℝ)
    (g : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (hEac : AbsolutelyContinuousOnInterval E a b)
    (hFae : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      fun τ => E τ.val)
    (hEderiv : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt E (g τ) τ.val)
    (hEend : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, E t.val = F t)
    (rho : ℝ → ℝ) (hrho : AbsolutelyContinuousOnInterval rho a b) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (∫ τ, rho τ.val * g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        rho t.val * F t - rho s.val * F s -
          ∫ τ, deriv rho τ.val * F (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst
  have hsub : Set.uIcc s.val t.val ⊆ Set.uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hbt.le]
    exact Icc_subset_Icc s.property.1 t.property.2
  have hparts := (hrho.mono hsub).integral_mul_deriv_eq_deriv_mul (hEac.mono hsub)
  have htransport (f : ℝ → ℝ) :
      (∫ x in s.val..t.val, f x) = ∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    rw [intervalIntegral.integral_of_le hst, ← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real]
  have hpartsTime :
      (∫ τ, rho τ.val * deriv E τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        rho t.val * E t.val - rho s.val * E s.val -
          ∫ τ, deriv rho τ.val * E τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    rw [← htransport (fun x => rho x * deriv E x),
      ← htransport (fun x => deriv rho x * E x)]
    exact hparts
  have hderivSlice : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t, deriv E τ.val = g τ := by
    have hres := hEderiv.filter_mono
      (ae_mono (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b from Measure.restrict_le_self))
    filter_upwards [hres] with τ hτ
    exact hτ.deriv
  have hleft :
      (∫ τ, rho τ.val * g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, rho τ.val * deriv E τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    apply integral_congr_ae
    filter_upwards [hderivSlice] with τ hτ
    rw [hτ]
  have hFslice : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t,
      F (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) = E τ.val := by
    have hres := hFae.filter_mono
      (ae_mono (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b from Measure.restrict_le_self))
    filter_upwards [hres] with τ hτ
    exact hτ
  have hright :
      (∫ τ, deriv rho τ.val * E τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, deriv rho τ.val * F (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    apply integral_congr_ae
    filter_upwards [hFslice] with τ hτ
    rw [← hτ]
  calc
    (∫ τ, rho τ.val * g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, rho τ.val * deriv E τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hleft
    _ = rho t.val * E t.val - rho s.val * E s.val -
        ∫ τ, deriv rho τ.val * E τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hpartsTime
    _ = rho t.val * F t - rho s.val * F s -
        ∫ τ, deriv rho τ.val * F (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      rw [hEend t, hEend s, hright]

/-- The signed weighted formula for the original data when the time weight is
given as an absolutely continuous function on the interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_weighted_AC_originalData
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (_hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Evolution.HPath.interior U t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (z t).val.fst x)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (rho : ℝ → ℝ) (hrho : AbsolutelyContinuousOnInterval rho a b) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (∫ τ, rho τ.val * d τ
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z τ))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        rho t.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t) -
          rho s.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U s) -
          ∫ τ, deriv rho τ.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨E, _hFmem, _hpair, hEac, hFae, hEderiv, _hEinc, hEend, _hwout⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_originalData hbt Incl _hDlip U z hz hU q hq0
      hK hKD hqK j hj hconv hM d hd hweak
  exact Wiener.LocalEnergy.Nonlinear.Time.source_AC_weighted_interval_product_rule hbt E
    (fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t))
    (fun τ => d τ (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK
      j hj hconv hM (z τ))) hEac hFae hEderiv hEend rho hrho


end Wiener.LocalEnergy.Nonlinear.Time
end
