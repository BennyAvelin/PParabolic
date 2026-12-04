/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartIntegratedSqueeze
public import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Distributional scalar identity from the integrated source convex squeeze.
The energy path remains the original continuous H path throughout.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem source_integrable_test_mul {a c : ℝ} {f : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem source_integrable_zeroExtend {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) volume := by
  have hcoe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t.val = f t := by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
  have hi : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f)
      (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, hcoe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have hind : (Ioo b T).indicator (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) =
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg hx]
  rw [← hind]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

private theorem source_integral_real_eq_time {a c : ℝ} (g : ℝ → ℝ)
    (hg : ∀ x, x ∉ Ioo a c → g x = 0) :
    (∫ x, g x) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  calc
    (∫ x, g x) = ∫ x in Ioo a c, g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c :=
      (integral_subtype_comap measurableSet_Ioo g).symm

private theorem source_integral_zeroExtend_test {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {ψ : ℝ → ℝ} (hs : support ψ ⊆ Ioo b T) :
    (∫ x, ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ψ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [source_integral_real_eq_time
    (fun x => ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f x) (fun x hx => by
      have hnot : x ∉ support ψ := fun hm => hx (hs hm)
      rw [notMem_support.mp hnot]
      simp)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]

private theorem source_integrable_energyTime
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) c)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let E : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U c⟩
  obtain ⟨C, hC⟩ := (isCompact_range E.continuous).isBounded.exists_norm_le
  have hcont := E.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)
  exact (integrable_const C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

private theorem source_exists_test_margin {φ : ℝ → ℝ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b T) (hbt : b < T) :
    ∃ δ : ℝ, 0 < δ ∧ b+δ ≤ T-δ ∧ tsupport φ ⊆ Ioo (b+δ) (T-δ) := by
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).2)
  let δ : ℝ := min (min a z / 2) ((T-b)/4)
  have hmin : 0 < min a z := lt_min ha hz
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ < a := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hmina : min a z ≤ a := min_le_left _ _
    nlinarith
  have hδz : δ < z := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hminz : min a z ≤ z := min_le_right _ _
    nlinarith
  have hδlen : δ ≤ (T-b)/4 := min_le_right _ _
  refine ⟨δ, hδ, ?_, ?_⟩
  · linarith
  · intro x hx
    have h₁ := hla x hx
    have h₂ := hlz x hx
    change a ≤ x-b at h₁
    change z ≤ T-x at h₂
    constructor <;> linarith

private theorem source_scalarEnergyQuotient_integrable
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D) {δ h : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => ψ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  let sc : Set.Icc (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t =>
    ⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hδ, hh, hsmall]⟩
  let bc : Set.Icc (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hδ]⟩
  have hsc : Continuous sc :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbc : Continuous bc := continuous_subtype_val.subtype_mk _
  let E : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c
  have hE : Continuous E := PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U c
  let G : C(Set.Icc (b+δ) (T-δ), ℝ) :=
    ⟨fun t => ψ t.val * ((E (sc t)-E (bc t))/h),
      (hψ.comp continuous_subtype_val).mul
        (((hE.comp hsc).sub (hE.comp hbc)).div_const h)⟩
  let proj : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → Set.Icc (b+δ) (T-δ) :=
    fun t => ⟨t.val, t.property.1.le, t.property.2.le⟩
  have hproj : Continuous proj := continuous_subtype_val.subtype_mk _
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => ψ t.val *
      ((E (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
        E (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h)) = fun t => G (proj t) := by
    funext t
    have hs : sc (proj t) = PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t := by
      apply Subtype.ext
      rfl
    have hb : bc (proj t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) := by
      apply Subtype.ext
      rfl
    change ψ t.val * ((E (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      E (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h) =
        ψ t.val * ((E (sc (proj t))-E (bc (proj t))) / h)
    rw [hs, hb]
  obtain ⟨C, hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  have hcont := G.continuous.comp hproj
  rw [heq]
  exact (integrable_const C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (proj t)))

private theorem source_tendsto_scalar_energy_middle
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo b T) {δ : ℝ} (hδ : 0 < δ)
    (hsδ : tsupport φ ⊆ Ioo (b+δ) (T-δ))
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h j)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val *
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  let f : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) c)
  have hfT := source_integrable_energyTime U c
  have hf := source_integrable_zeroExtend hfT
  have hright : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  have hreal := (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_differenceQuotient hf hφ hc).comp hright
  have hrealTime : Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ),
      φ t.val * ((f (t.val+h j)-f t.val)/h j)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (-∫ x, deriv φ x * f x)) := by
    convert hreal using 1
    funext j
    symm
    apply source_integral_real_eq_time
    intro x hx
    have hnot : x ∉ support φ := fun hm =>
      hx (hsδ ((subset_closure : support φ ⊆ tsupport φ) hm))
    rw [notMem_support.mp hnot]
    simp
  have heq (j : ℕ) :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => φ t.val *
        ((f (t.val+h j)-f t.val)/h j)) =
      (fun t => φ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t)) c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h j)) := by
    funext t
    have hmem₁ : t.val+h j ∈ Ioo b T :=
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ (hh j) (hsmall j) t).property
    have hmem₀ : t.val ∈ Ioo b T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
    simp only [f, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos hmem₁, dif_pos hmem₀]
    have hsft : PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val+h j, hmem₁⟩ =
        PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t := by
      apply Subtype.ext
      rfl
    have hbtm : PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val, hmem₀⟩ = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) := by
      apply Subtype.ext
      rfl
    rw [hsft, hbtm]
  have htime := hrealTime.congr' (Eventually.of_forall fun j => by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrFun (heq j) t)
  have hsderiv : support (deriv φ) ⊆ Ioo b T :=
    support_deriv_subset.trans hs
  have htest := source_integral_zeroExtend_test
    (f := fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) c) hsderiv
  have hlimit : -(∫ x, deriv φ x * f x) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val *
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [htest]
    rfl
  simpa only [hlimit] using htime

/-- The distributional derivative identity for the actual scalar positive-part
energy, obtained from the source convex squeeze and the two strong difference
limits. Nonnegative continuous weights are split into their positive and
negative parts only after the source squeeze.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_test_identity
    (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J.toValue v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t-c))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b T) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.Analysis.Internal.Analysis.positivePartEnergy
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨δ, hδ, hinner, hsδ⟩ := Wiener.Evolution.source_exists_test_margin hc hs hbt
  let steps : ℕ → ℝ := fun j => (δ/2) * (1 / ((j : ℝ)+1))
  have hstep (j : ℕ) : 0 < steps j := by
    dsimp only [steps]
    exact mul_pos (by positivity) (one_div_pos.mpr (by positivity))
  have hsmall (j : ℕ) : steps j < δ := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hden : (1 : ℝ) ≤ (j : ℝ)+1 := by linarith
    have hinv : 1 / ((j : ℝ)+1) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr hden
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ δ/2)
    dsimp only [steps]
    linarith
  have ht : Tendsto steps atTop (𝓝 0) := by
    simpa only [steps, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)
  let ψ₁ : ℝ → ℝ := fun x => max (φ x) 0
  let ψ₂ : ℝ → ℝ := fun x => max (-φ x) 0
  have hψ₁ : Continuous ψ₁ := hφ.continuous.max continuous_const
  have hψ₂ : Continuous ψ₂ := hφ.continuous.neg.max continuous_const
  have hsplit (x : ℝ) : φ x = ψ₁ x - ψ₂ x := by
    dsimp only [ψ₁, ψ₂]
    exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm
  have hcomp₁ := PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_integrated_convex_squeeze
    hbt J U c hd hw hweak hshared hδ hinner hstep hsmall ht hψ₁
    (fun x => le_max_right _ _)
  have hcomp₂ := PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_integrated_convex_squeeze
    hbt J U c hd hw hweak hshared hδ hinner hstep hsmall ht hψ₂
    (fun x => le_max_right _ _)
  have hmid₁ : Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₁ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep j) (hsmall j) t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / steps j)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₁ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hcomp₁.2.1 hcomp₁.2.2
    · intro j
      exact (hcomp₁.1 j).1
    · intro j
      exact (hcomp₁.1 j).2
  have hmid₂ : Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₂ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep j) (hsmall j) t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / steps j)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₂ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hcomp₂.2.1 hcomp₂.2.2
    · intro j
      exact (hcomp₂.1 j).1
    · intro j
      exact (hcomp₂.1 j).2
  have hmidSigned : Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep j) (hsmall j) t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / steps j)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 ((∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₁ t.val *
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₂ t.val *
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
    have hsub := hmid₁.sub hmid₂
    apply hsub.congr'
    filter_upwards [] with j
    rw [← integral_sub
      (Wiener.Evolution.source_scalarEnergyQuotient_integrable U c hδ (hstep j) (hsmall j) hψ₁)
      (Wiener.Evolution.source_scalarEnergyQuotient_integrable U c hδ (hstep j) (hsmall j) hψ₂)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change ψ₁ t.val * _ - ψ₂ t.val * _ = φ t.val * _
      rw [hsplit t.val, sub_mul]
  have hpair := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw)
  have hpair₁ := Wiener.Evolution.source_integrable_test_mul hpair hψ₁
  have hpair₂ := Wiener.Evolution.source_integrable_test_mul hpair hψ₂
  have hpairSplit :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₁ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ₂ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ) := by
    rw [← integral_sub hpair₁ hpair₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change ψ₁ t.val * _ - ψ₂ t.val * _ = φ t.val * _
      rw [hsplit t.val, sub_mul]
  have hpairOriginal :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    let f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t => d t (w t)
    let g : ℝ → ℝ := fun x => φ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f x
    have hg : ∀ x, x ∉ Ioo (b+δ) (T-δ) → g x = 0 := by
      intro x hx
      have hnot : x ∉ support φ := fun hm => hx (hsδ ((subset_closure :
        support φ ⊆ tsupport φ) hm))
      change φ x * _ = 0
      rw [notMem_support.mp hnot]
      simp
    calc
      _ = ∫ x, g x := by
        rw [Wiener.Evolution.source_integral_real_eq_time g hg]
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          simp only [g, f, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile]
          split_ifs with h
          · have heq : PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t = ⟨t.val, Set.mem_Ioo.mpr h⟩ := by
              apply Subtype.ext
              rfl
            rw [heq]
          · have hIoo : t.val ∈ Ioo b T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
            exact False.elim (h (Set.mem_Ioo.mp hIoo))
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        simpa only [g, f] using
          Wiener.Evolution.source_integral_zeroExtend_test (f := f)
            ((subset_closure : support φ ⊆ tsupport φ).trans hs)
  have hmidOriginal : Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep j) (hsmall j) t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / steps j)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
    simpa only [hpairSplit, hpairOriginal] using hmidSigned
  have hscalar := Wiener.Evolution.source_tendsto_scalar_energy_middle U c hφ hc hs
    hδ hsδ hstep hsmall ht
  have hunique := tendsto_nhds_unique hmidOriginal hscalar
  have hderivLift :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val *
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.Analysis.Internal.Analysis.positivePartEnergy
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) c * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by ring
  have hpairComm :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by ring
  linarith [hunique, hderivLift, hpairComm]

end Wiener.Evolution
end
