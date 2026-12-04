/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.VariableSqueeze
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! The genuinely variable-cutoff primitive chain from the original V-star
derivative. Scalar real-line adapters follow the signed quadratic proof. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution
variable {b T δ : ℝ}

private def identityZeroLift (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem identityZeroLift_coe (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    identityZeroLift f t.val = f t := by
  simp only [identityZeroLift, dif_pos t.property]

private theorem integrable_identityZeroLift {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Integrable (identityZeroLift f) volume := by
  have hi : Integrable (identityZeroLift f) (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, identityZeroLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo b T).indicator (identityZeroLift f) = identityZeroLift f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, identityZeroLift, dif_neg hx]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

private theorem integral_real_eq_time (g : ℝ → ℝ)
    (hg : ∀ x, x ∉ Ioo b T → g x = 0) :
    (∫ x, g x) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  calc
    _ = ∫ x in Ioo b T, g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = _ := (integral_subtype_comap measurableSet_Ioo g).symm

private theorem integral_test_lift (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) {ψ : ℝ → ℝ}
    (hs : support ψ ⊆ Ioo b T) :
    (∫ x, ψ x * identityZeroLift f x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ψ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [integral_real_eq_time (fun x => ψ x * identityZeroLift f x)
    (fun x hx => by rw [notMem_support.mp (fun h => hx (hs h)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [identityZeroLift_coe]

private theorem integral_test_inner (hδ : 0 < δ) (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    {ψ : ℝ → ℝ} (hs : support ψ ⊆ Ioo (b+δ) (T-δ)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ψ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [← integral_test_lift f (hs.trans (fun x hx =>
    ⟨by linarith only [hx.1, hδ], by linarith only [hx.2, hδ]⟩))]
  rw [integral_real_eq_time (b := b+δ) (T := T-δ) (fun x => ψ x * identityZeroLift f x)
    (fun x hx => by rw [notMem_support.mp (fun h => hx (hs h)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    change ψ t.val * f (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) =
      ψ t.val * identityZeroLift f (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).val
    rw [identityZeroLift_coe]

private theorem integrable_closed_scalar (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (F.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

private def scalarInnerQuotient (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) (hδ : 0 < δ)
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : ℝ :=
  (F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
    F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h

private theorem integrable_scalarInnerQuotient (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ))
    (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ) :
    Integrable (scalarInnerQuotient F hδ hh hsmall) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  have h₁ : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) :=
    F.continuous.comp ((continuous_subtype_val.add continuous_const).subtype_mk _)
  have h₂ : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) :=
    F.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hi₁ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) :=
    (integrable_const C).mono' h₁.aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self _))
  have hi₂ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      F (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) :=
    (integrable_const C).mono' h₂.aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self _))
  exact (hi₁.sub hi₂).div_const h

private theorem integral_test_scalarInnerQuotient (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ))
    (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    {φ : ℝ → ℝ} (hs : support φ ⊆ Ioo (b+δ) (T-δ)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val * scalarInnerQuotient F hδ hh hsmall t
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) =
      ∫ x, φ x * ((identityZeroLift (fun t => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (x+h) -
        identityZeroLift (fun t => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x) / h) := by
  rw [integral_real_eq_time (b := b+δ) (T := T-δ) _ (fun x hx => by
    rw [notMem_support.mp (fun hm => hx (hs hm)), zero_mul])]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    have hm₁ : t.val+h ∈ Ioo b T := (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
    have hm₂ : t.val ∈ Ioo b T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
    simp only [identityZeroLift, dif_pos hm₁, dif_pos hm₂]
    rfl

private theorem tendsto_integral_test_scalarInnerQuotient
    (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) (hδ : 0 < δ)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0)) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo (b+δ) (T-δ)) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ),
      φ t.val * scalarInnerQuotient F hδ (hh j) (hsmall j) t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val * F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  have hright : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  have hl := (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_differenceQuotient
    (integrable_identityZeroLift (integrable_closed_scalar F)) hφ hc).comp hright
  have hs' : support (deriv φ) ⊆ Ioo b T :=
    support_deriv_subset.trans (hs.trans (fun x hx =>
      ⟨by linarith only [hx.1, hδ], by linarith only [hx.2, hδ]⟩))
  rw [integral_test_lift _ hs'] at hl
  apply hl.congr'
  exact Eventually.of_forall fun j =>
    (integral_test_scalarInnerQuotient F hδ (hh j) (hsmall j)
      ((subset_closure : support φ ⊆ tsupport φ).trans hs)).symm

private theorem exists_test_margin {φ : ℝ → ℝ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo b T) :
    ∃ δ : ℝ, 0 < δ ∧ tsupport φ ⊆ Ioo (b+δ) (T-δ) := by
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn (fun x hx => sub_pos.mpr (hs hx).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_pos.mpr (hs hx).2)
  refine ⟨min a z / 2, by positivity, fun x hx => ?_⟩
  have h₁ := hla x hx
  have h₂ := hlz x hx
  change a ≤ x-b at h₁
  change z ≤ T-x at h₂
  have h₃ := min_le_left a z
  have h₄ := min_le_right a z
  have h₅ : 0 < min a z := lt_min ha hz
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅]


private theorem integrable_test_mul {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}
  [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] {J G : ℝ → ℝ} {A : ℝ≥0}

/-- The actual primitive L1 profile on the original continuous H path. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1Path (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G) :
    C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D)) :=
  ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG (U t), (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveL1 hJ hG hm).comp U.continuous⟩

/-- The literal joint-cutoff primitive energy on the original closed path. -/
private def variablePrimitivePath (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q) : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
  ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U t),
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitivePairing_primitiveL1 hJ hG hm).comp
      ((hq.continuous.comp continuous_subtype_val).prodMk U.continuous)⟩

/-- The actual cutoff-time partial contribution, including the J(0) offset. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q) : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
  ⟨fun t => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (deriv q t.val) (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG (U t)),
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing.continuous.comp
      ((hq.continuous_deriv (by norm_num)).comp continuous_subtype_val)).clm_apply
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1Path U hJ hG hm).continuous⟩

private theorem tendsto_integral_nonneg_test_variableQuotient
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    (hq1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, q t.val x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    (hδ : 0 < δ) {h : ℕ → ℝ} (hh : ∀ j, 0 < h j)
    (hsmall : ∀ j, h j < δ) (ht : Tendsto h atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
      scalarInnerQuotient (variablePrimitivePath U hJ hG hm q hq) hδ (hh j) (hsmall j) t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) +
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
  let R := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1Path U hJ hG hm
  have hlimits := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_hPathDifferenceQuotient_pairings
    hp hbt U hd hw hweak hδ hh hsmall ht hψ
  have hcorr := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.tendsto_integral_cutoffQuotient_pairings PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing R hq
    hδ hh hsmall ht hψ
  have hQ (j) := integrable_test_mul
    (integrable_scalarInnerQuotient (variablePrimitivePath U hJ hG hm q hq)
      hδ (hh j) (hsmall j)) hψ
  have hleft (j) := integrable_test_mul (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_hPathDifferenceQuotient hp hbt U hd hweak hδ (hh j) (hsmall j))
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw)) hψ
  have hright (j) := integrable_test_mul (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_hPathDifferenceQuotient hp hbt U hd hweak hδ (hh j) (hsmall j))
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hh j) (hsmall j))) hψ
  have hC (j) := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_cutoffQuotient_pairings PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing R hq hδ
    (hh j) (hsmall j) hψ
  have hi := integrable_test_mul (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw)) hψ
  have hc₀ := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq)
  have hcI := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ (memLp_one_iff_integrable.mpr hc₀)).integrable
    (by norm_num)
  have hc := integrable_test_mul hcI hψ
  have he : (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
      (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) +
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (deriv q t.val) (R (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ) := by
    simp_rw [mul_add]
    exact integral_add hi hc
  have hl := hlimits.1.add hcorr.2
  have hr := hlimits.2.add hcorr.1
  rw [← he] at hl hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
  · intro j
    dsimp only
    rw [← integral_add (hleft j) (hC j).2]
    apply integral_mono_ae ((hleft j).add (hC j).2) (hQ j)
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.ae_variableEnergy_differenceQuotient_bounds hp U hJ hG hm q hq0 hq1
      hshared hδ (hh j) (hsmall j)] with t ht'
    simpa only [Pi.add_apply, ← mul_add, R, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1Path, ContinuousMap.coe_mk,
      scalarInnerQuotient, variablePrimitivePath, PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime,
      PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime, PParabolic.FunctionSpaces.Evolution.Time.toClosed, PParabolic.FunctionSpaces.Internal.Evolution.innerTime] using
      mul_le_mul_of_nonneg_left ht'.1 (hψpos t.val)
  · intro j
    dsimp only
    rw [← integral_add (hright j) (hC j).1]
    apply integral_mono_ae (hQ j) ((hright j).add (hC j).1)
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.ae_variableEnergy_differenceQuotient_bounds hp U hJ hG hm q hq0 hq1
      hshared hδ (hh j) (hsmall j)] with t ht'
    simpa only [Pi.add_apply, ← mul_add, R, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1Path, ContinuousMap.coe_mk,
      scalarInnerQuotient, variablePrimitivePath, PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime,
      PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime, PParabolic.FunctionSpaces.Evolution.Time.toClosed, PParabolic.FunctionSpaces.Internal.Evolution.innerTime] using
      mul_le_mul_of_nonneg_left ht'.2 (hψpos t.val)

private theorem tendsto_integral_signed_test_variableQuotient
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    (hq1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, q t.val x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    (hδ : 0 < δ) {h : ℕ → ℝ} (hh : ∀ j, 0 < h j)
    (hsmall : ∀ j, h j < δ) (ht : Tendsto h atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
      scalarInnerQuotient (variablePrimitivePath U hJ hG hm q hq) hδ (hh j) (hsmall j) t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) +
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
  let ψ₁ : ℝ → ℝ := fun x => max (φ x) 0
  let ψ₂ : ℝ → ℝ := fun x => max (-φ x) 0
  have h₁ : Continuous ψ₁ := hφ.max continuous_const
  have h₂ : Continuous ψ₂ := hφ.neg.max continuous_const
  have he (x : ℝ) : φ x = ψ₁ x - ψ₂ x := by
    dsimp only [ψ₁, ψ₂]
    exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm
  have hl₁ := tendsto_integral_nonneg_test_variableQuotient hp hbt U hJ hG hm q hq hq0 hq1 hd hw hweak
    hshared hδ hh hsmall ht h₁ (fun x => le_max_right _ _)
  have hl₂ := tendsto_integral_nonneg_test_variableQuotient hp hbt U hJ hG hm q hq hq0 hq1 hd hw hweak
    hshared hδ hh hsmall ht h₂ (fun x => le_max_right _ _)
  have hsplit {f : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → ℝ}
      (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) :
      (∫ t, ψ₁ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) -
        (∫ t, ψ₂ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) =
        ∫ t, φ t.val * f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ) := by
    rw [← integral_sub (integrable_test_mul hf h₁) (integrable_test_mul hf h₂)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [he t.val, sub_mul]
  have hcI := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ (memLp_one_iff_integrable.mpr
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq)))).integrable
      (by norm_num)
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw)).add hcI
  change Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
    PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) +
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) at hi
  simpa only [hsplit (integrable_scalarInnerQuotient
    (variablePrimitivePath U hJ hG hm q hq) hδ _ _), hsplit hi] using hl₁.sub hl₂

/-- The weighted signed scalar weak identity is derived from the original weak
V tests, strong dual quotients, V translations and the common-AE convex
sandwich. Only the weighted profile is required to belong to V. -/
private theorem integral_variablePrimitiveEnergy_mul_deriv
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    (hq1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, q t.val x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b T) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, variablePrimitivePath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (d t (w t) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨δ, hδ, hsδ⟩ := exists_test_margin hc hs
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
  have hscalar := tendsto_integral_test_scalarInnerQuotient
    (variablePrimitivePath U hJ hG hm q hq) hδ hh hsmall ht hφ hc hsδ
  have hpair := tendsto_integral_signed_test_variableQuotient hp hbt U hJ hG hm q hq hq0 hq1 hd hw
    hweak hshared hδ hh hsmall ht hφ.continuous
  have he := tendsto_nhds_unique hscalar hpair
  change -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val * variablePrimitivePath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ (fun τ => (d τ (w τ) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ) at he
  rw [integral_test_inner hδ (fun t => (d t (w t) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    ((subset_closure : support φ ⊆ tsupport φ).trans hsδ)] at he
  simp only [mul_comm] at he ⊢
  exact neg_eq_iff_eq_neg.mp he

/-- The nonlinear convex primitive chain from the original weak V-star
derivative and an actual Bochner V profile. Both outer endpoints, equal times,
empty spatial domains and all original exponents are included. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.variablePrimitiveEnergy_time_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ) (hq : ContDiff ℝ 1 q)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    (hq1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, q t.val x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)) :
    Integrable (fun t => (d t (w t) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U t) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q s.val) J (U s) =
          ∫ τ, (d τ (w τ) + PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hw).add
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_closedScalar (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveCorrectionPath U hJ hG hm q hq))
  have hpEq := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hbt
    (Wiener.LocalEnergy.Nonlinear.Time.variablePrimitivePath U hJ hG hm q hq) hi
    (Wiener.LocalEnergy.Nonlinear.Time.integral_variablePrimitiveEnergy_mul_deriv hp hbt U hJ hG hm q hq hq0 hq1 hd hw hweak hshared)
  refine ⟨hi, fun s t hst => ?_⟩
  change ((Wiener.LocalEnergy.Nonlinear.Time.variablePrimitivePath U hJ hG hm q hq) : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) t -
    ((Wiener.LocalEnergy.Nonlinear.Time.variablePrimitivePath U hJ hG hm q hq) : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) s = _
  rw [hpEq t, hpEq s, add_sub_add_left_eq_sub, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hi s t hst]
  simp only [Pi.add_apply]

end Wiener.LocalEnergy.Nonlinear.Time
end
