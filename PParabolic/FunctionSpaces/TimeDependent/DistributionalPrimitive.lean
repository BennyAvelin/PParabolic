/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Analysis.ZeroDistributionalDerivative
import Mathlib.Analysis.Normed.Module.Dual
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The Banach-valued fundamental theorem from the original scalar compact-time tests.
This identifies a raw integrable profile with a translate of the literal primitive;
it does not assert the Gelfand energy identity or an H-valued representative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Wiener.Evolution
variable {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

private def zeroLift (h : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then h ⟨x, hx⟩ else 0

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem zeroLift_coe (h : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    zeroLift h t.val = h t := by
  simp only [zeroLift, dif_pos t.property]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem integrable_zeroLift {h : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hh : Integrable h (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Integrable (zeroLift h) volume := by
  have hi : IntegrableOn (zeroLift h) (Ioo b T) := by
    change Integrable (zeroLift h) (volume.restrict (Ioo b T))
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, zeroLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hh
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  exact dif_neg hx

omit [CompleteSpace X] in
private theorem integral_zeroLift_smul (h : PParabolic.FunctionSpaces.Evolution.Time b T → X) (f : ℝ → ℝ) :
    (∫ x, f x • zeroLift h x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t.val • h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo b T) (fun x hx => by simp only [zeroLift, dif_neg hx, smul_zero])]
  rw [← integral_subtype_comap measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => congrArg (fun z => f t.val • z) (zeroLift_coe h t)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem integrable_closed_path (f : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → X) (hf : Continuous f) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact (integrable_const C).mono'
    (hf.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

omit [CompleteSpace X] in
private theorem integrable_time_smul {h : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hh : Integrable h (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val • h t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact hh.bdd_smul C (hf.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- The original full-dual compact-test identity identifies an integrable Banach profile
with a constant plus its literal Bochner primitive. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_ae_eq_add_bochnerPrimitive (hbt : b < T) {u d : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hu : Integrable u (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ c : X, u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  let P : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hP : Integrable P (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Wiener.Evolution.integrable_closed_path _ (PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hd)
  let h : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => u t - P t
  have hh : Integrable h (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hu.sub hP
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T → ∫ x, deriv φ x • Wiener.Evolution.zeroLift h x = 0 := by
    intro φ hφ hφc hφs
    rw [Wiener.Evolution.integral_zeroLift_smul]
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    rw [← L.integral_comp_comm (Wiener.Evolution.integrable_time_smul hh (hφ.continuous_deriv (by simp)))]
    have hiu : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (u t) * deriv φ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      simpa only [smul_eq_mul, mul_comm] using
        Wiener.Evolution.integrable_time_smul (L.integrable_comp hu) (hφ.continuous_deriv (by simp))
    have hiP := (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_integrable hbt hd L hφ).1
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => L (deriv φ t.val • h t)) =
        fun t => L (u t) * deriv φ t.val - L (P t) * deriv φ t.val := by
      funext t
      simp only [h, map_smul, map_sub, smul_eq_mul, mul_sub, mul_comm]
    rw [he, integral_sub hiu hiP, hweak L φ hφ hφc hφs,
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_test_identity hbt hd L hφ hφc hφs, sub_self]
  obtain ⟨c, hc⟩ := PParabolic.Analysis.Internal.Analysis.ae_eq_const_of_integral_deriv_smul_eq_zero hbt
    (Wiener.Evolution.integrable_zeroLift hh).locallyIntegrable hzero
  have hcI : ∀ᵐ x ∂volume.restrict (Ioo b T), Wiener.Evolution.zeroLift h x = c :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hc
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hcI
  have hct := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hcI
  refine ⟨c, ?_⟩
  filter_upwards [hct] with t ht
  rw [Wiener.Evolution.zeroLift_coe] at ht
  exact (sub_eq_iff_eq_add.mp ht)

/-- The raw weak profile has an actual continuous closed-interval representative,
with the ordered vector increments, including endpoint times. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_representative_of_weak_derivative (hbt : b < T)
    {u d : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hu : Integrable u (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X),
      u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨c, hc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_ae_eq_add_bochnerPrimitive hbt hu hd hweak
  refine ⟨⟨fun t => c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t,
    continuous_const.add (PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hd)⟩, hc, ?_⟩
  intro s t hst
  change (c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t) - (c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d s) = _
  rw [add_sub_add_left_eq_sub, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hd s t hst]

end Wiener.Evolution
end
