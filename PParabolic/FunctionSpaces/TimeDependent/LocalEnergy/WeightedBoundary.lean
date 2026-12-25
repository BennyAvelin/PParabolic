/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.WeightedIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy


/-! C¹ temporal weights and all closed slice endpoints. Scalar transport
adapters follow from the TimeBoundaryIdentity lemmas. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.LocalEnergy
open Wiener.Evolution
variable {b T : ℝ}

private def realLift (d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo b T then d ⟨x, hx⟩ else 0

private theorem realLift_coe (d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    realLift d t.val = d t := by
  simp only [realLift, dif_pos t.property]

private theorem integral_comp (f : ℝ → ℝ) :
    (∫ t, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ x in Ioo b T, f x :=
  integral_subtype_comap measurableSet_Ioo f

private theorem integral_slice (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val)
    (f : ℝ → ℝ) :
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

private theorem integrableOn_realLift {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : IntegrableOn (realLift d) (Ioo b T) := by
  change Integrable (realLift d) (volume.restrict (Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, realLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hd

private theorem intervalIntegrable_realLift {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hbt : b < T) :
    IntervalIntegrable (realLift d) volume b T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrableOn_realLift hd

private theorem primitive_eq_intervalIntegral (hbt : b < T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t = ∫ x in b..t.val, realLift d x := by
  change _ = ∫ x in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..t.val, realLift d x
  rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive, ← integral_slice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1]
  apply integral_congr_ae
  exact Eventually.of_forall fun τ => (realLift_coe d τ).symm


private theorem scalar_C1_boundary_slice (hbt : b < T)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (∫ τ, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) * deriv ρ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      u t * ρ t.val - u s * ρ s.val -
        ∫ τ, d τ * ρ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let f := realLift d
  let F : ℝ → ℝ := fun x => u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) + ∫ y in b..x, f y
  have hf := intervalIntegrable_realLift hd hbt
  have hF : AbsolutelyContinuousOnInterval F b T :=
    ((contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ => u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).contDiffOn.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : b ∈ uIcc b T))
  have hsub : uIcc s.val t.val ⊆ uIcc b T := by
    rw [uIcc_of_le hst, uIcc_of_le hbt.le]
    intro x hx
    exact ⟨s.property.1.trans hx.1, hx.2.trans t.property.2⟩
  have hparts := (hF.mono hsub).integral_mul_deriv_eq_deriv_mul
    (hρ.contDiffOn.absolutelyContinuousOnInterval (a := s.val) (b := t.val))
  have hFd : (∫ x in s.val..t.val, deriv F x * ρ x) =
      ∫ x in s.val..t.val, f x * ρ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(IntervalIntegrable.ae_hasDerivAt_integral hf)] with x hx hxmem
    have hx' := (hx (hsub (uIoc_subset_uIcc hxmem)) b left_mem_uIcc).const_add
      (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    rw [hx'.deriv]
  rw [hFd] at hparts
  have hFu (τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : F τ.val = u τ := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hbt u hd hweak τ,
      primitive_eq_intervalIntegral]
  have hleft : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) * deriv ρ τ.val) =
      fun τ => F τ.val * deriv ρ τ.val := by
    funext τ
    exact congrArg (fun z => z * deriv ρ τ.val) (hFu (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)).symm
  have hright : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => d τ * ρ τ.val) =
      fun τ => f τ.val * ρ τ.val := by
    funext τ
    exact congrArg (fun z => z * ρ τ.val) (realLift_coe d τ).symm
  rw [hleft, hright, integral_slice s t hst (fun x => F x * deriv ρ x),
    integral_slice s t hst (fun x => f x * ρ x)]
  rw [hFu t, hFu s] at hparts
  exact hparts

private theorem integrable_continuous_factor {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Integrable (fun t => f t * ρ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ.continuousOn
  exact hf.mul_bdd (hρ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Weighted integration by parts for every ordered closed pair and an actual
C¹ real temporal weight. The upper and lower endpoint energies are retained. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_integral_mul_boundary
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (G τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (∫ τ, d τ (G τ) * ρ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      ρ t.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U t) - ρ s.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U s) -
        ∫ τ, deriv ρ τ.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hG
  have he := Wiener.LocalEnergy.scalar_C1_boundary_slice hbt
    ⟨_, PParabolic.FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy_path U q hq hq0 hq1⟩ hi
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.integral_weightedEnergy_mul_deriv hp hbt U q hq hq0 hq1 hd hG hweak hshared)
    hρ s t hst
  simp only [ContinuousMap.coe_mk, PParabolic.FunctionSpaces.Evolution.HPath.interior, mul_comm] at he ⊢
  linarith only [he]

/-- Both temporal terms are actually integrable over the original interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_boundary_integrable
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) :
    Integrable (fun τ => d τ (G τ) * ρ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => deriv ρ τ.val *
        PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  refine ⟨Wiener.LocalEnergy.integrable_continuous_factor (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hG)
    hρ.continuous, ?_⟩
  let F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨_, PParabolic.FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy_path U q hq hq0 hq1⟩
  obtain ⟨C, hC⟩ := (isCompact_range F.continuous).isBounded.exists_norm_le
  have hi : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (integrable_const C).mono'
      (F.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
      (Eventually.of_forall fun τ => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)))
  simpa only [F, ContinuousMap.coe_mk, PParabolic.FunctionSpaces.Evolution.HPath.interior, mul_comm] using
    Wiener.LocalEnergy.integrable_continuous_factor hi (hρ.continuous_deriv (by norm_num))

/-- A real source power is C¹, including its zeros, for every p>1. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.contDiff_time_power (p : PParabolic.Exponent) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    ContDiff ℝ 1 (fun t => θ t ^ p.val) :=
  (hθ.of_le (by norm_num)).rpow_const_of_le
    (by simpa only [Nat.cast_one] using p.one_lt.le)

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.deriv_time_power (p : PParabolic.Exponent) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (t : ℝ) :
    deriv (fun s => θ s ^ p.val) t = p.val * θ t ^ (p.val-1) * deriv θ t := by
  have ht := ((hθ.differentiable (by norm_num) t).hasDerivAt.rpow_const
    (Or.inr p.one_lt.le)).deriv
  rw [ht]
  ring

end Wiener.LocalEnergy
end
