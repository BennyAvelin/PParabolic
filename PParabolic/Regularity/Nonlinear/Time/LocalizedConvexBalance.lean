/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
public import PParabolic.Regularity.Nonlinear.Time.PrimitiveEnergy
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.LocalizedConvexTest
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.Regularity.Nonlinear.Time.PrimitiveDifferentiability
import PParabolic.Regularity.Nonlinear.Time.LocalizedConvexDifferenceQuotients

/-! Primitive energy identities along localized convex tests. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
open FunctionSpaces FunctionSpaces.Evolution

private def realLift {δ τ : ℝ}
    (g : Time δ τ → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo δ τ then g ⟨x, hx⟩ else 0

private theorem real_lift_coe {δ τ : ℝ}
    (g : Time δ τ → ℝ) (t : Time δ τ) :
    realLift g t.val = g t := by
  simp only [realLift, dif_pos t.property]

private theorem integrable_on_real_lift {δ τ : ℝ}
    {g : Time δ τ → ℝ} (hg : Integrable g (timeMeasure δ τ)) :
    IntegrableOn (realLift g) (Ioo δ τ) := by
  change Integrable (realLift g) (volume.restrict (Ioo δ τ))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, real_lift_coe, timeMeasure] using hg

private theorem interval_integrable_real_lift {δ τ : ℝ}
    {g : Time δ τ → ℝ} (hg : Integrable g (timeMeasure δ τ)) (hδτ : δ < τ) :
    IntervalIntegrable (realLift g) volume δ τ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδτ.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact integrable_on_real_lift hg

private theorem time_integral_eq_interval_integral
    {δ τ : ℝ} (hδτ : δ < τ) {k : Time δ τ → ℝ} {f : ℝ → ℝ}
    (hk : ∀ x ∈ Ioo δ τ, realLift k x = f x) :
    (∫ t, k t ∂timeMeasure δ τ) = ∫ x in δ..τ, f x := by
  calc
    (∫ t, k t ∂timeMeasure δ τ) =
        ∫ t, realLift k t.val ∂timeMeasure δ τ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => (real_lift_coe k t).symm
    _ = ∫ x in Ioo δ τ, realLift k x :=
      PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
    _ = ∫ x in Ioo δ τ, f x :=
      setIntegral_congr_fun measurableSet_Ioo hk
    _ = ∫ x in δ..τ, f x := by
      rw [intervalIntegral.integral_of_le hδτ.le, integral_Ioc_eq_integral_Ioo]

private theorem primitive_interval_integral {δ τ : ℝ}
    (hδτ : δ < τ) {g : Time δ τ → ℝ} (s : ClosedTime δ τ) :
    PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ g s =
      ∫ x in δ..s.val, realLift g x := by
  calc
    _ = ∫ r, realLift g r.val
        ∂timeSliceMeasure (initialTime hδτ) s := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive]
      apply integral_congr_ae
      exact Eventually.of_forall fun r =>
        (real_lift_coe g r).symm
    _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (initialTime hδτ) s s.property.1 _

/-- For p > 2 and dimension at least one on a bounded open base, the weak scalar identity for the
Sobolev profile and dual time derivative determines the localized primitive at every closed time
for the smooth cutoff and C² primitive. Integration by parts with the C¹ time collar gives the
weighted identity with both endpoint primitives. -/
theorem primitiveEnergy_eq_add_integral_and_weighted_balance {n : ℕ} (p : Exponent) (hp2 : 2 < p.val) (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {δ τ : ℝ} (hδτ : δ < τ)
    (U : HPath D δ τ)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (J G : ℝ → ℝ) (A : ℝ)
    (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : ContDiff ℝ 1 G) (hJ2 : ContDiff ℝ 2 J)
    (hJconvex : ConvexOn ℝ univ J)
    (hA : 0 ≤ A) (hGbound : ∀ s, |deriv G s| ≤ A)
    (Q : W1pFunction D ⊤)
    (hQval : Q.toFun = FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p η)
    (hQnonneg : ∀ x, 0 ≤ Q.toFun x)
    (hK : IsCompact (tsupport η)) (hKD : tsupport η ⊆ D)
    (hQzero : ∀ x, x ∉ tsupport η → Q.toFun x = 0)
    (u : Time δ τ → Sobolev p ho)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a)
    (γ : ℝ)
    (ha_gamma : ∀ t ∈ Icc δ τ,
      a t = t ^ γ ∧ deriv a t = γ * t ^ (γ - 1)) :
    let F : ClosedTime δ τ → ℝ := fun s =>
      Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
        (μ := spatialMeasure D) Q.toFun J (U s)
    let W := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexTest p ho hb Q hQnonneg hK hKD hQzero
      J G A hJ hJ2 hJconvex hGbound u
    (∀ s : ClosedTime δ τ,
      F s = F (initialTime hδτ) +
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ
          (fun t => d t (W t)) s) ∧
    (∫ t : Time δ τ, t.val ^ γ * d t (W t) ∂timeMeasure δ τ) =
      τ ^ γ * F (terminalTime hδτ) - δ ^ γ * F (initialTime hδτ) -
        ∫ t : Time δ τ, γ * t.val ^ (γ - 1) * F (Time.toClosed t)
          ∂timeMeasure δ τ := by
  let F : ClosedTime δ τ → ℝ := fun s =>
    Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy
      (μ := spatialMeasure D) Q.toFun J (U s)
  let W := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexTest p ho hb Q hQnonneg hK hKD hQzero
    J G A hJ hJ2 hJconvex hGbound u
  obtain ⟨_, _, _, _, _, hFpath⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.continuous_primitiveEnergy_and_derivative_bound p hb δ τ U η hη hη01 J G A hJ hG hJconvex hA hGbound Q hQval
  let Fcont : C(ClosedTime δ τ, ℝ) := ⟨F, hFpath.2⟩
  obtain ⟨_, _, _, hpair, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.memLp_localizedConvexTest_and_integrable_pairing p ho hb Q hQnonneg hK hKD hQzero J G A hJ hJ2 hJconvex
      hGbound u hu d hd
  have hlimit :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integral_primitiveEnergy_mul_deriv_eq_neg p hp2 hn ho hb hδτ U η hη hη01 J G A hJ hG hJ2 hJconvex
      hA hGbound Q hQval hK hKD hQzero u hu d hd huU hderiv
  change Integrable (fun t => d t (W t)) (timeMeasure δ τ) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo δ τ →
      (∫ t, Fcont (Time.toClosed t) * deriv ψ t.val ∂timeMeasure δ τ) =
        -(∫ t, d t (W t) * ψ t.val ∂timeMeasure δ τ) at hlimit
  rcases hlimit with ⟨_, hweak⟩
  have hprimitive :=
    PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive
      hδτ Fcont hpair hweak
  have hpath : ∀ s : ClosedTime δ τ,
      F s = F (initialTime hδτ) +
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ
          (fun t => d t (W t)) s := by
    intro s
    exact hprimitive s
  let g : Time δ τ → ℝ := fun t => d t (W t)
  let f : ℝ → ℝ := realLift g
  let Fext : ℝ → ℝ := fun x => F (initialTime hδτ) + ∫ y in δ..x, f y
  have hFext : ∀ s : ClosedTime δ τ, Fext s.val = F s := by
    intro s
    change F (initialTime hδτ) + ∫ y in δ..s.val, f y = F s
    dsimp only [f]
    rw [hpath s, primitive_interval_integral hδτ s]
  have hf : IntervalIntegrable f volume δ τ :=
    interval_integrable_real_lift hpair hδτ
  have hFabs : AbsolutelyContinuousOnInterval Fext δ τ :=
    ((contDiff_const : ContDiff ℝ 1
      (fun _ : ℝ => F (initialTime hδτ))).contDiffOn.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral
        (left_mem_uIcc : δ ∈ uIcc δ τ))
  have haac : AbsolutelyContinuousOnInterval a δ τ :=
    ha.contDiffOn.absolutelyContinuousOnInterval
  have hparts := hFabs.integral_mul_deriv_eq_deriv_mul haac
  have hFderiv :
      (∫ x in δ..τ, deriv Fext x * a x) = ∫ x in δ..τ, f x * a x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxmem
    have hx' := (hx (uIoc_subset_uIcc hxmem) δ left_mem_uIcc).const_add
      (F (initialTime hδτ))
    rw [hx'.deriv]
  have hFextτ : Fext τ = F (terminalTime hδτ) := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val] using
      hFext (terminalTime hδτ)
  have hFextδ : Fext δ = F (initialTime hδτ) := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using
      hFext (initialTime hδτ)
  rw [hFderiv, hFextτ, hFextδ] at hparts
  have hpartsTime :
      (∫ t : Time δ τ, F (Time.toClosed t) * deriv a t.val
        ∂timeMeasure δ τ) =
      F (terminalTime hδτ) * a τ - F (initialTime hδτ) * a δ -
        ∫ t : Time δ τ, g t * a t.val ∂timeMeasure δ τ := by
    have hleft :
        (∫ t : Time δ τ, F (Time.toClosed t) * deriv a t.val
          ∂timeMeasure δ τ) = ∫ x in δ..τ, Fext x * deriv a x := by
      apply time_integral_eq_interval_integral hδτ
      intro x hx
      simp only [realLift, dif_pos hx]
      change F (Time.toClosed ⟨x, hx⟩) * deriv a x = Fext x * deriv a x
      rw [← hFext (Time.toClosed ⟨x, hx⟩)]
      change Fext x * deriv a x = Fext x * deriv a x
      rfl
    have hright :
        (∫ t : Time δ τ, g t * a t.val ∂timeMeasure δ τ) =
          ∫ x in δ..τ, f x * a x := by
      apply time_integral_eq_interval_integral hδτ
      intro x hx
      change realLift (fun t => g t * a t.val) x =
        realLift g x * a x
      simp only [realLift, dif_pos hx]
    rw [hleft, hright]
    exact hparts
  have hδ := ha_gamma δ ⟨le_rfl, hδτ.le⟩
  have hτ := ha_gamma τ ⟨hδτ.le, le_rfl⟩
  have hderivWeight :
      (∫ t : Time δ τ, F (Time.toClosed t) * deriv a t.val
        ∂timeMeasure δ τ) =
      ∫ t : Time δ τ, γ * t.val ^ (γ - 1) * F (Time.toClosed t)
        ∂timeMeasure δ τ := by
    apply integral_congr_ae
    filter_upwards with t
    rw [(ha_gamma t.val ⟨t.property.1.le, t.property.2.le⟩).2]
    ring
  have hpairWeight :
      (∫ t : Time δ τ, d t (W t) * a t.val ∂timeMeasure δ τ) =
      ∫ t : Time δ τ, t.val ^ γ * d t (W t) ∂timeMeasure δ τ := by
    apply integral_congr_ae
    filter_upwards with t
    rw [(ha_gamma t.val ⟨t.property.1.le, t.property.2.le⟩).1]
    ring
  refine ⟨hpath, ?_⟩
  have hweighted :
      (∫ t : Time δ τ, γ * t.val ^ (γ - 1) * F (Time.toClosed t)
        ∂timeMeasure δ τ) =
      τ ^ γ * F (terminalTime hδτ) - δ ^ γ * F (initialTime hδτ) -
        ∫ t : Time δ τ, t.val ^ γ * g t ∂timeMeasure δ τ := by
    calc
      _ = ∫ t : Time δ τ, Fcont (Time.toClosed t) * deriv a t.val
          ∂timeMeasure δ τ := hderivWeight.symm
      _ = F (terminalTime hδτ) * a τ -
            F (initialTime hδτ) * a δ -
            ∫ t : Time δ τ, g t * a t.val ∂timeMeasure δ τ := hpartsTime
      _ = _ := by rw [hδ.1, hτ.1, hpairWeight]; ring
  change (∫ t : Time δ τ, γ * t.val ^ (γ - 1) * F (Time.toClosed t)
      ∂timeMeasure δ τ) =
    τ ^ γ * F (terminalTime hδτ) - δ ^ γ * F (initialTime hδτ) -
      ∫ t : Time δ τ, t.val ^ γ * g t ∂timeMeasure δ τ at hweighted
  linarith

end PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time
end
