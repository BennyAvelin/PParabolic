/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.Equation.Analysis.SmoothApproximation.JointTimeDerivative
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Analysis.SpatialLpMollification
import PParabolic.Equation.Weak.Testing.TruncationLevelRemoval
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Prod

/-! The fixed-radius temporal pairing for obstacle energy regularizations. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution

namespace PParabolic.Equation.LocalEnergy.Weak
private abbrev ST (n : ℕ) := Space n × ℝ
private abbrev E (n : ℕ) := Space (n + 1)

private def energyPrimitive (ε δ t : ℝ) : ℝ :=
  t * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t - obstacleEnergyPrimitive ε δ t

private def jointKernel {n : ℕ}
    (r : Analysis.Internal.SpatialLpMollification.Radius) : E n → ℝ :=
  fun y => Analysis.Internal.SpatialLpMollification.kernel (n + 1) r y

private def pullback {n : ℕ} (f : ST n → ℝ) : E n → ℝ :=
  fun y => f (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)


private theorem jointKernel_even {n : ℕ}
    (r : Analysis.Internal.SpatialLpMollification.Radius) (y : E n) :
    jointKernel r (-y) = jointKernel r y := by
  simp [jointKernel, Analysis.Internal.SpatialLpMollification.kernel,
    Analysis.Internal.SpatialLpMollification.rawKernel]

private theorem beta_zero {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ 0 = 0 := by
  unfold FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [intervalIntegral.integral_zero_ae]
  filter_upwards with s hs
  have hs' : s ∈ Ioc 0 ε := by
    simpa [uIoc, min_eq_right hε.le, max_eq_left hε.le] using hs
  rw [FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ
    (by linarith [hs'.2])]

private theorem beta_zero_of_le {ε δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≤ ε) : FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t = 0 := by
  unfold FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [← intervalIntegral.integral_zero (a := ε) (b := t) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_ge ht] at hs
  exact FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (by linarith [hs.2])

private theorem primitive_hasDerivAt (ε δ t : ℝ) :
    HasDerivAt (obstacleEnergyPrimitive ε δ) (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t) t := by
  unfold obstacleEnergyPrimitive
  exact intervalIntegral.integral_hasDerivAt_right
    ((FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.intervalIntegrable _ _)
    ((FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.stronglyMeasurableAtFilter _ _)
    ((FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.continuousAt)

private theorem primitive_zero {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    obstacleEnergyPrimitive ε δ 0 = 0 := by
  unfold obstacleEnergyPrimitive
  rw [intervalIntegral.integral_zero_ae]
  filter_upwards with s hs
  have hs' : s ∈ Ioc 0 ε := by
    simpa [uIoc, min_eq_right hε.le, max_eq_left hε.le] using hs
  exact beta_zero_of_le hδ hs'.2

private theorem energyPrimitive_hasDerivAt (ε δ t : ℝ) :
    HasDerivAt (energyPrimitive ε δ) (t * deriv (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) t) t := by
  have hβ : HasDerivAt (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ)
      (deriv (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) t) t :=
    by simpa [FunctionSpaces.Internal.SobolevTruncation.positiveApprox, FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox] using
      FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt ε δ t
  have h := (hasDerivAt_id t).mul hβ |>.sub (primitive_hasDerivAt ε δ t)
  change HasDerivAt (id * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ - obstacleEnergyPrimitive ε δ) _ _
  simpa [id, mul_comm] using h

private theorem integrable_of_memLp_compact {n : ℕ} {f : E n → ℝ}
    (hf : MemLp f 2 volume) (hfc : HasCompactSupport f) : Integrable f volume := by
  let K := tsupport f
  have hK : IsCompact K := hfc
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hrestr : IntegrableOn f K volume := hloc.integrableOn_isCompact hK
  have hind : Integrable (K.indicator f) volume :=
    (integrable_indicator_iff hK.measurableSet).2 hrestr
  have heq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hzero : f x = 0 := by
        by_contra hne
        exact hx (subset_tsupport f hne)
      simp [hx, hzero]
  simpa only [heq] using hind

private theorem integral_even_translate {n : ℕ} {f k : E n → ℝ}
    (heven : ∀ y, k (-y) = k y) (x : E n) :
    (∫ y, k y * f (x + y)) = ∫ y, k y * f (x - y) := by
  rw [← integral_neg_eq_self (fun y : E n => k y * f (x + y)) volume]
  apply integral_congr_ae
  filter_upwards with y
  rw [heven]
  simp [sub_eq_add_neg]

private theorem integral_even_convolution_pairing {n : ℕ}
    {f k h : E n → ℝ} (hf : Integrable f volume) (hk : Integrable k volume)
    (heven : ∀ y, k (-y) = k y) (hh : Continuous h)
    (hhc : HasCompactSupport h) :
    (∫ x, f x * (∫ y, k y * h (x - y))) =
      ∫ x, (∫ y, k y * f (x - y)) * h x := by
  have hbase : Integrable (fun z : E n × E n => f z.1 * k z.2)
      (volume.prod volume) := hf.mul_prod hk
  obtain ⟨C, hC⟩ := hh.bounded_above_of_compact_support hhc
  have hfst : MemLp (fun z : E n × E n => h z.1) ∞ (volume.prod volume) := by
    apply memLp_top_of_bound (hh.comp continuous_fst).aestronglyMeasurable C
    exact Eventually.of_forall fun z => hC z.1
  have hshift : MemLp (fun z : E n × E n => h (z.1 - z.2)) ∞
      (volume.prod volume) := by
    apply memLp_top_of_bound
      (hh.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable C
    exact Eventually.of_forall fun z => hC (z.1 - z.2)
  have htriple : Integrable
      (fun z : E n × E n => f z.1 * k z.2 * h (z.1 - z.2))
      (volume.prod volume) := by
    have hi := hbase.smul_of_top_right hshift
    have heq : (fun z : E n × E n => f z.1 * k z.2 * h (z.1-z.2)) =
        (fun z => h (z.1-z.2) * (f z.1 * k z.2)) := by
      funext z
      ring
    rw [heq]
    exact hi
  have htripleAdd : Integrable
      (fun z : E n × E n => f (z.1 + z.2) * k z.2 * h z.1)
      (volume.prod volume) := by
    have hm := measurePreserving_add_prod (volume : Measure (E n)) volume
    have hi := hm.integrable_comp_of_integrable htriple
    convert hi using 1
    funext z
    simp only [Function.comp_apply, add_sub_cancel_right]
  have htripleAddSwap : Integrable
      (fun z : E n × E n => f (z.2 + z.1) * k z.1 * h z.2)
      (volume.prod volume) := by
    have hm : MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume) :=
      MeasureTheory.Measure.measurePreserving_swap
        (μ := (volume : Measure (E n))) (ν := (volume : Measure (E n)))
    have hi := hm.integrable_comp_of_integrable htripleAdd
    convert hi using 1
    funext z
    rfl
  have hfirst :
      (∫ x, f x * (∫ y, k y * h (x-y))) =
        ∫ x, ∫ y, f x * k y * h (x-y) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [hfirst, integral_integral_swap htriple]
  have hmove (y : E n) :
      (∫ x, f x * k y * h (x-y)) =
        k y * (∫ x, f (x+y) * h x) := by
    have htrans : (∫ x, f x * h (x-y)) =
        ∫ x, f (x+y) * h x := by
      have hm := measurePreserving_add_right (volume : Measure (E n)) y
      have hcomp := hm.integral_comp
        (MeasurableEquiv.addRight y).measurableEmbedding
        (fun x : E n => f x * h (x-y))
      simpa only [add_sub_cancel_right] using hcomp.symm
    calc
      (∫ x, f x * k y * h (x-y)) =
          ∫ x, (f x * h (x-y)) * k y := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = (∫ x, f x * h (x-y)) * k y := integral_mul_const _ _
      _ = k y * (∫ x, f x * h (x-y)) := by ring
      _ = k y * (∫ x, f (x+y) * h x) := congrArg (fun z => k y * z) htrans
  have hsecond :
      (∫ y, ∫ x, f x * k y * h (x-y)) =
        ∫ x, h x * (∫ y, k y * f (x+y)) := by
    calc
      (∫ y, ∫ x, f x * k y * h (x-y)) =
          ∫ y, k y * (∫ x, f (x+y) * h x) := by
        apply integral_congr_ae
        filter_upwards with y
        exact hmove y
      _ = ∫ y, ∫ x, f (x+y) * k y * h x := by
        apply integral_congr_ae
        filter_upwards with y
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = ∫ x, ∫ y, f (x+y) * k y * h x :=
        integral_integral_swap
          (f := fun y x : E n => f (x+y) * k y * h x) htripleAddSwap
      _ = ∫ x, h x * (∫ y, k y * f (x+y)) := by
        apply integral_congr_ae
        filter_upwards with x
        calc
          (∫ y, f (x+y) * k y * h x) =
              ∫ y, (k y * f (x+y)) * h x := by
            apply integral_congr_ae
            filter_upwards with y
            ring
          _ = (∫ y, k y * f (x+y)) * h x := integral_mul_const _ _
          _ = h x * (∫ y, k y * f (x+y)) := by ring
  rw [hsecond]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_even_translate heven]
  ring_nf

private theorem smooth_scalar_identity {n : ℕ} {v : E n → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (_hχc : HasCompactSupport χ) :
    (∫ y, v y * fderiv ℝ
        (fun y : E n => χ (y 0) * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ (v y)) y
        (FunctionSpaces.Internal.basisVec 0)) =
      ∫ y, deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) := by
  let p : ℝ → ℝ := obstacleEnergyPrimitive ε δ
  let q : ℝ → ℝ := energyPrimitive ε δ
  let A : E n → ℝ := fun y => χ (y 0)
  let B : E n → ℝ := fun y => FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ (v y)
  let Q : E n → ℝ := fun y => q (v y)
  let F : E n → ℝ := A * Q
  let g : E n → ℝ := A * B
  let e0 : E n := FunctionSpaces.Internal.basisVec 0
  let L : E n →L[ℝ] ℝ := {
    toLinearMap := {
      toFun := fun y => y 0
      map_add' := by intro x y; rfl
      map_smul' := by intro c y; rfl }
    cont := by fun_prop }
  have hβ : ContDiff ℝ 1 (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) :=
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ
  have hpderiv (t : ℝ) : HasDerivAt p (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t) t := by
    exact primitive_hasDerivAt ε δ t
  have hpderiv_eq : deriv p = FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ := by
    funext t
    exact (hpderiv t).deriv
  have hp : ContDiff ℝ 1 p := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hpderiv t).differentiableAt, ?_⟩
    rw [hpderiv_eq]
    exact hβ.continuous
  have hq : ContDiff ℝ 1 q := by
    dsimp [q, energyPrimitive]
    exact (contDiff_id.mul hβ).sub hp
  have hqzero : q 0 = 0 := by
    dsimp [q, energyPrimitive]
    rw [beta_zero hε hδ, primitive_zero hε hδ]
    ring
  have hA : ContDiff ℝ 1 A := by
    apply (hχ.of_le (by norm_num)).comp
    fun_prop
  have hB : ContDiff ℝ 1 B := by
    dsimp [B]
    exact hβ.comp (hv.of_le (by norm_num))
  have hQ : ContDiff ℝ 1 Q := by
    dsimp [Q, q]
    exact hq.comp (hv.of_le (by norm_num))
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    exact hA.mul hB
  have hF : ContDiff ℝ 1 F := by
    dsimp [F]
    exact hA.mul hQ
  have hQzero : ∀ y, v y = 0 → Q y = 0 := by
    intro y hy
    simp [Q, hy, hqzero]
  have hQc : HasCompactSupport Q := by
    apply HasCompactSupport.of_support_subset_isCompact hvc
    intro y hy
    by_contra hvy
    have hval : Q y = 0 := hQzero y (by
      by_contra hne
      exact hvy (subset_tsupport v hne))
    exact (Function.mem_support.mp hy) hval
  have hFc : HasCompactSupport F := by
    change HasCompactSupport (A * Q)
    exact hQc.mul_left
  have hFderivCont : Continuous (fun y => fderiv ℝ F y e0) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFderivCompact : HasCompactSupport (fun y => fderiv ℝ F y e0) :=
    hFc.fderiv_apply (𝕜 := ℝ) e0
  have hFderivInt : Integrable (fun y => fderiv ℝ F y e0) volume :=
    hFderivCont.integrable_of_hasCompactSupport hFderivCompact
  have hFInt : Integrable F volume := hF.continuous.integrable_of_hasCompactSupport hFc
  have hzeroDeriv : (∫ y, fderiv ℝ F y e0) = 0 := by
    have hderivInt : Integrable
        (fun y => (1 : ℝ) * fderiv ℝ F y e0) volume := by
      simpa using hFderivInt
    have hprodInt : Integrable (fun y : E n => (1 : ℝ) * F y) volume := by
      simpa using hFInt
    have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (v := e0)
      (by simp)
      hderivInt hprodInt
      (fun _ _ => differentiableAt_const (1 : ℝ))
      (fun y _ => ((hF.differentiable (by norm_num)).differentiableAt (x := y)))
    simpa using hIBP
  have hLderiv (y : E n) :
      fderiv ℝ (fun z : E n => z 0) y = L := by
    have hh : HasFDerivAt (fun z : E n => L z) L y := L.hasFDerivAt
    have heq : (fun z : E n => L z) = fun z => z 0 := by
      funext z
      rfl
    rw [← heq]
    exact hh.fderiv
  have hLzero : L e0 = 1 := by
    simp [L, e0, FunctionSpaces.Internal.basisVec]
  have hAderiv (y : E n) : fderiv ℝ A y e0 = deriv χ (y 0) := by
    have hχdiff : DifferentiableAt ℝ χ (y 0) :=
      (hχ.differentiable (by norm_num)).differentiableAt (x := y 0)
    have hcomp := hχdiff.hasFDerivAt.comp y L.hasFDerivAt
    have hcompF : fderiv ℝ A y = (fderiv ℝ χ (y 0)).comp L := by
      rw [show A = χ ∘ (fun z : E n => z 0) by rfl]
      exact hcomp.fderiv
    rw [hcompF, ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul, hLzero, mul_one]
  have hBderiv (y : E n) :
      fderiv ℝ B y e0 = deriv (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) (v y) * fderiv ℝ v y e0 := by
    change fderiv ℝ (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ ∘ v) y e0 = _
    have hβdiff : DifferentiableAt ℝ (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) (v y) :=
      (hβ.differentiable (by norm_num)).differentiableAt (x := v y)
    have hvdiff : DifferentiableAt ℝ v y :=
      (hv.differentiable (by norm_num)).differentiableAt (x := y)
    rw [fderiv_comp y hβdiff hvdiff]
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  have hQderiv (y : E n) :
      fderiv ℝ Q y e0 = deriv q (v y) * fderiv ℝ v y e0 := by
    change fderiv ℝ (q ∘ v) y e0 = _
    have hqdiff : DifferentiableAt ℝ q (v y) :=
      (hq.differentiable (by norm_num)).differentiableAt (x := v y)
    have hvdiff : DifferentiableAt ℝ v y :=
      (hv.differentiable (by norm_num)).differentiableAt (x := y)
    rw [fderiv_comp y hqdiff hvdiff]
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  have hgderiv (y : E n) :
      fderiv ℝ g y e0 = deriv χ (y 0) * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ (v y) +
        χ (y 0) * (deriv (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) (v y) * fderiv ℝ v y e0) := by
    rw [show g = A * B by rfl]
    have hAdiff : DifferentiableAt ℝ A y :=
      (hA.differentiable (by norm_num)).differentiableAt (x := y)
    have hBdiff : DifferentiableAt ℝ B y :=
      (hB.differentiable (by norm_num)).differentiableAt (x := y)
    rw [fderiv_mul hAdiff hBdiff]
    simp only [add_apply, smul_apply, smul_eq_mul, A, B]
    rw [hAderiv, hBderiv]
    ring
  have hFderiv (y : E n) :
      fderiv ℝ F y e0 = deriv χ (y 0) * q (v y) +
        χ (y 0) * (v y * deriv (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) (v y) * fderiv ℝ v y e0) := by
    rw [show F = A * Q by rfl]
    have hAdiff : DifferentiableAt ℝ A y :=
      (hA.differentiable (by norm_num)).differentiableAt (x := y)
    have hQdiff : DifferentiableAt ℝ Q y :=
      (hQ.differentiable (by norm_num)).differentiableAt (x := y)
    rw [fderiv_mul hAdiff hQdiff]
    simp only [add_apply, smul_apply, smul_eq_mul, A, Q]
    rw [hAderiv, hQderiv, (energyPrimitive_hasDerivAt ε δ (v y)).deriv]
    ring
  have hpoint (y : E n) :
      v y * fderiv ℝ g y e0 = fderiv ℝ F y e0 +
        deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) := by
    rw [hgderiv, hFderiv]
    dsimp [q, energyPrimitive, obstacleEnergyPrimitive]
    ring
  have hR : Continuous (fun y : E n => deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y)) := by
    exact (hχ.continuous_deriv (by norm_num)).comp (by fun_prop) |>.mul
      ((hp.comp (hv.of_le (by norm_num))).continuous)
  have hRc : HasCompactSupport
      (fun y : E n => deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y)) := by
    apply HasCompactSupport.of_support_subset_isCompact hvc
    intro y hy
    by_contra hvy
    have hv0 : v y = 0 := by
      by_contra hne
      exact hvy (subset_tsupport v hne)
    have hval : obstacleEnergyPrimitive ε δ (v y) = 0 := by
      rw [hv0, primitive_zero hε hδ]
    exact (Function.mem_support.mp hy) (by simp [hval])
  have hRint : Integrable
      (fun y : E n => deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y)) volume :=
    hR.integrable_of_hasCompactSupport hRc
  calc
    (∫ y, v y * fderiv ℝ g y e0) =
        ∫ y, fderiv ℝ F y e0 + deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) := by
      apply integral_congr_ae
      filter_upwards with y
      exact hpoint y
    _ = (∫ y, fderiv ℝ F y e0) +
          ∫ y, deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) :=
      integral_add hFderivInt hRint
    _ = ∫ y, deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) := by rw [hzeroDeriv]; simp

private theorem smooth_pairing {n : ℕ} {f : E n → ℝ}
    (hf : MemLp f 2 volume) (hfc : HasCompactSupport f)
    {r : Analysis.Internal.SpatialLpMollification.Radius}
    {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ x, f x * fderiv ℝ
      (Analysis.Internal.SpatialLpMollification.smooth r g) x
      (FunctionSpaces.Internal.basisVec 0)) =
      ∫ x, (Analysis.Internal.SpatialLpMollification.smooth r f x) *
        fderiv ℝ g x (FunctionSpaces.Internal.basisVec 0) := by
  let k := jointKernel (n := n) r
  let e0 : E n := FunctionSpaces.Internal.basisVec 0
  let h : E n → ℝ := fun x => fderiv ℝ g x e0
  have hfInt : Integrable f volume := integrable_of_memLp_compact hf hfc
  have hkCont : ContDiff ℝ (⊤ : ℕ∞) k :=
    Analysis.Internal.SpatialLpMollification.contDiff_kernel (n + 1) r
  have hkCompact : HasCompactSupport k :=
    Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n + 1) r
  have hkInt : Integrable k volume := hkCont.continuous.integrable_of_hasCompactSupport hkCompact
  have hkLp : MemLp k 2 volume := hkCont.continuous.memLp_of_hasCompactSupport hkCompact
  have hkLoc : LocallyIntegrable k volume := hkLp.locallyIntegrable (by norm_num)
  have heven : ∀ y, k (-y) = k y := jointKernel_even r
  have hhCont : Continuous h :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hhCompact : HasCompactSupport h := hgc.fderiv_apply (𝕜 := ℝ) e0
  have hderiv (x : E n) :
      fderiv ℝ (Analysis.Internal.SpatialLpMollification.smooth r g) x e0 =
        ∫ y, k y * h (x-y) := by
    change fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x e0 = _
    have hconv := hgc.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hkLoc (hg.of_le (by norm_num)) x
    rw [hconv.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hkLoc
      (hgc.fderiv ℝ) (hg.continuous_fderiv (by norm_num))]
    change (∫ y, k y * fderiv ℝ g (x-y) e0) = _
    rfl
  have hpair := integral_even_convolution_pairing hfInt hkInt heven hhCont hhCompact
  calc
    (∫ x, f x * fderiv ℝ
        (Analysis.Internal.SpatialLpMollification.smooth r g) x e0) =
        ∫ x, f x * (∫ y, k y * h (x-y)) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hderiv]
    _ = ∫ x, (∫ y, k y * f (x-y)) * h x := hpair
    _ = ∫ x, (Analysis.Internal.SpatialLpMollification.smooth r f x) *
          fderiv ℝ g x e0 := by
      apply integral_congr_ae
      filter_upwards with x
      rfl

/-- The fixed-radius
temporal pairing for obstacle energy regularizations. -/
theorem obstacle_energy_temporal_pairing :
    ∀ {n : ℕ} (f : Space n × ℝ → ℝ), MemLp f 2 volume → HasCompactSupport f →
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ χ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∀ r : {r : ℝ // 0 < r},
        Integrable (fun z => -f z * Equation.LocalEnergy.Weak.testTimeDerivative
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r
            (fun z => χ z.2 *
              FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
                (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z))) z) volume ∧
        (∫ z, -f z * Equation.LocalEnergy.Weak.testTimeDerivative
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r
            (fun z => χ z.2 *
              FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
                (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z))) z) =
          -(∫ z, deriv χ z.2 *
            (∫ s in ε..Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z,
              FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s)) := by
  intro n f hf hfc ε δ hε hδ χ hχ hχc r
  let e := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fE : E n → ℝ := pullback f
  let two : Exponent := ⟨2, by norm_num⟩
  have hp2 : two.q = 2 := by norm_num [two, Exponent.q]
  have hfE : MemLp fE 2 volume :=
    Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hfE_two : MemLp fE two.q volume := by
    simpa [two, Exponent.q] using hfE
  let v : E n → ℝ := Analysis.Internal.SpatialLpMollification.smooth r fE
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := by
    dsimp [v]
    exact Analysis.Internal.SpatialLpMollification.contDiff_smooth two hfE_two r
  have hfcE : HasCompactSupport fE := hfc.comp_homeomorph e.toHomeomorph.symm
  have hvc : HasCompactSupport v := by
    dsimp [v]
    exact (Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel
      (n + 1) r).convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hfcE
  let g : E n → ℝ := fun y => χ (y 0) * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ (v y)
  have hχE : ContDiff ℝ 1 (fun y : E n => χ (y 0)) := by
    exact (hχ.of_le (by norm_num)).comp (by fun_prop)
  have hβ : ContDiff ℝ 1 (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) :=
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    exact hχE.mul (hβ.comp (hv.of_le (by norm_num)))
  have hβzero : FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ 0 = 0 := beta_zero hε hδ
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hvc
    intro y hy
    by_contra hvy
    have hv0 : v y = 0 := by
      by_contra hne
      exact hvy (subset_tsupport v hne)
    have hval : g y = 0 := by simp [g, hv0, hβzero]
    exact (Function.mem_support.mp hy) hval
  have hgMem : MemLp g two.q volume := by
    simpa [two, Exponent.q] using hg.continuous.memLp_of_hasCompactSupport hgc
  let gST : Space n × ℝ → ℝ := fun z =>
    χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z)
  have hvCoord (z : Space n × ℝ) :
      Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z = v (e z) := by
    change Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => f (e.symm y)) (e z) =
      Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => f (e.symm y)) (e z)
    rfl
  have hgSTeq : gST = g ∘ e := by
    funext z
    dsimp [gST, Function.comp_apply]
    rw [hvCoord]
    simp [g, e, Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_zero]
  have hgSTMem : MemLp gST two.q volume := by
    have hcomp := hgMem.comp_measurePreserving
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n))
    simpa [hgSTeq, Function.comp_def] using hcomp
  let raw : Space n × ℝ → ℝ :=
    Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r gST
  have hraw : ContDiff ℝ (⊤ : ℕ∞) raw :=
    Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth two hgSTMem r
  let rawE : E n → ℝ := Analysis.Internal.SpatialLpMollification.smooth r g
  have hrawEc : HasCompactSupport rawE := by
    dsimp [rawE]
    exact (Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel
      (n + 1) r).convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hgc
  have hrawE : ContDiff ℝ (⊤ : ℕ∞) rawE := by
    dsimp [rawE]
    exact Analysis.Internal.SpatialLpMollification.contDiff_smooth two hgMem r
  have hrawEq : raw = fun z => rawE (e z) := by
    funext z
    change Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => gST (e.symm y)) (e z) =
      Analysis.Internal.SpatialLpMollification.smooth r g (e z)
    congr 1
  have hrawc : HasCompactSupport raw := by
    rw [hrawEq]
    exact hrawEc.comp_homeomorph e.toHomeomorph
  have hfEInt : Integrable fE volume := integrable_of_memLp_compact hfE hfcE
  have hmp := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
    (n := n)
  have hfInt : Integrable f volume := by
    have hi := hmp.integrable_comp_of_integrable hfEInt
    convert hi using 1
    funext z
    simp [fE, pullback]
  have hdt : MemLp (Equation.LocalEnergy.Weak.testTimeDerivative raw) ∞ volume :=
    Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hraw hrawc ∞ volume
  have hprodInt : Integrable (fun z => f z *
      Equation.LocalEnergy.Weak.testTimeDerivative raw z) volume :=
    hfInt.mul_of_top_left hdt
  have hnegInt : Integrable (fun z => -f z *
      Equation.LocalEnergy.Weak.testTimeDerivative raw z) volume := by
    have heq : (fun z => -f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) =
        fun z => -(f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) := by
      funext z
      ring
    rw [heq]
    exact hprodInt.neg
  have hpairCoord :
      (∫ z, f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) =
        ∫ y, fE y * fderiv ℝ rawE y (FunctionSpaces.Internal.basisVec 0) := by
    calc
      _ = ∫ z, (fE (e z)) * fderiv ℝ rawE (e z)
            (FunctionSpaces.Internal.basisVec 0) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hrawEq]
        rw [Equation.Internal.LocalEnergy.Weak.Density.timeDerivative_coordinate_pullback
          (hrawE.of_le (by norm_num)) z]
        simp [fE, pullback, e]
      _ = ∫ y, fE y * fderiv ℝ rawE y
            (FunctionSpaces.Internal.basisVec 0) := by
        rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
  have hpairSmooth := smooth_pairing (r := r) hfE hfcE hg hgc
  have henergy := smooth_scalar_identity hv hvc hε hδ hχ hχc
  have hrightCoord :
      (∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ
        (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z)) =
        ∫ y, deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) := by
    calc
      _ = ∫ z, deriv χ ((e z) 0) * obstacleEnergyPrimitive ε δ (v (e z)) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hvCoord z]
        simp [e, Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_zero]
      _ = ∫ y, deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) :=
        by
          rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
  have hidentity :
      (∫ z, f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) =
        ∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z) := by
    calc
      _ = ∫ y, fE y * fderiv ℝ rawE y
            (FunctionSpaces.Internal.basisVec 0) := hpairCoord
      _ = ∫ y, (Analysis.Internal.SpatialLpMollification.smooth r fE y) *
            fderiv ℝ g y (FunctionSpaces.Internal.basisVec 0) := hpairSmooth
      _ = ∫ y, deriv χ (y 0) * obstacleEnergyPrimitive ε δ (v y) := henergy
      _ = _ := hrightCoord.symm
  have hformula :
      (∫ z, -f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) =
        -(∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z)) := by
    calc
      (∫ z, -f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) =
          -(∫ z, f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) := by
        rw [show (fun z => -f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) =
          fun z => -(f z * Equation.LocalEnergy.Weak.testTimeDerivative raw z) by
            funext z; ring, integral_neg]
      _ = -(∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ
            (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z)) :=
        congrArg Neg.neg hidentity
  refine ⟨?_, ?_⟩
  · simpa [raw, gST] using hnegInt
  · simpa [raw, gST, obstacleEnergyPrimitive] using hformula

end PParabolic.Equation.LocalEnergy.Weak
