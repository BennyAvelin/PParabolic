/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Comparison.DifferenceEnergy.NonlinearTest
import PParabolic.Comparison.DifferenceEnergy.PowerIntegrability
import PParabolic.Comparison.DifferenceEnergy.VectorAverage
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

/-! Time-regularized C¹-profile tests of the inequality for the difference of two solutions (proof of `lem:difference-smoothing`). -/

public section
noncomputable section

open Set MeasureTheory Filter
open PParabolic.Comparison.Internal
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity

/-- The value `η(t) F(w_h(x,t))` of the time-regularized test in the proof of
`lem:difference-smoothing`, where `w_h` is the zero-extended Steklov average of the difference `w`. -/
@[expose]
def _root_.PParabolic.Boundary.Internal.Necessity.movingProfileTestValue {n : ℕ} (b T h : ℝ) (F eta : ℝ → ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  eta y.2*F (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w y)

/-- The spatial gradient `η(t) F'(w_h) ∇w_h` of the profile test `movingProfileTestValue`, used in the
proof of `lem:difference-smoothing`. -/
@[expose]
def _root_.PParabolic.Boundary.Internal.Necessity.movingProfileTestGradient {n : ℕ} (b T h : ℝ) (F eta : ℝ → ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (eta y.2*deriv F (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w y)) •
    PParabolic.Comparison.Internal.zeroExtendedAverageGradient b T h g y

open PParabolic.Boundary.Internal.Necessity

/-- Composing the averaged zero-trace graph with the profile gives the nonnegative test
and its physical sections in the proof of `lem:difference-smoothing`. -/
private theorem exists_moving_profile_graph {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] v.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] v.toW1pFunction.grad)
    (h2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧ (∫ x in D, (w (x,t))^2) ≤ C)
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ w y ∧ w y ≤ M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) (hFnn : ∀ s, 0 ≤ s → 0 ≤ F s)
    (eta : ℝ → ℝ) (heta : Continuous eta) (hc : HasCompactSupport eta) (heta0 : ∀ t, 0 ≤ eta t)
    (h : ℝ) (hh : 0 < h) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b (T-h) → zeroTraceL2Graph p hD,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
        ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => movingProfileTestValue b T h F eta w (x,t.val)) ∧
        ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => movingProfileTestGradient b T h F eta w g (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h), ∀ᵐ x ∂volume.restrict D,
        0 ≤ (Z t).val.2 x) := by
  obtain ⟨Y, hY, _, hYs⟩ := exists_global_mixed_graph_profile p D hD b T w g hw hg htrace h2
  have hrange := source_average_range p D b T w hw M hb hh
  let X := PParabolic.Analysis.Internal.movingTimeAverage h Y
  let V := fun t : ℝ => mixedGraphComposition p hD F hF hF0 A hA (X t)
  let W := fun t : ℝ => eta t • V t
  have hX : Continuous X := continuous_mixed_graph_average p hD hY hh
  have hV : Continuous V := (continuous_mixedGraphComposition p hD F hF hF0 A hA).comp hX
  have hW : Continuous W := heta.smul hV
  have hcW : HasCompactSupport W := hc.smul_right
  have hZW : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T-h) => W t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      ((hW.memLp_of_hasCompactSupport hcW).restrict (Ioo b (T-h)))
  have hsections (t : ℝ) :
      (W t).val.2 =ᵐ[volume.restrict D] (fun x => movingProfileTestValue b T h F eta w (x,t)) ∧
      (W t).val.1.val.snd =ᵐ[volume.restrict D]
        (fun x => movingProfileTestGradient b T h F eta w g (x,t)) := by
    have hs := moving_mixed_graph_sections p D hD b T w g hw hg Y hY hYs h t
    have hvF := mixedGraphComposition_value p hD F hF hF0 A hA (X t)
    have hgF := mixedGraphComposition_gradient p hD F hF hF0 A hA (X t)
    constructor
    · filter_upwards [Lp.coeFn_smul (eta t) (V t).val.2, hvF, hs.1] with x hx hFx hxx
      change ((eta t) • (V t).val.2) x = _
      have hxx' : (X t).val.2 x = zeroExtendedAverageValue b T h w (x,t) := hxx
      rw [hx, Pi.smul_apply, smul_eq_mul, hFx, hxx']
      rfl
    · filter_upwards [Lp.coeFn_smul (eta t) (V t).val.1.val.snd, hgF, hs.1, hs.2]
        with x hx hFx hvx hgx
      change ((eta t) • (V t).val.1.val.snd) x = _
      have hvx' : (X t).val.2 x = zeroExtendedAverageValue b T h w (x,t) := hvx
      have hgx' : (X t).val.1.val.snd x = zeroExtendedAverageGradient b T h g (x,t) := hgx
      rw [hx, Pi.smul_apply, hFx, hvx', hgx', smul_smul]
      rfl
  refine ⟨fun t => W t.val, hZW, Eventually.of_forall (fun t => hsections t.val), ?_⟩
  filter_upwards with t
  filter_upwards [(hsections t.val).1, hrange.2 t.val] with x hx hr
  rw [hx]
  exact mul_nonneg (heta0 t.val) (hFnn _ hr.1)

/-- The normalized primitive has quadratic growth for the profile tests in
`lem:difference-smoothing`. -/
private theorem norm_profile_primitive_le {F Φ : ℝ → ℝ} {A : ℝ}
    (hF : Continuous F) (hlinear : ∀ s, ‖F s‖ ≤ A * ‖s‖)
    (hΦ : ∀ s, HasDerivAt Φ (F s) s) (hΦ0 : Φ 0 = 0) (s : ℝ) :
    ‖Φ s‖ ≤ (A / 2) * s^2 := by
  let g : ℝ → ℝ := fun r => F (r*s)*s
  have hg : Continuous g := (hF.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hd (r : ℝ) : HasDerivAt (fun z => Φ (z*s)) (g r) r := by
    simpa only [g, Function.comp_def, id_eq, one_mul, smul_eq_mul] using
      (hΦ (r*s)).comp r ((hasDerivAt_id r).mul_const s)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun r _ => hd r) (hg.intervalIntegrable 0 1)
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖g r‖ ≤ (A*s^2)*r := by
    change ‖F (r*s)*s‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (A * ‖r*s‖) * ‖s‖ := mul_le_mul_of_nonneg_right (hlinear _) (norm_nonneg _)
      _ = _ := by
        rw [norm_mul, Real.norm_of_nonneg hr.1, Real.norm_eq_abs, ← sq_abs s]
        ring
  calc
    ‖Φ s‖ = ‖∫ r in (0 : ℝ)..1, g r‖ := by
      rw [he, one_mul, zero_mul, hΦ0, sub_zero]
    _ ≤ ∫ r in (0 : ℝ)..1, ‖g r‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ r in (0 : ℝ)..1, (A*s^2)*r :=
      intervalIntegral.integral_mono_on zero_le_one (hg.norm.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- On each spatial fiber the Steklov quotient paired with the profile equals
the time integration by parts with its primitive in `lem:difference-smoothing`. -/
private theorem integral_steklov_profile_fiber {f F Φ eta : ℝ → ℝ} {a c h : ℝ}
    (hf : LocallyIntegrable f volume) (hh : 0 < h) (hF : Continuous F)
    (hΦ : ∀ s, HasDerivAt Φ (F s) s)
    (heta : ContDiff ℝ ∞ eta) (hs : tsupport eta ⊆ Ioo a c) :
    (∫ t, (h⁻¹*(f (t+h)-f t)) *
      (eta t * F (PParabolic.Analysis.Internal.movingTimeAverage h f t))) =
      -(∫ t, Φ (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv eta t) := by
  have hder : deriv Φ = F := funext fun s => (hΦ s).deriv
  have hΦc : ContDiff ℝ 1 Φ :=
    contDiff_one_iff_deriv.mpr ⟨fun s => (hΦ s).differentiableAt, hder.symm ▸ hF⟩
  have hetaAC := (heta.of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
    (a := a) (b := c)
  have hea : eta a = 0 := image_eq_zero_of_notMem_tsupport (fun ha => (hs ha).1.false)
  have hec : eta c = 0 := image_eq_zero_of_notMem_tsupport (fun hc => (hs hc).2.false)
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
    hf hΦc hh hetaAC
  simp only [hder, hea, hec, mul_zero, sub_zero, zero_sub] at he
  rw [intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      (h⁻¹*(f (t+h)-f t)) * F (PParabolic.Analysis.Internal.movingTimeAverage h f t) * eta t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (subset_tsupport eta
          (Function.mem_support.mpr (right_ne_zero_of_mul ht))))),
    intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      Φ (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv eta t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (tsupport_deriv_subset
          (subset_tsupport (deriv eta) (Function.mem_support.mpr (right_ne_zero_of_mul ht))))))] at he
  simpa only [mul_assoc, mul_comm (F _) (eta _)] using he

/-- Product integrability and Fubini identify the time pairing with the integral
of the primitive against the derivative of the time test in `lem:difference-smoothing`. -/
private theorem steklov_profile_primitive {n : ℕ} (D : Set (PParabolic.Space n))
    {f : PParabolic.Space n × ℝ → ℝ} {F Φ eta : ℝ → ℝ} {a c h A B : ℝ}
    (hf : MemLp f 2 ((volume.restrict D).prod volume)) (hh : 0 < h)
    (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0) (hA : ∀ s, |deriv F s| ≤ A)
    (hΦ : ∀ s, HasDerivAt Φ (F s) s) (hΦ0 : Φ 0 = 0)
    (heta : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta) (heB : ∀ t, |eta t| ≤ B)
    (hs : tsupport eta ⊆ Ioo a c) :
    let wh := fun y : PParabolic.Space n × ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2
    let qh := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h f
    Integrable (fun y => Φ (wh y) * deriv eta y.2) ((volume.restrict D).prod volume) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (∫ x in D, qh (x,t.val) * (eta t.val * F (wh (x,t.val))))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (∫ x in D, Φ (wh (x,t.val)) * deriv eta t.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  dsimp only
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let wh := fun y : PParabolic.Space n × ℝ =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2
  let qh := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h f
  let timePair := fun y => qh y * (eta y.2 * F (wh y))
  let primitivePair := fun y => Φ (wh y) * deriv eta y.2
  have hw : MemLp wh 2 μ := memLp_two_raw_average _ hf hh
  have hq : MemLp qh 2 μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hf h
  have hFmem := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hw hF hF0 hA
  have hlinear (s : ℝ) : ‖F s‖ ≤ A * ‖s‖ := by
    have hl := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hF hA
    simpa only [hF0, dist_eq_norm, sub_zero, Real.coe_toNNReal _ ((abs_nonneg _).trans (hA 0))]
      using hl.dist_le_mul s 0
  have htime : Integrable timePair μ := by
    have hi := (hq.integrable_mul hFmem).mul_bdd
      ((heta.continuous.comp continuous_snd).aestronglyMeasurable (μ := μ))
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact heB y.2)
    exact hi.congr (Eventually.of_forall fun y => by
      change qh y * F (wh y) * eta y.2 = qh y * (eta y.2 * F (wh y))
      rw [mul_assoc, mul_comm (F _) (eta _)])
  have hΦc : Continuous Φ := (show Differentiable ℝ Φ from fun s =>
    (hΦ s).differentiableAt).continuous
  have hΦi : Integrable (fun y => Φ (wh y)) μ :=
    (hw.integrable_sq.const_mul (A / 2)).mono'
      (hΦc.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun y => norm_profile_primitive_le hF.continuous hlinear hΦ hΦ0 _)
  have hder : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hder.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have hprim : Integrable primitivePair μ := hΦi.mul_bdd
    (hder.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun y => hC (mem_range_self y.2))
  refine ⟨hprim, ?_⟩
  have htimeSupport (t : ℝ) (ht : t ∉ Ioo a c) (x : PParabolic.Space n) : timePair (x,t) = 0 := by
    have he := image_eq_zero_of_notMem_tsupport (f := eta) (fun hx => ht (hs hx))
    simp only [timePair, he, zero_mul, mul_zero]
  have hprimSupport (t : ℝ) (ht : t ∉ Ioo a c) (x : PParabolic.Space n) : primitivePair (x,t) = 0 := by
    have he := image_eq_zero_of_notMem_tsupport (f := deriv eta)
      (fun hx => ht (hs (tsupport_deriv_subset hx)))
    simp only [primitivePair, he, mul_zero]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x in D, timePair (x,t.val))
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x in D, primitivePair (x,t.val))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ∫ x in D, timePair (x,t)),
    PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ∫ x in D, primitivePair (x,t))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp only [htimeSupport t ht, integral_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp only [hprimSupport t ht, integral_zero])]
  calc
    _ = ∫ x in D, ∫ t, timePair (x,t) := (integral_integral_swap htime).symm
    _ = ∫ x in D, -(∫ t, primitivePair (x,t)) := by
      apply integral_congr_ae
      filter_upwards [hf.integrable_sq.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with x hx hxm
      have hx2 := (memLp_two_iff_integrable_sq hxm).mpr hx
      exact integral_steklov_profile_fiber (hx2.locallyIntegrable (by norm_num)) hh hF.continuous hΦ heta hs
    _ = -(∫ x in D, ∫ t, primitivePair (x,t)) := integral_neg _
    _ = _ := congrArg Neg.neg (integral_integral_swap hprim)

/-- Before the Steklov average is removed, the difference inequality tested with `η F(w_h)` gives
`-∬ Φ(w_h) η' + ∬ ⟨flux_h, η F'(w_h) ∇w_h⟩ ≤ 0` for every C¹ profile `F` with `F 0 = 0`, bounded
derivative and `F ≥ 0` on `[0, ∞)`, where `Φ' = F` and `Φ 0 = 0`. Time regularization of the tests in
the proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.difference_moving_profile_inequality {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.toW1pFunction.grad)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (F Φ : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0) (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A)
    (hFnn : ∀ s, 0 ≤ s → 0 ≤ F s) (hΦ : ∀ s, HasDerivAt Φ (F s) s) (hΦ0 : Φ 0 = 0)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta →
      Integrable (fun y => Φ (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h (fun z => v z-u z) y)*
        deriv eta y.2) ((volume.restrict D).prod volume) ∧
      Integrable (fun y => inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv y)
        (PParabolic.Boundary.Internal.Necessity.movingProfileTestGradient b T h F eta (fun z => v z-u z) (fun z => Gv z-Gu z) y))
        ((volume.restrict D).prod volume) ∧
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
        Φ (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h (fun z => v z-u z) (x,t.val))*deriv eta t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
        inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv (x,t.val))
          (PParabolic.Boundary.Internal.Necessity.movingProfileTestGradient b T h F eta (fun z => v z-u z)
            (fun z => Gv z-Gu z) (x,t.val)))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ≤ 0 := by
  obtain ⟨margin, B, hm, _, heB, hmargin⟩ := compact_time_test_margin hbt heta.continuous hc hs
  refine ⟨min margin ((T-b)/2), lt_min hm (by linarith), ?_⟩
  intro h hh hhd
  have hsmall : h < T-b := by
    have hhalf := hhd.trans_le (min_le_right _ _)
    linarith
  have hsnew := hmargin h hh (hhd.trans_le (min_le_left _ _))
  let w := fun y => v y-u y
  let g := fun y => Gv y-Gu y
  let q := PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v
  let flux := PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv
  let test := movingProfileTestValue b T h F eta w
  let grad := movingProfileTestGradient b T h F eta w g
  let wh := zeroExtendedAverageValue b T h w
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  obtain ⟨M, hM⟩ := hbounded
  have hw := hv.value_memLp.sub hu.value_memLp
  have hg := hv.gradient_memLp.sub hu.gradient_memLp
  obtain ⟨Z, hZ, hZsec, hZpos⟩ := exists_moving_profile_graph p D hD b T w g hw hg htrace
    (difference_uniform_slice_square_bound D b T u v hL2) M hM F hF hF0 A hA hFnn
    eta heta.continuous hc heta0 h hh
  obtain ⟨Q, K, hQ, hK, hsign⟩ :=
    PParabolic.Comparison.Internal.Necessity.difference_averaged_graph_residual_nonpos
      (p := p) (D := D) (hD := hD) hp b T u v Gu Gv hu hv hL2 hres h hh hsmall
  have hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
      (((hZ.toLp Z) t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => test (x,t.val)) ∧
      (((hZ.toLp Z) t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => grad (x,t.val)) := by
    filter_upwards [hZ.coeFn_toLp, hZsec] with t ht htsec
    rw [ht]
    exact htsec
  obtain ⟨hqi, hfi, hpair⟩ := actual_residual_eq_weak_sections p hD b (T-h)
    Q K (hZ.toLp Z) q test flux grad hQ hK hU
  have hsum := hpair.symm.le.trans (hsign Z hZ hZpos)
  have hsplit := (integral_add hqi hfi).symm.le.trans hsum
  have hu2v2 := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two
    p n D b T u v Gu Gv hu hv hL2
  have hsource : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
      b T w) 2 μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w (hu2v2.2.sub hu2v2.1)
  have htime := steklov_profile_primitive D hsource hh hF hF0 hA hΦ hΦ0 heta hc heB hsnew
  have htimeEq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h),
      (∫ x in D, q (x,t.val) * test (x,t.val))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h),
      (∫ x in D, Φ (wh (x,t.val)) * deriv eta t.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) := htime.2
  refine ⟨htime.1, ?_, (add_le_add htimeEq.ge le_rfl).trans hsplit⟩
  have hflux : MemLp flux p.dual.q μ := by
    have hraw := (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp).sub
      (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp)
    exact MemLp.of_eval_piLp fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p.dual
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hraw.eval_piLp i)) hh
  have hGavg : MemLp (zeroExtendedAverageGradient b T h g) p.q μ :=
    memLp_vector_average _ p (memLp_zero_time_extension D b T p.q g hg) hh
  have hwh : MemLp wh 2 μ := memLp_two_raw_average _ hsource hh
  have hFgrad := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hwh.aestronglyMeasurable hGavg hF hA
  have hetaMem : MemLp (fun y : PParabolic.Space n × ℝ => eta y.2) ∞ μ :=
    memLp_top_of_bound (heta.continuous.comp continuous_snd).aestronglyMeasurable B
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact heB y.2)
  have hgrad : MemLp grad p.q μ := (hetaMem.smul hFgrad).ae_eq
    (Eventually.of_forall fun y => by
      change eta y.2 • (deriv F (wh y) • zeroExtendedAverageGradient b T h g y) = grad y
      rw [smul_smul]
      rfl)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hflux hgrad)

end Wiener.Necessity
