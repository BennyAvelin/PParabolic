/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.Necessity.DifferenceSmoothing.ProfileEnergy
import PParabolic.Equation.Operator.SharpCoercivity
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The energy inequality for the level truncations of the difference of two solutions (proof of `lem:difference-smoothing`). -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity

open PParabolic.Boundary.Internal.Necessity (difference_profile_energy)
open PParabolic.Comparison.Internal.Necessity (difference_originals_memLp_two)
open PParabolic.FunctionSpaces.Internal.SobolevTruncation
  (centeredApprox centeredApprox_contDiff centeredApprox_zero abs_centeredApprox_le
   abs_deriv_centeredApprox_le deriv_centeredApprox centeredPositivePart tendsto_centeredApprox
   gStep gStep_nonneg gStep_continuous tendsto_gStep)

/-- The primitive of the smooth level truncation is bounded by the quadratic
energy in the proof of `lem:difference-smoothing`. -/
private theorem _root_.PParabolic.Boundary.Internal.Necessity.norm_level_primitive_le
    (k δ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖∫ r in (0 : ℝ)..s, centeredApprox k δ r‖ ≤ s^2 / 2 := by
  have hF := (centeredApprox_contDiff k δ).continuous
  calc
    _ ≤ ∫ r in (0 : ℝ)..s, ‖centeredApprox k δ r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs
    _ ≤ ∫ r in (0 : ℝ)..s, r :=
      intervalIntegral.integral_mono_on hs (hF.norm.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _) fun r hr => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg hr.1] using abs_centeredApprox_le k δ r
    _ = _ := by rw [integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]

/-- The normalized smooth primitives converge to half the squared level truncation
used in `lem:difference-smoothing`. -/
private theorem _root_.PParabolic.Boundary.Internal.Necessity.tendsto_level_primitive
    {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) :
    Tendsto (fun j : ℕ => ∫ r in (0 : ℝ)..s, centeredApprox k (1 / (j + 1)) r)
      atTop (𝓝 ((max (s - k) 0)^2 / 2)) := by
  have htrunc : Continuous (fun r : ℝ => max (r - k) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hzero (a : ℝ) (ha : 0 ≤ a) (hak : a ≤ k) :
      (∫ r in (0 : ℝ)..a, max (r - k) 0) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ha] at hr
        exact max_eq_right (sub_nonpos.mpr (hr.2.trans hak))
      _ = 0 := intervalIntegral.integral_zero
  have heval : (∫ r in (0 : ℝ)..s, max (r - k) 0) = (max (s - k) 0)^2 / 2 := by
    rcases le_or_gt s k with hsk | hks
    · rw [hzero s hs hsk, max_eq_right (sub_nonpos.mpr hsk)]
      norm_num
    · have hab := htrunc.intervalIntegrable (μ := volume) 0 k
      have hbc := htrunc.intervalIntegrable (μ := volume) k s
      have hright : (∫ r in k..s, max (r - k) 0) = ∫ r in k..s, r - k := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hks.le] at hr
        exact max_eq_left (sub_nonneg.mpr hr.1)
      have hshift : (∫ r in k..s, r - k) = ∫ r in k - k..s - k, r :=
        intervalIntegral.integral_comp_sub_right (fun r : ℝ => r) k
      rw [← intervalIntegral.integral_add_adjacent_intervals hab hbc,
        hzero k hk le_rfl, zero_add, hright, hshift,
        integral_id, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
        max_eq_left (sub_nonneg.mpr hks.le)]
  rw [← heval]
  simp only [intervalIntegral.integral_of_le hs]
  apply tendsto_integral_of_dominated_convergence (fun r : ℝ => |r|)
  · exact fun j => (centeredApprox_contDiff k _).continuous.aestronglyMeasurable
  · exact (continuous_abs.intervalIntegrable 0 s).1
  · exact fun j => Eventually.of_forall fun r => by
      simpa only [Real.norm_eq_abs] using abs_centeredApprox_le k (1 / (j + 1)) r
  · exact Eventually.of_forall fun r => by
      simpa only [centeredPositivePart, max_eq_right (neg_nonpos.mpr hk), sub_zero]
        using tendsto_centeredApprox k r

/-- Fubini and dominated convergence permit passage to the limit in the
time-tested slice integrals of `lem:difference-smoothing`. -/
private theorem _root_.PParabolic.Boundary.Internal.Necessity.tendsto_level_slice_integral
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {ν : Measure ℝ} [SFinite ν]
    {F : ℕ → X × ℝ → ℝ} {f B : X × ℝ → ℝ} {e : ℝ → ℝ}
    (hF : ∀ j, AEStronglyMeasurable (F j) (μ.prod ν)) (hf : Integrable f (μ.prod ν))
    (hB : Integrable B (μ.prod ν)) (hbound : ∀ j, ∀ᵐ y ∂μ.prod ν, ‖F j y‖ ≤ B y)
    (hlim : ∀ᵐ y ∂μ.prod ν, Tendsto (fun j => F j y) atTop (𝓝 (f y)))
    (he : Continuous e) (hc : HasCompactSupport e) :
    Tendsto (fun j => ∫ t, (∫ x, F j (x,t) ∂μ) * e t ∂ν) atTop
      (𝓝 (∫ t, (∫ x, f (x,t) ∂μ) * e t ∂ν)) := by
  obtain ⟨C, hC⟩ := he.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hem : AEStronglyMeasurable (fun y : X × ℝ => e y.2) (μ.prod ν) :=
    he.measurable.comp measurable_snd |>.aestronglyMeasurable
  have hFubini (G : X × ℝ → ℝ) (hG : Integrable G (μ.prod ν)) :
      (∫ y, G y * e y.2 ∂μ.prod ν) = ∫ t, (∫ x, G (x,t) ∂μ) * e t ∂ν := by
    have hi := hG.mul_bdd hem (Eventually.of_forall fun y => hC (mem_range_self y.2))
    rw [integral_prod_symm _ hi]
    simp only [integral_mul_const]
  have hseq (j : ℕ) := hFubini (F j) (hB.mono' (hF j) (hbound j))
  simp only [← hseq, ← hFubini f hf]
  refine tendsto_integral_of_dominated_convergence (fun y => B y * C)
    (fun j => (hF j).mul hem) (hB.mul_const C) (fun j => (hbound j).mono fun y hy => ?_)
    (hlim.mono fun y hy => hy.mul_const _)
  rw [norm_mul]
  exact mul_le_mul hy (hC (mem_range_self y.2)) (norm_nonneg _) ((norm_nonneg _).trans hy)

open PParabolic.Boundary.Internal.Necessity
  (norm_level_primitive_le tendsto_level_primitive tendsto_level_slice_integral)

/-- The level energy inequality `I_k' + 2 · 2^(2-p) ∫_D |∇g_k|^p ≤ 0` in the sense of distributions,
where `g_k = (w - k)₊` and `I_k = ∫_D g_k²` (test with `g_k` and `eq:monotonicity`); proof of
`lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.difference_level_energy {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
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
    (k : ℝ) (hk : 0 ≤ k)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
    IntegrableOn (fun t => ∫ x in D, (max (v (x,t)-u (x,t)-k) 0)^2) (Ioo b T) ∧
    IntegrableOn (fun t => ∫ x in D,
      ‖(if k < v (x,t)-u (x,t) then Gv (x,t)-Gu (x,t) else 0)‖^p.val) (Ioo b T) ∧
    (∫ t in Ioo b T, (-(∫ x in D, (max (v (x,t)-u (x,t)-k) 0)^2)*deriv eta t +
      2*(2:ℝ)^(2-p.val)*eta t*∫ x in D,
        ‖(if k < v (x,t)-u (x,t) then Gv (x,t)-Gu (x,t) else 0)‖^p.val)) ≤ 0 := by
  let μ := volume.restrict D
  let ν := (volume : Measure ℝ).restrict (Ioo b T)
  let w := fun y => v y - u y
  let g := fun y => Gv y - Gu y
  let gradPower := fun y => ‖g y‖^p.val
  let c := (2 : ℝ)^(2 - p.val)
  let U := fun y => (max (w y - k) 0)^2
  let V := fun y => ‖(if k < w y then g y else 0)‖^p.val
  obtain ⟨hu₂, hv₂⟩ := difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hw : MemLp w 2 (μ.prod ν) := hv₂.sub hu₂
  have hg : MemLp g p.q (μ.prod ν) := hv.gradient_memLp.sub hu.gradient_memLp
  have hw0 : ∀ᵐ y ∂μ.prod ν, 0 ≤ w y := hbounded.choose_spec.mono fun _ hy => hy.1
  have hq : Integrable gradPower (μ.prod ν) := by
    simpa only [p.q_toReal] using hg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hq0 (y : PParabolic.Space n × ℝ) : 0 ≤ gradPower y := Real.rpow_nonneg (norm_nonneg _) _
  have hU : Integrable U (μ.prod ν) := by
    have hcont : Continuous (fun r : ℝ => (max (r - k) 0)^2) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow 2
    refine hw.integrable_sq.mono' (hcont.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (hw0.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hk) hy) _
  have hVeq (y : PParabolic.Space n × ℝ) : V y = (if k < w y then 1 else 0) * gradPower y := by
    by_cases h : k < w y
    · simp only [V, gradPower, h, if_true, one_mul]
    · simp only [V, h, if_false, norm_zero, Real.zero_rpow p.pos.ne', zero_mul]
  have hV : Integrable V (μ.prod ν) := by
    classical
    have hm : NullMeasurableSet (w ⁻¹' Ioi k) (μ.prod ν) :=
      hw.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
    refine (hq.indicator₀ hm).congr (Eventually.of_forall fun y => ?_)
    rw [hVeq, indicator_apply, mem_preimage, mem_Ioi]
    split <;> simp only [one_mul, zero_mul]
  refine ⟨hU.integral_prod_right, hV.integral_prod_right, ?_⟩
  let δ := fun j : ℕ => (1 : ℝ) / (j + 1)
  let F := fun j => centeredApprox k (δ j)
  let Φ := fun j s => ∫ r in (0 : ℝ)..s, F j r
  let primitive := fun j y => Φ j (w y)
  let dissipation := fun j y => gStep k (δ j) (w y) * gradPower y
  have hF (j : ℕ) : ContDiff ℝ 1 (F j) := centeredApprox_contDiff k (δ j)
  have hΦ (j : ℕ) (s : ℝ) : HasDerivAt (Φ j) (F j s) s :=
    intervalIntegral.integral_hasDerivAt_right ((hF j).continuous.intervalIntegrable _ _)
      ((hF j).continuous.stronglyMeasurableAtFilter _ _) (hF j).continuous.continuousAt
  have hF0 (j : ℕ) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ F j s := by
    have hd (r : ℝ) : HasDerivAt (F j) (gStep k (δ j) r) r := by
      rw [← deriv_centeredApprox]
      exact ((hF j).differentiable (by norm_num) r).hasDerivAt
    have hrepr : (∫ r in (0 : ℝ)..s, gStep k (δ j) r) = F j s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        ((gStep_continuous k (δ j)).intervalIntegrable 0 s),
        show F j 0 = 0 from centeredApprox_zero _ _, sub_zero]
    rw [← hrepr]
    exact intervalIntegral.integral_nonneg_of_forall hs (gStep_nonneg k (δ j))
  have hAm (j : ℕ) : AEStronglyMeasurable (primitive j) (μ.prod ν) :=
    (continuous_iff_continuousAt.mpr fun s => (hΦ j s).continuousAt).comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hAb (j : ℕ) : ∀ᵐ y ∂μ.prod ν, ‖primitive j y‖ ≤ (w y)^2 / 2 :=
    hw0.mono fun _ hy => norm_level_primitive_le k (δ j) hy
  have hBm (j : ℕ) : AEStronglyMeasurable (dissipation j) (μ.prod ν) :=
    ((gStep_continuous k (δ j)).comp_aestronglyMeasurable hw.aestronglyMeasurable).mul hq.1
  have hBb (j : ℕ) : ∀ᵐ y ∂μ.prod ν, ‖dissipation j y‖ ≤ gradPower y := by
    refine Eventually.of_forall fun y => ?_
    have hstep := abs_deriv_centeredApprox_le k (δ j) (w y)
    rw [deriv_centeredApprox] at hstep
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hq0 y)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hstep (hq0 y)
  have hBi (j : ℕ) := hq.mono' (hBm j) (hBb j)
  let negDeriv := fun t => -deriv eta t
  let fluxWeight := fun t => eta t * c
  have hde : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  have hdeLp : MemLp negDeriv ∞ ν := (hde.neg.memLp_of_hasCompactSupport hc.deriv.neg).restrict _
  have he : Continuous fluxWeight := heta.continuous.mul continuous_const
  have hec : HasCompactSupport fluxWeight := hc.mul_right
  have heLp : MemLp fluxWeight ∞ ν := (he.memLp_of_hasCompactSupport hec).restrict _
  have hAlim := tendsto_level_slice_integral hAm (hU.div_const 2) (hw.integrable_sq.div_const 2) hAb
    (hw0.mono fun _ hy => tendsto_level_primitive hk hy) hde.neg hc.deriv.neg
  have hBlim := tendsto_level_slice_integral hBm hV hq hBb (Eventually.of_forall fun y => by
    rw [hVeq]
    exact (tendsto_gStep (δ := δ) (fun j => by dsimp only [δ]; positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat (w y)).mul_const (gradPower y)) he hec
  have htest (j : ℕ) :
      (∫ t, (∫ x, primitive j (x,t) ∂μ) * negDeriv t ∂ν) +
      (∫ t, (∫ x, dissipation j (x,t) ∂μ) * fluxWeight t ∂ν) ≤ 0 := by
    obtain ⟨hslice, hprim, hflux, htest⟩ :=
      difference_profile_energy p hp D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres
        (F j) (Φ j) (hF j) (centeredApprox_zero _ _) 1 (abs_deriv_centeredApprox_le _ _)
        (hF0 j) (hΦ j) (intervalIntegral.integral_same) eta heta hc hs heta0
    have htime : Integrable (fun t => (∫ x, primitive j (x,t) ∂μ) * negDeriv t) ν :=
      hprim.mul_of_top_left hdeLp
    have hspace : Integrable (fun t => (∫ x, dissipation j (x,t) ∂μ) * fluxWeight t) ν :=
      (hBi j).integral_prod_right.mul_of_top_left heLp
    have hetaLp : MemLp eta ∞ ν :=
      (heta.continuous.memLp_of_hasCompactSupport hc).restrict _
    rw [← integral_add htime hspace]
    refine (integral_mono_ae (htime.add hspace)
      (htime.add (hflux.mul_of_top_right hetaLp)) ?_).trans ?_
    · filter_upwards [(hBi j).swap.prod_right_ae, hslice] with t ht ht'
      simp only [Pi.add_apply, Pi.mul_apply]
      apply add_le_add_right
      rw [show (∫ x, dissipation j (x,t) ∂μ) * fluxWeight t = eta t * (∫ x, c * dissipation j (x,t) ∂μ) by
        rw [integral_const_mul]
        dsimp only [fluxWeight]
        ring]
      apply mul_le_mul_of_nonneg_left _ (heta0 t)
      refine integral_mono_ae (ht.const_mul c) ht'.2 (Eventually.of_forall fun x => ?_)
      change c * dissipation j (x,t) ≤ deriv (F j) (w (x,t)) *
        inner ℝ (PParabolic.Equation.pFlux p (Gv (x,t)) - PParabolic.Equation.pFlux p (Gu (x,t)))
          (g (x,t))
      rw [show deriv (F j) (w (x,t)) = gStep k (δ j) (w (x,t)) from
        deriv_centeredApprox k (δ j) (w (x,t))]
      calc
        c * dissipation j (x,t) = gStep k (δ j) (w (x,t)) * (c * gradPower (x,t)) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n (Gv (x,t)) (Gu (x,t)))
          (gStep_nonneg _ _ _)
    · simpa only [Pi.add_apply, Pi.mul_apply, negDeriv, mul_neg, neg_mul] using htest
  have hlimit := le_of_tendsto' (hAlim.add hBlim) htest
  change (∫ t, (∫ x, U (x,t) / 2 ∂μ) * negDeriv t ∂ν) +
    (∫ t, (∫ x, V (x,t) ∂μ) * fluxWeight t ∂ν) ≤ 0 at hlimit
  have htime : Integrable (fun t => (∫ x, U (x,t) / 2 ∂μ) * negDeriv t) ν :=
    (hU.div_const 2).integral_prod_right.mul_of_top_left hdeLp
  have hspace : Integrable (fun t => (∫ x, V (x,t) ∂μ) * fluxWeight t) ν :=
    hV.integral_prod_right.mul_of_top_left heLp
  rw [← integral_add htime hspace] at hlimit
  change (∫ t, -(∫ x, U (x,t) ∂μ) * deriv eta t + 2 * c * eta t * (∫ x, V (x,t) ∂μ) ∂ν) ≤ 0
  calc
    _ = 2 * (∫ t, (∫ x, U (x,t) / 2 ∂μ) * negDeriv t + (∫ x, V (x,t) ∂μ) * fluxWeight t ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      dsimp only [negDeriv, fluxWeight]
      rw [integral_div]
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlimit

end Wiener.Necessity
