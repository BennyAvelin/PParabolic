/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.Necessity.DifferenceSmoothing.ProfileEnergy
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Linfty
import PParabolic.Equation.Operator.SharpCoercivity
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The level masses of the difference of two solutions are nonincreasing in time (proof of `lem:difference-smoothing`). -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity

open PParabolic.Boundary.Internal.Necessity (difference_profile_energy)
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure)
open PParabolic.FunctionSpaces.Internal.SobolevTruncation
  (gStep gStep_contDiff gStep_nonneg gStep_eq_zero positiveApprox_hasDerivAt
   centeredApprox centeredApprox_zero abs_centeredApprox_le tendsto_centeredApprox centeredPositivePart)

/-- The derivative of the smooth step in the level mass test of
`lem:difference-smoothing` is bounded because the step is constant off its transition interval. -/
private theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_gStep_deriv_bound
    (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, ∀ r, |deriv (gStep k ε) r| ≤ A := by
  have hc : HasCompactSupport (deriv (gStep k ε)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := k + ε) (b := k + 2 * ε))
    intro r hr
    by_contra hn
    have hz : deriv (gStep k ε) r = 0 := by
      rcases lt_or_ge r (k + ε) with hlo | hlo
      · have heq : gStep k ε =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
          filter_upwards [eventually_lt_nhds hlo] with _ ht
          exact gStep_eq_zero hε ht.le
        simpa only [deriv_const] using heq.deriv_eq
      · have hhi : k + 2 * ε < r := lt_of_not_ge fun h => hn ⟨hlo, h⟩
        have heq : gStep k ε =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
          filter_upwards [eventually_gt_nhds hhi] with t ht
          apply Real.smoothTransition.one_of_one_le
          rw [le_sub_iff_add_le, le_div_iff₀ hε]
          linarith only [ht]
        simpa only [deriv_const] using heq.deriv_eq
    exact hr hz
  have hcont : Continuous (deriv (gStep k ε)) :=
    (gStep_contDiff k ε).continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨A, fun r => by simpa only [Real.norm_eq_abs] using hA (mem_range_self r)⟩

/-- The level mass `F_k(t) = ∫_D (w - k)₊` is almost everywhere nonincreasing in time for every
`k ≥ 0`, by the test `η_ε(w - k)` and monotonicity of the flux; proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.difference_level_mass_antitone {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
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
    (M : ℝ) (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M)
    (k : ℝ) (hk : 0 ≤ k) :
    ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo b T), s < t →
      (∫ x in D, max (v (x,t)-u (x,t)-k) 0) ≤ ∫ x in D, max (v (x,s)-u (x,s)-k) 0 := by
  let μ := volume.restrict D
  let ν := (volume : Measure ℝ).restrict (Ioo b T)
  let w := fun y => v y - u y
  let Y := fun t => ∫ x, max (w (x,t) - k) 0 ∂μ
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hwm : AEStronglyMeasurable w (μ.prod ν) :=
    (hv.value_memLp.sub hu.value_memLp).aestronglyMeasurable
  have hw0 : ∀ᵐ y ∂μ.prod ν, 0 ≤ w y := hbounded.choose_spec.mono fun _ hy => hy.1
  have hw0s : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ w (x,t) := by
    rw [← Measure.prod_swap] at hw0
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hw0)
  have hslice : ∀ᵐ t ∂ν, Integrable (fun x => w (x,t)) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ w (x,t)) ∧ (∫ x, w (x,t) ∂μ) ≤ B := by
    filter_upwards [hwm.prodMk_right, hw0s, hmass] with t hm h0 ht
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm h0).mp
      ((ht.trans_lt ENNReal.ofReal_lt_top).ne)
    refine ⟨hi, h0, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hi h0]
    exact ht.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hYb : ∀ᵐ t ∂ν, 0 ≤ Y t ∧ Y t ≤ B := by
    filter_upwards [hslice] with t ⟨hi, h0, hb⟩
    refine ⟨integral_nonneg (fun _ => le_max_right _ _), ?_⟩
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _) hi
      (h0.mono fun _ hx => max_le (sub_le_self _ hk) hx)).trans hb
  have htrunc : Continuous (fun r : ℝ => max (r - k) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hYm : AEStronglyMeasurable Y ν :=
    (htrunc.comp_aestronglyMeasurable hwm).prod_swap.integral_prod_right'
  let timeIsFinite : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hYi : IntegrableOn Y (Ioo b T) :=
    (integrable_const B).mono' hYm (hYb.mono fun _ ht => by
      rw [Real.norm_of_nonneg ht.1]
      exact ht.2)
  refine ae_antitone_of_distribution hYi ⟨B, hYb⟩ ?_
  intro eta heta hc hs heta0
  let ε := fun j : ℕ => (1 : ℝ) / (j + 1)
  let Yε := fun j t => ∫ x, centeredApprox k (ε j) (w (x,t)) ∂μ
  have hΦ (j : ℕ) (r : ℝ) : HasDerivAt (centeredApprox k (ε j)) (gStep k (ε j) r) r :=
    (positiveApprox_hasDerivAt k (ε j) r).sub_const _
  have hflux (y : PParabolic.Space n × ℝ) :
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p (Gv y) - PParabolic.Equation.pFlux p (Gu y))
        (Gv y - Gu y) :=
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n (Gv y) (Gu y))
  have hde : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  have hdeLp : MemLp (deriv eta) ∞ ν :=
    (hde.memLp_of_hasCompactSupport hc.deriv).restrict _
  have heLp : MemLp eta ∞ ν :=
    (heta.continuous.memLp_of_hasCompactSupport hc).restrict _
  have happ (j : ℕ) : Integrable (Yε j) ν ∧
      (∫ t, -Yε j t * deriv eta t ∂ν) ≤ 0 := by
    have hε : 0 < ε j := by dsimp [ε]; positivity
    have hF : ContDiff ℝ 1 (gStep k (ε j)) :=
      (gStep_contDiff k (ε j)).of_le (by exact_mod_cast le_top)
    obtain ⟨A, hA⟩ := PParabolic.Boundary.Internal.Necessity.exists_gStep_deriv_bound k hε
    have hF0 : gStep k (ε j) 0 = 0 := gStep_eq_zero hε (add_nonneg hk hε.le)
    have hmono : Monotone (gStep k (ε j)) := by
      intro r s hrs
      exact Real.smoothTransition.monotone
        (sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right hrs k) hε.le) 1)
    obtain ⟨_, hYi', hQi, henergy⟩ :=
      difference_profile_energy p hp D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres
        _ _ hF hF0 A hA (fun r _ => gStep_nonneg k (ε j) r) (hΦ j) (centeredApprox_zero _ _)
        eta heta hc hs heta0
    have hYεi : Integrable (Yε j) ν := hYi'
    refine ⟨hYεi, ?_⟩
    have htime : Integrable (fun t => -Yε j t * deriv eta t) ν :=
      (hYεi.neg.mul_of_top_right hdeLp).congr
        (Eventually.of_forall fun t => mul_comm (deriv eta t) (-Yε j t))
    refine (integral_mono_ae htime (htime.add (hQi.mul_of_top_right heLp)) ?_).trans henergy
    exact Eventually.of_forall fun t => le_add_of_nonneg_right
      (mul_nonneg (heta0 t) (integral_nonneg fun x =>
        mul_nonneg hmono.deriv_nonneg (hflux (x,t))))
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun j => Yε j t) atTop (𝓝 (Y t)) := by
    filter_upwards [hslice] with t ⟨hi, _, _⟩
    refine tendsto_integral_of_dominated_convergence (fun x => |w (x,t)|)
      (fun j => ?_) hi.abs (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have hΦc : Continuous (centeredApprox k (ε j)) :=
        continuous_iff_continuousAt.2 fun r => (hΦ j r).continuousAt
      exact hΦc.comp_aestronglyMeasurable hi.aestronglyMeasurable
    · exact abs_centeredApprox_le k (ε j) (w (x,t))
    · simpa only [ε, centeredPositivePart, zero_sub, max_eq_right (neg_nonpos.mpr hk), sub_zero]
        using tendsto_centeredApprox k (w (x,t))
  have happroxBound (j : ℕ) : ∀ᵐ t ∂ν, ‖Yε j t‖ ≤ B := by
    filter_upwards [hslice] with t ⟨hi, h0, hb⟩
    refine (norm_integral_le_of_norm_le hi (h0.mono fun x hx => ?_)).trans hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using abs_centeredApprox_le k (ε j) (w (x,t))
  change (∫ t, -Y t * deriv eta t ∂ν) ≤ 0
  refine le_of_tendsto' (x := atTop) (f := fun j => ∫ t, -Yε j t * deriv eta t ∂ν)
    ?_ (fun j => (happ j).2)
  refine tendsto_integral_of_dominated_convergence (fun t => B * ‖deriv eta t‖)
    (fun j => ((happ j).1.aestronglyMeasurable.neg).mul hde.aestronglyMeasurable)
    (((hde.norm.integrable_of_hasCompactSupport hc.deriv.norm).restrict (s := Ioo b T)).const_mul B)
    (fun j => (happroxBound j).mono fun t ht => ?_) (hlim.mono fun t ht => ht.neg.mul_const _)
  rw [norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

end Wiener.Necessity
