/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.Necessity.DifferenceSmoothing.ProfileTest
import PParabolic.Comparison.DifferenceEnergy.SourceLpAverages
import PParabolic.Comparison.DifferenceEnergy.SourceL2Averages

namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

/-! The profile energy inequality for the difference of two solutions, with the Steklov average removed (proof of `lem:difference-smoothing`). -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Necessity

open PParabolic.Comparison.Internal
open PParabolic.Comparison.Internal.Necessity (difference_originals_memLp_two differenceResidualFlux)
open PParabolic.Boundary.Internal.Necessity
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure)
open PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual (memLp_spatialMovingTimeAverage)

/-- The normalized primitive has quadratic growth for the profile tests in
`lem:difference-smoothing`. -/
private theorem norm_profile_primitive_le_quadratic {F Φ : ℝ → ℝ} {A : ℝ}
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
      have hid : (∫ r in (0 : ℝ)..1, r) = 1 / 2 := by
        have hsq (r : ℝ) : HasDerivAt (fun z : ℝ => z^2 / 2) r r := by
          have hd : HasDerivAt (fun z : ℝ => z^2) (2 * r) r := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
              (hasDerivAt_id' r).fun_pow 2
          have hr : 2 * r / 2 = r := by ring
          simpa only [hr] using hd.div_const (2 : ℝ)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hsq r)
          (continuous_id.intervalIntegrable _ _)]
        norm_num
      rw [intervalIntegral.integral_const_mul, hid]
      ring

/-- A subsequence with summable squared errors supplies one integrable bound for
the quadratic primitive in the proof of `lem:difference-smoothing`. -/
private theorem exists_tendsto_profile_primitive_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ws : ℕ → X → ℝ} {w e : X → ℝ} {Φ : ℝ → ℝ} {C B : ℝ}
    (hws : ∀ j, MemLp (ws j) 2 μ) (hw : MemLp w 2 μ)
    (ht : Tendsto (fun j => eLpNorm (ws j - w) 2 μ) atTop (𝓝 0))
    (hΦ : Continuous Φ) (hC : ∀ r, ‖Φ r‖ ≤ C * r^2) (hC0 : 0 ≤ C)
    (he : AEStronglyMeasurable e μ) (hB : ∀ᵐ y ∂μ, ‖e y‖ ≤ B) (hB0 : 0 ≤ B) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      Tendsto (fun j => ∫ y, Φ (ws (σ j) y) * e y ∂μ) atTop
        (𝓝 (∫ y, Φ (w y) * e y ∂μ)) := by
  obtain ⟨τ, hτ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ht).exists_seq_tendsto_ae
  let error : ℕ → X → ℝ := fun j => ws (τ j) - w
  have ht2 : Tendsto (fun j => eLpNorm (error j) 2 μ ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [error, Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ENNReal.Tendsto.pow (n := 2) (ht.comp hτ.tendsto_atTop)
  obtain ⟨ρ, hρ, hρb⟩ := ht2.subseq_mem
    (V := fun j => Iio ((2⁻¹ : ℝ≥0∞)^j)) (fun j => Iio_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) j))
  let Q : ℕ → X → ℝ≥0∞ := fun j y => ‖error (ρ j) y‖ₑ ^ (2 : ℕ)
  let S : X → ℝ≥0∞ := fun y => ∑' j, Q j y
  have hQ (j : ℕ) : AEMeasurable (Q j) μ :=
    (((hws (τ (ρ j))).aestronglyMeasurable.sub hw.aestronglyMeasurable).enorm).pow_const _
  have hS : AEMeasurable S μ := AEMeasurable.tsum hQ
  have hfinite : ∫⁻ y, S y ∂μ ≠ ⊤ := by
    change (∫⁻ y, ∑' j, Q j y ∂μ) ≠ ⊤
    rw [lintegral_tsum hQ]
    apply ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞)^j)
    · rw [ENNReal.tsum_geometric_two]
      norm_num
    · apply ENNReal.tsum_le_tsum
      intro j
      have hnorm := eLpNorm_nnreal_pow_eq_lintegral (f := error (ρ j)) (μ := μ)
        (p := 2) (by norm_num) ((hws (τ (ρ j))).aestronglyMeasurable.sub hw.aestronglyMeasurable)
      simp only [NNReal.coe_ofNat, ENNReal.rpow_two] at hnorm
      change (∫⁻ y, ‖error (ρ j) y‖ₑ ^ (2 : ℕ) ∂μ) ≤ _
      exact hnorm.symm.trans_le (le_of_lt (hρb j))
  refine ⟨τ ∘ ρ, hτ.tendsto_atTop.comp hρ.tendsto_atTop, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun y => (2 * C * B) * ((w y)^2 + (S y).toReal))
  · exact fun j => (hΦ.comp_aestronglyMeasurable (hws _).aestronglyMeasurable).mul he
  · exact (hw.integrable_sq.add (integrable_toReal_of_lintegral_ne_top hS hfinite)).const_mul _
  · intro j
    filter_upwards [hB, ae_lt_top' hS hfinite] with y hy hSy
    have herror : (ws (τ (ρ j)) y - w y)^2 ≤ (S y).toReal := by
      have hle : Q j y ≤ S y := ENNReal.le_tsum (f := fun i => Q i y) j
      have hr := ENNReal.toReal_mono hSy.ne hle
      simpa only [Q, error, Pi.sub_apply, ENNReal.toReal_pow, toReal_enorm,
        Real.norm_eq_abs, sq_abs] using hr
    rw [norm_mul, Function.comp_apply]
    calc
      _ ≤ (C * ws (τ (ρ j)) y ^ 2) * B := by
        exact mul_le_mul (hC _) hy (norm_nonneg _) (mul_nonneg hC0 (sq_nonneg _))
      _ ≤ (2 * C * B) * ((w y)^2 + (S y).toReal) := by
        have hsq : ws (τ (ρ j)) y ^ 2 ≤ 2 * ((w y)^2 + (ws (τ (ρ j)) y - w y)^2) := by
          nlinarith only [sq_nonneg (ws (τ (ρ j)) y - 2 * w y)]
        calc
          _ = (C * B) * ws (τ (ρ j)) y ^ 2 := by ring
          _ ≤ (C * B) * (2 * ((w y)^2 + (ws (τ (ρ j)) y - w y)^2)) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg hC0 hB0)
          _ ≤ _ := by
            rw [← mul_assoc, mul_comm (C * B) 2, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (add_le_add_right herror _)
              (mul_nonneg (mul_nonneg (by norm_num) hC0) hB0)
  · filter_upwards [hae] with y hy
    exact ((hΦ.tendsto _).comp (hy.comp hρ.tendsto_atTop)).mul_const (e y)

/-- The literal residual flux agrees with the vector Steklov average in the
profile test of `lem:difference-smoothing`. -/
private theorem profile_residual_flux_ae_eq_average {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T h : ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : MemLp ((univ ×ˢ Ioo b T).indicator
      (fun y => PParabolic.Equation.pFlux p (Gv y) - PParabolic.Equation.pFlux p (Gu y)))
      p.dual.q ((volume.restrict D).prod volume)) :
    differenceResidualFlux p b T h Gu Gv =ᵐ[(volume.restrict D).prod volume]
      zeroExtendedAverageGradient b T h
        (fun y => PParabolic.Equation.pFlux p (Gv y) - PParabolic.Equation.pFlux p (Gu y)) := by
  let f := (univ ×ˢ Ioo b T).indicator
    (fun y => PParabolic.Equation.pFlux p (Gv y) - PParabolic.Equation.pFlux p (Gu y))
  have hfib : ∀ᵐ x ∂volume.restrict D, MemLp (fun t => f (x,t)) p.dual.q volume := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, (hf.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne).prod_right_ae]
      with x hx hxi
    exact (integrable_norm_rpow_iff hx p.dual.q_ne_zero p.dual.q_lt_top.ne).mp hxi
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hfib] with y hy
  apply PiLp.ext
  intro i
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage p.dual hy
    (PiLp.proj 2 (fun _ : Fin n => ℝ) i : PParabolic.HilbertVec n →L[ℝ] ℝ) h y.2
  change _ = PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2 i
  rw [show (PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2) i =
    PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r) i) y.2 from he]
  change PParabolic.Analysis.Internal.movingTimeAverage h
    (fun r => (univ ×ˢ Ioo b T).indicator
      (fun z => (PParabolic.Equation.pFlux p (Gv z) - PParabolic.Equation.pFlux p (Gu z)) i) (y.1,r)) y.2 = _
  congr 1
  funext r
  dsimp only [f]
  by_cases hr : (y.1,r) ∈ univ ×ˢ Ioo b T
  · rw [indicator_of_mem hr, indicator_of_mem hr]
  · rw [indicator_of_notMem hr, indicator_of_notMem hr]
    rfl

/-- Strong convergence of the two product-space Hölder factors gives the
flux integral limit in the proof of `lem:difference-smoothing`. -/
private theorem tendsto_integral_profile_flux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (p : PParabolic.Exponent) {fs gs : ℕ → X → PParabolic.HilbertVec n}
    {f g : X → PParabolic.HilbertVec n}
    (hfs : ∀ j, MemLp (fs j) p.dual.q μ) (hf : MemLp f p.dual.q μ)
    (hgs : ∀ j, MemLp (gs j) p.q μ) (hg : MemLp g p.q μ)
    (hft : Tendsto (fun j => eLpNorm (fs j - f) p.dual.q μ) atTop (𝓝 0))
    (hgt : Tendsto (fun j => eLpNorm (gs j - g) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, inner ℝ (fs j y) (gs j y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (f y) (g y) ∂μ)) := by
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have hpair (a b : X → PParabolic.HilbertVec n) (ha : MemLp a p.dual.q μ) (hb : MemLp b p.q μ) :
      P (ha.toLp a) (hb.toLp b) = ∫ y, inner ℝ (a y) (b y) ∂μ := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y hy hz
    rw [hy, hz]
  have hfl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fs hfs f hf).mpr hft
  have hgl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs hgs g hg).mpr hgt
  have ht := (P.continuous₂.tendsto (hf.toLp f, hg.toLp g)).comp (hfl.prodMk_nhds hgl)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, hpair] using ht

/-- Fubini identifies a pairing supported in the allowed time interval with
its iterated integral in the regularization argument for `lem:difference-smoothing`. -/
private theorem integral_profile_eq_setIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {a c : ℝ} {K : X × ℝ → ℝ}
    (hK : Integrable K (μ.prod volume))
    (hzero : ∀ t ∉ Ioo a c, ∀ x, K (x,t) = 0) :
    (∫ y, K y ∂μ.prod volume) = ∫ t in Ioo a c, ∫ x, K (x,t) ∂μ := by
  rw [integral_prod_symm _ hK]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp only [hzero t ht, integral_zero]

/-- The profile energy inequality
`∫ (-(∫_D Φ(w)) η' + η ∫_D F'(w) ⟨A(∇v) - A(∇u), ∇w⟩) dt ≤ 0` for the difference `w = v - u`, with the
integrability of each term; the tested inequalities in the proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.difference_profile_energy {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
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
    (∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => Φ (v (x,t)-u (x,t))) (volume.restrict D) ∧
      Integrable (fun x => deriv F (v (x,t)-u (x,t))*
        inner ℝ (PParabolic.Equation.pFlux p (Gv (x,t))-PParabolic.Equation.pFlux p (Gu (x,t)))
          (Gv (x,t)-Gu (x,t))) (volume.restrict D)) ∧
    IntegrableOn (fun t => ∫ x in D, Φ (v (x,t)-u (x,t))) (Ioo b T) ∧
    IntegrableOn (fun t => ∫ x in D, deriv F (v (x,t)-u (x,t))*
      inner ℝ (PParabolic.Equation.pFlux p (Gv (x,t))-PParabolic.Equation.pFlux p (Gu (x,t)))
        (Gv (x,t)-Gu (x,t))) (Ioo b T) ∧
    (∫ t in Ioo b T, (-(∫ x in D, Φ (v (x,t)-u (x,t)))*deriv eta t +
      eta t*∫ x in D, deriv F (v (x,t)-u (x,t))*
        inner ℝ (PParabolic.Equation.pFlux p (Gv (x,t))-PParabolic.Equation.pFlux p (Gu (x,t)))
          (Gv (x,t)-Gu (x,t)))) ≤ 0 := by
  obtain ⟨delta, hdelta, htest⟩ :=
    difference_moving_profile_inequality p hp D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres
      F Φ hF hF0 A hA hFnn hΦ hΦ0 eta heta hc hs heta0
  obtain ⟨margin, B, hmargin, _, heB, hwindow⟩ :=
    compact_time_test_margin hbt heta.continuous hc hs
  let d := min delta margin
  let s := fun j : ℕ => d / ((j + 2 : ℕ) : ℝ)
  have hd : 0 < d := lt_min hdelta hmargin
  have hsp (j : ℕ) : 0 < s j := div_pos hd (by positivity)
  have hsd (j : ℕ) : s j < d := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ))).mpr
    have hj : (1 : ℝ) < ((j + 2 : ℕ) : ℝ) := by norm_cast; omega
    exact (lt_mul_iff_one_lt_right hd).mpr hj
  have hst : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 2)
  have hwin (j : ℕ) : tsupport eta ⊆ Ioo b (T - s j) :=
    hwindow (s j) (hsp j) ((hsd j).trans_le (min_le_right _ _))
  have hsder := tsupport_deriv_subset.trans hs
  have hwind (j : ℕ) := tsupport_deriv_subset.trans (hwin j)

  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hp₂ : p₂.q = 2 := by norm_num [p₂, PParabolic.Exponent.q]
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let ν := cylinderMeasure D b T
  let J : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo b T
  let w := fun y => v y - u y
  let g := fun y => Gv y - Gu y
  let f := fun y => PParabolic.Equation.pFlux p (Gv y) - PParabolic.Equation.pFlux p (Gu y)
  let w₀ := J.indicator w
  let g₀ := J.indicator g
  let f₀ := J.indicator f
  let ws := fun j => zeroExtendedAverageValue b T (s j) w
  let gs := fun j => zeroExtendedAverageGradient b T (s j) g
  let fs := fun j => zeroExtendedAverageGradient b T (s j) f
  have hwu : MemLp w p.q ν := hv.value_memLp.sub hu.value_memLp
  have hgu : MemLp g p.q ν := hv.gradient_memLp.sub hu.gradient_memLp
  have hfu : MemLp f p.dual.q ν :=
    (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp).sub
      (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp)
  obtain ⟨hu₂, hv₂⟩ := difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hw₂ : MemLp w 2 ν := hv₂.sub hu₂
  have hw₀₂ : MemLp w₀ 2 μ := memLp_zero_time_extension D b T 2 w hw₂
  have hw₀ : MemLp w₀ p.q μ := memLp_zero_time_extension D b T p.q w hwu
  have hg₀ : MemLp g₀ p.q μ := memLp_zero_time_extension D b T p.q g hgu
  have hf₀ : MemLp f₀ p.dual.q μ := memLp_zero_time_extension D b T p.dual.q f hfu
  have hws₂ (j : ℕ) : MemLp (ws j) 2 μ := memLp_two_raw_average _ hw₀₂ (hsp j)
  have hws (j : ℕ) : MemLp (ws j) p.q μ := memLp_spatialMovingTimeAverage _ p hw₀ (hsp j)
  have hgs (j : ℕ) : MemLp (gs j) p.q μ := memLp_vector_average _ p hg₀ (hsp j)
  have hfs (j : ℕ) : MemLp (fs j) p.dual.q μ := memLp_vector_average _ p.dual hf₀ (hsp j)
  have hwt₂ : Tendsto (fun j => eLpNorm (ws j - w₀) 2 μ) atTop (𝓝 0) := by
    have hw₂' : MemLp w p₂.q ν := by rw [hp₂]; exact hw₂
    have ht := tendsto_source_scalar_average p₂ D b T w hw₂' hsp hst
    dsimp only at ht
    rw [hp₂] at ht
    exact ht
  have hwt : Tendsto (fun j => eLpNorm (ws j - w₀) p.q μ) atTop (𝓝 0) :=
    tendsto_source_scalar_average p D b T w hwu hsp hst
  have hgt : Tendsto (fun j => eLpNorm (gs j - g₀) p.q μ) atTop (𝓝 0) :=
    tendsto_source_vector_average p D b T g hgu hsp hst
  have hft : Tendsto (fun j => eLpNorm (fs j - f₀) p.dual.q μ) atTop (𝓝 0) :=
    tendsto_source_vector_average p.dual D b T f hfu hsp hst

  let U := fun y => Φ (w y)
  let V := fun y => deriv F (w y) * inner ℝ (f y) (g y)
  let e := fun y : PParabolic.Space n × ℝ => eta y.2
  let de := fun y : PParabolic.Space n × ℝ => deriv eta y.2
  let P := fun y => Φ (w₀ y) * de y
  let Ps := fun j y => Φ (ws j y) * de y
  let H := fun y => deriv F (w₀ y) • g₀ y
  let Hs := fun j y => deriv F (ws j y) • gs j y
  let W := fun y => e y • H y
  let Ws := fun j y => e y • Hs j y
  let Q := fun y => inner ℝ (f₀ y) (W y)
  let Qs := fun j y => inner ℝ (fs j y) (Ws j y)
  have hΦc : Continuous Φ := (show Differentiable ℝ Φ from fun r => (hΦ r).differentiableAt).continuous
  have hA0 := (abs_nonneg _).trans (hA 0)
  have hlinear (r : ℝ) : ‖F r‖ ≤ A * ‖r‖ := by
    have hl := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hF hA
    simpa only [hF0, dist_eq_norm, sub_zero, Real.coe_toNNReal _ hA0] using hl.dist_le_mul r 0
  have hquad := norm_profile_primitive_le_quadratic hF.continuous hlinear hΦ hΦ0
  have hde : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hde.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have hdeB : ∀ᵐ y ∂μ, ‖de y‖ ≤ C := Eventually.of_forall fun y => hC (mem_range_self y.2)
  have hC0 := (norm_nonneg (deriv eta 0)).trans (hC (mem_range_self 0))
  have hdem : AEStronglyMeasurable de μ := (hde.comp continuous_snd).aestronglyMeasurable
  obtain ⟨σ, hσ, hprim⟩ := exists_tendsto_profile_primitive_integral hws₂ hw₀₂ hwt₂
    hΦc hquad (by positivity) hdem hdeB hC0
  have hP : Integrable P μ :=
    ((hw₀₂.integrable_sq.const_mul (A / 2)).mono'
      (hΦc.comp_aestronglyMeasurable hw₀₂.aestronglyMeasurable) (Eventually.of_forall fun y => hquad (w₀ y))).mul_bdd
      hdem hdeB

  have he : MemLp e ⊤ μ := memLp_top_of_bound
    (heta.continuous.comp continuous_snd).aestronglyMeasurable B
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact heB y.2)
  have hW : MemLp W p.q μ :=
    he.smul (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hw₀.aestronglyMeasurable hg₀ hF hA)
  have hWs (j : ℕ) : MemLp (Ws j) p.q μ :=
    he.smul (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (hws j).aestronglyMeasurable (hgs j) hF hA)
  have hHt : Tendsto (fun j => eLpNorm (Hs j - H) p.q μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
      (fun j => (hws j).aestronglyMeasurable) hw₀.aestronglyMeasurable hgs hg₀ hwt hgt hF hA
  have hWt : Tendsto (fun j => eLpNorm (Ws j - W) p.q μ) atTop (𝓝 0) := by
    have hbound (j : ℕ) : eLpNorm (Ws j - W) p.q μ ≤
        ENNReal.ofReal B * eLpNorm (Hs j - H) p.q μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hWs j).sub hW).aestronglyMeasurable _ p.q
      filter_upwards with y
      change ‖e y • Hs j y - e y • H y‖ ≤ B * ‖Hs j y - H y‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (heB y.2) (norm_nonneg _)
    have hmajor := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hHt
      (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hmajor) (fun _ => zero_le) hbound
  have hQ : Integrable Q μ := PParabolic.Analysis.Internal.integrable_dual_inner p hf₀ hW
  have hflux := tendsto_integral_profile_flux p hfs hf₀ hWs hW hft hWt

  have hU : Integrable U ν :=
    (hw₂.integrable_sq.const_mul (A / 2)).mono'
      (hΦc.comp_aestronglyMeasurable hw₂.aestronglyMeasurable) (Eventually.of_forall fun y => hquad (w y))
  have hV : Integrable V ν := by
    have hgF := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hwu.aestronglyMeasurable hgu hF hA
    simpa only [V, real_inner_smul_right] using PParabolic.Analysis.Internal.integrable_dual_inner p hfu hgF
  refine ⟨hU.prod_left_ae.and hV.prod_left_ae, hU.integral_prod_right, hV.integral_prod_right, ?_⟩

  have hlim : -(∫ y, P y ∂μ) + (∫ y, Q y ∂μ) ≤ 0 := by
    apply le_of_tendsto (hprim.neg.add (hflux.comp hσ))
    apply Eventually.of_forall
    intro k
    let j := σ k
    have hj := htest (s j) (hsp j) ((hsd j).trans_le (min_le_left _ _))
    let R := fun y => inner ℝ (differenceResidualFlux p b T (s j) Gu Gv y)
      (movingProfileTestGradient b T (s j) F eta w g y)
    have hR : Integrable R μ := hj.2.1
    have hR_eq : R =ᵐ[μ] Qs j := by
      filter_upwards [profile_residual_flux_ae_eq_average p D b T (s j) Gu Gv hf₀] with y hy
      change differenceResidualFlux p b T (s j) Gu Gv y = fs j y at hy
      change inner ℝ (differenceResidualFlux p b T (s j) Gu Gv y)
        ((eta y.2 * deriv F (ws j y)) • gs j y) =
        inner ℝ (fs j y) (eta y.2 • (deriv F (ws j y) • gs j y))
      rw [hy, smul_smul]
    have hP_eq : (∫ y, Ps j y ∂μ) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - s j),
          (∫ x in D, Ps j (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - s j) := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
        (fun t => ∫ x in D, Ps j (x,t))]
      apply integral_profile_eq_setIntegral hj.1
      intro t ht x
      have hz := image_eq_zero_of_notMem_tsupport (f := deriv eta) (fun hx => ht (hwind j hx))
      change Φ (ws j (x,t)) * deriv eta t = 0
      rw [hz, mul_zero]
    have hR_int : (∫ y, R y ∂μ) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - s j),
          (∫ x in D, R (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - s j) := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
        (fun t => ∫ x in D, R (x,t))]
      apply integral_profile_eq_setIntegral hR
      intro t ht x
      have hz := image_eq_zero_of_notMem_tsupport (f := eta) (fun hx => ht (hwin j hx))
      simp only [R, movingProfileTestGradient, hz, zero_mul, zero_smul, inner_zero_right]
    change -(∫ y, Ps j y ∂μ) + (∫ y, Qs j y ∂μ) ≤ 0
    rw [← integral_congr_ae hR_eq, hP_eq, hR_int]
    exact hj.2.2

  have hP_time : (∫ y, P y ∂μ) = ∫ t in Ioo b T, (∫ x in D, U (x,t)) * deriv eta t := by
    rw [integral_profile_eq_setIntegral hP]
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hxt (x : PParabolic.Space n) : (x,t) ∈ univ ×ˢ Ioo b T := ⟨mem_univ x, ht⟩
      simp only [P, w₀, J, indicator_of_mem (hxt _), de, ← integral_mul_const, U]
    · intro t ht x
      have hz := image_eq_zero_of_notMem_tsupport (f := deriv eta) (fun hx => ht (hsder hx))
      change Φ (w₀ (x,t)) * deriv eta t = 0
      rw [hz, mul_zero]
  have hQ_time : (∫ y, Q y ∂μ) = ∫ t in Ioo b T, eta t * (∫ x in D, V (x,t)) := by
    rw [integral_profile_eq_setIntegral hQ]
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hxt (x : PParabolic.Space n) : (x,t) ∈ univ ×ˢ Ioo b T := ⟨mem_univ x, ht⟩
      simp only [Q, W, H, e, f₀, g₀, w₀, J, indicator_of_mem (hxt _), real_inner_smul_right,
        ← integral_const_mul, V]
    · intro t ht x
      have hz := image_eq_zero_of_notMem_tsupport (f := eta) (fun hx => ht (hs hx))
      simp only [Q, W, e, hz, zero_smul, inner_zero_right]
  rw [hP_time, hQ_time] at hlim
  have hI₁ := hU.integral_prod_right.mul_bdd (g := deriv eta) hde.aestronglyMeasurable
    (Eventually.of_forall fun t => hC (mem_range_self t))
  have hI₂ := hV.integral_prod_right.bdd_mul (f := eta) heta.continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact heB t)
  have hneg : Integrable (fun t => -((∫ x in D, U (x,t)) * deriv eta t))
      (volume.restrict (Ioo b T)) := hI₁.neg
  change (∫ t in Ioo b T, (-(∫ x in D, U (x,t))) * deriv eta t +
    eta t * ∫ x in D, V (x,t)) ≤ 0
  simp only [neg_mul]
  rw [integral_add hneg hI₂, integral_neg]
  exact hlim

end Wiener.Necessity
