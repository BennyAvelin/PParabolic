/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.PastRepresentative
public import PParabolic.Coefficient.Wiener.Sufficiency.Difference
import PParabolic.Boundary.Necessity.PastRepresentativeOrder
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.ProfileTest
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.ProfileEnergy
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.LevelEnergy
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Linfty
import all PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Decay
import PParabolic.Coefficient.Wiener.Sufficiency.Interpolation
import PParabolic.Analysis.Iteration.DeGiorgiRecurrence
import PParabolic.Regularity.Moser.Singular.Exponents

/-!
Proves the truncated-difference energy inequality and decay of the squared excess.
An excess estimate and level iteration give difference smoothing for a nonnegative difference.
The smoothing bound holds pointwise when each profile agrees with its past representative.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
open PParabolic.FunctionSpaces.Evolution (Time timeMeasure)
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testTimeDerivative testSpatialGradient)
open PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (forwardDifferenceQuotient sourceTimeExtension sourceTimeExtension_memLp memLp_spatialMovingTimeAverage)
open PParabolic.Comparison.Internal
open PParabolic.Boundary.Internal.Necessity (movingProfileTestValue movingProfileTestGradient)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- A continuous time bound for a difference also bounds the two past representatives. -/
theorem pastRepresentativeTransfer
    (O : Set (Space n × ℝ)) (hO : IsOpen O) (u v : Space n × ℝ → ℝ)
    (B : ℝ → ℝ) (hAE : ∀ᵐ z ∂volume.restrict O, v z - u z ≤ B z.2)
    (hB : ∀ z ∈ O, ContinuousAt B z.2)
    (hu : ∀ z : O, PParabolic.pastEssLiminf O u z = (u z.val : EReal))
    (hv : ∀ z : O, PParabolic.pastEssLiminf O v z = (v z.val : EReal)) :
    ∀ z ∈ O, v z - u z ≤ B z.2 := by
  have hcont : ContinuousOn (fun z : Space n × ℝ => B z.2) O := by
    intro z hz
    exact ((hB z hz).comp continuous_snd.continuousAt).continuousWithinAt
  have horder := Boundary.Internal.Necessity.removal_past_representative_order
    O hO u v (fun z => B z.2) hAE hcont hu hv
  intro z hz
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using horder z hz)

private def averagedFlux (b T h : ℝ) (F : Space n × ℝ → HilbertVec n)
    (y : Space n × ℝ) : HilbertVec n :=
  HilbertVec.ofVec fun i => Analysis.Internal.movingTimeAverage h
    (fun t => sourceTimeExtension b T (fun z => F z i) (y.1,t)) y.2

section

variable (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)

attribute [local instance] timeDensityGraphNormedAddCommGroup timeDensityGraphNormedSpace

set_option maxHeartbeats 1500000 in
/-- The averaged residual has the same sign on the nonnegative zero-trace graph. -/
private theorem mixed_averaged_graph_residual_nonpos (hp : 2 < p.val)
    {b T h : ℝ} (hh : 0 < h) (hshort : b < T-h)
    {w : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    (hw : MemLp w p.q (cylinderMeasure D b T))
    (hw₂ : MemLp w 2 (cylinderMeasure D b T))
    (hF : MemLp F p.dual.q (cylinderMeasure D b T))
    (hres : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T),
      (∀ y, 0 ≤ ψ.val y) →
      (∫ y, -w y * testTimeDerivative ψ.val y +
        inner ℝ (F y) (testSpatialGradient ψ.val y) ∂cylinderMeasure D b T) ≤ 0) :
    let q := forwardDifferenceQuotient h (sourceTimeExtension b T w)
    let f := averagedFlux b T h F
    ∃ Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (timeMeasure b (T-h)),
    ∃ K : Lp (Lp (HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q (timeMeasure b (T-h)),
      (∀ᵐ t ∂timeMeasure b (T-h),
        (Q t : Space n → ℝ) =ᵐ[volume.restrict D] fun x => q (x,t.val)) ∧
      (∀ᵐ t ∂timeMeasure b (T-h),
        (K t : Space n → HilbertVec n) =ᵐ[volume.restrict D] fun x => f (x,t.val)) ∧
      MemLp f p.dual.q ((volume.restrict D).prod volume) ∧
      ∀ (Z : Time b (T-h) → zeroTraceL2Graph p hD) (hZ : MemLp Z p.q (timeMeasure b (T-h))),
        (∀ᵐ t ∂timeMeasure b (T-h), ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).val.2 x) →
        actualMixedGraphResidual p hD b (T-h) Q K (hZ.toLp Z) ≤ 0 := by
  dsimp only
  let q := forwardDifferenceQuotient h (sourceTimeExtension b T w)
  let f := averagedFlux b T h F
  have havg : MemLp q 2 ((volume.restrict D).prod volume) ∧
      MemLp f p.dual.q ((volume.restrict D).prod volume) ∧
      (∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b (T-h)),
        (∀ y, 0 ≤ φ.val y) → (∫ y, q y * φ.val y + inner ℝ (f y)
          (testSpatialGradient φ.val y) ∂(volume.restrict D).prod volume) ≤ 0) :=
    PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.mixed_flux_averaged_residual
      (p := p) (D := D) (a := b) (c := T) (h := h) (V := w) (F := F) hw hw₂ hF hres hh
  obtain ⟨hq, hf, hsmooth⟩ := havg
  have hle : cylinderMeasure D b (T-h) ≤ (volume.restrict D).prod (volume : Measure ℝ) :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hq' : MemLp q 2 (cylinderMeasure D b (T-h)) := hq.mono_measure hle
  have hf' : MemLp f p.dual.q (cylinderMeasure D b (T-h)) := hf.mono_measure hle
  have hclasses := @exists_mixed_coefficient_classes n p hp.le D b (T-h) q f hq' hf'
  obtain ⟨Q, K, hQs, hKs⟩ := hclasses
  refine ⟨Q, K, hQs, hKs, hf, ?_⟩
  intro Z hZ hZ0
  let R := actualMixedGraphResidual p hD b (T-h) Q K
  have htest (U : Lp (zeroTraceL2Graph p hD) p.q (timeMeasure b (T-h)))
      (hU : HasPositiveSmoothGraphRepresentative p hD b (T-h) U) : R U ≤ 0 := by
    obtain ⟨φ, hφ, hcφ, hsφ, hφ0, hUsections⟩ := hU
    have hpair := actualMixedGraphResidual_eq_raw_pairings p hD b (T-h) Q K U q f φ
      hQs hKs hUsections
    have hraw := integral_raw_mixed_pairing p D b (T-h) q f φ hq hf hφ hcφ hsφ
    exact (hpair.trans hraw).le.trans (hsmooth ⟨φ, hφ, hcφ, hsφ⟩ hφ0)
  have hseq : ∃ U : ℕ → Lp (zeroTraceL2Graph p hD) p.q (timeMeasure b (T-h)),
      (∀ j, HasPositiveSmoothGraphRepresentative p hD b (T-h) (U j)) ∧
      Tendsto U atTop (𝓝 (hZ.toLp Z)) :=
    @exists_positive_joint_graph_density n p D hD b (T-h) hshort Z hZ hZ0
  obtain ⟨U, hU, hlim⟩ := hseq
  exact isClosed_Iic.mem_of_tendsto ((R.continuous.tendsto (hZ.toLp Z)).comp hlim)
    (Eventually.of_forall fun j => htest (U j) (hU j))
private theorem averaged_flux_ae_eq_vector_average {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T h : ℝ)
    (f₀ : Space n × ℝ → HilbertVec n)
    (hf : MemLp ((univ ×ˢ Ioo b T).indicator
      f₀)
      p.dual.q ((volume.restrict D).prod volume)) :
    averagedFlux b T h f₀ =ᵐ[(volume.restrict D).prod volume]
      zeroExtendedAverageGradient b T h
        f₀ := by
  let f := (univ ×ˢ Ioo b T).indicator
    f₀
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
      (fun z => f₀ z i) (y.1,r)) y.2 = _
  congr 1
  funext r
  dsimp only [f]
  by_cases hr : (y.1,r) ∈ univ ×ˢ Ioo b T
  · rw [indicator_of_mem hr, indicator_of_mem hr]
  · rw [indicator_of_notMem hr, indicator_of_notMem hr]
    rfl

include hD in
/-- The averaged graph test yields the time primitive paired with the structural flux. -/
private theorem structural_moving_profile (hp : 2 < p.val)
    {b T h : ℝ} {w : Space n × ℝ → ℝ} {g f : Space n × ℝ → HilbertVec n}
    (hw : MemLp w p.q (cylinderMeasure D b T))
    (hw₂ : MemLp w 2 (cylinderMeasure D b T))
    (hg : MemLp g p.q (cylinderMeasure D b T))
    (hf : MemLp f p.dual.q (cylinderMeasure D b T))
    (hres : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T),
      (∀ y, 0 ≤ ψ.val y) → (∫ y, -w y * testTimeDerivative ψ.val y +
        inner ℝ (f y) (testSpatialGradient ψ.val y) ∂cylinderMeasure D b T) ≤ 0)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] z.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] z.toW1pFunction.grad)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧ (∫ x in D, (w (x,t))^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (F Φ : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) (hFnn : ∀ s, 0 ≤ s → 0 ≤ F s)
    (hΦ : ∀ s, HasDerivAt Φ (F s) s) (hΦ0 : Φ 0 = 0)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    {B : ℝ} (heB : ∀ t, |eta t| ≤ B) (heta0 : ∀ t, 0 ≤ eta t)
    (hh : 0 < h) (hshort : b < T-h) (hs : tsupport eta ⊆ Ioo b (T-h)) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ);
    -(∫ y, Φ (zeroExtendedAverageValue b T h w y) * deriv eta y.2 ∂μ) +
      (∫ y, inner ℝ (averagedFlux b T h f y)
        (movingProfileTestGradient b T h F eta w g y) ∂μ) ≤ 0 := by
  dsimp only
  let q := forwardDifferenceQuotient h (sourceTimeExtension b T w)
  let flux := averagedFlux b T h f
  let test := movingProfileTestValue b T h F eta w
  let grad := movingProfileTestGradient b T h F eta w g
  let wh := zeroExtendedAverageValue b T h w
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨Z, hZ, hZsec, hZpos⟩ := Wiener.Necessity.exists_moving_profile_graph p D hD b T
    w g hw hg htrace hL2 M hM F hF hF0 A hA hFnn eta heta.continuous hc heta0 h hh
  obtain ⟨Q, K, hQ, hK, hflux, hsign⟩ :=
    mixed_averaged_graph_residual_nonpos p hD hp hh hshort hw hw₂ hf hres
  have hU : ∀ᵐ t ∂timeMeasure b (T-h),
      (((hZ.toLp Z) t).val.2 : Space n → ℝ) =ᵐ[volume.restrict D] (fun x => test (x,t.val)) ∧
      (((hZ.toLp Z) t).val.1.val.snd : Space n → HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => grad (x,t.val)) := by
    filter_upwards [hZ.coeFn_toLp, hZsec] with t ht htsec
    rw [ht]
    exact htsec
  obtain ⟨hqi, hfi, hpair⟩ := actual_residual_eq_weak_sections p hD b (T-h)
    Q K (hZ.toLp Z) q test flux grad hQ hK hU
  have hsum := hpair.symm.le.trans (hsign Z hZ hZpos)
  rw [integral_add hqi hfi] at hsum
  have hsource : MemLp (sourceTimeExtension b T w) 2 μ := sourceTimeExtension_memLp w hw₂
  have htime := Wiener.Necessity.steklov_profile_primitive D hsource hh hF hF0 hA hΦ hΦ0
    heta hc heB hs
  have htimeEq : (∫ t : Time b (T-h), (∫ x in D, q (x,t.val) * test (x,t.val))
      ∂timeMeasure b (T-h)) =
    -(∫ t : Time b (T-h), (∫ x in D, Φ (wh (x,t.val)) * deriv eta t.val)
      ∂timeMeasure b (T-h)) := htime.2
  rw [htimeEq] at hsum
  have hGavg : MemLp (zeroExtendedAverageGradient b T h g) p.q μ :=
    memLp_vector_average _ p (memLp_zero_time_extension D b T p.q g hg) hh
  have hwh : MemLp wh 2 μ := memLp_two_raw_average _ hsource hh
  have hFgrad := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hwh.aestronglyMeasurable hGavg hF hA
  have hetaMem : MemLp (fun y : Space n × ℝ => eta y.2) ∞ μ :=
    memLp_top_of_bound (heta.continuous.comp continuous_snd).aestronglyMeasurable B
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact heB y.2)
  have hgrad : MemLp grad p.q μ := (hetaMem.smul hFgrad).ae_eq
    (Eventually.of_forall fun y => by
      change eta y.2 • (deriv F (wh y) • zeroExtendedAverageGradient b T h g y) = grad y
      rw [smul_smul]
      rfl)
  have hi := Analysis.Internal.integrable_dual_inner p hflux hgrad
  have hprim (t : ℝ) (ht : t ∉ Ioo b (T-h)) (x : Space n) :
      Φ (wh (x,t)) * deriv eta t = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := deriv eta)
      (fun hx => ht (hs (tsupport_deriv_subset hx))), mul_zero]
  have hfluxzero (t : ℝ) (ht : t ∉ Ioo b (T-h)) (x : Space n) :
      inner ℝ (flux (x,t)) (grad (x,t)) = 0 := by
    simp only [grad, movingProfileTestGradient,
      image_eq_zero_of_notMem_tsupport (f := eta) (fun hx => ht (hs hx)),
      zero_mul, zero_smul, inner_zero_right]
  change -(∫ y, Φ (wh y) * deriv eta y.2 ∂μ) + (∫ y, inner ℝ (flux y) (grad y) ∂μ) ≤ 0
  have hti : Integrable (fun y => Φ (wh y) * deriv eta y.2) μ := htime.1
  have hfi' : Integrable (fun y => inner ℝ (flux y) (grad y)) μ := hi
  rw [Wiener.Necessity.integral_profile_eq_setIntegral hti hprim,
      Wiener.Necessity.integral_profile_eq_setIntegral hfi' hfluxzero]
  rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
      (fun t => ∫ x in D, Φ (wh (x,t)) * deriv eta t),
    FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp
      (fun t => ∫ x in D, inner ℝ (flux (x,t)) (grad (x,t)))] at hsum
  exact hsum

include hD in
/-- Strong convergence of the averages removes the Steklov width for a smooth profile. -/
private theorem structural_smooth_profile (hp : 2 < p.val)
    {b T : ℝ} (hbt : b < T) {w : Space n × ℝ → ℝ} {g f : Space n × ℝ → HilbertVec n}
    (hwu : MemLp w p.q (cylinderMeasure D b T))
    (hw₂ : MemLp w 2 (cylinderMeasure D b T))
    (hgu : MemLp g p.q (cylinderMeasure D b T))
    (hfu : MemLp f p.dual.q (cylinderMeasure D b T))
    (hres : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T),
      (∀ y, 0 ≤ ψ.val y) → (∫ y, -w y * testTimeDerivative ψ.val y +
        inner ℝ (f y) (testSpatialGradient ψ.val y) ∂cylinderMeasure D b T) ≤ 0)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] z.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] z.toW1pFunction.grad)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧ (∫ x in D, (w (x,t))^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (F Φ : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) (hFnn : ∀ s, 0 ≤ s → 0 ≤ F s)
    (hΦ : ∀ s, HasDerivAt Φ (F s) s) (hΦ0 : Φ 0 = 0)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
    -(∫ y, Φ (w y) * deriv eta y.2 ∂cylinderMeasure D b T) +
      (∫ y, eta y.2 * (deriv F (w y) * inner ℝ (f y) (g y))
        ∂cylinderMeasure D b T) ≤ 0 := by
  obtain ⟨margin, B, hmargin, _, heB, hwindow⟩ :=
    compact_time_test_margin hbt heta.continuous hc hs
  let d := min margin ((T - b) / 2)
  let s := fun j : ℕ => d / ((j + 2 : ℕ) : ℝ)
  have hd : 0 < d := lt_min hmargin (by linarith only [hbt])
  have hsp (j : ℕ) : 0 < s j := div_pos hd (by positivity)
  have hsd (j : ℕ) : s j < d := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ))).mpr
    have hj : (1 : ℝ) < ((j + 2 : ℕ) : ℝ) := by norm_cast; omega
    exact (lt_mul_iff_one_lt_right hd).mpr hj
  have hst : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 2)
  have hwin (j : ℕ) : tsupport eta ⊆ Ioo b (T - s j) :=
    hwindow (s j) (hsp j) ((hsd j).trans_le (min_le_left _ _))
  let p₂ : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hp₂ : p₂.q = 2 := by norm_num [p₂, PParabolic.Exponent.q]
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let J : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioo b T
  let w₀ := J.indicator w
  let g₀ := J.indicator g
  let f₀ := J.indicator f
  let ws := fun j => zeroExtendedAverageValue b T (s j) w
  let gs := fun j => zeroExtendedAverageGradient b T (s j) g
  let fs := fun j => zeroExtendedAverageGradient b T (s j) f
  have hw₀₂ : MemLp w₀ 2 μ := memLp_zero_time_extension D b T 2 w hw₂
  have hw₀ : MemLp w₀ p.q μ := memLp_zero_time_extension D b T p.q w hwu
  have hg₀ : MemLp g₀ p.q μ := memLp_zero_time_extension D b T p.q g hgu
  have hf₀ : MemLp f₀ p.dual.q μ := memLp_zero_time_extension D b T p.dual.q f hfu
  have hws₂ (j : ℕ) : MemLp (ws j) 2 μ := memLp_two_raw_average _ hw₀₂ (hsp j)
  have hws (j : ℕ) : MemLp (ws j) p.q μ := memLp_spatialMovingTimeAverage _ p hw₀ (hsp j)
  have hgs (j : ℕ) : MemLp (gs j) p.q μ := memLp_vector_average _ p hg₀ (hsp j)
  have hfs (j : ℕ) : MemLp (fs j) p.dual.q μ := memLp_vector_average _ p.dual hf₀ (hsp j)
  have hwt₂ : Tendsto (fun j => eLpNorm (ws j - w₀) 2 μ) atTop (𝓝 0) := by
    have hw₂' : MemLp w p₂.q (cylinderMeasure D b T) := by rw [hp₂]; exact hw₂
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
  have hquad := Wiener.Necessity.norm_profile_primitive_le hF.continuous hlinear hΦ hΦ0
  have hde : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hde.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have hdeB : ∀ᵐ y ∂μ, ‖de y‖ ≤ C := Eventually.of_forall fun y => hC (mem_range_self y.2)
  have hC0 := (norm_nonneg (deriv eta 0)).trans (hC (mem_range_self 0))
  have hdem : AEStronglyMeasurable de μ := (hde.comp continuous_snd).aestronglyMeasurable
  obtain ⟨σ, hσ, hprim⟩ := Wiener.Necessity.exists_tendsto_profile_primitive_integral hws₂ hw₀₂ hwt₂
    hΦc hquad (by positivity) hdem hdeB hC0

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
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hWs j).sub hW).aestronglyMeasurable
      filter_upwards with y
      change ‖e y • Hs j y - e y • H y‖ ≤ B * ‖Hs j y - H y‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (heB y.2) (norm_nonneg _)
    have hmajor := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hHt
      (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hmajor) (fun _ => zero_le) hbound
  have hflux := Wiener.Necessity.tendsto_integral_profile_flux p hfs hf₀ hWs hW hft hWt

  have hlim : -(∫ y, P y ∂μ) + (∫ y, Q y ∂μ) ≤ 0 := by
    apply le_of_tendsto (hprim.neg.add (hflux.comp hσ))
    apply Eventually.of_forall
    intro k
    let j := σ k
    have hj := structural_moving_profile p hD hp hwu hw₂ hgu hfu hres htrace hL2
      hbounded F Φ hF hF0 A hA hFnn hΦ hΦ0 eta heta hc heB heta0 (hsp j)
      (by have := (hsd j).trans_le (min_le_right _ _)
          linarith only [this, hbt]) (hwin j)
    have hR_eq :
        (fun y => inner ℝ (averagedFlux b T (s j) f y)
          (movingProfileTestGradient b T (s j) F eta w g y)) =ᵐ[μ] Qs j := by
      filter_upwards [averaged_flux_ae_eq_vector_average p D b T (s j) f hf₀] with y hy
      change inner ℝ (averagedFlux b T (s j) f y)
        ((eta y.2 * deriv F (ws j y)) • gs j y) =
        inner ℝ (fs j y) (eta y.2 • (deriv F (ws j y) • gs j y))
      rw [hy, smul_smul]
    change -(∫ y, Ps j y ∂μ) + (∫ y, Qs j y ∂μ) ≤ 0
    rw [← integral_congr_ae hR_eq]
    exact hj
  have heq : cylinderMeasure D b T = μ.restrict J := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) = _
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) =
      ((volume.restrict D).prod volume).restrict (univ ×ˢ Ioo b T)
    rw [← Measure.prod_restrict (s := (univ : Set (Space n))) (t := Ioo b T),
      Measure.restrict_univ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (f := P),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (f := Q), ← heq] at hlim
  · have hJ : ∀ᵐ y ∂cylinderMeasure D b T, y ∈ J := heq ▸ ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)
    have hP_eq : P =ᵐ[cylinderMeasure D b T] fun y => Φ (w y) * deriv eta y.2 :=
      hJ.mono fun y hy => by simp only [P, w₀, indicator_of_mem hy, de]
    have hQ_eq : Q =ᵐ[cylinderMeasure D b T] fun y => eta y.2 *
        (deriv F (w y) * inner ℝ (f y) (g y)) :=
      hJ.mono fun y hy => by
        simp only [Q, W, H, e, f₀, g₀, w₀, indicator_of_mem hy, real_inner_smul_right]
    rwa [integral_congr_ae hP_eq, integral_congr_ae hQ_eq] at hlim
  · intro y hy
    simp only [Q, W, H, g₀, indicator_of_notMem hy, smul_zero, inner_zero_right]
  · intro y hy
    simp only [P, w₀, indicator_of_notMem hy, hΦ0, zero_mul]

end

open PParabolic.FunctionSpaces.Internal.SobolevTruncation

/-- The upper transition ends at `k + ε`, so the limiting derivative vanishes there. -/
private def smoothBand (k ε δ s : ℝ) : ℝ :=
  gStep k δ s * (1 - gStep (k + ε - 2 * δ) δ s) / ε

private theorem smooth_band_continuous (k ε δ : ℝ) : Continuous (smoothBand k ε δ) :=
  ((gStep_continuous k δ).mul
    (continuous_const.sub (gStep_continuous (k + ε - 2 * δ) δ))).div_const ε

private theorem smooth_band_bounds (k ε δ s : ℝ) (hε : 0 < ε) :
    0 ≤ smoothBand k ε δ s ∧ smoothBand k ε δ s ≤ 1 / ε := by
  have h₀ := sub_nonneg.mpr (gStep_le_one (k + ε - 2 * δ) δ s)
  have h₁ := sub_le_self (1 : ℝ) (gStep_nonneg (k + ε - 2 * δ) δ s)
  refine ⟨div_nonneg (mul_nonneg (gStep_nonneg k δ s) h₀) hε.le, ?_⟩
  apply div_le_div_of_nonneg_right _ hε.le
  calc
    _ ≤ 1 * 1 := mul_le_mul (gStep_le_one k δ s) h₁ h₀ zero_le_one
    _ = _ := one_mul 1

private theorem tendsto_smooth_band {k ε : ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ j, 0 < δ j) (s : ℝ) :
    Tendsto (fun j => smoothBand k ε (δ j) s) atTop
      (𝓝 (if k < s ∧ s < k + ε then 1 / ε else 0)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  by_cases hs : k < s ∧ s < k + ε
  · have hsmall := (tendsto_order.1 hδ).2 (min ((s - k) / 2) (k + ε - s))
      (lt_min (div_pos (sub_pos.mpr hs.1) (by norm_num)) (sub_pos.mpr hs.2))
    filter_upwards [hsmall] with j hj
    have hl := (lt_min_iff.mp hj).1
    have hr := (lt_min_iff.mp hj).2
    rw [if_pos hs, smoothBand,
      gStep_eq_one (hδpos j) (by linarith only [hl]),
      gStep_eq_zero (hδpos j) (show s ≤ k + ε - 2 * δ j + δ j by linarith only [hr])]
    simp only [sub_zero, one_mul]
  · apply Eventually.of_forall
    intro j
    change (if k < s ∧ s < k + ε then 1 / ε else 0) = smoothBand k ε (δ j) s
    rw [if_neg hs, smoothBand]
    by_cases hks : k < s
    · have hupper : k + ε ≤ s := le_of_not_gt fun h => hs ⟨hks, h⟩
      rw [gStep_eq_one (hδpos j)
        (show k + ε - 2 * δ j + 2 * δ j ≤ s by linarith only [hupper])]
      simp only [sub_self, mul_zero, zero_div]
    · rw [gStep_eq_zero (hδpos j) ((le_of_not_gt hks).trans (le_add_of_nonneg_right (hδpos j).le))]
      simp only [zero_mul, zero_div]

open PParabolic.Equation.Internal.LocalEnergy.Weak
  (cappedPositivePart cappedPositiveEnergy cappedPositiveEnergy_hasDerivAt
   cappedPositiveEnergy_eq_zero_of_nonpos cappedPositiveEnergy_eq_quadratic
   cappedPositiveEnergy_eq_linear)

private def profileWidth (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem profile_width_pos (j : ℕ) : 0 < profileWidth j := by
  unfold profileWidth
  positivity

private theorem profile_width_tendsto : Tendsto profileWidth atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

private def primitive (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, F r

private theorem primitive_hasDerivAt {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) :
    HasDerivAt (primitive F) (F s) s :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt

private theorem primitive_contDiff {F : ℝ → ℝ} (hF : Continuous F) :
    ContDiff ℝ 1 (primitive F) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun s => (primitive_hasDerivAt hF s).differentiableAt,
      (show deriv (primitive F) = F from funext fun s => (primitive_hasDerivAt hF s).deriv).symm ▸ hF⟩

private theorem primitive_zero (F : ℝ → ℝ) : primitive F 0 = 0 :=
  intervalIntegral.integral_same

private theorem primitive_nonneg {F : ℝ → ℝ} (hF : ∀ s, 0 ≤ F s)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ primitive F s :=
  intervalIntegral.integral_nonneg hs (fun r _ => hF r)

private theorem primitive_bound {F : ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ s, ‖F s‖ ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    ‖primitive F s‖ ≤ C * s := by
  calc
    _ ≤ ∫ r in (0 : ℝ)..s, ‖F r‖ := intervalIntegral.norm_integral_le_integral_norm hs
    _ ≤ ∫ _ in (0 : ℝ)..s, C := intervalIntegral.integral_mono_on hs
      (hF.norm.intervalIntegrable _ _) (intervalIntegrable_const) (fun r _ => hC r)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

private theorem integral_above {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) :
    (∫ r in (0 : ℝ)..s, if k < r then (1 : ℝ) else 0) = max (s - k) 0 := by
  rw [intervalIntegral.integral_of_le hs]
  change (∫ r in Ioc 0 s, (Ioi k).indicator (fun _ => (1 : ℝ)) r) = _
  rw [setIntegral_indicator measurableSet_Ioi]
  by_cases hks : k ≤ s
  · have hset : Ioc 0 s ∩ Ioi k = Ioc k s := by
      ext r
      exact ⟨fun hr => ⟨hr.2, hr.1.2⟩, fun hr => ⟨⟨hk.trans_lt hr.1, hr.2⟩, hr.1⟩⟩
    rw [hset, ← intervalIntegral.integral_of_le hks, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, max_eq_left (sub_nonneg.mpr hks)]
  · have hks := lt_of_not_ge hks
    have hset : Ioc 0 s ∩ Ioi k = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun r hr => (not_lt_of_ge (hr.1.2.trans hks.le)) hr.2
    rw [hset, setIntegral_empty, max_eq_right (sub_nonpos.mpr hks.le)]

private theorem intervalIntegrable_above (k s : ℝ) :
    IntervalIntegrable (fun r => if k < r then (1 : ℝ) else 0) volume 0 s := by
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
  · exact (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
  · exact Eventually.of_forall fun r => by dsimp only; split <;> simp

private theorem integral_band {k ε s : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) (hs : 0 ≤ s) :
    (∫ r in (0 : ℝ)..s, if k < r ∧ r < k + ε then 1 / ε else 0) =
      cappedPositivePart ε (s-k) / ε := by
  calc
    _ = ∫ r in (0 : ℝ)..s,
        ((if k < r then (1 : ℝ) else 0) - (if k + ε < r then 1 else 0)) / ε := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(show ∀ᵐ r : ℝ ∂volume, r ≠ k+ε from ae_iff.mpr (by simp))] with r hr _
      by_cases hkr : k < r
      · rcases lt_or_gt_of_ne hr with hlow | hhigh
        · simp only [hkr, hlow, true_and, if_true, not_lt_of_ge hlow.le, if_false, sub_zero]
        · simp only [hkr, hhigh, not_lt_of_ge hhigh.le, and_false, if_false, if_true, sub_self, zero_div]
      · have hu : ¬ k + ε < r := not_lt_of_ge ((le_of_not_gt hkr).trans (le_add_of_nonneg_right hε.le))
        simp only [hkr, hu, false_and, if_false, sub_self, zero_div]
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (intervalIntegrable_above k s) (intervalIntegrable_above (k + ε) s),
        integral_above hk hs, integral_above (add_nonneg hk hε.le) hs]
      congr 1
      unfold cappedPositivePart
      rcases le_or_gt s k with h | h
      · have h' : s - (k + ε) ≤ 0 := by linarith only [h, hε]
        rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h', sub_zero, min_eq_right hε.le]
      · rw [max_eq_left (sub_nonneg.mpr h.le)]
        rcases le_or_gt s (k + ε) with h' | h'
        · rw [max_eq_right (sub_nonpos.mpr h'), sub_zero, min_eq_right (by linarith only [h'])]
        · rw [max_eq_left (sub_nonneg.mpr h'.le), min_eq_left (by linarith only [h'])]
          ring

private theorem tendsto_band_profile {k ε s : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) (hs : 0 ≤ s) :
    Tendsto (fun j => primitive (smoothBand k ε (profileWidth j)) s) atTop
      (𝓝 (cappedPositivePart ε (s-k) / ε)) := by
  rw [← integral_band hk hε hs]
  simp only [primitive, intervalIntegral.integral_of_le hs]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 / ε)
    (fun j => (smooth_band_continuous k ε _).aestronglyMeasurable)
    (intervalIntegrable_const (c := 1 / ε)).1
    (fun j => Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => ?_)
  · obtain ⟨hn, hu⟩ := smooth_band_bounds k ε (profileWidth j) r hε
    rwa [Real.norm_of_nonneg hn]
  · exact tendsto_smooth_band profile_width_tendsto profile_width_pos r

private theorem tendsto_band_primitive {k ε s : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) (hs : 0 ≤ s) :
    Tendsto (fun j => primitive (primitive (smoothBand k ε (profileWidth j))) s) atTop
      (𝓝 (cappedPositiveEnergy ε (s-k) / ε)) := by
  have hc : Continuous (fun r => cappedPositivePart ε (r-k) / ε) :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz ε).continuous.comp
      (continuous_id.sub continuous_const)).div_const ε
  have hd (r : ℝ) : HasDerivAt (fun r => cappedPositiveEnergy ε (r-k) / ε)
      (cappedPositivePart ε (r-k) / ε) r := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((cappedPositiveEnergy_hasDerivAt ε (r-k)).comp r
        ((hasDerivAt_id r).sub_const k)).div_const ε
  have htarget := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := s) (fun r _ => hd r) (hc.intervalIntegrable 0 s)
  simp only [zero_sub, cappedPositiveEnergy_eq_zero_of_nonpos hε.le (neg_nonpos.mpr hk),
    zero_div, sub_zero] at htarget
  rw [← htarget]
  simp only [primitive, intervalIntegral.integral_of_le hs]
  refine tendsto_integral_of_dominated_convergence (fun r => (1 / ε) * r)
    (fun j => ((primitive_contDiff (smooth_band_continuous k ε _)).continuous.aestronglyMeasurable))
    (((continuous_const (y := 1 / ε)).mul continuous_id).intervalIntegrable 0 s).1
    (fun j => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact primitive_bound (smooth_band_continuous k ε _)
      (fun z => by
        obtain ⟨hn, hu⟩ := smooth_band_bounds k ε (profileWidth j) z hε
        rwa [Real.norm_of_nonneg hn]) hr.1.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact tendsto_band_profile hk hε hr.1.le

section

variable (p : Exponent) {D : Set (Space n)}

/-- Dominated convergence for the two terms in a time-tested truncation inequality. -/
private theorem truncation_profile_limit {b T : ℝ} {w L Ψ : Space n × ℝ → ℝ}
    {f g : Space n × ℝ → HilbertVec n}
    (hw : MemLp w 2 (cylinderMeasure D b T)) (hf : MemLp f p.dual.q (cylinderMeasure D b T))
    (hg : MemLp g p.q (cylinderMeasure D b T))
    {F : ℕ → ℝ → ℝ} (hF : ∀ j, ContDiff ℝ 1 (F j)) (hF0 : ∀ j, F j 0 = 0)
    {C : ℝ} (hC : ∀ j r, |deriv (F j) r| ≤ C)
    (hΨ : ∀ᵐ y ∂cylinderMeasure D b T,
      Tendsto (fun j => primitive (F j) (w y)) atTop (𝓝 (Ψ y)))
    (hL : ∀ᵐ y ∂cylinderMeasure D b T,
      Tendsto (fun j => deriv (F j) (w y)) atTop (𝓝 (L y)))
    {eta : ℝ → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hineq : ∀ j,
      -(∫ y, primitive (F j) (w y) * deriv eta y.2 ∂cylinderMeasure D b T) +
      (∫ y, eta y.2 * (deriv (F j) (w y) * inner ℝ (f y) (g y))
        ∂cylinderMeasure D b T) ≤ 0) :
    (∫ t in Ioo b T, -(∫ x in D, Ψ (x,t)) * deriv eta t +
      eta t * (∫ x in D, L (x,t) * inner ℝ (f (x,t)) (g (x,t)))) ≤ 0 := by
  let μ := volume.restrict D
  let ν := (volume : Measure ℝ).restrict (Ioo b T)
  let R := fun y => inner ℝ (f y) (g y)
  let U := fun j y => primitive (F j) (w y)
  let V := fun j y => deriv (F j) (w y) * R y
  let V₀ := fun y => L y * R y
  have hR : Integrable R (μ.prod ν) := Analysis.Internal.integrable_dual_inner p hf hg
  have hC0 := (abs_nonneg _).trans (hC 0 0)
  have hU (j : ℕ) : AEStronglyMeasurable (U j) (μ.prod ν) :=
    (primitive_contDiff (hF j).continuous).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hV (j : ℕ) : AEStronglyMeasurable (V j) (μ.prod ν) :=
    (((hF j).continuous_deriv (by norm_num)).comp_aestronglyMeasurable hw.aestronglyMeasurable).mul hR.1
  have hUb (j : ℕ) (y : Space n × ℝ) : ‖U j y‖ ≤ (C/2) * (w y)^2 := by
    have hlinear (s : ℝ) : ‖F j s‖ ≤ C * ‖s‖ := by
      have hl := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (hF j) (hC j)
      simpa only [hF0 j, dist_eq_norm, sub_zero, Real.coe_toNNReal _ hC0] using hl.dist_le_mul s 0
    exact Wiener.Necessity.norm_profile_primitive_le (hF j).continuous hlinear
      (primitive_hasDerivAt (hF j).continuous) (primitive_zero _) (w y)
  have hVb (j : ℕ) (y : Space n × ℝ) : ‖V j y‖ ≤ C * ‖R y‖ := by
    change ‖deriv (F j) (w y) * R y‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC j _) (norm_nonneg _)
  have hUdom : Integrable (fun y => (C/2) * (w y)^2) (μ.prod ν) :=
    hw.integrable_sq.const_mul _
  have hVdom : Integrable (fun y => C * ‖R y‖) (μ.prod ν) := hR.norm.const_mul _
  have hVt : ∀ᵐ y ∂μ.prod ν, Tendsto (fun j => V j y) atTop (𝓝 (V₀ y)) :=
    hL.mono fun y hy => hy.mul_const (R y)
  have hUi : Integrable Ψ (μ.prod ν) :=
    hUdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop hU hΨ)
      (hΨ.mono fun y hy => le_of_tendsto hy.norm (Eventually.of_forall fun j => hUb j y))
  have hVi : Integrable V₀ (μ.prod ν) :=
    hVdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop hV hVt)
      (hVt.mono fun y hy => le_of_tendsto hy.norm (Eventually.of_forall fun j => hVb j y))
  have hde : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  have hUt := PParabolic.Boundary.Internal.Necessity.tendsto_level_slice_integral hU hUi hUdom
    (fun j => Eventually.of_forall (hUb j)) hΨ hde hc.deriv
  have hVt' := PParabolic.Boundary.Internal.Necessity.tendsto_level_slice_integral hV hVi hVdom
    (fun j => Eventually.of_forall (hVb j)) hVt heta.continuous hc
  have hS (j : ℕ) :
      -(∫ t, (∫ x, U j (x,t) ∂μ) * deriv eta t ∂ν) +
      (∫ t, (∫ x, V j (x,t) ∂μ) * eta t ∂ν) ≤ 0 := by
    have hj := hineq j
    obtain ⟨B, hB⟩ := hde.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
    obtain ⟨M, hM⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hiU := (hUdom.mono' (hU j) (Eventually.of_forall (hUb j))).mul_bdd
      (hde.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun y => hB (mem_range_self y.2))
    have hiV := (hVdom.mono' (hV j) (Eventually.of_forall (hVb j))).mul_bdd
      (heta.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun y => hM (mem_range_self y.2))
    change -(∫ y, U j y * deriv eta y.2 ∂μ.prod ν) +
      (∫ y, eta y.2 * V j y ∂μ.prod ν) ≤ 0 at hj
    have hcomm : (fun y : Space n × ℝ => eta y.2 * V j y) = fun y => V j y * eta y.2 :=
      funext fun _ => mul_comm _ _
    rw [hcomm] at hj
    change Integrable (fun y => U j y * deriv eta y.2) (μ.prod ν) at hiU
    change Integrable (fun y => V j y * eta y.2) (μ.prod ν) at hiV
    rw [integral_prod_symm _ hiU, integral_prod_symm _ hiV] at hj
    simpa only [integral_mul_const] using hj
  have hlim := le_of_tendsto (hUt.neg.add hVt') (Eventually.of_forall hS)
  obtain ⟨B, hB⟩ := hde.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  obtain ⟨M, hM⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hI₁ := (hUi.integral_prod_right.mul_bdd hde.aestronglyMeasurable
    (Eventually.of_forall fun t => hB (mem_range_self t))).neg
  have hI₂ := hVi.integral_prod_right.mul_bdd heta.continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => hM (mem_range_self t))
  change (∫ t, -(∫ x, Ψ (x,t) ∂μ) * deriv eta t +
    eta t * (∫ x, V₀ (x,t) ∂μ) ∂ν) ≤ 0
  simp_rw [neg_mul, mul_comm (eta _) (∫ x, V₀ (x,_) ∂μ)]
  change Integrable (fun t => -((∫ x, Ψ (x,t) ∂μ) * deriv eta t)) ν at hI₁
  rw [integral_add hI₁ hI₂]
  rw [← integral_neg] at hlim
  exact hlim

end

set_option linter.unusedVariables false in
/-- The capped sign and positive excess are admissible tests after time regularization
in the proof of `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Coefficient.Internal.truncationTestAdmissibility (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] :
    ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ)
      (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (k : ℝ) (hk : 0 ≤ k) (ε : ℝ) (hε : 0 < ε),
      let g := differenceExcess u v k
      let I := fun t => ∫ x in D, (g (x,t)) ^ 2
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
        tsupport η ⊆ Ioo b T → (∀ t, 0 ≤ η t) →
        let G := fun z => A z (Gv z) - A z (Gu z)
        let Pε := fun z => if g z ≤ ε then (g z)^2 / (2 * ε) else g z - ε / 2
        (∫ t in Ioo b T, -(∫ x in D, Pε (x,t)) * deriv (η : ℝ → ℝ) t +
          (η : ℝ → ℝ) t * (∫ x in D, if g (x,t) < ε then
            inner ℝ (G (x,t)) (differenceExcessGradient u v Gu Gv k (x,t)) / ε else 0)) ≤ 0 ∧
        (∫ t in Ioo b T, -(I t / 2) * deriv (η : ℝ → ℝ) t +
          (η : ℝ → ℝ) t * (∫ x in D,
            inner ℝ (G (x,t)) (differenceExcessGradient u v Gu Gv k (x,t)))) ≤ 0 := by
  intro D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak k hk ε hε
  dsimp only
  intro η hη hc hs hη0
  let w := fun z => v z - u z
  let K := fun z => Gv z - Gu z
  let G := fun z => A z (Gv z) - A z (Gu z)
  let μ := cylinderMeasure D b T
  have hμ : μ = volume.restrict (spaceTimeCylinder D b T) := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) = _
    rw [Measure.prod_restrict]
    rfl
  have hμle : μ ≤ volume := hμ ▸ Measure.restrict_le_self
  have hwu : MemLp w p.q μ := hv.value_memLp.sub hu.value_memLp
  have hK : MemLp K p.q μ := hv.gradient_memLp.sub hu.gradient_memLp
  have hG : MemLp G p.dual.q μ := (memLp_flux p (ν := ν) (Λ := Λ) A hμle hv.gradient_memLp).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμle hu.gradient_memLp)
  have hL2abs : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ B := by
    simpa only [sq_abs] using hL2
  obtain ⟨hu₂, hv₂⟩ :=
    Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2abs
  have hw₂ : MemLp w 2 μ := hv₂.sub hu₂
  have hwL2 := difference_uniform_slice_square_bound D b T u v hL2abs
  have hwBound : ∃ B : ℝ, ∀ᵐ y ∂μ, 0 ≤ w y ∧ w y ≤ B := hμ ▸ hw
  have hw0 : ∀ᵐ y ∂μ, 0 ≤ w y := hwBound.choose_spec.mono fun _ hy => hy.1
  have hwTrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ z : FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] z.toW1pFunction.toFun ∧
      (fun x i => K (x,t) i) =ᵐ[volume.restrict D] z.toW1pFunction.grad := by
    obtain ⟨W, _, hW⟩ := htr
    filter_upwards [hW] with t ht
    obtain ⟨z, hz, hzG⟩ := (FunctionSpaces.Internal.memSobolevZero_iff p hD
      (fun x => w (x,t)) (fun x => K (x,t))).mpr ⟨W t, ht.1, ht.2⟩
    exact ⟨z, hz, hzG.mono fun x hx => congrArg (fun q : HilbertVec n => fun i => q i) hx⟩
  have hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T),
      (∀ y, 0 ≤ φ.val y) → (∫ y, -w y * testTimeDerivative φ.val y +
        inner ℝ (G y) (testSpatialGradient φ.val y) ∂μ) ≤ 0 := by
    intro φ hφ
    have h := hweak φ hφ
    have he (y : Space n × ℝ) : differenceResidual A u v Gu Gv φ.val y =
        -w y * testTimeDerivative φ.val y + inner ℝ (G y) (testSpatialGradient φ.val y) := by
      simp only [differenceResidual, weakIntegrand, w, G, inner_sub_left]
      ring
    simp only [he, Pi.zero_apply, zero_mul, integral_zero] at h
    rw [hμ]
    exact h
  have hsmooth (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
      (C : ℝ) (hC : ∀ s, |deriv F s| ≤ C) (hFn : ∀ s, 0 ≤ s → 0 ≤ F s) :=
    structural_smooth_profile p hD hp₂ hbt hwu hw₂ hK hG hres hwTrace hwL2 hwBound F (primitive F)
      hF hF0 C hC hFn (primitive_hasDerivAt hF.continuous) (primitive_zero F) η hη hc hs hη0
  let E := differenceExcess u v k
  let J := differenceExcessGradient u v Gu Gv k
  let capEnergy := fun z => cappedPositiveEnergy ε (w z - k) / ε
  let band := fun z => if k < w z ∧ w z < k + ε then 1 / ε else 0
  have hcapEnergy (z : Space n × ℝ) : capEnergy z =
      if E z ≤ ε then (E z)^2 / (2 * ε) else E z - ε / 2 := by
    change cappedPositiveEnergy ε (w z - k) / ε = _
    by_cases hz : E z ≤ ε
    · have hq : w z - k ≤ ε := (le_max_left _ _).trans hz
      rw [if_pos hz, cappedPositiveEnergy_eq_quadratic hε.le hq]
      change (E z)^2 / 2 / ε = _
      rw [div_div]
    · have hq := (lt_of_not_ge hz)
      have hq' : 0 ≤ w z - k := by
        by_contra hn
        have hzero : E z = 0 := max_eq_right (le_of_not_ge hn)
        rw [hzero] at hq
        exact (lt_asymm hε hq)
      have he : E z = w z - k := max_eq_left hq'
      rw [if_neg hz, cappedPositiveEnergy_eq_linear hε.le (he ▸ hq.le), he]
      field_simp [hε.ne']
  have hcapFlux (z : Space n × ℝ) : band z * inner ℝ (G z) (K z) =
      if E z < ε then inner ℝ (G z) (J z) / ε else 0 := by
    change (if k < w z ∧ w z < k + ε then 1 / ε else 0) * inner ℝ (G z) (K z) =
      if E z < ε then inner ℝ (G z) (if k < w z then K z else 0) / ε else 0
    by_cases hz : k < w z
    · have he : E z = w z - k := max_eq_left (sub_nonneg.mpr hz.le)
      have hab : E z < ε ↔ w z < k + ε := by
        rw [he]
        constructor <;> intro hh <;> linarith only [hh]
      simp only [hz, true_and, hab, if_true]
      split
      · ring
      · rw [zero_mul]
    · simp only [hz, false_and, if_false, zero_mul, inner_zero_right, zero_div, ite_self]
  let capProfile := fun j => primitive (smoothBand k ε (profileWidth j))
  have hcapC (j : ℕ) : ContDiff ℝ 1 (capProfile j) :=
    primitive_contDiff (smooth_band_continuous k ε _)
  have hcapDer (j : ℕ) (s : ℝ) : deriv (capProfile j) s = smoothBand k ε (profileWidth j) s :=
    (primitive_hasDerivAt (smooth_band_continuous k ε _) s).deriv
  have hcapB (j : ℕ) (s : ℝ) : |deriv (capProfile j) s| ≤ 1 / ε := by
    rw [hcapDer, abs_of_nonneg (smooth_band_bounds k ε _ s hε).1]
    exact (smooth_band_bounds k ε _ s hε).2
  have hcap := truncation_profile_limit p hw₂ hG hK hcapC (fun _ => primitive_zero _)
    hcapB (Ψ := capEnergy) (L := band)
    (hw0.mono fun _ hy => tendsto_band_primitive hk hε hy)
    (Eventually.of_forall fun z => by
      simp only [hcapDer]
      exact tendsto_smooth_band profile_width_tendsto profile_width_pos (w z))
    hη hc (fun j => hsmooth _ (hcapC j) (primitive_zero _) (1/ε) (hcapB j)
      (fun _ hs => primitive_nonneg (fun s => (smooth_band_bounds k ε _ s hε).1) hs))
  let levelProfile := fun j => centeredApprox k (profileWidth j)
  let levelEnergy := fun z => (E z)^2 / 2
  let levelSlope := fun z : Space n × ℝ => if k < w z then (1 : ℝ) else 0
  have hlevelC (j : ℕ) : ContDiff ℝ 1 (levelProfile j) := centeredApprox_contDiff k _
  have hlevelB (j : ℕ) (s : ℝ) : |deriv (levelProfile j) s| ≤ 1 :=
    abs_deriv_centeredApprox_le k _ s
  have hlevel := truncation_profile_limit p hw₂ hG hK hlevelC (fun _ => centeredApprox_zero k _)
    hlevelB (Ψ := levelEnergy) (L := levelSlope)
    (hw0.mono fun _ hy => PParabolic.Boundary.Internal.Necessity.tendsto_level_primitive hk hy)
    (Eventually.of_forall fun y => by
      simp only [levelProfile, deriv_centeredApprox]
      exact tendsto_gStep profile_width_pos profile_width_tendsto (w y))
    hη hc (fun j => hsmooth _ (hlevelC j) (centeredApprox_zero k _) 1 (hlevelB j)
      (fun s hs => by
        have hdi := (hlevelC j).differentiable (by norm_num)
        have hmono : Monotone (levelProfile j) :=
          monotone_of_deriv_nonneg hdi fun r => by
            rw [show deriv (levelProfile j) r = gStep k (profileWidth j) r from deriv_centeredApprox _ _ _]
            exact gStep_nonneg _ _ _
        exact (centeredApprox_zero k (profileWidth j)).symm.trans_le (hmono hs)))
  have hlevelFlux (z : Space n × ℝ) : levelSlope z * inner ℝ (G z) (K z) =
      inner ℝ (G z) (J z) := by
    change (if k < w z then (1 : ℝ) else 0) * inner ℝ (G z) (K z) =
      inner ℝ (G z) (if k < w z then K z else 0)
    split <;> simp only [one_mul, zero_mul, inner_zero_right]
  constructor
  · simpa only [hcapEnergy, hcapFlux] using hcap
  · simpa only [levelEnergy, hlevelFlux, integral_div] using hlevel

/-- Product restriction for the cylinder in `lem:difference-smoothing`. -/
private theorem difference_cylinder_measure (D : Set (Space n)) (b T : ℝ) :
    cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) := by
  change (volume.restrict D).prod (volume.restrict (Ioo b T)) = _
  rw [Measure.prod_restrict]
  rfl

/-- The excess gradient and its flux pairing in `lem:difference-smoothing`. -/
private theorem difference_excess_pairing (p : Exponent) (ν Λ κ : ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ κ A]
    {D : Set (Space n)} {b T : ℝ} {u v : Space n × ℝ → ℝ}
    {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (k : ℝ) :
    MemLp (differenceExcessGradient u v Gu Gv k) p.q (cylinderMeasure D b T) ∧
    Integrable (fun z => inner ℝ (A z (Gv z) - A z (Gu z))
      (differenceExcessGradient u v Gu Gv k z)) (cylinderMeasure D b T) := by
  let μ := cylinderMeasure D b T
  have hμ : μ ≤ volume := by
    change cylinderMeasure D b T ≤ volume
    rw [difference_cylinder_measure]
    exact Measure.restrict_le_self
  have hw := (hv.value_memLp.sub hu.value_memLp).aemeasurable
  have hmask : NullMeasurableSet {z | k < v z - u z} μ :=
    nullMeasurableSet_lt aemeasurable_const hw
  have hK := hv.gradient_memLp.sub hu.gradient_memLp
  have hJ : MemLp (differenceExcessGradient u v Gu Gv k) p.q μ := by
    refine hK.norm.mono' (hK.aestronglyMeasurable.indicator₀ hmask) (Eventually.of_forall fun z => ?_)
    change ‖if k < v z - u z then Gv z - Gu z else 0‖ ≤ ‖Gv z - Gu z‖
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hG := (memLp_flux p (ν := ν) (Λ := Λ) A hμ hv.gradient_memLp).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμ hu.gradient_memLp)
  exact ⟨hJ, Analysis.Internal.integrable_dual_inner p hG hJ⟩

/-- Uniform monotonicity on the active set in `lem:difference-smoothing`. -/
private theorem difference_excess_pairing_lower_bound (p : Exponent) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [hA : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (b T : ℝ) (u v : Space n × ℝ → ℝ)
    (Gu Gv : Space n × ℝ → HilbertVec n) (k : ℝ) :
    ∀ᵐ z ∂cylinderMeasure D b T,
      ν₁ hp₂ * ‖differenceExcessGradient u v Gu Gv k z‖ ^ p.val ≤
        inner ℝ (A z (Gv z) - A z (Gu z)) (differenceExcessGradient u v Gu Gv k z) := by
  have hμ : cylinderMeasure D b T ≤ volume :=
    difference_cylinder_measure D b T ▸ Measure.restrict_le_self
  filter_upwards [ae_mono hμ (hA.uniformMono hp₂)] with z hz
  unfold differenceExcessGradient
  split_ifs
  · simpa only [wienerMonotonicityConstant_of_two_lt p hp₂ ν₁] using hz (Gv z) (Gu z)
  · rw [norm_zero, Real.zero_rpow p.pos.ne', mul_zero, inner_zero_right]

set_option linter.unusedVariables false in
/-- The squared excess dissipates by uniform monotonicity in `lem:difference-smoothing`. -/
theorem _root_.PParabolic.Coefficient.Internal.truncatedDifferenceEnergy
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] :
    ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ)
      (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (k : ℝ) (hk : 0 ≤ k),
      let g := differenceExcess u v k
      let F := fun t => ∫ x in D, g (x,t)
      let I := fun t => ∫ x in D, (g (x,t)) ^ 2
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
        tsupport η ⊆ Ioo b T → (∀ t, 0 ≤ η t) →
        (∫ t in Ioo b T, -(I t) * deriv (η : ℝ → ℝ) t +
          2 * ν₁ hp₂ * (η : ℝ → ℝ) t * (∫ x in D,
            ‖differenceExcessGradient u v Gu Gv k (x,t)‖ ^ p.val)) ≤ 0 := by
  intro D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak k hk
  dsimp only
  intro η hη hc hs hη0
  let μ := volume.restrict D
  let ρ := (volume : Measure ℝ).restrict (Ioo b T)
  let g := differenceExcess u v k
  let J := differenceExcessGradient u v Gu Gv k
  let R := fun z => inner ℝ (A z (Gv z) - A z (Gu z)) (J z)
  let V := fun z => ν₁ hp₂ * ‖J z‖ ^ p.val
  let Y := fun t => ∫ x, (g (x,t))^2 ∂μ
  have htest := (truncationTestAdmissibility hn p hp hp₂ ν Λ ν₁ A D hD hgeom b T hbt
    u v Gu Gv hu hv hL2 hw htr hweak k hk 1 zero_lt_one η hη hc hs hη0).2
  obtain ⟨hJ, hR⟩ := difference_excess_pairing p ν Λ (wienerMonotonicityConstant p ν₁) A hu hv k
  have hJi : Integrable (fun z => ‖J z‖ ^ p.val) (cylinderMeasure D b T) := by
    simpa only [p.q_toReal] using hJ.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hV : Integrable V (μ.prod ρ) := hJi.const_mul (ν₁ hp₂)
  have hlower : ∀ᵐ z ∂μ.prod ρ, V z ≤ R z :=
    difference_excess_pairing_lower_bound p hp₂ ν Λ ν₁ A D b T u v Gu Gv k
  have hslice : ∀ᵐ t ∂ρ, (∫ x, V (x,t) ∂μ) ≤ ∫ x, R (x,t) ∂μ := by
    filter_upwards [hV.swap.prod_right_ae, hR.swap.prod_right_ae,
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hlower)]
      with t hVt hRt ht
    exact integral_mono_ae hVt hRt ht
  have hL2abs : ∃ B : ℝ, ∀ᵐ t ∂ρ,
      MemLp (fun x => u (x,t)) 2 μ ∧ MemLp (fun x => v (x,t)) 2 μ ∧
      (∫ x, |u (x,t)|^2 ∂μ) + (∫ x, |v (x,t)|^2 ∂μ) ≤ B := by
    simpa only [sq_abs] using hL2
  obtain ⟨hu₂, hv₂⟩ :=
    Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2abs
  have hw₂ := hv₂.sub hu₂
  have hw₀ : ∀ᵐ z ∂μ.prod ρ, 0 ≤ v z - u z := by
    change ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ v z - u z
    rw [difference_cylinder_measure]
    exact hw.choose_spec.mono fun _ hz => hz.1
  have hY : Integrable Y ρ := by
    have hcont : Continuous (fun r : ℝ => (max (r - k) 0)^2) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow 2
    refine (hw₂.integrable_sq.mono' (hcont.comp_aestronglyMeasurable hw₂.aestronglyMeasurable)
      (hw₀.mono fun z hz => ?_)).integral_prod_right
    change ‖(g z)^2‖ ≤ (v z - u z)^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hk) hz) _
  have heLp : MemLp η ∞ ρ :=
    (hη.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hdLp : MemLp (deriv η) ∞ ρ :=
    ((hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv).restrict _
  have htime := (hY.div_const 2).neg.mul_of_top_left hdLp
  have hineq : (∫ t, -(Y t / 2) * deriv η t + η t * (∫ x, V (x,t) ∂μ) ∂ρ) ≤ 0 := by
    refine (integral_mono_ae (htime.add (hV.integral_prod_right.mul_of_top_right heLp))
      (htime.add (hR.integral_prod_right.mul_of_top_right heLp)) ?_).trans htest
    exact hslice.mono fun t ht => add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht (hη0 t))
  calc
    _ = 2 * (∫ t, -(Y t / 2) * deriv η t + η t * (∫ x, V (x,t) ∂μ) ∂ρ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      change -(Y t) * deriv η t + 2 * ν₁ hp₂ * η t * (∫ x, ‖J (x,t)‖ ^ p.val ∂μ) =
        2 * (-(Y t / 2) * deriv η t + η t * (∫ x, ν₁ hp₂ * ‖J (x,t)‖ ^ p.val ∂μ))
      rw [integral_const_mul]
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hineq

/-- The almost-everywhere pair order in `lem:difference-smoothing` extends to a real antitone representative. -/
private theorem antitoneOn_of_ae_pair_order {b T B : ℝ} {Y : ℝ → ℝ}
    (hB : 0 ≤ B)
    (hY : AEMeasurable Y (volume.restrict (Ioo b T)))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo b T), 0 ≤ Y t ∧ Y t ≤ B)
    (horder : ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo b T),
      s < t → Y t ≤ Y s) :
    ∃ Y' : ℝ → ℝ, AntitoneOn Y' (Ioo b T) ∧ Y' =ᵐ[volume.restrict (Ioo b T)] Y := by
  let ρ := (volume : Measure ℝ).restrict (Ioo b T)
  let Z := hY.mk Y
  have hZ : Measurable Z := hY.measurable_mk
  have hZeq : Y =ᵐ[ρ] Z := hY.ae_eq_mk
  have hZorder : ∀ᵐ s ∂ρ, ∀ᵐ t ∂ρ, s < t → Z t ≤ Z s := by
    filter_upwards [horder, hZeq] with s hst hs
    filter_upwards [hst, hZeq] with t ht he
    simpa only [← hs, ← he] using ht
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 < z.2 → Z z.2 ≤ Z z.1} := by
    simp_rw [imp_iff_not_or]
    change MeasurableSet ({z : ℝ × ℝ | z.1 < z.2}ᶜ ∪ {z | Z z.2 ≤ Z z.1})
    exact (measurableSet_lt measurable_fst measurable_snd).compl.union
      (measurableSet_le (hZ.comp measurable_snd) (hZ.comp measurable_fst))
  have hreverse : ∀ᵐ t ∂ρ, ∀ᵐ s ∂ρ, s < t → Y t ≤ Y s := by
    filter_upwards [(Measure.ae_ae_comm hm).mp hZorder, hZeq] with t ht he
    filter_upwards [ht, hZeq] with s hs he'
    simpa only [← he, ← he'] using hs
  let S := {s ∈ Ioo b T | (0 ≤ Y s ∧ Y s ≤ B) ∧
    (∀ᵐ t ∂ρ, s < t → Y t ≤ Y s) ∧ (∀ᵐ t ∂ρ, t < s → Y s ≤ Y t)}
  have hS : ∀ᵐ s ∂ρ, s ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hb, horder, hreverse] with s hs hsb ho hr
    exact ⟨hs, hsb, ho, hr⟩
  have hanti : AntitoneOn Y S := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · rfl
    have hsub : Ioo s t ⊆ Ioo b T := fun r hr =>
      ⟨hs.1.1.trans hr.1, hr.2.trans ht.1.2⟩
    have hpos : ρ (Ioo s t) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne'
    obtain ⟨r, hr, hrs, hrt⟩ := ((frequently_ae_iff.mpr hpos).and_eventually
      (hs.2.2.1.and ht.2.2.2)).exists
    exact (hrt hr.2).trans (hrs hr.1)
  let values := fun s => {0} ∪ Y '' (S ∩ Ici s)
  have hupper (s : ℝ) : BddAbove (values s) := by
    refine ⟨B, ?_⟩
    rintro r (hr | ⟨t, ht, rfl⟩)
    · exact (mem_singleton_iff.mp hr).trans_le hB
    · exact ht.1.2.1.2
  refine ⟨fun s => sSup (values s), ?_, hS.mono fun s hs => ?_⟩
  · intro s _ t _ hst
    apply csSup_le_csSup (hupper s) ⟨0, Or.inl rfl⟩
    rintro r (hr | ⟨x, hx, rfl⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨x, ⟨hx.1, hst.trans hx.2⟩, rfl⟩
  · change sSup (values s) = Y s
    have hne : (values s).Nonempty := ⟨0, Or.inl rfl⟩
    apply le_antisymm
    · apply csSup_le hne
      rintro r (hr | ⟨t, ht, rfl⟩)
      · exact (mem_singleton_iff.mp hr).trans_le hs.2.1.1
      · exact hanti hs ht.1 ht.2
    · exact le_csSup (hupper s) (Or.inr ⟨s, ⟨hs, mem_Ici.mpr le_rfl⟩, rfl⟩)

/-- The normalized capped primitive in the sign test of `lem:difference-smoothing`. -/
private def normalizedCapPrimitive (ε r : ℝ) : ℝ :=
  if r ≤ ε then r^2 / (2 * ε) else r - ε / 2

/-- Domination of the sign primitive by the same level excess in `lem:difference-smoothing`. -/
private theorem normalized_cap_primitive_bounds {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    0 ≤ normalizedCapPrimitive ε r ∧ normalizedCapPrimitive ε r ≤ r := by
  unfold normalizedCapPrimitive
  split_ifs with h
  · refine ⟨div_nonneg (sq_nonneg _) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left h hr, mul_nonneg hr hε.le]
  · have hlt := lt_of_not_ge h
    constructor <;> linarith only [hlt, hε]

set_option linter.unusedVariables false in
/-- The mass of a fixed truncation in `lem:difference-smoothing` has an antitone representative. -/
theorem _root_.PParabolic.Coefficient.Internal.truncatedMassAntitone
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] :
    ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ)
      (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (M : ℝ) (hM : 0 ≤ M) (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) ≤ ENNReal.ofReal M)
      (k : ℝ) (hk : 0 ≤ k),
      let g := differenceExcess u v k
      let F := fun t => ∫ x in D, g (x,t)
      let I := fun t => ∫ x in D, (g (x,t)) ^ 2
      (∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
        tsupport η ⊆ Ioo b T → (∀ t, 0 ≤ η t) →
        (∫ t in Ioo b T, -(F t) * deriv (η : ℝ → ℝ) t) ≤ 0) ∧
      ∃ F' : ℝ → ℝ, AntitoneOn F' (Ioo b T) ∧ F' =ᵐ[volume.restrict (Ioo b T)] F := by
  intro D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass k hk
  dsimp only
  let μ := volume.restrict D
  let ρ := (volume : Measure ℝ).restrict (Ioo b T)
  let w := fun z => v z - u z
  let g := differenceExcess u v k
  let Y := fun t => ∫ x, g (x,t) ∂μ
  let J := differenceExcessGradient u v Gu Gv k
  let R := fun z => inner ℝ (A z (Gv z) - A z (Gu z)) (J z)
  let P := fun j z => normalizedCapPrimitive (profileWidth j) (g z)
  let Q := fun j z => if g z < profileWidth j then R z / profileWidth j else 0
  have hwm : AEStronglyMeasurable w (μ.prod ρ) := (hv.value_memLp.sub hu.value_memLp).aestronglyMeasurable
  have hw₀ : ∀ᵐ z ∂μ.prod ρ, 0 ≤ w z := by
    change ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ w z
    rw [difference_cylinder_measure]
    exact hw.choose_spec.mono fun _ hz => hz.1
  have hwi : Integrable w (μ.prod ρ) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hwm hw₀).mp ?_
    rw [lintegral_prod_symm _ hwm.aemeasurable.ennreal_ofReal]
    exact ((lintegral_mono_ae hmass).trans_lt (by
      simp only [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)).ne
  have hg₀ (z : Space n × ℝ) : 0 ≤ g z := le_max_right _ _
  have hgm : AEStronglyMeasurable g (μ.prod ρ) :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hwm
  have hg : Integrable g (μ.prod ρ) := by
    refine hwi.mono' hgm (hw₀.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (hg₀ z)]
    exact max_le (sub_le_self _ hk) hz
  have hY : Integrable Y ρ := hg.integral_prod_right
  have hYb : ∀ᵐ t ∂ρ, 0 ≤ Y t ∧ Y t ≤ M := by
    filter_upwards [hg.swap.prod_right_ae, hmass,
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hw₀)]
      with t hgt ht h0
    refine ⟨integral_nonneg (fun x => hg₀ (x,t)), (ENNReal.ofReal_le_ofReal_iff hM).mp ?_⟩
    change Integrable (fun x => g (x,t)) μ at hgt
    change ENNReal.ofReal (∫ x, g (x,t) ∂μ) ≤ ENNReal.ofReal M
    rw [ofReal_integral_eq_lintegral_ofReal hgt (Eventually.of_forall fun x => hg₀ (x,t))]
    exact (lintegral_mono_ae (h0.mono fun x hx =>
      ENNReal.ofReal_le_ofReal (max_le (sub_le_self _ hk) hx))).trans ht
  have hR : Integrable R (μ.prod ρ) :=
    (difference_excess_pairing p ν Λ (wienerMonotonicityConstant p ν₁) A hu hv k).2
  have hR₀ : ∀ᵐ z ∂μ.prod ρ, 0 ≤ R z := by
    have hA : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A := inferInstance
    have hc : 0 < ν₁ hp₂ := wienerMonotonicityConstant_of_two_lt p hp₂ ν₁ ▸ hA.ν₁_pos
    exact (difference_excess_pairing_lower_bound p hp₂ ν Λ ν₁ A D b T u v Gu Gv k).mono
      fun _ hz => (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)).trans hz
  have hPm (j : ℕ) : AEStronglyMeasurable (P j) (μ.prod ρ) := by
    have hcont : Continuous (normalizedCapPrimitive (profileWidth j)) := by
      unfold normalizedCapPrimitive
      apply Continuous.if_le ((continuous_id.pow 2).div_const _)
        (continuous_id.sub continuous_const) continuous_id continuous_const
      intro r hr
      change r = profileWidth j at hr
      change r^2 / (2 * profileWidth j) = r - profileWidth j / 2
      rw [hr]
      field_simp [(profile_width_pos j).ne']
      ring
    exact hcont.comp_aestronglyMeasurable hgm
  have hPb (j : ℕ) : ∀ᵐ z ∂μ.prod ρ, ‖P j z‖ ≤ g z := Eventually.of_forall fun z => by
    obtain ⟨h0, hb⟩ := normalized_cap_primitive_bounds (profile_width_pos j) (hg₀ z)
    exact (Real.norm_of_nonneg h0).symm ▸ hb
  have hPlim : ∀ᵐ z ∂μ.prod ρ, Tendsto (fun j => P j z) atTop (𝓝 (g z)) := by
    refine Eventually.of_forall fun z => ?_
    rcases (hg₀ z).eq_or_lt with he | he
    · simpa only [P, ← he, normalizedCapPrimitive, if_pos (profile_width_pos _).le,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hlim : Tendsto (fun j => g z - profileWidth j / 2) atTop (𝓝 (g z)) := by
        simpa only [zero_div, sub_zero] using
          (tendsto_const_nhds.sub (profile_width_tendsto.div_const 2))
      apply hlim.congr'
      filter_upwards [profile_width_tendsto.eventually (gt_mem_nhds he)] with j hj
      exact (if_neg (not_le.mpr hj)).symm
  have hQi (j : ℕ) : Integrable (Q j) (μ.prod ρ) := by
    have hset : NullMeasurableSet {z | g z < profileWidth j} (μ.prod ρ) :=
      nullMeasurableSet_lt hgm.aemeasurable aemeasurable_const
    refine ((hR.div_const (profileWidth j)).indicator₀ hset).congr
      (Eventually.of_forall fun z => ?_)
    rw [indicator_apply]
    rfl
  have hdist (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
      (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioo b T) (hη0 : ∀ t, 0 ≤ η t) :
      (∫ t, -Y t * deriv η t ∂ρ) ≤ 0 := by
    have hde : Continuous (deriv η) := hη.continuous_deriv (by simp)
    have hdLp : MemLp (deriv η) ∞ ρ :=
      (hde.memLp_of_hasCompactSupport hc.deriv).restrict _
    have heLp : MemLp η ∞ ρ :=
      (hη.continuous.memLp_of_hasCompactSupport hc).restrict _
    have htest (j : ℕ) : (∫ t, -(∫ x, P j (x,t) ∂μ) * deriv η t ∂ρ) ≤ 0 := by
      have ht := (truncationTestAdmissibility hn p hp hp₂ ν Λ ν₁ A D hD hgeom b T hbt
        u v Gu Gv hu hv hL2 hw htr hweak k hk (profileWidth j) (profile_width_pos j)
        η hη hc hs hη0).1
      have hi := (hg.mono' (hPm j) (hPb j)).integral_prod_right.neg.mul_of_top_left hdLp
      refine (integral_mono_ae hi (hi.add ((hQi j).integral_prod_right.mul_of_top_right heLp))
        ?_).trans ht
      filter_upwards
        [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hR₀)]
        with t ht₀
      apply le_add_of_nonneg_right
      refine mul_nonneg (hη0 t) (integral_nonneg_of_ae (ht₀.mono fun x hx => ?_))
      change 0 ≤ if g (x,t) < profileWidth j then R (x,t) / profileWidth j else 0
      split_ifs
      · exact div_nonneg hx (profile_width_pos j).le
      · exact le_rfl
    have hlim := PParabolic.Boundary.Internal.Necessity.tendsto_level_slice_integral
      hPm hg hg hPb hPlim hde hc.deriv
    have hnonpos (j : ℕ) : -(∫ t, (∫ x, P j (x,t) ∂μ) * deriv η t ∂ρ) ≤ 0 := by
      rw [← integral_neg]
      simpa only [neg_mul] using htest j
    rw [show (fun t => -Y t * deriv η t) = (fun t => -(Y t * deriv η t)) from
      funext fun _ => neg_mul _ _, integral_neg]
    exact le_of_tendsto' hlim.neg hnonpos
  refine ⟨hdist, antitoneOn_of_ae_pair_order hM hY.aestronglyMeasurable.aemeasurable hYb ?_⟩
  exact Wiener.Necessity.ae_antitone_of_distribution hY ⟨M, hYb⟩ hdist

/-- Hölder's inequality on a nonnegative slice, raised to the exponent `r - 1`. -/
private theorem squared_integral_rpow_le_mass_mul_moment
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {r : ℝ}
    (hr : 2 < r) (hf₀ : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    (hfr : Integrable (fun x => f x ^ r) μ) :
    (∫ x, (f x)^2 ∂μ) ^ (r - 1) ≤ (∫ x, f x ∂μ) ^ (r - 2) * (∫ x, f x ^ r ∂μ) := by
  let q := r - 1
  let a := q / (r - 2)
  have hr₀ : 0 ≤ r := zero_le_two.trans hr.le
  have hs : 0 < r - 2 := sub_pos.mpr hr
  have hq : 1 < q := by dsimp [q]; linarith only [hr]
  have hab : a.HolderConjugate q := by
    apply ((Real.holderConjugate_iff_eq_conjExponent hq).2 ?_).symm
    dsimp [a, q]
    ring
  have hq₀ := hab.symm.pos
  let φ := fun x => f x ^ ((r - 2) / q)
  let ψ := fun x => f x ^ (r / q)
  have hφ₀ : 0 ≤ᵐ[μ] φ := Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ x) _
  have hψ₀ : 0 ≤ᵐ[μ] ψ := Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ x) _
  have hφ_pow (x : α) : φ x ^ a = f x := by
    have he : (r - 2) / q * a = 1 := by
      dsimp only [a]
      field_simp [hq₀.ne', hs.ne']
    rw [show φ x = f x ^ ((r - 2) / q) from rfl, ← Real.rpow_mul (hf₀ x), he, Real.rpow_one]
  have hψ_pow (x : α) : ψ x ^ q = f x ^ r := by
    rw [show ψ x = f x ^ (r / q) from rfl, ← Real.rpow_mul (hf₀ x), div_mul_cancel₀ _ hq₀.ne']
  have hmem {g : α → ℝ} {s : ℝ} (hs₀ : 0 < s) (hg₀ : 0 ≤ᵐ[μ] g)
      (hg : AEStronglyMeasurable g μ) (hi : Integrable (fun x => g x ^ s) μ) :
      MemLp g (ENNReal.ofReal s) μ := by
    apply (integrable_norm_rpow_iff hg (ENNReal.ofReal_pos.mpr hs₀).ne'
      ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hs₀.le]
    refine hi.congr (hg₀.mono fun x hx => ?_)
    change g x ^ s = ‖g x‖ ^ s
    rw [Real.norm_of_nonneg hx]
  have hφ_exp := div_nonneg hs.le hq₀.le
  have hψ_exp := div_nonneg hr₀ hq₀.le
  have hφ : MemLp φ (ENNReal.ofReal a) μ :=
    hmem hab.pos hφ₀ ((Real.continuous_rpow_const hφ_exp).comp_aestronglyMeasurable hf.1)
      (by simpa only [hφ_pow] using hf)
  have hψ : MemLp ψ (ENNReal.ofReal q) μ :=
    hmem hq₀ hψ₀ ((Real.continuous_rpow_const hψ_exp).comp_aestronglyMeasurable hf.1)
      (by simpa only [hψ_pow] using hfr)
  have hprod (x : α) : φ x * ψ x = (f x)^2 := by
    have he : (r - 2) / q + r / q = 2 := by
      rw [← add_div, div_eq_iff hq₀.ne']
      dsimp [q]
      ring
    change f x ^ ((r - 2) / q) * f x ^ (r / q) = _
    rw [← Real.rpow_add_of_nonneg (hf₀ x) hφ_exp hψ_exp, he, Real.rpow_two]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hab hφ₀ hψ₀ hφ hψ
  simp only [hprod, hφ_pow, hψ_pow] at hH
  have hF₀ : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fun x => hf₀ x
  have hR₀ : 0 ≤ ∫ x, f x ^ r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hf₀ x) r
  have hraised := Real.rpow_le_rpow (integral_nonneg (fun x => sq_nonneg (f x))) hH hq₀.le
  have ha_inv : 1 / a * q = r - 2 := by
    dsimp only [a]
    field_simp [hq₀.ne', hs.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hF₀ _) (Real.rpow_nonneg hR₀ _),
    ← Real.rpow_mul hF₀, ← Real.rpow_mul hR₀, ha_inv, one_div_mul_cancel hq₀.ne',
    Real.rpow_one] at hraised
  exact hraised

set_option linter.unusedVariables false in
/-- The two interpolation bounds in `lem:difference-smoothing` use the actual slice mass. -/
theorem interpolatedDissipation (hn : 2 ≤ n) (p : Exponent) (hp₂ : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (M : ℝ) (hM : 0 ≤ M)
      (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) ≤ ENNReal.ofReal M)
      (k : ℝ) (hk : 0 ≤ k),
      let g := differenceExcess u v k
      let F := fun t => ∫ x in D, g (x,t)
      let I := fun t => ∫ x in D, (g (x,t)) ^ 2
      let r := p.val * (1 + 1 / (n : ℝ))
      let lam := (n : ℝ) * (p.val - 2) + p.val
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        (I t) ^ (1 + lam / (n : ℝ)) ≤ (F t) ^ (r - 2) * (∫ x in D, (g (x,t)) ^ r) ∧
        (F t) ^ (r - 2) * (∫ x in D, (g (x,t)) ^ r) ≤
          C * (F t) ^ ((lam + p.val) / (n : ℝ)) *
            (∫ x in D, ‖differenceExcessGradient u v Gu Gv k (x,t)‖ ^ p.val) := by
  obtain ⟨C, hC, _, hinterp⟩ := massInterpolation hn p hp₂
  let r := p.val * (1 + 1 / (n : ℝ))
  let lam := (n : ℝ) * (p.val - 2) + p.val
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpDiv : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hn₀.le
  have hr_eq : r = p.val + p.val / (n : ℝ) := by dsimp [r]; ring
  have hr : 2 < r := by rw [hr_eq]; linarith only [hp₂, hpDiv]
  have hIexp : 1 + lam / (n : ℝ) = r - 1 := by
    rw [hr_eq]
    dsimp only [lam]
    field_simp [hn₀.ne']
    ring
  have hFexp : (lam + p.val) / (n : ℝ) = r - 2 + p.val / (n : ℝ) := by
    rw [hr_eq]
    dsimp only [lam]
    field_simp [hn₀.ne']
    ring
  refine ⟨C, hC, ?_⟩
  intro D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr M hM hmass k hk
  obtain ⟨W, _, hW⟩ := htr
  filter_upwards [hW, hmass] with t ht hmt
  let f := fun x => differenceExcess u v k (x,t)
  let G := fun x => differenceExcessGradient u v Gu Gv k (x,t)
  let μ := volume.restrict D
  obtain ⟨w, hwf, hwG⟩ := (FunctionSpaces.Internal.memSobolevZero_iff p hD
    (fun x => v (x,t) - u (x,t)) (fun x => Gv (x,t) - Gu (x,t))).mpr ⟨W t, ht.1, ht.2⟩
  obtain ⟨wₖ, hwₖf, hwₖG⟩ := FunctionSpaces.Internal.exists_w10p_positivePart p w hk
  have hfₖ : f =ᵐ[μ] wₖ.toW1pFunction.toFun := by
    filter_upwards [hwf] with x hx
    change max (v (x,t) - u (x,t) - k) 0 = wₖ.toW1pFunction.toFun x
    rw [hwₖf]
    exact congrArg (fun y : ℝ => max (y - k) 0) hx
  have hGₖ : G =ᵐ[μ] fun x => HilbertVec.ofVec (wₖ.toW1pFunction.grad x) := by
    filter_upwards [hwf, hwG] with x hx hGx
    apply PiLp.ext
    intro i
    change (if k < v (x,t) - u (x,t) then Gv (x,t) - Gu (x,t) else 0) i = wₖ.grad x i
    rw [hx, show wₖ.grad x i = (if k < w.toFun x then w.grad x i else 0) from
      congrFun (congrFun hwₖG x) i]
    split_ifs
    · exact congrArg (fun q : HilbertVec n => q i) hGx
    · rfl
  have hf₀ (x : Space n) : 0 ≤ f x := le_max_right _ _
  have hfMass : (∫⁻ x, ‖f x‖ₑ ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono ?_).trans hmt)
    intro x
    change ‖f x‖ₑ ≤ ENNReal.ofReal (v (x,t) - u (x,t))
    rw [← ofReal_norm, Real.norm_of_nonneg (hf₀ x)]
    change ENNReal.ofReal (max (v (x,t) - u (x,t) - k) 0) ≤ _
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact max_le (ENNReal.ofReal_le_ofReal (sub_le_self _ hk)) zero_le
  have hf : Integrable f μ := memLp_one_iff_integrable.mp
    ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (by
      rw [eLpNorm_one_eq_lintegral_eNorm (wₖ.memLp.aestronglyMeasurable.congr hfₖ.symm)]
      exact hfMass.lt_top))
  obtain ⟨hfr, hbound⟩ := hinterp D hD f G ⟨wₖ, hfₖ, hGₖ⟩ hfMass
  simp only [abs_of_nonneg (hf₀ _)] at hfr hbound
  change (∫ x, (f x)^2 ∂μ) ^ (1 + lam / (n : ℝ)) ≤
      (∫ x, f x ∂μ) ^ (r - 2) * (∫ x, f x ^ r ∂μ) ∧
    (∫ x, f x ∂μ) ^ (r - 2) * (∫ x, f x ^ r ∂μ) ≤
      C * (∫ x, f x ∂μ) ^ ((lam + p.val) / (n : ℝ)) *
        (∫ x, ‖G x‖ ^ p.val ∂μ)
  rw [hIexp, hFexp]
  refine ⟨squared_integral_rpow_le_mass_mul_moment hr hf₀ hf hfr, ?_⟩
  have hF₀ : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fun x => hf₀ x
  rw [Real.rpow_add_of_nonneg hF₀ (sub_nonneg.mpr hr.le) hpDiv]
  calc
    _ ≤ (∫ x, f x ∂μ) ^ (r - 2) *
        (C * (∫ x, f x ∂μ) ^ (p.val / (n : ℝ)) * (∫ x, ‖G x‖ ^ p.val ∂μ)) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hF₀ _)
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- The squared excess decays in time at the rate set by the earlier slice mass. -/
theorem _root_.PParabolic.Coefficient.Internal.truncatedDecay
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (M : ℝ) (hM : 0 ≤ M)
      (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) ≤ ENNReal.ofReal M)
      (k : ℝ) (hk : 0 ≤ k),
      let g := differenceExcess u v k
      let F := fun t => ∫ x in D, g (x,t)
      let I := fun t => ∫ x in D, (g (x,t)) ^ 2
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo b T), s < t →
        I t ≤ C * (t - s) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) *
          (F s) ^ (1 + p.val / ((n : ℝ) * (p.val - 2) + p.val)) := by
  by_cases hν₁ : 0 < ν₁ hp₂
  case neg =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro A hA
    exact (hν₁ (wienerMonotonicityConstant_of_two_lt p hp₂ ν₁ ▸ hA.ν₁_pos)).elim
  obtain ⟨K, hK, hinterp⟩ := interpolatedDissipation hn p hp₂
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  have hlam : 0 < lam := add_pos (mul_pos hn₀ (sub_pos.mpr hp₂)) p.pos
  let a := lam / (n : ℝ)
  let m := (lam + p.val) / (n : ℝ)
  have ha : 0 < a := div_pos hlam hn₀
  have hm : 0 < m := div_pos (add_pos hlam p.pos) hn₀
  let d := 2 * ν₁ hp₂
  have hd : 0 < d := mul_pos two_pos hν₁
  let c := d / K
  have hc : 0 < c := div_pos hd hK
  let C := (c * a) ^ (-1 / a)
  refine ⟨C, Real.rpow_pos_of_pos (mul_pos hc ha) _, ?_⟩
  intro A hA D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass k hk
  let μ := volume.restrict D
  let ρ := (volume : Measure ℝ).restrict (Ioo b T)
  let g := differenceExcess u v k
  let F := fun t => ∫ x, g (x,t) ∂μ
  let I := fun t => ∫ x, (g (x,t)) ^ 2 ∂μ
  let E := fun t => ∫ x, ‖differenceExcessGradient u v Gu Gv k (x,t)‖ ^ p.val ∂μ
  change ∀ᵐ s ∂ρ, ∀ᵐ t ∂ρ, s < t →
    I t ≤ C * (t - s) ^ (-(n : ℝ) / lam) * (F s) ^ (1 + p.val / lam)
  have hF₀ (t : ℝ) : 0 ≤ F t := integral_nonneg fun _ => le_max_right _ _
  have hI₀ (t : ℝ) : 0 ≤ I t := integral_nonneg fun _ => sq_nonneg _
  have hE₀ (t : ℝ) : 0 ≤ E t := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨F', hmono, hF'⟩ := (truncatedMassAntitone hn p hp hp₂ ν Λ ν₁ A D hD hgeom
    b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass k hk).2
  have hpoint : ∀ᵐ t ∂ρ, (I t) ^ (1 + a) ≤ K * (F t) ^ m * E t :=
    (hinterp D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr M hM hmass k hk).mono
      fun _ ht => ht.1.trans ht.2
  have henergy (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηC : HasCompactSupport η)
      (hηS : tsupport η ⊆ Ioo b T) (hη₀ : ∀ t, 0 ≤ η t) :
      (∫ t in Ioo b T, -I t * deriv η t + d * η t * E t) ≤ 0 :=
    truncatedDifferenceEnergy hn p hp hp₂ ν Λ ν₁ A D hD hgeom b T hbt u v Gu Gv
      hu hv hL2 hw htr hweak k hk η hη hηC hηS hη₀
  have hE : IntegrableOn E (Ioo b T) := by
    have hJ := (difference_excess_pairing p ν Λ (wienerMonotonicityConstant p ν₁) A hu hv k).1
    have hi : Integrable (fun z => ‖differenceExcessGradient u v Gu Gv k z‖ ^ p.val)
        (cylinderMeasure D b T) := by
      simpa only [p.q_toReal] using hJ.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    exact hi.integral_prod_right
  have hL2abs : ∃ B : ℝ, ∀ᵐ t ∂ρ,
      MemLp (fun x => u (x,t)) 2 μ ∧ MemLp (fun x => v (x,t)) 2 μ ∧
      (∫ x, |u (x,t)| ^ 2 ∂μ) + (∫ x, |v (x,t)| ^ 2 ∂μ) ≤ B := by
    simpa only [sq_abs] using hL2
  obtain ⟨hu₂, hv₂⟩ :=
    Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2abs
  have hw₂ := hv₂.sub hu₂
  have hw₀ : ∀ᵐ z ∂μ.prod ρ, 0 ≤ v z - u z := by
    change ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ v z - u z
    rw [difference_cylinder_measure]
    exact hw.choose_spec.mono fun _ hz => hz.1
  have hg_sq_le (z : Space n × ℝ) (hz : 0 ≤ v z - u z) :
      (g z) ^ 2 ≤ (v z - u z) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hk) hz) _
  have hI : IntegrableOn I (Ioo b T) := by
    have hcont : Continuous (fun r : ℝ => (max (r - k) 0) ^ 2) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow 2
    refine (hw₂.integrable_sq.mono' (hcont.comp_aestronglyMeasurable hw₂.aestronglyMeasurable)
      (hw₀.mono fun z hz => ?_)).integral_prod_right
    change ‖(g z) ^ 2‖ ≤ (v z - u z) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg_sq_le z hz
  obtain ⟨B, hB⟩ := difference_uniform_slice_square_bound D b T u v hL2abs
  have hIbound : ∀ᵐ t ∂ρ, 0 ≤ I t ∧ I t ≤ B := by
    filter_upwards [hB, Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hw₀)] with t ht hwt
    refine ⟨hI₀ t, le_trans ?_ ht.2⟩
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ht.1.integrable_sq (hwt.mono fun x hx => hg_sq_le (x,t) hx)
  let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hIpow : IntegrableOn (fun t => (I t) ^ (1 + a)) (Ioo b T) := by
    have hq : 0 ≤ 1 + a := (add_pos zero_lt_one ha).le
    apply (integrable_const ((max B 0) ^ (1 + a))).mono'
      ((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hI.aestronglyMeasurable)
    filter_upwards [hIbound] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact Real.rpow_le_rpow ht.1 (ht.2.trans (le_max_left _ _)) hq
  -- The same antitone representative supplies the comparison at both times.
  filter_upwards [hF', ae_restrict_mem measurableSet_Ioo] with s hs hsI
  have hsub : Ioo s T ⊆ Ioo b T := Ioo_subset_Ioo_left hsI.1.le
  let ρs := (volume : Measure ℝ).restrict (Ioo s T)
  have hae : ae ρs ≤ ae ρ := ae_mono (Measure.restrict_mono hsub le_rfl)
  have hFle : ∀ᵐ t ∂ρs, F t ≤ F s := by
    filter_upwards [hae hF', ae_restrict_mem measurableSet_Ioo] with t ht htI
    change F' t = F t at ht
    change F' s = F s at hs
    rw [← ht, ← hs]
    exact hmono hsI (hsub htI) htI.1.le
  have hpoint_s : ∀ᵐ t ∂ρs, (I t) ^ (1 + a) ≤ K * (F s) ^ m * E t := by
    filter_upwards [hae hpoint, hFle] with t ht hft
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hF₀ t) hft hm.le) hK.le) (hE₀ t))
  suffices hdecay : ∀ᵐ t ∂ρs,
      I t ≤ C * (t - s) ^ (-(n : ℝ) / lam) * (F s) ^ (1 + p.val / lam) by
    have ht := ae_mono (Measure.restrict_le_self (μ := volume) (s := Ioo b T))
      ((ae_restrict_iff' measurableSet_Ioo).mp hdecay)
    filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with t ht htI hst
    exact ht ⟨hst, htI.2⟩
  rcases (hF₀ s).eq_or_lt with hzero | hpositive
  · -- The interpolation bound forces zero squared excess when the earlier mass vanishes.
    filter_upwards [hpoint_s] with t ht
    rw [← hzero, Real.zero_rpow hm.ne', mul_zero, zero_mul] at ht
    have hz : 0 = I t := (hI₀ t).eq_or_lt.resolve_right fun h =>
      (Real.rpow_pos_of_pos h _).not_ge ht
    rw [← hz, ← hzero, Real.zero_rpow (add_pos zero_lt_one (div_pos p.pos hlam)).ne', mul_zero]
  · have heff : 0 < c * (F s) ^ (-m) := mul_pos hc (Real.rpow_pos_of_pos hpositive _)
    have hweak_s (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
        (hηC : HasCompactSupport η) (hηS : tsupport η ⊆ Ioo s T) (hη₀ : ∀ t, 0 ≤ η t) :
        (∫ t in Ioo s T, -I t * deriv η t + c * (F s) ^ (-m) * (I t) ^ (1 + a) * η t) ≤ 0 := by
      have htest := henergy η hη hηC (hηS.trans hsub) hη₀
      have hloc : (∫ t in Ioo b T, -I t * deriv η t + d * η t * E t) =
          ∫ t in Ioo s T, -I t * deriv η t + d * η t * E t := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
        intro t ht
        have hηt : η t = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht.2 (hηS hm))
        have hdηt : deriv η t = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => ht.2 (hηS (tsupport_deriv_subset hm)))
        rw [hηt, hdηt, mul_zero, mul_zero, zero_mul, add_zero]
      rw [hloc] at htest
      have hηLp : MemLp η ∞ ρs := (hη.continuous.memLp_of_hasCompactSupport hηC).restrict _
      have hderivLp : MemLp (deriv η) ∞ ρs :=
        ((hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hηC.deriv).restrict _
      have htime := (hI.mono_set hsub).neg.mul_of_top_left hderivLp
      have hspace := (hE.mono_set hsub).mul_of_top_right (hηLp.const_mul d)
      have hdiss := ((hIpow.mono_set hsub).const_mul (c * (F s) ^ (-m))).mul_of_top_left hηLp
      refine (integral_mono_ae (htime.add hdiss) (htime.add hspace) ?_).trans htest
      filter_upwards [hpoint_s] with t ht
      change -I t * deriv η t + c * (F s) ^ (-m) * (I t) ^ (1 + a) * η t ≤
        -I t * deriv η t + d * η t * E t
      apply add_le_add_right
      calc
        c * (F s) ^ (-m) * (I t) ^ (1 + a) * η t ≤
            c * (F s) ^ (-m) * (K * (F s) ^ m * E t) * η t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht heff.le) (hη₀ t)
        _ = d * η t * E t := by
          rw [Real.rpow_neg hpositive.le]
          dsimp only [c]
          field_simp [hK.ne', (Real.rpow_pos_of_pos hpositive m).ne']
    have hdecay := Wiener.Necessity.scalar_power_decay_of_distribution heff ha (hI.mono_set hsub)
      (hIpow.mono_set hsub) ⟨B, hae hIbound⟩ hweak_s
    have halpha : -1 / a = -(n : ℝ) / lam := by
      dsimp only [a]
      field_simp [hn₀.ne', hlam.ne']
    have hexp : (-m) * (-1 / a) = 1 + p.val / lam := by
      dsimp only [m, a]
      field_simp [hn₀.ne', hlam.ne']
    filter_upwards [hdecay, ae_restrict_mem measurableSet_Ioo] with t ht hts
    refine ht.trans_eq ?_
    calc
      (c * (F s) ^ (-m) * a * (t - s)) ^ (-1 / a) =
          ((c * a) * (F s) ^ (-m) * (t - s)) ^ (-1 / a) := by
        apply congrArg (fun r : ℝ => r ^ (-1 / a))
        ring
      _ = C * (F s) ^ ((-m) * (-1 / a)) * (t - s) ^ (-1 / a) := by
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg hc.le ha.le) (Real.rpow_nonneg hpositive.le _))
          (sub_nonneg.mpr hts.1.le), Real.mul_rpow (mul_nonneg hc.le ha.le)
          (Real.rpow_nonneg hpositive.le _), ← Real.rpow_mul hpositive.le]
      _ = C * (t - s) ^ (-(n : ℝ) / lam) * (F s) ^ (1 + p.val / lam) := by
        rw [hexp, halpha]
        ring

set_option linter.unusedVariables false in
/-- The level-to-level excess decay `eq:difference-excess-step` (forthcoming revision of
arXiv:2610.26466). -/
theorem _root_.PParabolic.Coefficient.Internal.differenceExcessStep
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (M : ℝ) (hM : 0 ≤ M)
      (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) ≤ ENNReal.ofReal M)
      (k : ℝ) (hk : 0 ≤ k) (ℓ : ℝ) (hℓ : 0 < ℓ),
      let g := differenceExcess u v k
      let F := fun t => ∫ x in D, g (x,t)
      let I := fun t => ∫ x in D, (g (x,t)) ^ 2
      ∀ᵐ s ∂volume.restrict (Ioo b T), ∀ᵐ t ∂volume.restrict (Ioo b T), s < t →
        (∫ x in D, differenceExcess u v (k + ℓ) (x,t)) ≤
          (C / ℓ) * (t - s) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) *
            (F s) ^ (1 + p.val / ((n : ℝ) * (p.val - 2) + p.val)) := by
  obtain ⟨C, hC, hdecay⟩ := truncatedDecay hn p hp hp₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass k hk ℓ hℓ
  have hpoint (a : ℝ) : max (a - (k + ℓ)) 0 ≤ (max (a - k) 0) ^ 2 / ℓ := by
    rw [le_div_iff₀ hℓ]
    rcases le_total (a - (k + ℓ)) 0 with h | h
    · rw [max_eq_right h, zero_mul]
      exact sq_nonneg _
    · have hℓk : ℓ ≤ a - k := by linarith only [h]
      rw [max_eq_left h, max_eq_left (hℓ.le.trans hℓk), pow_two]
      exact mul_le_mul (by linarith only [hℓ]) hℓk hℓ.le (hℓ.le.trans hℓk)
  have hstep : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫ x in D, differenceExcess u v (k + ℓ) (x,t)) ≤
        (∫ x in D, (differenceExcess u v k (x,t)) ^ 2) / ℓ := by
    filter_upwards [hL2.choose_spec] with t ht
    let w := fun x => v (x,t) - u (x,t)
    have hw₂ : MemLp w 2 (volume.restrict D) := ht.2.1.sub ht.1
    have hcont : Continuous (fun a : ℝ => (max (a - k) 0) ^ 2) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow 2
    have hsq : Integrable (fun x => (differenceExcess u v k (x,t)) ^ 2) (volume.restrict D) := by
      refine hw₂.integrable_sq.mono_nonneg (hcont.comp_aestronglyMeasurable hw₂.aestronglyMeasurable)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun x => ?_)
      change (max (w x - k) 0) ^ 2 ≤ (w x) ^ 2
      rw [← sq_abs (w x)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)) 2
    rw [← integral_div]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _)
      (hsq.div_const ℓ) (Eventually.of_forall fun x => hpoint (w x))
  have hlevel := hdecay A D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass k hk
  filter_upwards [hlevel] with s hs
  filter_upwards [hs, hstep] with t ht htd hst
  exact (htd.trans (div_le_div_of_nonneg_right (ht hst) hℓ.le)).trans_eq (by ring)

set_option linter.unusedVariables false in
/-- The dyadic excess bounds and the resulting almost-everywhere smoothing estimate. -/
theorem _root_.PParabolic.Coefficient.Internal.differenceLevelIteration
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (M : ℝ) (hM : 0 ≤ M)
      (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) ≤ ENNReal.ofReal M),
      (0 < M → ∀ (τ : ℝ), 0 < τ → τ < T-b →
        let kInf := C * M ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
          τ ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))
        (∀ j : ℕ, ∀ᵐ σ ∂volume.restrict (Ioo (b + τ/2 * (1 - (2 : ℝ) ^ (-(j : ℝ)))) T),
          (∫ x in D, differenceExcess u v (kInf * (1 - (2 : ℝ) ^ (-(j : ℝ)))) (x,σ)) ≤
            M * (2 : ℝ) ^ (-((n : ℝ) + 1) * (j : ℝ))) ∧
        ∀ᵐ σ ∂volume.restrict (Ioo (b + τ/2) T), ∀ᵐ x ∂volume.restrict D,
          v (x,σ) - u (x,σ) ≤ kInf) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
        v (x,t) - u (x,t) ≤ C * M ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
          (t - b) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by
  obtain ⟨Ce, hCe, hexcess⟩ := differenceExcessStep hn p hp hp₂ ν Λ ν₁
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let α : ℝ := p.val / lam
  let β : ℝ := (n : ℝ) / lam
  let C : ℝ := Ce * (2 : ℝ) ^ (1 + 3 * β)
  let C₀ : ℝ := (2 : ℝ) ^ (n + 1) * C
  have hlam : 0 < lam := by
    have h := Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos
      (hp.singular_threshold_and_energy hn p).1
    rwa [show Regularity.LocalEnergy.Moser.Singular.lambda n p.val = lam by
      unfold Regularity.LocalEnergy.Moser.Singular.lambda lam
      ring] at h
  have hα : 0 < α := div_pos p.pos hlam
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg n) hlam.le
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hC : 0 < C := mul_pos hCe (Real.rpow_pos_of_pos htwo _)
  have hC₀ : 0 < C₀ := mul_pos (pow_pos htwo _) hC
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass
  let μ := volume.restrict D
  let ρ := fun a : ℝ => (volume : Measure ℝ).restrict (Ioo a T)
  have hlocal (hM_pos : 0 < M) (tau : ℝ) (htau : 0 < tau) (htauT : tau < T - b) :
      let K := C₀ * M ^ α * tau ^ (-β)
      (∀ j : ℕ, ∀ᵐ t ∂ρ (b + tau / 2 * (1 - (2 : ℝ) ^ (-(j : ℝ)))),
        (∫ x, differenceExcess u v (K * (1 - (2 : ℝ) ^ (-(j : ℝ)))) (x,t) ∂μ) ≤
          M * (2 : ℝ) ^ (-((n : ℝ) + 1) * (j : ℝ))) ∧
      ∀ᵐ t ∂ρ (b + tau / 2), ∀ᵐ x ∂μ, v (x,t) - u (x,t) ≤ K := by
    let K := C₀ * M ^ α * tau ^ (-β)
    have hK : 0 < K :=
      mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hM_pos _)) (Real.rpow_pos_of_pos htau _)
    let q := fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ))
    have hq_pos (j : ℕ) : 0 < q j := Real.rpow_pos_of_pos htwo _
    have hq_le (j : ℕ) : q j ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))
    have hq_succ (j : ℕ) : q (j+1) = q j / 2 := by
      dsimp only [q]
      rw [Nat.cast_succ, neg_add, Real.rpow_add htwo, Real.rpow_neg_one, div_eq_mul_inv]
    let time := fun j => b + tau / 2 * (1 - q j)
    let level := fun j => K * (1 - q j)
    let d := fun j => K * q (j+1)
    have htime_ge (j : ℕ) : b ≤ time j :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (hq_le j)))
    have htime_le (j : ℕ) : time j ≤ b + tau / 2 := by
      dsimp only [time]
      linarith only [mul_nonneg (show 0 ≤ tau / 2 by positivity) (hq_pos j).le]
    have htime_lt (j : ℕ) : time j < T := by
      linarith only [htime_le j, htau, htauT]
    have htime_gap (j : ℕ) : time (j+1) - time j = tau * q j / 4 := by
      dsimp only [time]
      rw [hq_succ]
      ring
    have hlevel_nonneg (j : ℕ) : 0 ≤ level j := mul_nonneg hK.le (sub_nonneg.mpr (hq_le j))
    have hlevel_le (j : ℕ) : level j ≤ K := by
      dsimp only [level]
      exact mul_le_of_le_one_right hK.le (sub_le_self _ (hq_pos j).le)
    have hd (j : ℕ) : 0 < d j := mul_pos hK (hq_pos (j+1))
    have hlevel_succ (j : ℕ) : level (j+1) = level j + d j := by
      dsimp only [level, d]
      rw [hq_succ]
      ring
    let w := fun (t : ℝ) (x : Space n) => v (x,t) - u (x,t)
    let g := fun l t x => differenceExcess u v l (x,t)
    let F := fun l t => ∫ x, g l t x ∂μ
    have hg_nonneg (l t : ℝ) : 0 ≤ᵐ[μ] g l t := Eventually.of_forall fun _ => le_max_right _ _
    have hF_nonneg (l t : ℝ) : 0 ≤ F l t := integral_nonneg_of_ae (hg_nonneg l t)
    -- The mass bound gives integrability on the same good slices for every nonnegative level.
    have hslice : ∀ᵐ t ∂ρ b, ∀ l, 0 ≤ l →
        Integrable (g l t) μ ∧ ENNReal.ofReal (F l t) ≤ ENNReal.ofReal M := by
      filter_upwards [hL2.choose_spec, hmass] with t ht ht_mass
      have hw : AEStronglyMeasurable (w t) μ := ht.2.1.aestronglyMeasurable.sub ht.1.aestronglyMeasurable
      intro l hl
      have hg : AEStronglyMeasurable (g l t) μ :=
        ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hw
      have hmass_le : (∫⁻ x, ENNReal.ofReal (g l t x) ∂μ) ≤ ENNReal.ofReal M := by
        refine (lintegral_mono fun x => ?_).trans ht_mass
        rw [show g l t x = max (w t x - l) 0 from rfl, ENNReal.ofReal_max, ENNReal.ofReal_zero]
        exact max_le (ENNReal.ofReal_le_ofReal (sub_le_self _ hl)) zero_le
      have hInt : Integrable (g l t) μ :=
        (lintegral_ofReal_ne_top_iff_integrable hg (hg_nonneg l t)).mp
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass_le)
      exact ⟨hInt, (ofReal_integral_eq_lintegral_ofReal hInt (hg_nonneg l t)).trans_le hmass_le⟩
    let S := fun j => essSup (fun t => ENNReal.ofReal (F (level j) t)) (ρ (time j))
    let Y := fun j => (S j).toReal
    have hS (j : ℕ) : S j ≤ ENNReal.ofReal M := by
      refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (htime_ge j)) le_rfl)
        hslice] with t ht
      exact (ht (level j) (hlevel_nonneg j)).2
    have hY (j : ℕ) : 0 ≤ Y j := ENNReal.toReal_nonneg
    have hY0 : Y 0 ≤ M :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS 0)).trans_eq (ENNReal.toReal_ofReal hM)
    have hFa (j : ℕ) : ∀ᵐ t ∂ρ (time j), F (level j) t ≤ Y j := by
      filter_upwards [ENNReal.ae_le_essSup (μ := ρ (time j))
        (fun t => ENNReal.ofReal (F (level j) t))] with t ht
      have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hS j)
      exact (ENNReal.toReal_ofReal (hF_nonneg _ _)).symm.trans_le (ENNReal.toReal_mono hfinite ht)
    let gap := fun j : ℕ => tau * (2 : ℝ) ^ (-((j : ℝ) + 3))
    have hgap_eq (j : ℕ) : gap j = tau * q j / 8 := by
      dsimp only [gap, q]
      rw [neg_add, Real.rpow_add htwo, Real.rpow_neg htwo.le]
      norm_num [Real.rpow_ofNat, div_eq_mul_inv, mul_assoc]
    have hgap_pos (j : ℕ) : 0 < gap j := mul_pos htau (Real.rpow_pos_of_pos htwo _)
    let rate := fun j : ℕ => C * (2 : ℝ) ^ ((j : ℝ) * (1 + β)) / (K * tau ^ β)
    have hrate (j : ℕ) : Ce / d j * (gap j) ^ (-β) = rate j := by
      have hlevel_factor : Ce / d j = Ce / K * (2 : ℝ) ^ ((j : ℝ) + 1) := by
        dsimp only [d, q]
        rw [Nat.cast_succ, Real.rpow_neg htwo.le, div_mul_eq_div_div, div_inv_eq_mul]
      have htime_factor : (gap j) ^ (-β) = (2 : ℝ) ^ (((j : ℝ) + 3) * β) / tau ^ β := by
        dsimp only [gap]
        rw [Real.mul_rpow htau.le (Real.rpow_nonneg htwo.le _), ← Real.rpow_mul htwo.le,
          neg_mul_neg, Real.rpow_neg htau.le, div_eq_mul_inv, mul_comm]
      have hpowers : (2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (((j : ℝ) + 3) * β) =
          (2 : ℝ) ^ (1 + 3 * β) * (2 : ℝ) ^ ((j : ℝ) * (1 + β)) := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      calc
        _ = Ce * ((2 : ℝ) ^ ((j : ℝ) + 1) * (2 : ℝ) ^ (((j : ℝ) + 3) * β)) /
            (K * tau ^ β) := by
          rw [hlevel_factor, htime_factor]
          ring
        _ = _ := by
          rw [hpowers]
          dsimp only [rate, C]
          ring
    have hrec (j : ℕ) : Y (j+1) ≤ rate j * (Y j) ^ (1 + α) := by
      let mid := (time j + time (j+1)) / 2
      have hmid_left : time j < mid := by
        dsimp only [mid]
        linarith only [htime_gap j, mul_pos htau (hq_pos j)]
      have hmid_right : mid < time (j+1) := by
        dsimp only [mid] at hmid_left ⊢
        linarith only [hmid_left]
      have hvol : (volume : Measure ℝ) (Ioo (time j) mid) ≠ 0 := by
        rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
        exact sub_pos.mpr hmid_left
      have hsub : Ioo (time j) mid ⊆ Ioo (time j) T :=
        Ioo_subset_Ioo_right (hmid_right.trans (htime_lt (j+1))).le
      have hstep : ∀ᵐ s ∂ρ b, ∀ᵐ t ∂ρ s,
          F (level j + d j) t ≤ Ce / d j * (t - s) ^ (-β) * (F (level j) s) ^ (1 + α) := by
        have hstep := hexcess A D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass
          (level j) (hlevel_nonneg j) (d j) (hd j)
        filter_upwards [hstep, ae_restrict_mem (μ := (volume : Measure ℝ))
          (measurableSet_Ioo (a := b) (b := T))] with s hs hsI
        have hsub : Ioo s T ⊆ Ioo b T := Ioo_subset_Ioo_left hsI.1.le
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hs,
          ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := s) (b := T))]
            with t ht htI
        simpa only [neg_div] using ht htI.1
      -- Choose a time in the first half of the interval where both estimates hold.
      have hgood : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo (time j) mid),
          F (level j) s ≤ Y j ∧ ∀ᵐ t ∂ρ s,
            F (level j + d j) t ≤ Ce / d j * (t - s) ^ (-β) * (F (level j) s) ^ (1 + α) := by
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hFa j),
          ae_mono (Measure.restrict_mono
            (hsub.trans (Ioo_subset_Ioo_left (htime_ge j))) le_rfl) hstep] with s hsF hs_step
        exact ⟨hsF, hs_step⟩
      obtain ⟨s, hs, hsF, hs_step⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hgood
      have hsub_next : Ioo (time (j+1)) T ⊆ Ioo s T :=
        Ioo_subset_Ioo_left (hs.2.trans hmid_right).le
      have hnext : ∀ᵐ t ∂ρ (time (j+1)), F (level (j+1)) t ≤ rate j * (Y j) ^ (1 + α) := by
        filter_upwards [ae_mono (Measure.restrict_mono hsub_next le_rfl) hs_step,
          ae_restrict_mem (μ := (volume : Measure ℝ))
            (measurableSet_Ioo (a := time (j+1)) (b := T))] with t ht htI
        have hgap : gap j ≤ t - s := by
          rw [hgap_eq]
          have hs_mid : s < (time j + time (j+1)) / 2 := hs.2
          linarith only [htI.1, hs_mid, htime_gap j]
        have htime_decay : (t - s) ^ (-β) ≤ (gap j) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (hgap_pos j) hgap (neg_nonpos.mpr hβ)
        have hmass_growth : (F (level j) s) ^ (1 + α) ≤ (Y j) ^ (1 + α) :=
          Real.rpow_le_rpow (hF_nonneg _ _) hsF (by positivity)
        rw [hlevel_succ, ← hrate]
        exact ht.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left htime_decay (div_nonneg hCe.le (hd j).le)) hmass_growth
          (Real.rpow_nonneg (hF_nonneg _ _) _) (by positivity))
      have hbound := essSup_le_of_ae_le (ENNReal.ofReal (rate j * (Y j) ^ (1 + α)))
        (hnext.mono fun _ ht => ENNReal.ofReal_le_ofReal ht)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
        (ENNReal.toReal_ofReal (by dsimp only [rate]; positivity))
    have hgeometric := PParabolic.Analysis.Internal.deGiorgi_sequence_le_geometric p hp₂
      hC (C0 := C₀) (le_refl C₀) hM_pos htau Y hY hY0 (by simpa only [neg_div] using hrec)
    let ratio := (2 : ℝ) ^ (-((n : ℝ) + 1))
    have hratio_lt : ratio < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
    have hmajorant_limit :
        Tendsto (fun j : ℕ => M * (2 : ℝ) ^ (-(((n : ℝ) + 1) * (j : ℝ)))) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (x := (2 : ℝ)) htwo.le _) hratio_lt
      rw [← mul_zero M]
      refine (hpow.const_mul M).congr fun j => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul htwo.le, neg_mul]
    have hY_limit : Tendsto Y atTop (𝓝 0) := squeeze_zero hY hgeometric hmajorant_limit
    have hfinal (j : ℕ) : ∀ᵐ t ∂ρ (b + tau / 2), F (level j) t ≤ Y j :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (htime_le j)) le_rfl) (hFa j)
    constructor
    · intro j
      refine (hFa j).mono fun _ ht => ?_
      simpa only [neg_mul] using ht.trans (hgeometric j)
    change ∀ᵐ t ∂ρ (b + tau / 2), ∀ᵐ x ∂μ, w t x ≤ K
    filter_upwards [ae_all_iff.mpr hfinal,
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (show b ≤ b + tau / 2 by linarith)) le_rfl)
        hslice] with t ht ht_slice
    -- At the limiting level, the mass on this slice is bounded by every term of the sequence.
    have hF_zero : F K t = 0 := by
      apply le_antisymm _ (hF_nonneg _ _)
      apply ge_of_tendsto' hY_limit
      intro j
      refine (integral_mono_of_nonneg (hg_nonneg K t) (ht_slice _ (hlevel_nonneg j)).1
        (Eventually.of_forall fun x => ?_)).trans (ht j)
      change max (w t x - K) 0 ≤ max (w t x - level j) 0
      exact max_le_max_right _ (sub_le_sub_left (hlevel_le j) _)
    have hg_zero : g K t =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hg_nonneg K t) (ht_slice K hK.le).1).mp hF_zero
    filter_upwards [hg_zero] with x hx
    change max (w t x - K) 0 = 0 at hx
    exact sub_nonpos.mp ((le_max_left (w t x - K) 0).trans_eq hx)
  constructor
  · simpa only [α, β, lam, μ, ρ, neg_div] using hlocal
  change ∀ᵐ t ∂ρ b, ∀ᵐ x ∂μ,
    v (x,t) - u (x,t) ≤ C₀ * M ^ α * (t - b) ^ (-(n : ℝ) / lam)
  rw [neg_div]
  rcases hM.eq_or_lt with rfl | hM_pos
  · filter_upwards [hL2.choose_spec, hmass] with t ht ht_mass
    have hmeas := (ht.2.1.aestronglyMeasurable.sub ht.1.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hzero : (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) = 0 := by
      simpa only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] using ht_mass
    filter_upwards [(lintegral_eq_zero_iff' hmeas).mp hzero] with x hx
    change ENNReal.ofReal (v (x,t) - u (x,t)) = 0 at hx
    simpa only [Real.zero_rpow hα.ne', mul_zero, zero_mul] using ENNReal.ofReal_eq_zero.mp hx
  -- A countable family of scales gives a common conull set for all rational windows.
  let Scales := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < T - b}
  have hwindows (q : Scales) : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (b + (q : ℚ) / 2) T →
      ∀ᵐ x ∂μ, v (x,t) - u (x,t) ≤ C₀ * M ^ α * (q : ℝ) ^ (-β) :=
    (ae_restrict_iff' measurableSet_Ioo).mp
      (hlocal hM_pos (q : ℝ) q.property.1 q.property.2).2
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hwindows), ae_restrict_mem measurableSet_Ioo]
    with t ht_windows ht
  have htb : 0 < t - b := sub_pos.mpr ht.1
  obtain ⟨q, hq_left, hq_right⟩ := exists_rat_btwn
    (lt_min (sub_lt_sub_right ht.2 b) (show t - b < 2 * (t - b) by linarith only [htb]))
  have hqT : (q : ℝ) < T - b := hq_right.trans_le (min_le_left _ _)
  have hqt : (q : ℝ) < 2 * (t - b) := hq_right.trans_le (min_le_right _ _)
  have hscale := Real.rpow_le_rpow_of_nonpos htb hq_left.le (neg_nonpos.mpr hβ)
  filter_upwards [ht_windows ⟨q, htb.trans hq_left, hqT⟩ ⟨by linarith only [hqt], ht.2⟩]
    with x hx
  exact hx.trans (mul_le_mul_of_nonneg_left hscale (by positivity))

set_option linter.unusedVariables false in
/-- Smoothing for a nonnegative structural difference, including its past representatives. -/
theorem _root_.PParabolic.Coefficient.Internal.differenceSmoothing
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (D : Set (Space n)) (hD : IsOpen D)
      (hgeom : D = Set.univ ∨ (∃ Q : ReferenceDomain n, Q.carrier = D))
      (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
      (hu : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
      (hv : Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
      (hL2 : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, (u (x,t)) ^ 2) + (∫ x in D, (v (x,t)) ^ 2) ≤ B)
      (hw : ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T),
        0 ≤ v z - u z ∧ v z - u z ≤ B)
      (htr : HasZeroLateralProfileOn p hD (Ioo b T)
        (fun z => v z - u z) (fun z => Gv z - Gu z))
      (hweak : WeakDifferenceLe A (spaceTimeCylinder D b T) u v Gu Gv 0)
      (M : ℝ) (hM : 0 ≤ M)
      (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t) - u (x,t))) ≤ ENNReal.ofReal M),
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
        v (x,t) - u (x,t) ≤ C * M ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
          (t - b) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) ∧
      ((∀ z : spaceTimeCylinder D b T,
        PParabolic.pastEssLiminf (spaceTimeCylinder D b T) u z = (u z.val : EReal) ∧
        PParabolic.pastEssLiminf (spaceTimeCylinder D b T) v z = (v z.val : EReal)) →
        ∀ z : spaceTimeCylinder D b T,
          v z.val - u z.val ≤ C * M ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - b) ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) := by
  obtain ⟨C, hC, hiteration⟩ := differenceLevelIteration hn p hp hp₂ ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A hA D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass
  have hslice := (hiteration A D hD hgeom b T hbt u v Gu Gv hu hv hL2 hw htr hweak M hM hmass).2
  refine ⟨hslice, ?_⟩
  intro hrep z
  let O := spaceTimeCylinder D b T
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let B : ℝ → ℝ := fun t => C * M ^ (p.val / lam) * (t - b) ^ (-(n : ℝ) / lam)
  have hO : IsOpen O := hD.prod isOpen_Ioo
  have hB (y : Space n × ℝ) (hy : y ∈ O) : ContinuousAt B y.2 := by
    have ht : b < y.2 := hy.2.1
    have hsub : ContinuousAt (fun t : ℝ => t - b) y.2 :=
      continuous_id.continuousAt.sub continuousAt_const
    exact continuousAt_const.mul (hsub.rpow_const (Or.inl (sub_ne_zero.mpr ht.ne')))
  have hcont : ContinuousOn (fun y : Space n × ℝ => B y.2) O := fun y hy =>
    ((hB y hy).comp continuous_snd.continuousAt).continuousWithinAt
  have hBmeas : AEStronglyMeasurable (fun y : Space n × ℝ => B y.2) (cylinderMeasure D b T) := by
    rw [difference_cylinder_measure]
    exact hcont.aestronglyMeasurable hO.measurableSet
  have hAE : ∀ᵐ y ∂volume.restrict O, v y - u y ≤ B y.2 := by
    rw [← difference_cylinder_measure]
    exact PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
      (volume.restrict D) (volume.restrict (Ioo b T)) (fun y => v y - u y) (fun y => B y.2)
      (hv.value_memLp.sub hu.value_memLp).aestronglyMeasurable hBmeas hslice
  exact pastRepresentativeTransfer O hO u v B hAE hB
    (fun y => (hrep y).1) (fun y => (hrep y).2) z.val z.property

end PParabolic.Coefficient.Internal
