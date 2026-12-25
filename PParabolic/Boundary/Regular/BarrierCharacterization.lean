/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
public import PParabolic.Perron.Perron
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Perron.PerronInterior
import PParabolic.Boundary.PotentialTheory.BarrierFamilyCharacterizationForward
import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem integral_weakIntegrand_affine_flux_variable_time {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : ContDiff ℝ 1 f) (x0 : PParabolic.Space n) (c : ℝ)
    (hflux : ∀ z, PParabolic.Equation.pFlux p (G z) = c • PParabolic.HilbertVec.ofVec (z.1-x0))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ z) =
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z * φ z) - ((n:ℝ)*c) * ∫ z, φ z := by
  have hiTime : Integrable (fun z => -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z)
      (volume : Measure (PParabolic.Space n × ℝ)) :=
    (hf.continuous.neg.mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (0,1)).mul_left
  have hTime : (∫ z, -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z * φ z) := by
    have hi := PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts f φ hf hφ hc (0,1)
    change (∫ z, f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
      -(∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z * φ z) at hi
    simp_rw [neg_mul]
    rw [integral_neg, hi, neg_neg]
  have hcoord (i : Fin n) :
      (∫ z : PParabolic.Space n × ℝ, (z.1 i-x0 i)*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
        -(∫ z, φ z) := by
    have hfi : ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => z.1 i-x0 i) :=
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst).sub contDiff_const
    have hd (z : PParabolic.Space n × ℝ) :
        fderiv ℝ (fun y : PParabolic.Space n × ℝ => y.1 i-x0 i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 1 := by
      have hh := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt).comp z
        hasFDerivAt_fst).sub_const (x0 i)
      calc
        _ = _ := congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A (PParabolic.FunctionSpaces.Internal.basisVec i,0)) hh.fderiv
        _ = 1 := by
          change PParabolic.FunctionSpaces.Internal.basisVec i i = 1
          simp only [PParabolic.FunctionSpaces.Internal.basisVec_apply, ite_true]
    have hh := PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts _ φ hfi hφ hc (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    simpa only [hd, one_mul] using hh
  have hic (i : Fin n) : Integrable
      (fun z : PParabolic.Space n × ℝ => (z.1 i-x0 i)*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0))
        (volume : Measure (PParabolic.Space n × ℝ)) :=
    ((((continuous_apply i).comp continuous_fst).sub continuous_const).mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i,0)).mul_left
  have he (z : PParabolic.Space n × ℝ) :
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) =
        c * ∑ i, (z.1 i-x0 i)*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    rw [hflux, inner_smul_left]
    simp only [conj_trivial, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
      ← PParabolic.Analysis.Internal.spatialPairing_eq_inner, PParabolic.Analysis.Internal.spatialPairing, Pi.sub_apply]
  have hiSpace : Integrable
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z))
        (volume : Measure (PParabolic.Space n × ℝ)) := by
    simp_rw [he]
    exact (integrable_finsetSum Finset.univ (fun i _ => hic i)).const_mul c
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
  rw [integral_add hiTime hiSpace, hTime]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hic i)]
  simp_rw [hcoord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


/-- A C1 profile with affine flux is a weak subsolution wherever its time
derivative is bounded by the flux divergence. -/
private theorem affine_flux_weak_subsolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (x0 : PParabolic.Space n) (c : ℝ)
    (hflux : ∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z) =
      c • PParabolic.HilbertVec.ofVec (z.1-x0))
    (ht : ∀ z ∈ U, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z ≤ (n : ℝ) * c) :
    PParabolic.IsWeakSubsolution p U f := by
  obtain ⟨hS,hG⟩ := PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p U hf
  refine ⟨hS, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hG, ?_⟩
  intro φ hφ
  have hInt : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) φ.val z) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p f _ φ.val
      (fun hs => hz (φ.property.2.2 hs))
  rw [hInt, integral_weakIntegrand_affine_flux_variable_time p f _ hf x0 c hflux
      φ.val φ.property.1 φ.property.2.1]
  apply sub_nonpos.mpr
  have htime : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f) := by
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : Integrable (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z * φ.val z)
      (volume : Measure (PParabolic.Space n × ℝ)) :=
    (htime.mul φ.property.1.continuous).integrable_of_hasCompactSupport
      φ.property.2.1.mul_left
  have hJ : Integrable (fun z => ((n : ℝ) * c) * φ.val z)
      (volume : Measure (PParabolic.Space n × ℝ)) :=
    (φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1).const_mul _
  have hle : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z * φ.val z) ≤
      ∫ z, ((n : ℝ) * c) * φ.val z := by
    apply integral_mono hI hJ
    intro z
    by_cases hz : z ∈ U
    · exact mul_le_mul_of_nonneg_right (ht z hz) (hφ z)
    · have hzero : φ.val z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hz (φ.property.2.2 h)
      simp only [hzero, mul_zero, le_refl]
  simpa only [integral_const_mul] using hle

/-- The source's radial and quadratic-time data satisfy the weak inequality
on every set contained in the time slab. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (x0 : PParabolic.Space n) (t0 D j : ℝ)
    (hD : 0 < D) (hj : 0 ≤ j) (hU : ∀ z ∈ U, z.2 - t0 ≤ D) :
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1 - x0) ^ (p.val / (p.val - 1)) +
        j ^ (p.val - 1) * ((n : ℝ) / (2 * D)) * (z.2 - t0)^2
    ContDiff ℝ 1 f ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z =
      2 * (j ^ (p.val - 1) * ((n : ℝ) / (2 * D))) * (z.2-t0)) ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z =
      (j * ‖PParabolic.HilbertVec.ofVec (z.1-x0)‖ ^ (p.val/(p.val-1)-2)) •
        PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
    (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z) =
      j ^ (p.val - 1) • PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
    (∀ z ∈ U, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z - (n : ℝ) * j ^ (p.val - 1) ≤ 0) ∧
    PParabolic.IsWeakSubsolution p U f := by
  let K := j * ((p.val - 1) / p.val)
  let A := j ^ (p.val - 1) * ((n : ℝ) / (2 * D))
  let b := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 t0 K 0
  let f : PParabolic.Space n × ℝ → ℝ := fun z => b z + A * (z.2-t0)^2
  have hK : 0 ≤ K := mul_nonneg hj (div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le)
  have hb : ContDiff ℝ 1 b := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 t0 K 0
  have hf : ContDiff ℝ 1 f := by
    dsimp only [f]
    fun_prop
  have hg (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient b z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ b z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    dsimp only [f]
    change fderiv ℝ (b + (fun y : PParabolic.Space n × ℝ => A * (y.2-t0)^2)) z _ = _
    rw [fderiv_add (hb.differentiable one_ne_zero z) (by fun_prop)]
    simp only [add_apply]
    have hh : fderiv ℝ (fun y : PParabolic.Space n × ℝ => A * (y.2-t0)^2) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0 := by
      have hd := (((hasFDerivAt_snd : HasFDerivAt (fun y : PParabolic.Space n × ℝ => y.2)
        (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) z).sub_const t0).pow 2).const_mul A
      rw [hd.fderiv]
      simp
    rw [hh, add_zero]
  have ht (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z = 2*A*(z.2-t0) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    dsimp only [f]
    change fderiv ℝ (b + (fun y : PParabolic.Space n × ℝ => A * (y.2-t0)^2)) z _ = _
    rw [fderiv_add (hb.differentiable one_ne_zero z) (by fun_prop)]
    have hbz : fderiv ℝ b z (0,1) = 0 := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative p x0 t0 K 0 z
    have hd := (((hasFDerivAt_snd : HasFDerivAt (fun y : PParabolic.Space n × ℝ => y.2)
        (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) z).sub_const t0).pow 2).const_mul A
    rw [hd.fderiv]
    simp only [add_apply, hbz, zero_add]
    simp
    ring
  have he : K*(p.val/(p.val-1)) = j := by
    dsimp [K]
    field_simp [ne_of_gt p.pos, ne_of_gt (sub_pos.mpr p.one_lt)]
  have hgrad (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z =
      (j * ‖PParabolic.HilbertVec.ofVec (z.1-x0)‖ ^ (p.val/(p.val-1)-2)) •
        PParabolic.HilbertVec.ofVec (z.1-x0) := by
    rw [hg, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient p x0 t0 K 0, he]
  have hflux (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z) =
      j^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0) := by
    rw [hg, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 t0 K 0 hK, he]
  have hbound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z ≤ (n : ℝ)*j^(p.val-1) := by
    rw [ht]
    have hc : 0 ≤ j^(p.val-1) * (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hj _) (Nat.cast_nonneg n)
    have hh := mul_le_mul_of_nonneg_left (hU z hz) hc
    dsimp [A]
    have hDn : D ≠ 0 := ne_of_gt hD
    field_simp [hDn] at *
    nlinarith
  have hs := Wiener.Comparison.affine_flux_weak_subsolution p U f hf x0 (j^(p.val-1)) hflux hbound
  change ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => j * ((p.val - 1) / p.val) *
    PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) +
    j^(p.val-1)*((n : ℝ)/(2*D))*(z.2-t0)^2) ∧ _
  have hfe : f = fun z : PParabolic.Space n × ℝ => j * ((p.val - 1) / p.val) *
    PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) +
    j^(p.val-1)*((n : ℝ)/(2*D))*(z.2-t0)^2 := by
    funext z
    simp [f, b, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, K, A]
  rw [← hfe]
  exact ⟨hf,ht,hgrad,hflux,fun z hz => sub_nonpos.mpr (hbound z hz),hs⟩

private theorem barrier_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, he hz ▸ hfin⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy


/-- A continuous weak subsolution has its literal subparabolic representative. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (f : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn f U) (hsub : PParabolic.IsWeakSubsolution p U f) :
    PParabolic.IsSubparabolic p U (fun z => (f z : EReal)) := by
  have hsuper : PParabolic.IsWeakSupersolution p U (fun z => -f z) :=
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U (fun z => -f z)).mpr (by simpa only [neg_neg] using hsub)
  have hlower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ -f y := by
    intro z hz
    have hcAt : ContinuousAt f z := (hcont z hz).continuousAt (hU.mem_nhds hz)
    let m : ℝ := -f z - 1
    have hev : {y : PParabolic.Space n × ℝ | dist (f y) (f z) < 1} ∈ 𝓝 z := by
      exact hcAt.eventually (Metric.ball_mem_nhds (f z) (by norm_num : (0 : ℝ) < 1))
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, m, ?_⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    have hynear : dist (f y) (f z) < 1 := hrsub hy
    have hyabs : |f y - f z| < 1 := by simpa only [Real.dist_eq] using hynear
    have hylower := (abs_lt.mp hyabs).2
    dsimp [m]
    linarith
  obtain ⟨v, hv, hvSuper⟩ := PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source hn p U hU (fun z => -f z) hsuper hlower
  have he : EqOn v (fun z => -(f z : EReal)) U := by
    intro z hz
    have hAt : ContinuousAt (fun y => -f y) z := (hcont z hz).continuousAt (hU.mem_nhds hz) |>.neg
    rw [hv ⟨z,hz⟩]
    simpa only [EReal.coe_neg] using
      (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
        U hU (fun y => -f y) ⟨z,hz⟩ hAt)
  change PParabolic.IsSuperparabolic p U (fun z => -(f z : EReal))
  exact Wiener.Comparison.barrier_superparabolic_congr_on hvSuper he

/-- The literal source data are subparabolic on the source time slab. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_data_subparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hopen : IsOpen U) (x0 : PParabolic.Space n) (t0 D j : ℝ)
    (hD : 0 < D) (hj : 0 ≤ j) (hU : ∀ z ∈ U, z.2 - t0 ≤ D) :
    PParabolic.IsSubparabolic p U (fun z => ((j * ((p.val - 1) / p.val) *
      PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) +
      j^(p.val-1)*((n : ℝ)/(2*D))*(z.2-t0)^2 : ℝ) : EReal)) := by
  have h := PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution p U x0 t0 D j hD hj hU
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic hn p U hopen _ h.1.continuous.continuousOn h.2.2.2.2.2

/-- The literal datum is its own lower Perron competitor, and its lower
Perron envelope is the interior parabolic solution. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_data_lower_perron {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 D j : ℝ)
    (hD : 0 < D) (hj : 0 ≤ j) (hU : ∀ z ∈ U, z.2 - t0 ≤ D) :
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1 - x0) ^ (p.val / (p.val - 1)) +
        j ^ (p.val - 1) * ((n : ℝ) / (2 * D)) * (z.2 - t0)^2
    ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = f ζ.val) ∧
      (fun z => (f z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g ∧
      (∀ z, (f z : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      ∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
        ∀ z ∈ U, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z := by
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1 - x0) ^ (p.val / (p.val - 1)) +
        j ^ (p.val - 1) * ((n : ℝ) / (2 * D)) * (z.2 - t0)^2
  have hdata := PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution p U x0 t0 D j hD hj hU
  have hf : Continuous f := hdata.1.continuous
  let g : ContinuousMap (frontier U) ℝ := ⟨fun ζ => f ζ.val, hf.comp continuous_subtype_val⟩
  have hsub := PParabolic.Boundary.Internal.Comparison.barrier_data_subparabolic hn p U hopen x0 t0 D j hD hj hU
  have hbounded : BddAbove (f '' closure U) := (hbdd.isCompact_closure.image hf).bddAbove
  obtain ⟨M,hM⟩ := hbounded
  have hclass : (fun z => (f z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g := by
    refine ⟨hsub, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      exact EReal.coe_le_coe_iff.mpr (hM ⟨z, subset_closure hz, rfl⟩)
    · intro ζ
      let : (𝓝[U] ζ.val).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (frontier_subset_closure ζ.property)
      have ht : Tendsto (fun z => (f z : EReal)) (𝓝[U] ζ.val) (𝓝 (f ζ.val : EReal)) :=
        (continuous_coe_real_ereal.comp hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      change Filter.limsup (fun z => (f z : EReal)) (𝓝[U] ζ.val) ≤ (f ζ.val : EReal)
      exact le_of_eq ht.limsup_eq
  refine ⟨g, fun _ => rfl, hclass, ?_, ?_⟩
  · intro z
    exact le_iSup (fun v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g => v.1 z) ⟨_,hclass⟩
  · exact (PParabolic.Perron.Internal.PotentialTheory.perron_interior_negation_source hn p hp U hne hopen hbdd g).2.2.2

/-- Regularity also gives the source lower-Perron boundary limit. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.lower_perron_tendsto_at_regular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ξ : frontier U)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ξ)
    (g : ContinuousMap (frontier U) ℝ) :
    Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g)
      (𝓝[U] ξ.val) (𝓝 (g ξ : EReal)) := by
  have ht := (hreg (-g)).neg
  have he : (fun z => -PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U (-g) z) =
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g := by
    funext z
    exact (PParabolic.Perron.Internal.PotentialTheory.perron_literal_duality hn p U g z).symm
  rw [he] at ht
  simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using ht

/-- The source datum has its lower Perron limit zero at the regular point. -/
private theorem barrier_data_regular_perron {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 D j : ℝ)
    (hD : 0 < D) (hj : 0 ≤ j) (hU : ∀ z ∈ U, z.2 - t0 ≤ D)
    (hξ : (x0,t0) ∈ frontier U)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0), hξ⟩) :
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1 - x0) ^ (p.val / (p.val - 1)) +
        j ^ (p.val - 1) * ((n : ℝ) / (2 * D)) * (z.2 - t0)^2
    ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = f ζ.val) ∧
      (fun z => (f z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g ∧
      (∀ z, (f z : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      (∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
        ∀ z ∈ U, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) (𝓝[U] (x0,t0)) (𝓝 0) := by
  obtain ⟨g,hg,hclass,horder,hsol⟩ :=
    PParabolic.Boundary.Internal.Comparison.barrier_data_lower_perron hn p hp U hne hopen hbdd x0 t0 D j hD hj hU
  refine ⟨g,hg,hclass,horder,hsol,?_⟩
  have hg0 : g ⟨(x0,t0),hξ⟩ = 0 := by
    rw [hg]
    have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
      apply PiLp.ext
      intro i
      rfl
    simp [PParabolic.Analysis.spatialLength_eq_norm, hz, Real.zero_rpow
      (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]
  simpa only [hg0, EReal.coe_zero] using PParabolic.Boundary.Internal.Comparison.lower_perron_tendsto_at_regular hn p U ⟨(x0,t0),hξ⟩ hreg g

/-- The source's exact radial/time growth inequality. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_data_growth {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (t0 D j : ℝ) (hD : 0 < D) (z : PParabolic.Space n × ℝ) :
    min j (j ^ (p.val - 1)) *
      (((p.val - 1) / p.val) * PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) +
        ((n : ℝ)/(2*D)) * (z.2-t0)^2) ≤
      j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) +
        j ^ (p.val - 1) * ((n : ℝ)/(2*D)) * (z.2-t0)^2 := by
  let X := ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1))
  let Y := ((n : ℝ)/(2*D)) * (z.2-t0)^2
  have hX : 0 ≤ X := mul_nonneg (div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le)
    (Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _)
  have hY : 0 ≤ Y := mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right (min_le_left j (j^(p.val-1))) hX
  have h2 := mul_le_mul_of_nonneg_right (min_le_right j (j^(p.val-1))) hY
  dsimp [X,Y] at *
  nlinarith

/-- The source growth factor tends to infinity along the natural indices. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_growth_factor_tendsto_atTop (p : PParabolic.Exponent) :
    Tendsto (fun j : ℕ => min (j : ℝ) ((j : ℝ) ^ (p.val-1))) atTop atTop := by
  have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun j : ℕ => (j : ℝ) ^ (p.val-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr p.one_lt)).comp hcast
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 hcast b), (tendsto_atTop.1 hpow b)] with j hj hp
  exact le_min hj hp

/-- Away from the distinguished point the source datum is strictly positive. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_data_pos {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (t0 D j : ℝ) (hD : 0 < D) (hj : 0 < j)
    (z : PParabolic.Space n × ℝ) (hz : z ≠ (x0,t0)) :
    0 < j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) +
        j ^ (p.val - 1) * ((n : ℝ)/(2*D)) * (z.2-t0)^2 := by
  have hcoef : 0 < j * ((p.val - 1)/p.val) :=
    mul_pos hj (div_pos (sub_pos.mpr p.one_lt) p.pos)
  have htime : 0 < j ^ (p.val-1) * ((n : ℝ)/(2*D)) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    positivity
  by_cases hx : z.1 = x0
  · have ht : z.2 ≠ t0 := by
      intro ht
      apply hz
      exact Prod.ext hx ht
    have hs : 0 < (z.2-t0)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    have hspace : 0 ≤ PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) :=
      Real.rpow_nonneg (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _
    exact add_pos_of_nonneg_of_pos (mul_nonneg hcoef.le hspace) (mul_pos htime hs)
  · have hv : PParabolic.HilbertVec.ofVec (z.1-x0) ≠ 0 := by
      intro he
      apply hx
      apply sub_eq_zero.mp
      have he' := congrArg PParabolic.HilbertVec.toVec he
      change PParabolic.HilbertVec.toVec (PParabolic.HilbertVec.ofVec (z.1-x0)) = PParabolic.HilbertVec.toVec (0 : PParabolic.HilbertVec n) at he'
      rw [PParabolic.HilbertVec.toVec_ofVec] at he'
      exact he'
    have hr : 0 < PParabolic.spatialLength (z.1-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_pos_iff.mpr hv
    have hs : 0 < PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) := Real.rpow_pos_of_pos hr _
    exact add_pos_of_pos_of_nonneg (mul_pos hcoef hs) (mul_nonneg htime.le (sq_nonneg _))

/-- The literal continuous weak supersolution is superparabolic. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (f : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn f U) (hsuper : PParabolic.IsWeakSupersolution p U f) :
    PParabolic.IsSuperparabolic p U (fun z => (f z : EReal)) := by
  have hsub := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U f).mp hsuper
  have hs := PParabolic.Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic hn p U hU (fun z => -f z) hcont.neg hsub
  change PParabolic.IsSuperparabolic p U (fun z => -((-f z : ℝ) : EReal)) at hs
  simpa only [EReal.coe_neg, neg_neg] using hs

/-- The source Perron datum yields a positive continuous superparabolic
envelope, with its prescribed boundary value and pointwise growth. -/
private theorem barrier_data_perron_properties {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 D j : ℝ)
    (hD : 0 < D) (hj : 0 < j) (hU : ∀ z ∈ U, z.2 - t0 ≤ D)
    (hξ : (x0,t0) ∈ frontier U)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0), hξ⟩) :
    let f : PParabolic.Space n × ℝ → ℝ := fun z =>
      j * ((p.val - 1) / p.val) * PParabolic.spatialLength (z.1 - x0) ^ (p.val / (p.val - 1)) +
        j ^ (p.val - 1) * ((n : ℝ) / (2 * D)) * (z.2 - t0)^2
    ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = f ζ.val) ∧
      PParabolic.IsSuperparabolic p U (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) ∧
      ContinuousOn (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) U ∧
      (∀ z ∈ U, 0 < PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      (∀ z, ((min j (j ^ (p.val-1)) *
        (((p.val - 1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
          ((n : ℝ)/(2*D))*(z.2-t0)^2) : ℝ) : EReal) ≤
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
      Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) (𝓝[U] (x0,t0)) (𝓝 0) := by
  obtain ⟨g,hg,_hclass,horder,⟨H,hH,hident⟩,hlimit⟩ :=
    barrier_data_regular_perron hn p hp U hne hopen hbdd x0 t0 D j hD hj.le hU hξ hreg
  have hweak : PParabolic.IsWeakSupersolution p U H := by
    rcases hH.2 with ⟨hloc,G,hG,heq⟩
    exact ⟨hloc,G,hG,fun φ _ => (heq φ).symm.le⟩
  have hsuper := PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic hn p U hopen H hH.1 hweak
  have hsuperEnv : PParabolic.IsSuperparabolic p U (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) :=
    barrier_superparabolic_congr_on hsuper hident
  have hcont : ContinuousOn (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) U :=
    (continuous_coe_real_ereal.comp_continuousOn hH.1).congr (fun z hz => (hident z hz).symm)
  have hξU : (x0,t0) ∉ U := by
    rw [hopen.frontier_eq] at hξ
    exact hξ.2
  refine ⟨g,hg,hsuperEnv,hcont,?_,?_,hlimit⟩
  · intro z hz
    have hneq : z ≠ (x0,t0) := by
      intro he
      subst z
      exact hξU hz
    have hpz := PParabolic.Boundary.Internal.Comparison.barrier_data_pos hn p x0 t0 D j hD hj z hneq
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hpz) (horder z)
  · intro z
    exact (EReal.coe_le_coe_iff.mpr (PParabolic.Boundary.Internal.Comparison.barrier_data_growth p x0 t0 D j hD z)).trans (horder z)

/-- The distinguished source distance is continuous, nonnegative, and
vanishes exactly at the boundary point. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_distance_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (t0 D : ℝ) (hD : 0 < D) :
    let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        ((n : ℝ)/(2*D))*(z.2-t0)^2
    Continuous d ∧ (∀ z, 0 ≤ d z ∧ (d z = 0 ↔ z = (x0,t0))) := by
  have hd := PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution p (∅ : Set (PParabolic.Space n × ℝ)) x0 t0 D 1 hD
    (by norm_num) (by simp)
  have hc := hd.1.continuous
  refine ⟨?_, ?_⟩
  · simpa using hc
  · intro z
    have hnon : 0 ≤ ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        ((n : ℝ)/(2*D))*(z.2-t0)^2 := by
      have hA : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
      have hB : 0 ≤ (n : ℝ)/(2*D) := div_nonneg (Nat.cast_nonneg n) (by positivity)
      exact add_nonneg (mul_nonneg hA (Real.rpow_nonneg (by
        rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _)) (mul_nonneg hB (sq_nonneg _))
    refine ⟨hnon, ?_⟩
    constructor
    · intro hz
      by_contra hne
      have hpz := PParabolic.Boundary.Internal.Comparison.barrier_data_pos hn p x0 t0 D 1 hD (by norm_num) z hne
      have hpz' : 0 < ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
          ((n : ℝ)/(2*D))*(z.2-t0)^2 := by simpa using hpz
      linarith
    · intro hz
      subst z
      have hzero : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
        apply PiLp.ext
        intro i
        rfl
      simp [PParabolic.Analysis.spatialLength_eq_norm, hzero, Real.zero_rpow
        (ne_of_gt (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))]

/-- The Perron envelopes form the source's positive continuous
superparabolic sequence and satisfy every prescribed growth height. -/
private theorem barrier_perron_sequence_growth {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 D : ℝ)
    (hD : 0 < D) (hU : ∀ z ∈ U, z.2 - t0 ≤ D)
    (hξ : (x0,t0) ∈ frontier U)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩) :
    let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        ((n : ℝ)/(2*D))*(z.2-t0)^2
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal,
      (∀ j, PParabolic.IsSuperparabolic p U (w j) ∧ ContinuousOn (w j) U ∧
        (∀ z ∈ U, 0 < w j z) ∧ Tendsto (w j) (𝓝[U] (x0,t0)) (𝓝 0)) ∧
      (∀ j : ℕ, ∃ g : ContinuousMap (frontier U) ℝ,
        (∀ ζ, g ζ = (j+1 : ℝ)*((p.val-1)/p.val)*
          PParabolic.spatialLength (ζ.val.1-x0)^(p.val/(p.val-1)) +
          (j+1 : ℝ)^(p.val-1)*((n : ℝ)/(2*D))*(ζ.val.2-t0)^2) ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) ∧
      Continuous d ∧ (∀ z, 0 ≤ d z ∧ (d z = 0 ↔ z = (x0,t0))) ∧
      (∀ k : ℕ, ∃ j, ∀ z ∈ U, ((k : ℝ)*d z : EReal) ≤ w j z) := by
  classical
  choose g hg hsuper hcont hpos hgrowth hlimit using fun j : ℕ =>
    barrier_data_perron_properties hn p hp U hne hopen hbdd x0 t0 D (j+1 : ℝ) hD
      (by positivity) hU hξ hreg
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j =>
    PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U (g j)
  obtain ⟨hdcont,hd⟩ := PParabolic.Boundary.Internal.Comparison.barrier_distance_source hn p x0 t0 D hD
  refine ⟨w, ?_, ?_, hdcont, hd, ?_⟩
  · intro j
    exact ⟨hsuper j,hcont j,hpos j,hlimit j⟩
  · intro j
    exact ⟨g j,hg j,rfl⟩
  · intro k
    have hlim : Tendsto (fun j : ℕ => min ((j+1 : ℕ) : ℝ)
        (((j+1 : ℕ) : ℝ)^(p.val-1))) atTop atTop :=
      (PParabolic.Boundary.Internal.Comparison.barrier_growth_factor_tendsto_atTop p).comp (tendsto_add_atTop_nat 1)
    obtain ⟨j,hj⟩ := (tendsto_atTop.1 hlim (k : ℝ)).exists
    refine ⟨j, ?_⟩
    intro z _hz
    have hm := mul_le_mul_of_nonneg_right hj (hd z).1
    have hh := hgrowth j z
    apply (EReal.coe_le_coe_iff.mpr hm).trans
    simpa only [Nat.cast_add, Nat.cast_one] using hh

/-- Strong growth and a continuous point-separating distance give the
source boundary separation, uniformly away from the distinguished point. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (d : PParabolic.Space n × ℝ → ℝ) (hcont : Continuous d)
    (hd : ∀ z, 0 ≤ d z ∧ (d z = 0 ↔ z = ξ))
    (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hgrowth : ∀ k : ℕ, ∃ j, ∀ z ∈ U, ((k : ℝ)*d z : EReal) ≤ w j z) :
    ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, ∀ ζ ∈ frontier U,
      1 / (k : ℝ) ≤ Real.sqrt (PParabolic.spatialLength (ζ.1 - ξ.1)^2 + (ζ.2 - ξ.2)^2) →
      (k : EReal) ≤ Filter.liminf (w j) (𝓝[U] ζ) := by
  classical
  intro k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
      Real.sqrt (PParabolic.spatialLength (z.1-ξ.1)^2 + (z.2-ξ.2)^2)) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    fun_prop
  let K : Set (PParabolic.Space n × ℝ) := frontier U ∩ {z | 1/(k : ℝ) ≤
    Real.sqrt (PParabolic.spatialLength (z.1-ξ.1)^2 + (z.2-ξ.2)^2)}
  have hclosed : IsClosed {z : PParabolic.Space n × ℝ | 1/(k : ℝ) ≤
      Real.sqrt (PParabolic.spatialLength (z.1-ξ.1)^2 + (z.2-ξ.2)^2)} :=
    isClosed_le continuous_const hrad
  have hcompact : IsCompact K := (hbdd.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).inter_right hclosed
  by_cases hne : K.Nonempty
  · obtain ⟨z0,hz0,hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
    have hzneq : z0 ≠ ξ := by
      intro he
      subst z0
      have hr := hz0.2
      simp [PParabolic.Analysis.spatialLength_eq_norm] at hr
      omega
    have hc : 0 < d z0 := lt_of_le_of_ne (hd z0).1 (Ne.symm (fun h => hzneq ((hd z0).2.mp h)))
    obtain ⟨J,hJ⟩ := exists_nat_gt ((k : ℝ) / d z0)
    obtain ⟨j,hj⟩ := hgrowth J
    refine ⟨j, ?_⟩
    intro ζ hζ hsep
    have hζK : ζ ∈ K := ⟨hζ,hsep⟩
    have hmd : d z0 ≤ d ζ := hmin hζK
    have hheight : (k : ℝ) ≤ (J : ℝ)*d ζ := by
      have hh := (div_lt_iff₀ hc).mp hJ
      nlinarith [mul_nonneg (Nat.cast_nonneg J) (sub_nonneg.mpr hmd)]
    have ht : Tendsto (fun z => (((J : ℝ)*d z : ℝ) : EReal))
        (𝓝[U] ζ) (𝓝 (((J : ℝ)*d ζ : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp (continuous_const.mul hcont)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hineq : (fun z => (((J : ℝ)*d z : ℝ) : EReal)) ≤ᶠ[𝓝[U] ζ] w j := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hj z hz
    let : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
    have hlim := Filter.liminf_le_liminf hineq
    rw [ht.liminf_eq] at hlim
    exact (EReal.coe_le_coe_iff.mpr hheight).trans hlim
  · refine ⟨0, ?_⟩
    intro ζ hζ hsep
    exact (hne ⟨ζ, hζ,hsep⟩).elim

/-- Source Perron data form a strong barrier family on the time slab. -/
private theorem barrier_perron_strong_family_on_slab {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 D : ℝ)
    (hD : 0 < D) (hU : ∀ z ∈ U, z.2 - t0 ≤ D)
    (hξ : (x0,t0) ∈ frontier U)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩) :
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal, PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U (x0,t0) w ∧
      (∀ j : ℕ, ∃ g : ContinuousMap (frontier U) ℝ,
        (∀ ζ, g ζ = (j+1 : ℝ)*((p.val-1)/p.val)*
          PParabolic.spatialLength (ζ.val.1-x0)^(p.val/(p.val-1)) +
          (j+1 : ℝ)^(p.val-1)*((n : ℝ)/(2*D))*(ζ.val.2-t0)^2) ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) := by
  let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        ((n : ℝ)/(2*D))*(z.2-t0)^2
  obtain ⟨w, hw, hpinned, hdcont, hd, hgrowth⟩ :=
    barrier_perron_sequence_growth hn p hp U hne hopen hbdd x0 t0 D hD hU hξ hreg
  have hsep := PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation U hbdd (x0,t0) d hdcont hd w hgrowth
  refine ⟨w, ⟨?_, ?_, ?_⟩, hpinned⟩
  · refine ⟨?_, hsep⟩
    intro j
    exact ⟨(hw j).2.2.1, (hw j).1, (hw j).2.2.2⟩
  · exact fun j => (hw j).2.1
  · refine ⟨d, hdcont.continuousOn, ?_, ?_⟩
    · intro z _hz
      exact hd z
    · intro k _hk
      exact hgrowth k

/-- The literal Euclidean space-time diameter is positive and controls
the time distance to every boundary point. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.source_diameter_time_bound {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (hne : U.Nonempty) (hopen : IsOpen U) (hbdd : Bornology.IsBounded U)
    (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier U) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let D := sSup (distE '' (U ×ˢ U))
    0 < D ∧ (∀ z ∈ closure U, |z.2-ξ.2| ≤ D) := by
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let D := sSup (distE '' (U ×ˢ U))
  have hc : Continuous distE := by
    dsimp [distE]
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    fun_prop
  have hb : BddAbove (distE '' (U ×ˢ U)) :=
    ((hbdd.isCompact_closure.prod hbdd.isCompact_closure).image hc).bddAbove.mono
      (image_mono (prod_mono subset_closure subset_closure))
  have hle (a b : PParabolic.Space n × ℝ) (ha : a ∈ U) (hb' : b ∈ U) : distE (a,b) ≤ D :=
    le_csSup hb ⟨(a,b),⟨ha,hb'⟩,rfl⟩
  obtain ⟨z,hz⟩ := hne
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hopen z hz
  let y : PParabolic.Space n × ℝ := (z.1,z.2+r/2)
  have hy : y ∈ U := by
    apply hrU
    simp only [Metric.mem_ball, y, Prod.dist_eq, dist_self, Real.dist_eq]
    have : |(z.2+r/2)-z.2| < r := by rw [show (z.2+r/2)-z.2 = r/2 by ring, abs_of_pos (half_pos hr)]; linarith
    simpa using this
  have htime (a b : PParabolic.Space n × ℝ) : |a.2-b.2| ≤ distE (a,b) := by
    dsimp [distE]
    rw [← Real.sqrt_sq_eq_abs (a.2-b.2)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (PParabolic.spatialLength (a.1-b.1))]
  have hD : 0 < D := by
    have hh := htime y z
    have hp : 0 < |y.2-z.2| := by simp [y, ne_of_gt hr]
    exact hp.trans_le (hh.trans (hle y z hy hz))
  refine ⟨hD, ?_⟩
  have haux (a : PParabolic.Space n × ℝ) (ha : a ∈ U) : |a.2-ξ.2| ≤ D := by
    have hclosed : IsClosed {b : PParabolic.Space n × ℝ | distE (a,b) ≤ D} :=
      isClosed_le (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
    have hξbound : distE (a,ξ) ≤ D :=
      closure_minimal (fun b hb' => hle a b ha hb') hclosed (frontier_subset_closure hξ)
    exact (htime a ξ).trans hξbound
  have hclosed : IsClosed {a : PParabolic.Space n × ℝ | |a.2-ξ.2| ≤ D} :=
    isClosed_le ((continuous_snd.sub continuous_const).abs) continuous_const
  have hsub : U ⊆ {a : PParabolic.Space n × ℝ | |a.2-ξ.2| ≤ D} :=
    fun a ha => haux a ha
  exact closure_minimal hsub hclosed

/-- The divergence of the source's affine spatial flux is the dimension,
in the distributional sense. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.source_spatial_identity_distribution {n : ℕ}
    (x0 : PParabolic.Space n) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ z, ∑ i : Fin n, (z.1 i-x0 i)*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
      -((n : ℝ)* ∫ z, φ z) := by
  have hcoord (i : Fin n) :
      (∫ z : PParabolic.Space n × ℝ, (z.1 i-x0 i)*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
        -(∫ z, φ z) := by
    have hfi : ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => z.1 i-x0 i) :=
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst).sub contDiff_const
    have hd (z : PParabolic.Space n × ℝ) :
        fderiv ℝ (fun y : PParabolic.Space n × ℝ => y.1 i-x0 i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 1 := by
      have hh := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt).comp z
        hasFDerivAt_fst).sub_const (x0 i)
      calc
        _ = _ := congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A (PParabolic.FunctionSpaces.Internal.basisVec i,0)) hh.fderiv
        _ = 1 := by
          change PParabolic.FunctionSpaces.Internal.basisVec i i = 1
          simp only [PParabolic.FunctionSpaces.Internal.basisVec_apply, ite_true]
    have hh := PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts _ φ hfi hφ hc (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    simpa only [hd, one_mul] using hh
  have hic (i : Fin n) : Integrable
      (fun z : PParabolic.Space n × ℝ => (z.1 i-x0 i)*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0))
        (volume : Measure (PParabolic.Space n × ℝ)) :=
    ((((continuous_apply i).comp continuous_fst).sub continuous_const).mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i,0)).mul_left
  rw [integral_finsetSum _ (fun i _ => hic i)]
  simp_rw [hcoord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The source converse construction, including the literal diameter, data,
distributional flux, Perron limits, and strong barrier family. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.regular_point_source_strong_barrier {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (x0 : PParabolic.Space n) (t0 : ℝ)
    (hξ : (x0,t0) ∈ frontier U)
    (hreg : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨(x0,t0),hξ⟩) :
    let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
    let D := sSup (distE '' (U ×ˢ U))
    let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        ((n : ℝ)/(2*D))*(z.2-t0)^2
    let φ : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1))
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*D))*(z.2-t0)^2
    0 < D ∧ (∀ z ∈ closure U, |z.2-t0| ≤ D) ∧
    Continuous d ∧ (∀ z, 0 ≤ d z ∧ (d z = 0 ↔ z = (x0,t0))) ∧
    (∀ (j : ℕ) z, min (j : ℝ) ((j : ℝ)^(p.val-1))*d z ≤ ψ j z) ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z =
      (‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^((2-p.val)/(p.val-1))) • PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
    (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) = PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
    (∀ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      (∫ z, ∑ i : Fin n, (z.1 i-x0 i)*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
        -((n : ℝ)* ∫ z, η z)) ∧
    (∀ j, ContDiff ℝ 1 (ψ j) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z =
        2 * ((j : ℝ)^(p.val-1)*((n : ℝ)/(2*D)))*(z.2-t0)) ∧
      (∀ z, PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) z) =
        (j : ℝ)^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0)) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z - (n : ℝ)*(j : ℝ)^(p.val-1) =
        (j : ℝ)^(p.val-1)*(n : ℝ)*((z.2-t0)/D - 1)) ∧
      (∀ z ∈ U, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z -
        (n : ℝ)*(j : ℝ)^(p.val-1) ≤ 0) ∧
      (∀ z ∈ U, 1 ≤ j → 0 < ψ j z) ∧
      PParabolic.IsWeakSubsolution p U (ψ j) ∧
      PParabolic.IsSubparabolic p U (fun z => (ψ j z : EReal)) ∧
      ∃ g : ContinuousMap (frontier U) ℝ, (∀ ζ, g ζ = ψ j ζ.val) ∧
        (fun z => (ψ j z : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U g ∧
        (∀ z, (ψ j z : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
        (∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
          ∀ z ∈ U, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z) ∧
        Tendsto (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g) (𝓝[U] (x0,t0)) (𝓝 0)) ∧
    Tendsto (fun j : ℕ => min (j : ℝ) ((j : ℝ)^(p.val-1))) atTop atTop ∧
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal, PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U (x0,t0) w ∧
      (∀ j : ℕ, ∃ g : ContinuousMap (frontier U) ℝ,
        (∀ ζ, g ζ = ψ (j+1) ζ.val) ∧
        w j = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g ∧
        (∀ z, (ψ (j+1) z : EReal) ≤ w j z) ∧
        ∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
          ∀ z ∈ U, (H z : EReal) = w j z) := by
  let distE : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) → ℝ := fun a =>
      Real.sqrt (PParabolic.spatialLength (a.1.1-a.2.1)^2+(a.1.2-a.2.2)^2)
  let D := sSup (distE '' (U ×ˢ U))
  let d : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        ((n : ℝ)/(2*D))*(z.2-t0)^2
  let φ : PParabolic.Space n × ℝ → ℝ := fun z =>
      ((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1))
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (j : ℝ)*((p.val-1)/p.val)*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) +
        (j : ℝ)^(p.val-1)*((n : ℝ)/(2*D))*(z.2-t0)^2
  obtain ⟨hD,htime⟩ := PParabolic.Boundary.Internal.Comparison.source_diameter_time_bound U hne hopen hbdd (x0,t0) hξ
  have hU : ∀ z ∈ U, z.2-t0 ≤ D := fun z hz =>
    (le_abs_self (z.2-t0)).trans (htime z (subset_closure hz))
  have hd := PParabolic.Boundary.Internal.Comparison.barrier_distance_source hn p x0 t0 D hD
  have hc : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have he : ((p.val-1)/p.val)*(p.val/(p.val-1)) = 1 := by
    field_simp [ne_of_gt p.pos, ne_of_gt (sub_pos.mpr p.one_lt)]
  have hφ : φ = PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 t0 ((p.val-1)/p.val) 0 := by
    funext z
    simp [φ, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
  have hexp : p.val/(p.val-1)-2 = (2-p.val)/(p.val-1) := by
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
    ring
  have hgrad (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z =
      (‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^((2-p.val)/(p.val-1))) • PParabolic.HilbertVec.ofVec (z.1-x0) := by
    rw [hφ, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient p x0 t0 ((p.val-1)/p.val) 0, he, one_mul, hexp]
  have hflux (z : PParabolic.Space n × ℝ) : PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) =
      PParabolic.HilbertVec.ofVec (z.1-x0) := by
    rw [hφ, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 t0 ((p.val-1)/p.val) 0 hc, he, Real.one_rpow, one_smul]
  refine ⟨hD,htime,hd.1,hd.2,?_,hgrad,hflux,?_,?_,PParabolic.Boundary.Internal.Comparison.barrier_growth_factor_tendsto_atTop p,?_⟩
  · intro j z
    exact PParabolic.Boundary.Internal.Comparison.barrier_data_growth p x0 t0 D j hD z
  · intro η hη hcη
    exact PParabolic.Boundary.Internal.Comparison.source_spatial_identity_distribution x0 η hη hcη
  · intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hdata := PParabolic.Boundary.Internal.Comparison.barrier_data_weak_subsolution p U x0 t0 D j hD hj hU
    have hsub := PParabolic.Boundary.Internal.Comparison.barrier_data_subparabolic hn p U hopen x0 t0 D j hD hj hU
    have hperron := Wiener.Comparison.barrier_data_regular_perron hn p hp U hne hopen hbdd x0 t0 D j hD hj hU hξ hreg
    have heq (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j) z -
        (n : ℝ)*(j : ℝ)^(p.val-1) =
        (j : ℝ)^(p.val-1)*(n : ℝ)*((z.2-t0)/D - 1) := by
      rw [hdata.2.1 z]
      field_simp [ne_of_gt hD]
    have hpos (z : PParabolic.Space n × ℝ) (hz : z ∈ U) (hj1 : 1 ≤ j) : 0 < ψ j z := by
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hj1)
      have hnot : (x0,t0) ∉ U := by
        rw [hopen.frontier_eq] at hξ
        exact hξ.2
      have hneq : z ≠ (x0,t0) := by
        intro h
        subst z
        exact hnot hz
      exact PParabolic.Boundary.Internal.Comparison.barrier_data_pos hn p x0 t0 D j hD hjpos z hneq
    exact ⟨hdata.1,hdata.2.1,hdata.2.2.2.1,heq,hdata.2.2.2.2.1,hpos,
      hdata.2.2.2.2.2,hsub,hperron⟩
  · obtain ⟨w, hw, hpin⟩ :=
      Wiener.Comparison.barrier_perron_strong_family_on_slab hn p hp U hne hopen hbdd x0 t0 D hD hU hξ hreg
    refine ⟨w,hw,?_⟩
    intro j
    obtain ⟨g,hg,hwg⟩ := hpin j
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    obtain ⟨g',hg',_hc,horder,⟨H,hH,hHid⟩,_hlim⟩ :=
      Wiener.Comparison.barrier_data_regular_perron hn p hp U hne hopen hbdd x0 t0 D ((j : ℝ)+1)
        hD hj hU hξ hreg
    have hgg : g' = g := by
      apply ContinuousMap.ext
      intro ζ
      rw [hg' ζ, hg ζ]
    subst g'
    refine ⟨g, ?_, hwg, ?_, H,hH,?_⟩
    · simpa only [ψ, Nat.cast_add, Nat.cast_one] using hg
    · intro z
      rw [hwg]
      simpa only [ψ, Nat.cast_add, Nat.cast_one] using horder z
    · intro z hz
      rw [hwg]
      exact hHid z hz

/-- The full barrier characterization for the original source domain. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_characterization_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier U) :
    (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩ ↔
      ∃ w, PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ w) ∧
    (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩ ↔
      ∃ w, PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ w) := by
  have hforward (w : ℕ → PParabolic.Space n × ℝ → EReal) (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ w) :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩ := by
    exact (PParabolic.Boundary.Internal.PotentialTheory.barrier_family_characterization_forward_source hn p hp
      U hne hopen hbdd ξ hξ w hw (0 : ContinuousMap (frontier U) ℝ) 1 (by norm_num)).2
  have hstrong : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩ →
      ∃ w, PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ w := by
    intro hreg
    rcases ξ with ⟨x0,t0⟩
    have h := PParabolic.Boundary.Internal.Comparison.regular_point_source_strong_barrier hn p hp U hne hopen hbdd x0 t0 hξ hreg
    obtain ⟨w,hw,_hpin⟩ := h.2.2.2.2.2.2.2.2.2.2
    exact ⟨w,hw⟩
  constructor
  · constructor
    · intro hreg
      obtain ⟨w,hw⟩ := hstrong hreg
      exact ⟨w,hw.1⟩
    · rintro ⟨w,hw⟩
      exact hforward w hw
  · exact ⟨hstrong, fun ⟨w,hw⟩ => hforward w hw.1⟩

end Wiener.Comparison
