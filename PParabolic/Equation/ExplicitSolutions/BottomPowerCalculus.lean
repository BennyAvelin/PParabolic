/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
public import PParabolic.Equation.Weak.SignAndConstants
public import Mathlib.Analysis.InnerProductSpace.NormPow
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

@[expose] def _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  K * PParabolic.spatialLength (z.1-x0) ^ (p.val/(p.val-1)) + L*(z.2-a)

/-- The conjugate radial exponent is strictly larger than one. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt (p : PParabolic.Exponent) :
    1 < p.val / (p.val - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr p.one_lt)).mpr
  linarith only []

/-- The literal power barrier is C1, including at its spatial centre. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) :
    ContDiff ℝ 1 (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) := by
  have hx : ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec (z.1-x0)) :=
    (PParabolic.HilbertVec.ofVecL n).contDiff.comp (contDiff_fst.sub contDiff_const)
  have hp := hx.norm_rpow (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)
  change ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ =>
    K*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1))+L*(z.2-a))
  simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
  exact (contDiff_const.mul hp).add (contDiff_const.mul (contDiff_snd.sub contDiff_const))

/-- Future nonnegativity uses only the actual signs of the two coefficients. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (z : PParabolic.Space n × ℝ) (ht : a ≤ z.2) :
    0 ≤ PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z := by
  exact add_nonneg (mul_nonneg hK (Real.rpow_nonneg
    (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) _))
    (mul_nonneg hL (sub_nonneg.mpr ht))

/-- The two source coefficient choices, with no assumption on the size of the deficit. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.exists_bottom_power_parameters (n : ℕ) (p : PParabolic.Exponent)
    (r η d : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ d ≤ A*r^(p.val/(p.val-1)) ∧
      (n:ℝ)*(A*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧ d ≤ L*η := by
  let q := p.val/(p.val-1)
  let A := max 0 d / r^q
  let L := max 0 ((n:ℝ)*(A*q)^(p.val-1)) + max 0 (d/η)
  have hrq : 0 < r^q := Real.rpow_pos_of_pos hr _
  have hA : 0 ≤ A := div_nonneg (le_max_left _ _) hrq.le
  have hL : 0 ≤ L := add_nonneg (le_max_left _ _) (le_max_left _ _)
  refine ⟨A, L, hA, hL, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [div_mul_cancel₀ _ hrq.ne']
    exact le_max_right _ _
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
  · have he : d/η ≤ L := (le_max_right _ _).trans
      (le_add_of_nonneg_left (le_max_left _ _))
    exact (div_le_iff₀ hη).mp he

/-- Exact p-flux of the radial gradient; the centre and the zero coefficient are included. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottom_power_radial_flux {n : ℕ} (p : PParabolic.Exponent) (K : ℝ) (hK : 0 ≤ K)
    (x : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux p ((K*(p.val/(p.val-1))*‖x‖^(p.val/(p.val-1)-2)) • x) =
      (K*(p.val/(p.val-1)))^(p.val-1) • x := by
  let q := p.val/(p.val-1)
  let B := K*q
  have hq : 0 < q := (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p))
  have hB : 0 ≤ B := mul_nonneg hK hq.le
  change PParabolic.Equation.pFlux p ((B*‖x‖^(q-2)) • x) = B^(p.val-1) • x
  by_cases hx : x = 0
  · simp only [hx, smul_zero, PParabolic.Equation.Internal.pFlux_zero]
  by_cases hB0 : B = 0
  · simp only [hB0, zero_mul, zero_smul, PParabolic.Equation.Internal.pFlux_zero,
      Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : (q-1)*(p.val-2)+(q-2) = 0 := by
    dsimp only [q]
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
    ring
  have hn : ‖(B*‖x‖^(q-2)) • x‖ = B*‖x‖^(q-1) := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB (Real.rpow_nonneg hr.le _))]
    rw [mul_assoc, ← Real.rpow_add_one hr.ne']
    congr 2
    ring
  rw [PParabolic.Equation.pFlux, hn, smul_smul]
  congr 1
  rw [Real.mul_rpow hB (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  calc
    B^(p.val-2) * ‖x‖^((q-1)*(p.val-2)) * (B*‖x‖^(q-2)) =
        (B^(p.val-2)*B) * (‖x‖^((q-1)*(p.val-2))*‖x‖^(q-2)) := by ring
    _ = B^(p.val-1) := by
      rw [← Real.rpow_add hr, he, Real.rpow_zero, mul_one,
        ← Real.rpow_add_one hBp.ne']
      congr 1
      ring

/-- Full C1 derivative of the literal barrier on space-time. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (z : PParabolic.Space n × ℝ) :
    HasFDerivAt (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L)
      (K • (((p.val/(p.val-1))*‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^(p.val/(p.val-1)-2)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec (z.1-x0)))).comp
          ((PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ)) +
       L • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) z := by
  have hx : HasFDerivAt (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec (y.1-x0))
      ((PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ)) z := by
    exact (PParabolic.HilbertVec.ofVecL n).hasFDerivAt.comp z (hasFDerivAt_fst.sub_const x0)
  have hp := (hasFDerivAt_norm_rpow (PParabolic.HilbertVec.ofVec (z.1-x0))
    (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)).comp z hx
  have he : PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L =
      (fun y : PParabolic.Space n × ℝ => K*‖PParabolic.HilbertVec.ofVec (y.1-x0)‖^(p.val/(p.val-1))+L*(y.2-a)) := by
    funext y
    rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, PParabolic.Analysis.spatialLength_eq_norm]
  rw [he]
  exact (hp.const_mul K).add ((hasFDerivAt_snd.sub_const a).const_mul L)

/-- The actual spatial gradient, with its centre value fixed by the derivative. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z =
      (K*(p.val/(p.val-1))*‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^(p.val/(p.val-1)-2)) •
        PParabolic.HilbertVec.ofVec (z.1-x0) := by
  apply PiLp.ext
  intro i
  have hb : inner ℝ (PParabolic.HilbertVec.ofVec (z.1-x0)) (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      (z.1-x0) i := by
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing, PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change fderiv ℝ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
  rw [(PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt p x0 a K L z).fderiv]
  change K*((p.val/(p.val-1))*‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^(p.val/(p.val-1)-2)*
    inner ℝ (PParabolic.HilbertVec.ofVec (z.1-x0)) (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)))+L*0 =
    (K*(p.val/(p.val-1))*‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^(p.val/(p.val-1)-2))*(z.1-x0) i
  rw [hb]
  ring

/-- The actual time derivative is the selected constant L. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z = L := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [(PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt p x0 a K L z).fderiv]
  change K*((p.val/(p.val-1))*‖PParabolic.HilbertVec.ofVec (z.1-x0)‖^(p.val/(p.val-1)-2)*
    inner ℝ (PParabolic.HilbertVec.ofVec (z.1-x0)) (0 : PParabolic.HilbertVec n))+L*1 = L
  rw [inner_zero_right, mul_zero, mul_zero, mul_one, zero_add]

/-- The flux is affine throughout all space-time, including the spatial centre. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) z) =
      (K*(p.val/(p.val-1)))^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0) := by
  rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_spatialGradient]
  exact PParabolic.Equation.Internal.Comparison.bottom_power_radial_flux p K hK _

/-- A C1 space-time function has a continuous actual spatial gradient. -/
private theorem continuous_testSpatialGradient_of_contDiff {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) := by
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_pi (fun i => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- Continuous functions have genuine Lp membership on a precompact cylinder. -/
private theorem continuous_memLp_precompact_cylinder {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    (p : PParabolic.Exponent) (f : PParabolic.Space n × ℝ → E) (hf : Continuous f)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))) :
    MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let K := closure (PParabolic.spaceTimeCylinder D b T)
  let : IsFiniteMeasure ((volume : Measure (PParabolic.Space n × ℝ)).restrict K) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hmem : MemLp f p.q ((volume : Measure (PParabolic.Space n × ℝ)).restrict K) :=
    MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hc.isClosed.measurableSet).mono (fun z hz => hC z hz))
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  exact hmem.mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- C1 raw energy membership is derived, rather than added as a premise. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.contDiff_hasEnergyOn {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) := by
  refine ⟨Wiener.Comparison.continuous_memLp_precompact_cylinder p f hf.continuous D b T hc,
    Wiener.Comparison.continuous_memLp_precompact_cylinder p _
      (Wiener.Comparison.continuous_testSpatialGradient_of_contDiff hf) D b T hc, ?_⟩
  apply Eventually.of_forall
  intro t
  have hft : ContDiff ℝ 1 (fun x : PParabolic.Space n => f (x,t)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x : PParabolic.Space n => f (x,t))
      (fun x i => fderiv ℝ (fun y : PParabolic.Space n => f (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hft)
  have hd (x : PParabolic.Space n) :
      fderiv ℝ (fun y : PParabolic.Space n => f (y,t)) x =
        (fderiv ℝ f (x,t)).comp
          ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) := by
    exact ((hf.differentiable one_ne_zero (x,t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
  have heq : (fun x i => fderiv ℝ (fun y : PParabolic.Space n => f (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      (fun x i => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,t) i) := by
    funext x i
    rw [hd]
    rfl
  rw [heq] at hw
  exact hw

/-- C1 functions satisfy both literal local Sobolev interpretations on every open set. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) {f : PParabolic.Space n × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U f ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) := by
  refine ⟨⟨hf.continuous.aestronglyMeasurable, ?_⟩,
    (Wiener.Comparison.continuous_testSpatialGradient_of_contDiff hf).aestronglyMeasurable,
      fun D _ho b T _hbt hc _hsub => PParabolic.Equation.Internal.Comparison.contDiff_hasEnergyOn p hf D b T hc⟩
  intro D ho b T hbt hc _hsub
  have hb := PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hbt hc
  obtain ⟨z, hz, hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (PParabolic.Equation.Internal.Comparison.contDiff_hasEnergyOn p hf D b T hc)) ho hb)
  exact ⟨z, hz, hzu.mono (fun _ h => h.1)⟩

/-- Integration by parts for a C1 factor and a compact smooth joint test. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts {n : ℕ}
    (f φ : PParabolic.Space n × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (v : PParabolic.Space n × ℝ) :
    (∫ z, f z * fderiv ℝ φ z v) = -(∫ z, fderiv ℝ f z v * φ z) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hdf := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hdφ := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul hdφ).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z _ => hφ.differentiable (by simp) z)

/-- The weak integrand for a constant time derivative and an affine spatial flux. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : ContDiff ℝ 1 f) (x0 : PParabolic.Space n) (L c : ℝ)
    (ht : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z = L)
    (hflux : ∀ z, PParabolic.Equation.pFlux p (G z) = c • PParabolic.HilbertVec.ofVec (z.1-x0))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ z) =
      (L-(n:ℝ)*c) * ∫ z, φ z := by
  have hiTime : Integrable (fun z => -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z)
      (volume : Measure (PParabolic.Space n × ℝ)) :=
    (hf.continuous.neg.mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (0,1)).mul_left
  have hTime : (∫ z, -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) = L*∫ z, φ z := by
    have hi := PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts f φ hf hφ hc (0,1)
    change (∫ z, f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
      -(∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z * φ z) at hi
    simp_rw [ht] at hi
    simp_rw [neg_mul]
    rw [integral_neg, hi, neg_neg, integral_const_mul]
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

/-- Weak PDE at the centre as well as away from it. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.bottom_power_barrier_weak_signs {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K)
    (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L) :
    PParabolic.IsWeakSupersolution p univ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    PParabolic.IsWeakSubsolution p univ (fun z => -PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) ∧
    Continuous (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) ∧
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L (x0,a) = 0 ∧
    (∀ z, a ≤ z.2 → 0 ≤ PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) := by
  have _ := hn
  have hL0 : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg (mul_nonneg hK (le_of_lt
      (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))) _)).trans hL
  have hs : PParabolic.IsWeakSupersolution p univ
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L) := by
    obtain ⟨hS,hG⟩ := PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p univ
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L)
    refine ⟨hS, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L), hG, ?_⟩
    intro φ hφ
    rw [Measure.restrict_univ, PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p _ _
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L) x0 L
      ((K*(p.val/(p.val-1)))^(p.val-1))
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative p x0 a K L)
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK) φ.val φ.property.1 φ.property.2.1]
    exact mul_nonneg (sub_nonneg.mpr hL) (integral_nonneg hφ)
  refine ⟨hs, (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p univ _).mp hs,
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L).continuous, ?_,
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_nonneg p x0 a K L hK hL0⟩
  simp only [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, sub_self, PParabolic.Analysis.spatialLength_eq_norm]
  change K*‖(0 : PParabolic.HilbertVec n)‖^(p.val/(p.val-1))+L*0 = 0
  rw [norm_zero, Real.zero_rpow
    (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)).ne', mul_zero, mul_zero, add_zero]

/-- A constant minus the literal upper barrier is a global weak subsolution. -/
theorem _root_.PParabolic.Equation.Internal.Comparison.constant_sub_bottomPowerBarrier_subsolution {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (a K L c : ℝ) (hK : 0 ≤ K)
    (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L) :
    PParabolic.IsWeakSubsolution p univ
      (fun z => c-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z) := by
  let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L
  let f := fun z => c-B z
  have hB : ContDiff ℝ 1 B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L
  have hf : ContDiff ℝ 1 f := contDiff_const.sub hB
  have hd (z : PParabolic.Space n × ℝ) : fderiv ℝ f z = -fderiv ℝ B z :=
    ((hB.differentiable one_ne_zero z).hasFDerivAt.const_sub c).fderiv
  have ht (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z = -L := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [hd]
    change -(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B z) = -L
    rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative]
  have hg (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z = -PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = -fderiv ℝ B z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hd]
    rfl
  have hflux (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z) =
        -((K*(p.val/(p.val-1)))^(p.val-1)) • PParabolic.HilbertVec.ofVec (z.1-x0) := by
    rw [hg]
    have hneg (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    rw [hneg, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a K L hK, neg_smul]
  obtain ⟨hs,hG⟩ := PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p univ hf
  refine ⟨hs, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hG, ?_⟩
  intro φ hφ
  rw [Measure.restrict_univ, PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p f _ hf x0 (-L)
    (-((K*(p.val/(p.val-1)))^(p.val-1))) ht hflux φ.val φ.property.1 φ.property.2.1]
  apply mul_nonpos_of_nonpos_of_nonneg
  · linarith only [hL]
  · exact integral_nonneg hφ

end Wiener.Comparison
