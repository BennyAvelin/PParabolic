/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.TestFunctions.TimeCutoff
public import PParabolic.Equation.Weak.Basic.Integrability
public import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.Regularity.Moser.Cutoff.Transition
import PParabolic.Supersolutions.Continuation.ZeroPastPasting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! Seam pairings for continuation across a time slice.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace PParabolic.Supersolutions.Internal.Continuation

/-- construct the nonnegative old-side cutoff test, supported through `τ + δ`.
Its time factor is the complement of the fixed smooth step on `[τ, τ + δ]`.-/
theorem continue_seam_pairings_past_cutoff_test {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T τ S δ : ℝ)
    (_hbτ : b < τ) (_hτS : τ < S) (hτδT : τ + δ < T)
    (hδ : 0 < δ)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b S))
    (hφnonneg : ∀ z, 0 ≤ φ.val z) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T),
      (∀ z, ψ.val z =
        (1 - PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ z.2) * φ.val z) ∧
      (∀ z, 0 ≤ ψ.val z) := by
  classical
  let q : ℝ → ℝ := PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ
  let η : PParabolic.Space n × ℝ → ℝ := fun z => 1 - q z.2
  let f : PParabolic.Space n × ℝ → ℝ := fun z => η z * φ.val z
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := by
    dsimp [η]
    exact contDiff_const.sub (hq.comp contDiff_snd)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    dsimp [f]
    exact hη.mul φ.property.1
  have hcompact : HasCompactSupport f := by
    dsimp [f]
    exact φ.property.2.1.mul_left
  have hsupport_phi : tsupport f ⊆ PParabolic.spaceTimeCylinder D b S :=
    (tsupport_mul_subset_right (f := η) (g := φ.val)).trans φ.property.2.2
  have hsupport_top : tsupport f ⊆ {z : PParabolic.Space n × ℝ | z.2 ≤ τ + δ} := by
    apply closure_minimal ?_ (isClosed_Iic.preimage continuous_snd)
    intro z hz
    change f z ≠ 0 at hz
    have hηne : η z ≠ 0 := left_ne_zero_of_mul hz
    by_contra hnot
    change ¬ z.2 ≤ τ + δ at hnot
    have hratio : 2 ≤ (z.2 - (τ - δ)) / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith [not_le.mp hnot]
    have harg : 1 ≤ (z.2 - (τ - δ)) / δ - 1 := by linarith
    have hqone : q z.2 = 1 := by
      dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
      exact Real.smoothTransition.one_of_one_le harg
    apply hηne
    simp [η, hqone]
  have hsupport : tsupport f ⊆ PParabolic.spaceTimeCylinder D b T := by
    intro z hz
    have hp := hsupport_phi hz
    have ht := hsupport_top hz
    exact ⟨hp.1, hp.2.1, lt_of_le_of_lt ht hτδT⟩
  have hstep (t : ℝ) : 0 ≤ q t ∧ q t ≤ 1 := by
    dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b T) := ⟨f, hf, hcompact, hsupport⟩
  refine ⟨ψ, ?_, ?_⟩
  · intro z
    rfl
  · intro z
    dsimp [ψ, f, η]
    exact mul_nonneg (sub_nonneg.mpr (hstep z.2).2) (hφnonneg z)

/-- the nonnegative old-side cutoff test also has an integrable source weak
integrand on the full source cylinder.-/
theorem continue_seam_pairings_past_cutoff_integrable {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ S δ : ℝ} (_hbτ : b < τ) (hτS : τ < S)
    (hτδT : τ + δ < T) (hδ : 0 < δ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b S))
    (hφnonneg : ∀ z, 0 ≤ φ.val z) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier b T),
      (∀ z, ψ.val z =
        (1 - PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ z.2) * φ.val z) ∧
      (∀ z, 0 ≤ ψ.val z) ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) := by
  obtain ⟨ψ, hψ, hψnonneg⟩ :=
    continue_seam_pairings_past_cutoff_test D.carrier b T τ S δ
      _hbτ hτS hτδT hδ φ hφnonneg
  have hInt :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      henergy D.geometry.2.2.1 ψ.property.1 ψ.property.2.1
  exact ⟨ψ, hψ, hψnonneg, hInt⟩

/-- the signed product rule for a smooth temporal cutoff and a joint test. -/
theorem continue_seam_pairings_product_rule {n : ℕ}
    (p : PParabolic.Exponent) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {D : Set (PParabolic.Space n)} {b S : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b S))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G
        (fun y => χ y.2 * φ.val y) z =
      χ z.2 * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z -
        u z * φ.val z * deriv χ z.2 := by
  let q : PParabolic.Space n × ℝ → ℝ := fun y => χ y.2
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := hχ.comp contDiff_snd
  have hqD : DifferentiableAt ℝ q z := (hq.differentiable (by simp)).differentiableAt
  have hφD : DifferentiableAt ℝ φ.val z :=
    (φ.property.1.differentiable (by simp)).differentiableAt
  have hqF : fderiv ℝ q z = (fderiv ℝ χ z.2).comp
      (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
    simpa only [fderiv_snd, Function.comp_def] using
      (fderiv_comp z (hχ.differentiable (by simp)).differentiableAt differentiableAt_snd)
  have hfd := fderiv_mul hqD hφD
  have htime :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun y => χ y.2 * φ.val y) z =
        χ z.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          φ.val z * deriv χ z.2 := by
    change fderiv ℝ (q * φ.val) z (0, 1) = _
    rw [hfd, hqF]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    have hsnd : (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (0, 1) = 1 := rfl
    rw [hsnd, fderiv_apply_one_eq_deriv]
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    simp [q]
  have hgradient :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (fun y => χ y.2 * φ.val y) z =
        χ z.2 • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (q * φ.val) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hfd, hqF]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    have hsnd : (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0 := rfl
    rw [hsnd]
    simp only [map_zero, mul_zero, add_zero,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
      PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
    simp [q]
  unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
  rw [htime, hgradient, inner_smul_right]
  ring

private noncomputable def continueTransitionDerivBound : ℝ :=
  Classical.choose PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound

private theorem continue_transition_deriv_bound_spec :
    0 ≤ continueTransitionDerivBound ∧
      ∀ t, |deriv Real.smoothTransition t| ≤ continueTransitionDerivBound :=
  Classical.choose_spec PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound

private theorem continue_past_cutoff_deriv_formula {τ δ t : ℝ} (hδ : δ ≠ 0) :
    deriv (PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ) t =
      deriv Real.smoothTransition ((t - τ) / δ) * δ⁻¹ := by
  let g : ℝ → ℝ := fun r => (r - (τ - δ)) / δ - 1
  have hg : HasDerivAt g δ⁻¹ t := by
    have hbase : HasDerivAt (fun r => (r - (τ - δ)) / δ) δ⁻¹ t := by
      have h := (((hasDerivAt_id t).sub_const (τ - δ)).div_const δ)
      simpa [one_div] using h
    have hsub := hbase.sub (hasDerivAt_const t (1 : ℝ))
    have hsubfun :
        (fun r => (r - (τ - δ)) / δ) - (fun _ => (1 : ℝ)) = g := by
      funext r
      dsimp [g]
    rw [hsubfun] at hsub
    simpa using hsub
  have hσCD : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hσ := (hσCD.differentiable (by simp) (g t)).hasDerivAt
  have hcomp := hσ.comp t hg
  change HasDerivAt
    (fun r => Real.smoothTransition ((r - (τ - δ)) / δ - 1)) _ t at hcomp
  have harg : (t - (τ - δ)) / δ - 1 = (t - τ) / δ := by
    field_simp [hδ]
    ring
  have hcompder := hcomp.deriv
  dsimp [g] at hcompder
  rw [harg] at hcompder
  change deriv
    (fun r => Real.smoothTransition ((r - (τ - δ)) / δ - 1)) t = _
  exact hcompder

private theorem continue_past_cutoff_deriv_bound {τ δ t : ℝ} (hδ : 0 < δ) :
    |PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t| ≤
      continueTransitionDerivBound / δ := by
  rw [PParabolic.Analysis.shiftedSmoothTimeStepDerivative,
    continue_past_cutoff_deriv_formula hδ.ne']
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  calc
    |deriv Real.smoothTransition ((t - τ) / δ)| * δ⁻¹ ≤
        continueTransitionDerivBound * δ⁻¹ :=
      mul_le_mul_of_nonneg_right
        (continue_transition_deriv_bound_spec.2 _) (inv_nonneg.mpr hδ.le)
    _ = continueTransitionDerivBound / δ := by rw [div_eq_mul_inv]

/-- the old-side rising cutoff has unit derivative mass on its transition strip. -/
theorem continue_seam_pairings_past_cutoff_derivative_mass
    (τ δ : ℝ) (hδ : 0 < δ) :
    (∫ t in Set.Ioo τ (τ + δ),
      PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t) = 1 := by
  let χ := PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := by
    dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
    exact Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
  have hleft : χ τ = 0 := by
    dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
    have harg : (τ - (τ - δ)) / δ - 1 = 0 := by
      field_simp [hδ.ne']
      ring
    rw [harg]
    apply Real.smoothTransition.zero_of_nonpos
    simp
  have hright : χ (τ + δ) = 1 := by
    dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
    apply Real.smoothTransition.one_of_one_le
    have harg : ((τ + δ) - (τ - δ)) / δ - 1 = 1 := by
      field_simp [hδ.ne']
      ring
    rw [harg]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : τ ≤ τ + δ)]
  rw [show PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ = deriv χ by rfl]
  rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hχ.contDiffOn.of_le (by norm_num)) (by linarith : τ ≤ τ + δ), hright, hleft]
  norm_num

/-- the old weak integrand is integrable up to the seam for every nonnegative
compact joint test.-/
theorem continue_seam_pairings_past_integrable {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ S : ℝ} (_hbτ : b < τ) (hτT : τ < T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b S)) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) := by
  have hIntfull :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      henergy D.geometry.2.2.1 φ.property.1 φ.property.2.1
  have hle :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    have htime : Set.Ioo b τ ⊆ Set.Ioo b T := fun t ht => ⟨ht.1, ht.2.trans hτT⟩
    exact Measure.prod_mono le_rfl (Measure.restrict_mono htime le_rfl)
  exact hIntfull.mono_measure hle

private theorem continue_past_cutoff_dominated_convergence {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : MeasurableSet D)
    {b T τ : ℝ} (hτT : τ < T)
    (F : PParabolic.Space n × ℝ → ℝ)
    (hF : Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    Tendsto
      (fun δ : ℝ => ∫ y,
        (1 - PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ y.2) * F y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in D ×ˢ Set.Ioo b τ, F y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) := by
  classical
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let E : Set (PParabolic.Space n × ℝ) := {y | y.2 < τ}
  let q : ℝ → ℝ → ℝ := fun δ t =>
    PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ t
  let f : ℝ → PParabolic.Space n × ℝ → ℝ := fun δ y => F y * (1 - q δ y.2)
  have hmeasure (s : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b s =
        volume.restrict (D ×ˢ Set.Ioo b s) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμ : μ = volume.restrict (D ×ˢ Set.Ioo b T) := hmeasure T
  have hE : MeasurableSet E := measurableSet_lt measurable_snd measurable_const
  have htime : ∀ᵐ t ∂volume.restrict (Set.Ioo b T), t ≠ τ :=
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) τ)
  have hprod : (volume.restrict D).prod (volume.restrict (Set.Ioo b T)) =
      volume.restrict (D ×ˢ Set.Ioo b T) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hnot : ∀ᵐ y ∂μ, y.2 ≠ τ := by
    rw [hμ, ← hprod]
    have hset : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ≠ τ} :=
      ((measurableSet_singleton τ).preimage measurable_snd).compl
    apply (Measure.ae_prod_iff_ae_ae hset).2
    apply (Measure.ae_ae_comm hset).2
    filter_upwards [htime] with t ht
    exact Eventually.of_forall fun x => ht
  have hqrange (δ t : ℝ) (hδ : 0 < δ) : 0 ≤ q δ t ∧ q δ t ≤ 1 := by
    dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmeas (δ : ℝ) : AEStronglyMeasurable (f δ) μ := by
    apply hF.aestronglyMeasurable.mul
    have hqtime : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => q δ t) := by
      dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
      exact Real.smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
    have hqcont : ContDiff ℝ (⊤ : ℕ∞) (fun y : PParabolic.Space n × ℝ => q δ y.2) :=
      hqtime.comp contDiff_snd
    exact (continuous_const.sub hqcont.continuous).aestronglyMeasurable
  have hbound (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ y ∂μ, ‖f δ y‖ ≤ ‖F y‖ := by
    filter_upwards with y
    simp only [f, Real.norm_eq_abs, abs_mul]
    have hq := hqrange δ y.2 hδ
    have hfac : |1 - q δ y.2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      |F y| * |1 - q δ y.2| ≤ |F y| * 1 :=
        mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ = |F y| := by ring
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun δ => f δ y) (𝓝[>] (0 : ℝ))
      (𝓝 (E.indicator F y)) := by
    filter_upwards [hnot] with y hy
    by_cases hyt : y.2 < τ
    · have hq (δ : ℝ) (hδ : 0 < δ) : q δ y.2 = 0 := by
        dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
        have harg : (y.2 - (τ - δ)) / δ - 1 = (y.2 - τ) / δ := by
          field_simp [hδ.ne']
          ring
        rw [harg]
        apply Real.smoothTransition.zero_of_nonpos
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyt.le) hδ.le
      have hevent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      have heq : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), f δ y = F y := by
        filter_upwards [hevent] with δ hδ
        simp [f, hq δ hδ]
      have htarget : E.indicator F y = F y := by simp [E, hyt]
      rw [htarget]
      exact (tendsto_congr' heq).2 tendsto_const_nhds
    · have hty : τ < y.2 := lt_of_le_of_ne (le_of_not_gt hyt) (Ne.symm hy)
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hevent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < y.2 - τ :=
        hid.eventually (Iio_mem_nhds (sub_pos.mpr hty))
      have hq (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < y.2 - τ) : q δ y.2 = 1 := by
        dsimp [q, PParabolic.Analysis.shiftedSmoothTimeStep]
        have harg : (y.2 - (τ - δ)) / δ - 1 = (y.2 - τ) / δ := by
          field_simp [hδ.ne']
          ring
        rw [harg]
        apply Real.smoothTransition.one_of_one_le
        rw [le_div_iff₀ hδ]
        linarith
      have heq : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), f δ y = 0 := by
        filter_upwards [self_mem_nhdsWithin, hevent] with δ hδ hδsmall
        simp [f, hq δ hδ hδsmall]
      have htarget : E.indicator F y = 0 := by simp [E, not_lt.mpr (le_of_lt hty)]
      rw [htarget]
      exact (tendsto_congr' heq).2 tendsto_const_nhds
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (bound := fun y => ‖F y‖)
    (hF_meas := Eventually.of_forall hmeas)
    (h_bound := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hbound δ hδ)
    hF.norm hlim
  have hBmeas : MeasurableSet (D ×ˢ Set.Ioo b τ) := hD.prod measurableSet_Ioo
  have htargetSet : μ.restrict E = μ.restrict (D ×ˢ Set.Ioo b τ) := by
    rw [hμ, Measure.restrict_restrict hE,
      Measure.restrict_restrict hBmeas]
    congr 1
    ext ⟨x, t⟩
    change (t < τ ∧ x ∈ D ∧ b < t ∧ t < T) ↔
      ((x ∈ D ∧ b < t ∧ t < τ) ∧ x ∈ D ∧ b < t ∧ t < T)
    constructor
    · rintro ⟨ht, hx, hbt, hT⟩
      exact ⟨⟨hx, hbt, ht⟩, hx, hbt, hT⟩
    · rintro ⟨⟨hx, hbt, ht⟩, _hx, _hbt, _hT⟩
      exact ⟨ht, hx, hbt, ht.trans hτT⟩
  have htarget :
      (∫ y, E.indicator F y ∂μ) =
        ∫ y in D ×ˢ Set.Ioo b τ, F y ∂μ := by
    rw [integral_indicator hE]
    change (∫ y, F y ∂μ.restrict E) = (∫ y, F y ∂μ.restrict (D ×ˢ Set.Ioo b τ))
    rw [htargetSet]
  rw [← htarget]
  simpa [f, q, mul_comm] using hDCT

private theorem continue_integral_abs_le_l2 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : MemLp f 2 μ) :
    ∫ x, |f x| ∂μ ≤ (μ.real Set.univ) ^ ((1 : ℝ) / 2) *
      (∫ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  let hpq : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hone : MemLp (fun _ : α => (1 : ℝ)) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun _ => by norm_num)
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq
    (by simpa using hone) (by simpa using hf)
  have hleft : (∫ x, ‖(1 : ℝ)‖ * ‖f x‖ ∂μ) = ∫ x, |f x| ∂μ := by
    congr 1
    funext x
    simp
  rw [hleft] at hholder
  have hconst : (∫ x, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) = μ.real Set.univ := by
    simp [integral_const]
  have hnorm : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) = ∫ x, f x ^ 2 ∂μ := by
    congr 1
    funext x
    simp [Real.norm_eq_abs, sq_abs]
  rw [hconst, hnorm] at hholder
  exact hholder

private theorem continue_smooth_test_time_lipschitz {n : ℕ}
    (D : Set (PParabolic.Space n)) {b S : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x s t,
      |φ.val (x, t) - φ.val (x, s)| ≤ C * |t - s| := by
  have hφ : ContDiff ℝ (1 : ℕ∞) φ.val := φ.property.1.of_le (by norm_num)
  obtain ⟨C, hCnonneg, hC⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.exists_bound_timeDerivative
      hφ φ.property.2.1
  refine ⟨C, hCnonneg, ?_⟩
  intro x s t
  let f : ℝ → ℝ := fun r => φ.val (x, r)
  have hf : ContDiff ℝ (1 : ℕ∞) f := by
    dsimp [f]
    exact hφ.comp (contDiff_const.prodMk contDiff_id)
  have hm := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => hf.differentiable (by norm_num) r)
    (fun r _ => by
      have hder :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection
          hφ x r
      rw [hder.deriv]
      simpa only [Real.norm_eq_abs] using hC (x, r))
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [f, Real.norm_eq_abs] using hm

/-- the fixed homogeneous ray has the positive initial pairing against the same
actual slice, for every joint test whose support may meet `τ`.-/
theorem continue_seam_pairings_future_from_local_data {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ S : ℝ} (hbτ : b < τ) (hτS : τ < S)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D.carrier τ S)
    (hPg : P (PParabolic.FunctionSpaces.Evolution.initialTime hτS) = g)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, 0 ≤ g x)
    (Z : PParabolic.FunctionSpaces.Evolution.Time τ S →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (M : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfuture :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S v K ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D.carrier τ S v K ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        (fun x => v (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] P.interior t ∧
        (fun x => K (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] (Z t).gradientLp) ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S,
        0 ≤ v y ∧ v y ≤ M)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b S)) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S) ∧
    (∫ y in D.carrier ×ˢ Set.Ioo τ S,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) =
      ∫ x, g x * φ.val (x, τ)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  classical
  let A : Set (PParabolic.Space n × ℝ) := {y | τ < y.2}
  let J : PParabolic.Space n × ℝ → ℝ := A.indicator v
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := A.indicator K
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hmeasure (s : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s S =
        volume.restrict (D.carrier ×ˢ Set.Ioo s S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hre :
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S).restrict A =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S := by
    rw [hmeasure b, hmeasure τ, Measure.restrict_restrict hA]
    congr 1
    ext ⟨x, t⟩
    change (τ < t ∧ x ∈ D.carrier ∧ b < t ∧ t < S) ↔
      x ∈ D.carrier ∧ τ < t ∧ t < S
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.2⟩,
      fun h => ⟨h.2.1, h.1, hbτ.trans h.2.1, h.2.2⟩⟩
  obtain ⟨_hfull, _hsupersolution, hjump⟩ :=
    PParabolic.Supersolutions.isWeakSupersolution_zero_before_trace hn p D hbτ hτS g P hPg hg Z M v K hfuture
  obtain ⟨hIntJ, hJpair⟩ := hjump φ
  have hJpoint (y : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val y =
        A.indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val) y := by
    by_cases hy : y ∈ A
    · simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, J, H, A, hy]
    · simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, J, H, A, hy,
        PParabolic.Equation.Internal.pFlux_zero]
  have hJfun :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val =
        A.indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val) :=
    funext hJpoint
  have hIntJcyl : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S) := by
    rw [hmeasure b]
    exact hIntJ
  have hIntJRestr : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S |>.restrict A) := by
    have hle :
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S).restrict A ≤
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S :=
      Measure.restrict_le_self
    exact hIntJcyl.mono_measure hle
  have hIntFuture :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S) := by
    have hEqAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val =ᵐ[
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b S).restrict A]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val := by
      filter_upwards [ae_restrict_mem hA] with y hy
      simpa [A, Set.indicator_of_mem hy] using hJpoint y
    have hInt := hIntJRestr.congr hEqAE
    rw [hre] at hInt
    exact hInt
  have hpair :
      (∫ y in D.carrier ×ˢ Set.Ioo τ S,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) =
        ∫ y in D.carrier ×ˢ Set.Ioo b S,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val y := by
    rw [← hmeasure τ, ← hmeasure b, hJfun, integral_indicator hA, hre]
  refine ⟨hIntFuture, ?_⟩
  exact hpair.trans hJpair

private theorem lift_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) {f g : α → ℝ} (h : f =ᵐ[μ] g) :
    (fun z : α × β => f z.1) =ᵐ[μ.prod ν] (fun z => g z.1) := by
  exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae h

/-- The space-time square error against the actual slice is the iterated
space-time mean-square error. This isolates the product-measure transport used
in the weighted source-trace argument.-/
private theorem continue_square_integral_prod {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hbτ : b < τ) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Set.Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, τ))
    (hgBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < T - τ) :
    ∫ y, (u y - g y.1) ^ 2
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ) =
      ∫ t in Set.Ioo τ (τ + δ),
        (∫ x, (u (x,t) - u (x,τ)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
        ∂volume.restrict (Set.Ioo b T) := by
  classical
  let μx : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hboundFull : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier b T, 0 ≤ u y ∧ u y ≤ M := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hbound
  have htime (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < T - τ) :
      Set.Ioo τ (τ + δ) ⊆ Set.Ioo b T := by
    intro t ht
    exact ⟨hbτ.trans ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩
  let μδ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ)
  let νδ := volume.restrict (Set.Ioo τ (τ + δ))
  have htimeμ : (volume.restrict (Set.Ioo b T)).restrict (Set.Ioo τ (τ + δ)) = νδ := by
    rw [Measure.restrict_restrict
      (measurableSet_Ioo : MeasurableSet (Set.Ioo τ (τ + δ)))]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨htStrip, _htSource⟩
      exact htStrip
    · intro htStrip
      refine ⟨htStrip, ?_⟩
      exact ⟨hbτ.trans htStrip.1, lt_trans htStrip.2 (by linarith [hsmall])⟩
  have hsliceLift : (fun y : PParabolic.Space n × ℝ => g y.1) =ᵐ[μδ]
      (fun y => u (y.1, τ)) := by
    dsimp [μδ, νδ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    exact lift_ae_fst μx νδ hgslice
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (u y - g y.1) ^ 2
  have hfmeas : AEStronglyMeasurable f μδ := by
    have huStrip : AEStronglyMeasurable u μδ :=
      henergy.value_memLp.aestronglyMeasurable.mono_measure
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
          (subset_rfl : D.carrier ⊆ D.carrier) (htime δ hδ hsmall))
    have hgLift : AEStronglyMeasurable (fun y => (g : PParabolic.Space n → ℝ) y.1) μδ := by
      dsimp [μδ, νδ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      exact (Lp.aestronglyMeasurable g).comp_fst
    change AEStronglyMeasurable (fun y => (u y - g y.1) ^ 2) μδ
    exact (huStrip.sub hgLift).pow 2
  let : IsFiniteMeasure μx :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let : IsFiniteMeasure νδ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μδ := inferInstanceAs (IsFiniteMeasure (μx.prod νδ))
  have hboundStrip : ∀ᵐ y ∂μδ, 0 ≤ u y ∧ u y ≤ M := by
    exact ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      (subset_rfl : D.carrier ⊆ D.carrier) (htime δ hδ hsmall)) hboundFull
  have hgStrip : ∀ᵐ y ∂μδ, 0 ≤ g y.1 ∧ g y.1 ≤ M :=
    (Measure.quasiMeasurePreserving_fst (μ := μx) (ν := νδ)).ae hgBound
  have hfdiffBound : ∀ᵐ y ∂μδ, ‖u y - g y.1‖ ≤ M := by
    filter_upwards [hboundStrip, hgStrip] with y hu hg
    rw [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith
  have hfBound : ∀ᵐ y ∂μδ, ‖f y‖ ≤ M ^ 2 := by
    filter_upwards [hfdiffBound] with y hy
    dsimp [f]
    have hd : |u y - g y.1| ≤ M := by simpa [Real.norm_eq_abs] using hy
    rw [abs_of_nonneg (sq_nonneg (u y - g y.1))]
    have habs : |u y - g y.1| ^ 2 = (u y - g y.1) ^ 2 := sq_abs _
    nlinarith [mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg hM (abs_nonneg (u y - g y.1))), habs]
  have hfInt : Integrable f μδ := Integrable.of_bound hfmeas (M^2) hfBound
  rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier τ (τ + δ) = μx.prod νδ by rfl]
  rw [integral_prod_symm f hfInt]
  have hinnerEq (t : ℝ) :
      (∫ x, (u (x,t) - g x) ^ 2 ∂μx) =
      ∫ x, (u (x,t) - u (x,τ)) ^ 2 ∂μx := by
    apply integral_congr_ae
    filter_upwards [hgslice] with x hx
    rw [hx]
  have hiter :
      (∫ t, ∫ x, f (x,t) ∂μx ∂νδ) =
        ∫ t, ∫ x, (u (x,t) - u (x,τ)) ^ 2 ∂μx ∂νδ := by
    apply integral_congr_ae
    filter_upwards with t
    exact hinnerEq t
  rw [hiter, ← htimeμ]

/-- the exact old cutoff derivative pairing converges to the pairing of the same
actual slice under the stated one-sided mean-square trace limit.-/
theorem continue_seam_pairings_weighted_source_trace {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ S M : ℝ} (_hbT : b < T) (hbτ : b < τ) (hτT : τ < T)
    (_hτS : τ < S) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u G)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Set.Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, τ))
    (hgBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hmean : Tendsto
      (fun δ : ℝ => δ⁻¹ *
        ∫ t in Set.Ioo τ (τ + δ),
          (∫ x, (u (x, t) - u (x, τ)) ^ 2
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
          ∂volume.restrict (Set.Ioo b T))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b S)) :
    Tendsto
      (fun δ : ℝ =>
        ∫ y,
          PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 *
            u y * φ.val y
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)) := by
  classical
  let μx : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let V : ℝ := μx.real Set.univ
  obtain ⟨B₀, hB₀⟩ := φ.property.1.continuous.bounded_above_of_compact_support φ.property.2.1
  let B : ℝ := max B₀ 0
  have hBnonneg : 0 ≤ B := le_max_right _ _
  have hφBound (y : PParabolic.Space n × ℝ) : |φ.val y| ≤ B := by
    have h := hB₀ y
    have hnorm : ‖φ.val y‖ = |φ.val y| := Real.norm_eq_abs _
    rw [← hnorm]
    exact h.trans (le_max_left _ _)
  obtain ⟨L, hLnonneg, hL⟩ := continue_smooth_test_time_lipschitz D.carrier φ
  have hVnonneg : 0 ≤ V := by
    exact ENNReal.toReal_nonneg
  let μfull : Measure (PParabolic.Space n × ℝ) :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T
  have hboundFull : ∀ᵐ y ∂μfull, 0 ≤ u y ∧ u y ≤ M := by
    dsimp [μfull]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hbound
  have htime (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < T - τ) :
      Set.Ioo τ (τ + δ) ⊆ Set.Ioo b T := by
    intro t ht
    exact ⟨hbτ.trans ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < T - τ :=
    hid.eventually (Iio_mem_nhds (sub_pos.mpr hτT))
  have hsqProd (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < T - τ) :
      ∫ y, (u y - g y.1) ^ 2
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ) =
        ∫ t in Set.Ioo τ (τ + δ),
          (∫ x, (u (x,t) - u (x,τ)) ^ 2 ∂μx)
          ∂volume.restrict (Set.Ioo b T) := by
    simpa [μx] using continue_square_integral_prod
      p D hbτ hM u G henergy hbound g hgslice hgBound δ hδ hsmall
  have hVpos : 0 ≤ V := by
    dsimp [V, μx, PParabolic.FunctionSpaces.spatialMeasure]
    exact ENNReal.toReal_nonneg
  let A : ℝ → ℝ := fun δ =>
    ∫ t in Set.Ioo τ (τ + δ),
      (∫ x, (u (x, t) - u (x, τ)) ^ 2 ∂μx)
      ∂volume.restrict (Set.Ioo b T)
  let e : ℝ → ℝ := fun δ => δ⁻¹ * A δ
  have hAnonneg (δ : ℝ) : 0 ≤ A δ := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  have hemean : Tendsto e (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [e, A] using hmean
  have heroot : Tendsto (fun δ => Real.sqrt (e δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hemean)
  have hrootNonneg (δ : ℝ) : 0 ≤ Real.sqrt (e δ) := Real.sqrt_nonneg _
  have hVrootNonneg : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  let C : ℝ := continueTransitionDerivBound
  have hC : 0 ≤ C := continue_transition_deriv_bound_spec.1
  let K₁ : ℝ := C * B * Real.sqrt V
  let K₂ : ℝ := C * M * L * V
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hidδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := hid
  have hR₁ : Tendsto (fun δ => K₁ * Real.sqrt (e δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [K₁] using heroot.const_mul K₁
  have hR₂ : Tendsto (fun δ => K₂ * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [K₂] using hidδ.const_mul K₂
  have hR : Tendsto (fun δ => K₁ * Real.sqrt (e δ) + K₂ * δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hR₁.add hR₂
  have hδok : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < T - τ :=
    hδpos.and hδsmall
  have hnormLimit : Tendsto
      (fun δ => ‖(∫ y,
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ)) -
        ∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ) ∂μx‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      ?_
      hR
    filter_upwards [hδok] with δ ⟨hδ, hsmall⟩
    let νδ : Measure ℝ := volume.restrict (Set.Ioo τ (τ + δ))
    let μδ : Measure (PParabolic.Space n × ℝ) := μx.prod νδ
    let q : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2
    let d : PParabolic.Space n × ℝ → ℝ := fun y => u y - (g : PParabolic.Space n → ℝ) y.1
    let a : PParabolic.Space n × ℝ → ℝ := fun y => q y * u y * φ.val y
    let k : PParabolic.Space n → ℝ := fun x =>
      (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
    let c : PParabolic.Space n × ℝ → ℝ := fun y =>
      q y * ((g : PParabolic.Space n → ℝ) y.1 * φ.val (y.1, τ))
    let r : PParabolic.Space n × ℝ → ℝ := fun y => a y - c y
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier τ (τ + δ) = μδ := by
      rfl
    have hfiniteX : IsFiniteMeasure μx := by
      exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
    let _ := hfiniteX
    let _ : IsFiniteMeasure νδ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let _ : IsFiniteMeasure μδ := inferInstanceAs (IsFiniteMeasure (μx.prod νδ))
    have hμreal : μδ.real Set.univ = V * δ := by
      have hν : νδ.real Set.univ = δ := by
        simp [νδ, hδ.le]
      have hprod := measureReal_prod_prod (μ := μx) (ν := νδ)
        Set.univ Set.univ
      simpa [V, hν] using hprod
    have htimeStrip : ∀ᵐ y ∂μδ, y.2 ∈ Set.Ioo τ (τ + δ) := by
      exact (Measure.quasiMeasurePreserving_snd (μ := μx) (ν := νδ)).ae
        (ae_restrict_mem measurableSet_Ioo)
    have hboundStrip : ∀ᵐ y ∂μδ, 0 ≤ u y ∧ u y ≤ M := by
      have hfull : ∀ᵐ y ∂μfull, 0 ≤ u y ∧ u y ≤ M := hboundFull
      have hmono := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
        (subset_rfl : D.carrier ⊆ D.carrier) (htime δ hδ hsmall)
      rw [hμ] at hmono
      exact ae_mono (by simpa [μfull] using hmono) hfull
    have hgStrip : ∀ᵐ y ∂μδ,
        0 ≤ (g : PParabolic.Space n → ℝ) y.1 ∧ (g : PParabolic.Space n → ℝ) y.1 ≤ M :=
      (Measure.quasiMeasurePreserving_fst (μ := μx) (ν := νδ)).ae hgBound
    have hqBound (y : PParabolic.Space n × ℝ) : |q y| ≤ C / δ := by
      dsimp [q, C]
      exact continue_past_cutoff_deriv_bound hδ
    have hdiffBound : ∀ᵐ y ∂μδ, ‖d y‖ ≤ M := by
      filter_upwards [hboundStrip, hgStrip] with y hu hg
      dsimp [d]
      rw [abs_le]
      constructor <;> linarith
    have hqCont : Continuous (fun t : ℝ =>
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t) := by
      have hfactor : ContDiff ℝ (⊤ : ℕ∞)
          (PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ) := by
        unfold PParabolic.Analysis.shiftedSmoothTimeStep
        exact Real.smoothTransition.contDiff.comp (by fun_prop)
      unfold PParabolic.Analysis.shiftedSmoothTimeStepDerivative
      exact hfactor.continuous_deriv (by simp)
    have hdmeas : AEStronglyMeasurable d μδ := by
      have hu : AEStronglyMeasurable u μδ := by
        exact henergy.value_memLp.aestronglyMeasurable.mono_measure
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
            (subset_rfl : D.carrier ⊆ D.carrier) (htime δ hδ hsmall))
      have hg : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ =>
          (g : PParabolic.Space n → ℝ) y.1) μδ := by
        change AEStronglyMeasurable (fun y => (g : PParabolic.Space n → ℝ) y.1)
          (μx.prod νδ)
        exact (Lp.aestronglyMeasurable g).comp_fst
      change AEStronglyMeasurable
        (u - (fun y => (g : PParabolic.Space n → ℝ) y.1)) μδ
      exact hu.sub hg
    have hφmeas : AEStronglyMeasurable φ.val μδ :=
      φ.property.1.continuous.aestronglyMeasurable
    have hqmeas : AEStronglyMeasurable q μδ := by
      change AEStronglyMeasurable (fun y =>
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2) (μx.prod νδ)
      exact (hqCont.comp continuous_snd).aestronglyMeasurable
    have hgmeas : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ =>
        (g : PParabolic.Space n → ℝ) y.1) μδ := by
      change AEStronglyMeasurable (fun y => (g : PParabolic.Space n → ℝ) y.1)
        (μx.prod νδ)
      exact (Lp.aestronglyMeasurable g).comp_fst
    have htimeTraceMeas : AEStronglyMeasurable
        (fun y : PParabolic.Space n × ℝ => φ.val (y.1, τ)) μδ := by
      have hc : Continuous (fun x : PParabolic.Space n => φ.val (x, τ)) :=
        φ.property.1.continuous.comp (continuous_id.prodMk continuous_const)
      change AEStronglyMeasurable (fun y => φ.val (y.1, τ)) (μx.prod νδ)
      exact (hc.comp continuous_fst).aestronglyMeasurable
    have huMeas : AEStronglyMeasurable u μδ := by
      exact henergy.value_memLp.aestronglyMeasurable.mono_measure
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
          (subset_rfl : D.carrier ⊆ D.carrier) (htime δ hδ hsmall))
    have haMeas : AEStronglyMeasurable a μδ := by
      change AEStronglyMeasurable (fun y => q y * u y * φ.val y) μδ
      exact (hqmeas.mul huMeas).mul hφmeas
    have hcMeas : AEStronglyMeasurable c μδ := by
      change AEStronglyMeasurable
        (q * (fun y => (g : PParabolic.Space n → ℝ) y.1 * φ.val (y.1, τ))) μδ
      exact hqmeas.mul (hgmeas.mul htimeTraceMeas)
    have hrMeas : AEStronglyMeasurable r μδ := by
      change AEStronglyMeasurable (a - c) μδ
      exact haMeas.sub hcMeas
    have hφBoundTrace (y : PParabolic.Space n × ℝ) : |φ.val (y.1, τ)| ≤ B :=
      hφBound (y.1, τ)
    have hterm1 (y : PParabolic.Space n × ℝ) :
        |q y * d y * φ.val y| ≤ C / δ * B * |d y| := by
      calc
        |q y * d y * φ.val y| = |q y| * |d y| * |φ.val y| := by
          rw [abs_mul, abs_mul]
        _ ≤ (C / δ) * |d y| * B := by
          calc
            _ ≤ (C / δ) * |d y| * |φ.val y| := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_right (hqBound y) (abs_nonneg _)
              · exact abs_nonneg _
            _ ≤ (C / δ) * |d y| * B :=
              mul_le_mul_of_nonneg_left (hφBound y) (by positivity)
        _ = (C / δ) * B * |d y| := by ring
    have hterm2 (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Set.Ioo τ (τ + δ))
        (hg : 0 ≤ (g : PParabolic.Space n → ℝ) y.1 ∧
          (g : PParabolic.Space n → ℝ) y.1 ≤ M) :
        |q y * (g : PParabolic.Space n → ℝ) y.1 *
          (φ.val y - φ.val (y.1, τ))| ≤ C * M * L := by
      have htimeφ : |φ.val y - φ.val (y.1, τ)| ≤ L * δ := by
        calc
          |φ.val (y.1, y.2) - φ.val (y.1, τ)| ≤
              L * |y.2 - τ| := hL y.1 τ y.2
          _ ≤ L * δ := by
            have ht : |y.2 - τ| ≤ δ := by
              rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
              linarith [hy.2]
            exact mul_le_mul_of_nonneg_left ht hLnonneg
      have hgabs : |(g : PParabolic.Space n → ℝ) y.1| ≤ M := by
        rw [abs_of_nonneg hg.1]
        exact hg.2
      calc
        |q y * (g : PParabolic.Space n → ℝ) y.1 *
            (φ.val y - φ.val (y.1, τ))| =
            |q y| * |(g : PParabolic.Space n → ℝ) y.1| *
              |φ.val y - φ.val (y.1, τ)| := by rw [abs_mul, abs_mul]
        _ ≤ (C / δ) * M * (L * δ) := by
          calc
            _ ≤ (C / δ) * |(g : PParabolic.Space n → ℝ) y.1| *
                |φ.val y - φ.val (y.1, τ)| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hqBound y) (abs_nonneg _))
                (abs_nonneg _)
            _ ≤ (C / δ) * M * |φ.val y - φ.val (y.1, τ)| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgabs (by positivity)) (abs_nonneg _)
            _ ≤ (C / δ) * M * (L * δ) :=
              mul_le_mul_of_nonneg_left htimeφ (by positivity)
        _ = C * M * L := by field_simp [hδ.ne']
    have hrbound : ∀ᵐ y ∂μδ,
        |r y| ≤ C / δ * B * |d y| + C * M * L := by
      filter_upwards [hboundStrip, hgStrip, htimeStrip] with y _ hg hy
      have hdecomp : r y = q y * d y * φ.val y +
          q y * (g : PParabolic.Space n → ℝ) y.1 *
            (φ.val y - φ.val (y.1, τ)) := by
        dsimp [r, a, c, k, d]
        ring
      rw [hdecomp]
      calc
        |q y * d y * φ.val y +
            q y * (g : PParabolic.Space n → ℝ) y.1 *
              (φ.val y - φ.val (y.1, τ))| ≤
            |q y * d y * φ.val y| +
              |q y * (g : PParabolic.Space n → ℝ) y.1 *
              (φ.val y - φ.val (y.1, τ))| := abs_add_le _ _
        _ ≤ C / δ * B * |d y| + C * M * L := by
          exact add_le_add (hterm1 y) (hterm2 y hy hg)
    have hHbound : ∀ᵐ y ∂μδ, ‖a y‖ ≤ C / δ * M * B := by
      filter_upwards [hboundStrip] with y hy
      dsimp [a]
      calc
        |q y * u y * φ.val y| = |q y| * |u y| * |φ.val y| := by
          rw [abs_mul, abs_mul]
        _ ≤ C / δ * M * B := by
          have huabs : |u y| ≤ M := by rw [abs_of_nonneg hy.1]; exact hy.2
          have hqu : |q y| * |u y| ≤ C / δ * M := by
            calc
              |q y| * |u y| ≤ (C / δ) * |u y| :=
                mul_le_mul_of_nonneg_right (hqBound y) (abs_nonneg _)
              _ ≤ (C / δ) * M :=
                mul_le_mul_of_nonneg_left huabs (by positivity)
          calc
            _ ≤ (C / δ * M) * |φ.val y| := by
              exact mul_le_mul_of_nonneg_right hqu (abs_nonneg _)
            _ ≤ (C / δ * M) * B :=
              mul_le_mul_of_nonneg_left (hφBound y) (by positivity)
            _ = C / δ * M * B := by ring
    have hBbound : ∀ᵐ y ∂μδ, ‖c y‖ ≤ C / δ * M * B := by
      filter_upwards [hgStrip] with y hy
      dsimp [c, k]
      calc
        |q y * ((g : PParabolic.Space n → ℝ) y.1 * φ.val (y.1, τ))| =
            |q y| * |(g : PParabolic.Space n → ℝ) y.1| * |φ.val (y.1, τ)| := by
          rw [abs_mul, abs_mul]
          ring
        _ ≤ C / δ * M * B := by
          have hgabs : |(g : PParabolic.Space n → ℝ) y.1| ≤ M := by
            rw [abs_of_nonneg hy.1]
            exact hy.2
          have hqg : |q y| * |(g : PParabolic.Space n → ℝ) y.1| ≤ C / δ * M := by
            calc
              |q y| * |(g : PParabolic.Space n → ℝ) y.1| ≤
                  (C / δ) * |(g : PParabolic.Space n → ℝ) y.1| :=
                mul_le_mul_of_nonneg_right (hqBound y) (abs_nonneg _)
              _ ≤ (C / δ) * M := mul_le_mul_of_nonneg_left hgabs (by positivity)
          calc
            _ ≤ (C / δ * M) * |φ.val (y.1, τ)| := by
              exact mul_le_mul_of_nonneg_right hqg (abs_nonneg _)
            _ ≤ (C / δ * M) * B :=
              mul_le_mul_of_nonneg_left (hφBoundTrace y) (by positivity)
            _ = C / δ * M * B := by ring
    have haInt : Integrable a μδ := Integrable.of_bound haMeas (C / δ * M * B) hHbound
    have hcInt : Integrable c μδ := Integrable.of_bound hcMeas (C / δ * M * B) hBbound
    have hrInt : Integrable r μδ := haInt.sub hcInt
    have hdiffInt : Integrable d μδ := Integrable.of_bound hdmeas M hdiffBound
    have hAbsDiffInt : Integrable (fun y => |d y|) μδ := by
      simpa [Real.norm_eq_abs] using hdiffInt.norm
    let rhs : PParabolic.Space n × ℝ → ℝ := fun y =>
      C / δ * B * |d y| + C * M * L
    have hrhsInt : Integrable rhs μδ := by
      dsimp [rhs]
      exact (hAbsDiffInt.const_mul (C / δ * B)).add (integrable_const (C * M * L))
    have hinterror : ∫ y, |r y| ∂μδ ≤ ∫ y, rhs y ∂μδ :=
      integral_mono_ae hrInt.norm hrhsInt (by
        filter_upwards [hrbound] with y hy
        simpa [Real.norm_eq_abs] using hy)
    have hrhsEq : ∫ y, rhs y ∂μδ =
        (C / δ * B) * (∫ y, |d y| ∂μδ) + (C * M * L) * μδ.real Set.univ := by
      dsimp [rhs]
      rw [integral_add (hAbsDiffInt.const_mul _) (integrable_const _),
        integral_const_mul, integral_const]
      simp [smul_eq_mul, mul_comm]
    have hholder := continue_integral_abs_le_l2 μδ d
      (MemLp.of_bound hdmeas M hdiffBound)
    have hholder' : ∫ y, |d y| ∂μδ ≤
        Real.sqrt (μδ.real Set.univ) * Real.sqrt (∫ y, d y ^ 2 ∂μδ) := by
      simpa only [Real.sqrt_eq_rpow] using hholder
    have hsqEq : ∫ y, d y ^ 2 ∂μδ = A δ := by
      change ∫ y, (u y - (g : PParabolic.Space n → ℝ) y.1) ^ 2
          ∂μx.prod νδ = A δ
      change ∫ y, (u y - (g : PParabolic.Space n → ℝ) y.1) ^ 2
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ) = A δ
      simpa [A] using hsqProd δ hδ hsmall
    have hAprod : A δ = δ * e δ := by
      dsimp [e]
      field_simp [hδ.ne']
    have hmeasureRoot : Real.sqrt (μδ.real Set.univ) = Real.sqrt V * Real.sqrt δ := by
      rw [hμreal, Real.sqrt_mul hVnonneg]
    have hAroot : Real.sqrt (∫ y, d y ^ 2 ∂μδ) = Real.sqrt δ * Real.sqrt (e δ) := by
      rw [hsqEq, hAprod, Real.sqrt_mul hδ.le]
    have herrorNorm : ‖(∫ y, a y ∂μδ) - (∫ y, c y ∂μδ)‖ ≤
        K₁ * Real.sqrt (e δ) + K₂ * δ := by
      calc
        _ = ‖∫ y, r y ∂μδ‖ := by
          congr 2
          exact (integral_sub haInt hcInt).symm
        _ ≤ ∫ y, |r y| ∂μδ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm r
        _ ≤ ∫ y, rhs y ∂μδ := hinterror
        _ = (C / δ * B) * (∫ y, |d y| ∂μδ) + (C * M * L) * μδ.real Set.univ := hrhsEq
        _ ≤ (C / δ * B) *
              (Real.sqrt (μδ.real Set.univ) * Real.sqrt (∫ y, d y ^ 2 ∂μδ)) +
              (C * M * L) * μδ.real Set.univ := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hholder' (by positivity)) le_rfl
        _ = K₁ * Real.sqrt (e δ) + K₂ * δ := by
          rw [hmeasureRoot, hAroot, hμreal]
          dsimp [K₁, K₂]
          field_simp [hδ.ne']
          rw [Real.sq_sqrt hδ.le]
          ring
    have hbase : ∫ y, c y ∂μδ = ∫ x, k x ∂μx := by
      have hqMass : ∫ t, q (0, t) ∂νδ = 1 := by
        change (∫ t in Set.Ioo τ (τ + δ),
          PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t) = 1
        exact continue_seam_pairings_past_cutoff_derivative_mass τ δ hδ
      rw [show μδ = μx.prod νδ by rfl]
      calc
        ∫ y, c y ∂μx.prod νδ =
            (∫ x, k x ∂μx) * (∫ t, q (0, t) ∂νδ) := by
          simpa [c, q, k, mul_comm, mul_left_comm, mul_assoc] using
            (integral_prod_mul k (fun t =>
              PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t))
        _ = ∫ x, k x ∂μx := by rw [hqMass, mul_one]
    have hHtarget : ∫ y,
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ) =
        ∫ y, a y ∂μδ := by rfl
    have hBtarget : ∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ) ∂μx =
        ∫ x, k x ∂μx := by rfl
    rw [hμ] at hHtarget
    calc
      ‖(∫ y,
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ)) -
        ∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ) ∂μx‖ =
          ‖(∫ y, a y ∂μδ) - ∫ y, c y ∂μδ‖ := by
            congr 1
            rw [hμ, hHtarget, hBtarget, ← hbase]
      _ ≤ K₁ * Real.sqrt (e δ) + K₂ * δ := herrorNorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnormLimit

private theorem continue_past_cutoff_deriv_zero_left {τ δ t : ℝ}
    (hδ : 0 < δ) (ht : t < τ) :
    PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t = 0 := by
  let f : ℝ → ℝ := fun s => (s - (τ - δ)) / δ - 1
  have harg : f t < 0 := by
    dsimp [f]
    apply sub_neg.mpr
    apply (div_lt_one hδ).2
    linarith
  have hloc : (PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ) =ᶠ[𝓝 t]
      fun _ => 0 := by
    have hfc : ContinuousAt f t := by dsimp [f]; fun_prop
    filter_upwards [hfc.preimage_mem_nhds (Iio_mem_nhds harg)] with s hs
    dsimp [PParabolic.Analysis.shiftedSmoothTimeStep]
    exact Real.smoothTransition.zero_of_nonpos hs.le
  change deriv (PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ) t = 0
  simpa using hloc.deriv_eq

private theorem continue_past_cutoff_deriv_zero_right {τ δ t : ℝ}
    (hδ : 0 < δ) (ht : τ + δ < t) :
    PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t = 0 := by
  let f : ℝ → ℝ := fun s => (s - (τ - δ)) / δ - 1
  have harg : 1 < f t := by
    dsimp [f]
    have harg' : 2 < (t - (τ - δ)) / δ := (lt_div_iff₀ hδ).2 (by linarith)
    linarith
  have hloc : (PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ) =ᶠ[𝓝 t]
      fun _ => 1 := by
    have hfc : ContinuousAt f t := by dsimp [f]; fun_prop
    filter_upwards [hfc.preimage_mem_nhds (Ioi_mem_nhds harg)] with s hs
    dsimp [PParabolic.Analysis.shiftedSmoothTimeStep]
    exact Real.smoothTransition.one_of_one_le hs.le
  change deriv (PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ) t = 0
  simpa using hloc.deriv_eq

/-- the source supersolution inequality passes through the prescribed old-side
cutoff to the pairing with the actual slice at the seam.-/
theorem continue_seam_pairings_past_from_trace {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ S M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hτS : τ < S)
    (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioo b T) u G)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, τ))
    (hgBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hmean : Tendsto
      (fun δ : ℝ => δ⁻¹ *
        ∫ t in Ioo τ (τ + δ),
          (∫ x, (u (x, t) - u (x, τ)) ^ 2
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
          ∂volume.restrict (Ioo b T))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b S))
    (hφnonneg : ∀ z, 0 ≤ φ.val z) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) ∧
    -(∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
      ∫ y in D.carrier ×ˢ Ioo b τ,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
  classical
  let μ : Measure (PParabolic.Space n × ℝ) :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T
  let F : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val
  have hmeasure (s : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b s =
        volume.restrict (D.carrier ×ˢ Ioo b s) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hIntF : Integrable F μ := by
    dsimp [F, μ]
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      henergy D.geometry.2.2.1 φ.property.1 φ.property.2.1
  have hPastInt : Integrable F
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) :=
    continue_seam_pairings_past_integrable p D hbτ hτT u G henergy φ
  have hlimitPast := continue_past_cutoff_dominated_convergence
    D.carrier D.geometry.1.measurableSet hτT F hIntF
  have hlimitTrace := continue_seam_pairings_weighted_source_trace
    p D (lt_trans hbτ hτT) hbτ hτT hτS hM u G henergy hbound g hgslice hgBound hmean φ
  let I : ℝ → ℝ := fun δ =>
    ∫ y, (1 - PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ y.2) * F y ∂μ
  let J : ℝ → ℝ := fun δ =>
    ∫ y, PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ)
  let B : ℝ := ∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
    ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let P : ℝ := ∫ y in D.carrier ×ˢ Ioo b τ, F y ∂μ
  have hI : Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 P) := by
    simpa [I, P, F, μ, hmeasure] using hlimitPast
  have hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    simpa [J, B] using hlimitTrace
  have hSum : Tendsto (fun δ => I δ + J δ) (𝓝[>] (0 : ℝ)) (𝓝 (P + B)) :=
    hI.add hJ
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < T - τ := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.eventually (Iio_mem_nhds (sub_pos.mpr hτT))
  have hnonneg : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ I δ + J δ := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
    have hτδT : τ + δ < T := by linarith
    obtain ⟨ψ, hψ, hψnonneg, hψInt⟩ :=
      continue_seam_pairings_past_cutoff_integrable p D hbτ hτS
        hτδT hδ u G henergy φ hφnonneg
    let χ : ℝ → ℝ := fun t =>
      1 - PParabolic.Analysis.shiftedSmoothTimeStep (τ - δ) δ t
    have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := by
      dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
      exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
    have hχderiv (t : ℝ) : deriv χ t =
        -PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ t := by
      dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStepDerivative]
      rw [deriv_const_sub]
    have hsign := hweak.2 ψ hψnonneg
    have hUmeasure : volume.restrict (D.carrier ×ˢ Ioo b T) = μ := by
      dsimp [μ]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hsign' : 0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
        p u G ψ.val y ∂μ := by
      simpa only [hUmeasure] using hsign
    have hprodPoint (y : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y =
          χ y.2 * F y +
            PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y := by
      have hψfun : (ψ : PParabolic.Space n × ℝ → ℝ) =
          fun z => χ z.2 * φ.val z := by
        funext z
        simpa [χ] using hψ z
      rw [hψfun]
      have hp := continue_seam_pairings_product_rule p u G φ χ hχ y
      rw [hχderiv y.2] at hp
      dsimp [F] at hp ⊢
      nlinarith [hp]
    have hχmeas : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => χ y.2) μ :=
      (hχ.continuous.comp continuous_snd).aestronglyMeasurable
    have hχbound : ∀ᵐ y ∂μ, ‖χ y.2‖ ≤ 1 := by
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
        have hq := Real.smoothTransition.le_one ((y.2 - (τ - δ)) / δ - 1)
        nlinarith
      · dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
        have hq := Real.smoothTransition.nonneg ((y.2 - (τ - δ)) / δ - 1)
        nlinarith
    have hchiFInt : Integrable (fun y => χ y.2 * F y) μ := by
      simpa only [mul_comm] using hIntF.bdd_mul hχmeas hχbound
    have hderivInt : Integrable (fun y =>
        PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y) μ := by
      have hEq : (fun y =>
          PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y) =ᵐ[μ]
          (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y -
            χ y.2 * F y) := by
        filter_upwards with y
        rw [hprodPoint y]
        ring
      exact (hψInt.sub hchiFInt).congr hEq.symm
    have hsumIntegral :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y ∂μ) =
          (∫ y, χ y.2 * F y ∂μ) +
          ∫ y, PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y ∂μ := by
      rw [integral_congr_ae (ae_of_all μ hprodPoint), integral_add hchiFInt hderivInt]
    have hIeq : I δ = ∫ y, χ y.2 * F y ∂μ := by
      rfl
    have hJfull :
        (∫ y, PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y ∂μ) =
          J δ := by
      let E : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo τ (τ + δ)
      have hEmeas : MeasurableSet E :=
        D.geometry.1.measurableSet.prod measurableSet_Ioo
      have htimeNe1 : ∀ᵐ t ∂volume.restrict (Ioo b T), t ≠ τ :=
        ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) τ)
      have htimeNe2 : ∀ᵐ t ∂volume.restrict (Ioo b T), t ≠ τ + δ :=
        ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (τ + δ))
      have htimeNe : ∀ᵐ y ∂μ, y.2 ≠ τ ∧ y.2 ≠ τ + δ := by
        have hprod : (volume.restrict D.carrier).prod (volume.restrict (Ioo b T)) = μ := by
          dsimp [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
        rw [← hprod]
        exact (Measure.quasiMeasurePreserving_snd.ae htimeNe1).and
          (Measure.quasiMeasurePreserving_snd.ae htimeNe2)
      have hspaceMem : ∀ᵐ y ∂μ, y.1 ∈ D.carrier := by
        have hprod : (volume.restrict D.carrier).prod (volume.restrict (Ioo b T)) = μ := by
          dsimp [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
        rw [← hprod]
        exact Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem D.geometry.1.measurableSet)
      have hzeroAE : ∀ᵐ y ∂μ, y ∉ E →
          PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 = 0 := by
        filter_upwards [htimeNe, hspaceMem] with y hne hDy hy
        have hnotstrip : ¬ (τ < y.2 ∧ y.2 < τ + δ) := by
          intro ht
          exact hy ⟨hDy, ht⟩
        by_cases hleft : y.2 < τ
        · exact continue_past_cutoff_deriv_zero_left hδ hleft
        · have hτlt : τ < y.2 := by
            have hτle : τ ≤ y.2 := le_of_not_gt hleft
            exact lt_of_le_of_ne hτle (Ne.symm hne.1)
          have hδle : τ + δ ≤ y.2 := by
            by_contra hnot
            exact hnotstrip ⟨hτlt, lt_of_not_ge hnot⟩
          have hright : τ + δ < y.2 := lt_of_le_of_ne hδle (Ne.symm hne.2)
          exact continue_past_cutoff_deriv_zero_right hδ hright
      have hfunAE : (fun y =>
          PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y) =ᵐ[μ]
          E.indicator (fun y =>
            PParabolic.Analysis.shiftedSmoothTimeStepDerivative (τ - δ) δ y.2 * u y * φ.val y) := by
        filter_upwards [hzeroAE] with y hy
        by_cases hEy : y ∈ E
        · simp [hEy]
        · simp [hEy, hy hEy]
      rw [integral_congr_ae hfunAE, integral_indicator hEmeas]
      have hrestrict : μ.restrict E =
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ (τ + δ) := by
        rw [show μ = volume.restrict (D.carrier ×ˢ Ioo b T) by
          exact hmeasure T, Measure.restrict_restrict hEmeas,
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
        congr 1
        ext y
        dsimp [E]
        simp only [mem_inter_iff, mem_prod, mem_Ioo]
        constructor
        · rintro ⟨⟨hx, hτ, htδ⟩, ⟨_, _, _⟩⟩
          exact ⟨hx, hτ, htδ⟩
        · rintro ⟨hx, hτ, htδ⟩
          exact ⟨⟨hx, hτ, htδ⟩,
            ⟨hx, hbτ.trans hτ, htδ.trans hτδT⟩⟩
      rw [hrestrict]
    rw [hsumIntegral, ← hIeq, hJfull] at hsign'
    simpa [I, J, χ, μ, F] using hsign'
  have hlimitNonneg : 0 ≤ P + B :=
    ge_of_tendsto hSum hnonneg
  refine ⟨hPastInt, ?_⟩
  dsimp [P, B] at hlimitNonneg
  linarith

/-- The fixed raw and continuous data for the seam pairing theorem. The same
`V`, `v`, and `K` are retained at every finite horizon.
-/
structure HomogeneousSeamRay {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ M : ℝ) (hM : 0 ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M) where
  V : Set.Ici τ → PParabolic.FunctionSpaces.ValueLp D.carrier
  initial : V ⟨τ, Set.mem_Ici.mpr le_rfl⟩ = g
  continuous : Continuous V
  v : PParabolic.Space n × ℝ → ℝ
  K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n
  wv : ℝ → PParabolic.SobolevZero p D.geometry.1
  gradient_profile : ∀ᵐ t ∂volume.restrict (Ioi τ),
    ((wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => K (x, t)
  finite_horizons : ∀ S (hτS : τ < S),
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S v K ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
      (fun x => v (x, t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t) ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier τ S),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) ∧
      (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) = 0
  bound : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi τ),
    0 ≤ v y ∧ v y ≤ M
  same_path : ∀ S (hτS : τ < S) (t : PParabolic.FunctionSpaces.Evolution.Time τ S),
    V ⟨t.val, (Set.mem_Ioo.mp t.property).1.le⟩ =
      (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t

/-- For the actual source slice and the fixed homogeneous-ray package, all old and
future seam pairings hold for every finite future horizon and every nonnegative
compact joint test.
-/
theorem continue_seam_pairings {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ M : ℝ} (hbτ : b < τ) (hτT : τ < T) (hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioo b T) u G)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
      p D.carrier b T u G)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u z ∧ u z ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgslice : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x, τ))
    (hgBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hmean : Tendsto
      (fun δ : ℝ => δ⁻¹ *
        ∫ t in Ioo τ (τ + δ),
          (∫ x, (u (x, t) - u (x, τ)) ^ 2
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
          ∂volume.restrict (Ioo b T))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ray : HomogeneousSeamRay hn p hp D τ M hM g hgBound) :
    ∀ S (_hτS : τ < S)
        (φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D.carrier b S)),
        (∀ z, 0 ≤ φ.val z) →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) ∧
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p ray.v ray.K φ.val)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S) ∧
        Integrable (fun x => (g : PParabolic.Space n → ℝ) x * φ.val (x, τ))
          (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        -(∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤
          ∫ y in D.carrier ×ˢ Ioo b τ,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T ∧
        (∫ y in D.carrier ×ˢ Ioo τ S,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p ray.v ray.K φ.val y
          ) =
          ∫ x, (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  classical
  intro S _hτS φ hφnonneg
  obtain ⟨hPastInt, hPast⟩ := continue_seam_pairings_past_from_trace
    p D hbτ hτT _hτS hM u G hweak henergy hbound g hgslice hgBound hmean φ hφnonneg
  let e : PParabolic.FunctionSpaces.Evolution.ClosedTime τ S → Set.Ici τ :=
    fun t => ⟨t.val, t.property.1⟩
  have heContinuous : Continuous e :=
    continuous_subtype_val.subtype_mk fun t => t.property.1
  let P : PParabolic.FunctionSpaces.Evolution.HPath D.carrier τ S :=
    ⟨fun t => ray.V (e t), ray.continuous.comp heContinuous⟩
  have hPg : P (PParabolic.FunctionSpaces.Evolution.initialTime _hτS) = g := by
    change ray.V (e (PParabolic.FunctionSpaces.Evolution.initialTime _hτS)) = g
    have heval : e (PParabolic.FunctionSpaces.Evolution.initialTime _hτS) =
        (⟨τ, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici τ) := by
      apply Subtype.ext
      rfl
    rw [heval]
    exact ray.initial
  let Z : PParabolic.FunctionSpaces.Evolution.Time τ S →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.fromClass (ray.wv t.val)
  have henergyS := (ray.finite_horizons S _hτS).1
  have hvalueS := (ray.finite_horizons S _hτS).2.1
  have hlocal : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution
      p D.carrier τ S ray.v ray.K := by
    refine ⟨PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy
      (h := henergyS), ?_⟩
    intro ψ
    have hEq := (ray.finite_horizons S _hτS).2.2 ψ
    have hmeasureS :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
          volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S) := by
      change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
        volume.restrict (D.carrier ×ˢ Ioo τ S)
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hEq' :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
          p ray.v ray.K ψ.val y ∂volume.restrict
            (PParabolic.spaceTimeCylinder D.carrier τ S)) = 0 := by
      simpa only [integral_indicator] using hEq.2
    simpa only [hmeasureS, PParabolic.spaceTimeCylinder] using hEq'
  have hvalueRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
      (fun x => ray.v (x, t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] P.interior t := by
    filter_upwards [hvalueS] with t ht
    have hpathAE := (Lp.ext_iff.mp (ray.same_path S _hτS t))
    filter_upwards [ht, hpathAE] with x hx hxp
    exact hx.trans hxp.symm
  have hgradOnStrip : ∀ᵐ t ∂volume.restrict (Ioo τ S),
      ((ray.wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.K (x, t) := by
    have hle : volume.restrict (Ioo τ S) ≤ volume.restrict (Ioi τ) :=
      Measure.restrict_mono (Ioo_subset_Ioi_self) le_rfl
    exact ae_mono hle ray.gradient_profile
  have hgradActual : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
      ((ray.wv t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => ray.K (x, t.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).2 hgradOnStrip
  have hgradRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
      (fun x => ray.K (x, t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] (Z t).gradientLp := by
    filter_upwards [hgradActual] with t ht
    simpa [Z, PParabolic.FunctionSpaces.DirichletSpace.gradientLp,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass] using ht.symm
  have hboundS : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier τ S, 0 ≤ ray.v y ∧ ray.v y ≤ M := by
    have hmeasureS :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
          volume.restrict (D.carrier ×ˢ Ioo τ S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hsub : D.carrier ×ˢ Ioo τ S ⊆ D.carrier ×ˢ Ioi τ := by
      rintro y ⟨hyD, hyτ, hyS⟩
      exact ⟨hyD, hyτ⟩
    have hle : volume.restrict (D.carrier ×ˢ Ioo τ S) ≤
        volume.restrict (D.carrier ×ˢ Ioi τ) := Measure.restrict_mono hsub le_rfl
    rw [hmeasureS]
    exact ae_mono hle ray.bound
  have hfuture :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S ray.v ray.K ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D.carrier τ S ray.v ray.K ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        (fun x => ray.v (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] P.interior t ∧
        (fun x => ray.K (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] (Z t).gradientLp) ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S,
        0 ≤ ray.v y ∧ ray.v y ≤ M := by
    exact ⟨henergyS, hlocal,
      (hvalueRep.and hgradRep), hboundS⟩
  obtain ⟨hFutureInt, hFuture⟩ :=
    continue_seam_pairings_future_from_local_data hn p D hbτ _hτS g P hPg
      (hgBound.mono fun x hx => hx.1) Z M ray.v ray.K hfuture φ
  let μx := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hfiniteX : IsFiniteMeasure μx :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let _ := hfiniteX
  have hgInt : Integrable (g : PParabolic.Space n → ℝ) μx :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  obtain ⟨B₀, hB₀⟩ := φ.property.1.continuous.bounded_above_of_compact_support
    φ.property.2.1
  let B : ℝ := max B₀ 0
  have hφBound (x : PParabolic.Space n) : ‖φ.val (x, τ)‖ ≤ B :=
    (hB₀ (x, τ)).trans (le_max_left _ _)
  have hφMeas : AEStronglyMeasurable (fun x : PParabolic.Space n => φ.val (x, τ)) μx :=
    (φ.property.1.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hφBoundAE : ∀ᵐ x ∂μx, ‖φ.val (x, τ)‖ ≤ B := ae_of_all _ hφBound
  have hboundaryInt : Integrable
      (fun x => (g : PParabolic.Space n → ℝ) x * φ.val (x, τ)) μx :=
    by simpa only [mul_comm] using hgInt.bdd_mul hφMeas hφBoundAE
  refine ⟨hPastInt, hFutureInt, hboundaryInt, hPast, hFuture⟩

end PParabolic.Supersolutions.Internal.Continuation
