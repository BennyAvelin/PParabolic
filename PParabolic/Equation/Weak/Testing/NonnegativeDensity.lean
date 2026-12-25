/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.TestDensity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Positivity-preserving density in the actual Dirichlet Sobolev norm.
The approximants are genuine nonnegative compact smooth functions. Their
physical gradients converge strongly; uniform scalar approximation alone is
not used as a substitute for Sobolev approximation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Testing
open SobolevTruncation

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Actual supported-smooth Dirichlet classes retain their raw scalar formula. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_value_ae (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      φ hφ hc hs).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ :=
  ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp

/-- Actual supported-smooth Dirichlet classes retain their physical gradient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_gradient_ae (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      φ hφ hc hs).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.smoothSpatialGradient φ :=
  (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).coeFn_toLp

private theorem centeredApprox_zero_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ t := by
  simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox, PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox, intervalIntegral.integral_same, sub_zero]
  by_cases ht : 0 ≤ t
  · exact intervalIntegral.integral_nonneg ht (fun s _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ s)
  · have hz : (∫ s in (0 : ℝ)..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_ge (le_of_not_ge ht)] at hs
          exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (by linarith only [hs.2, hδ])
        _ = 0 := intervalIntegral.integral_zero
    rw [hz]

private theorem smoothSpatialGradient_centeredApprox
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (δ : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ (φ y)) x =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ (φ x) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  have hd := (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 δ).differentiable (by decide))
    (φ x)).hasDerivAt.comp_hasFDerivAt x
      (((hφ.differentiable (by decide)) x).hasFDerivAt)
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ ∘ φ) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ (φ x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [hd.fderiv, PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox]
  rfl

private theorem positivePart_supportedSmooth_mem_closure
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      max ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
        φ hφ hc hs).scalarLp x - 0) 0) :
    v ∈ closure {w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
      ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
        (hsψ : tsupport ψ ⊆ D), (∀ x, 0 ≤ ψ x) ∧
        w = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ} := by
  let u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs
  obtain ⟨v₀, hv₀, hvg₀, _, _⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt u (le_refl 0)
  have hveq : v = v₀ := PParabolic.FunctionSpaces.DirichletSpace.positivePartAt_unique u v v₀ 0 hv hv₀
  have hvg : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 φ (PParabolic.FunctionSpaces.smoothSpatialGradient φ) := by
    rw [hveq]
    filter_upwards [hvg₀, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_value_ae (hn := hn) (hb := hb) φ hφ hc hs,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_gradient_ae (hn := hn) (hb := hb) φ hφ hc hs]
      with x hvx hux hgx
    rw [hvx]
    change (if 0 < u.scalarLp x then u.gradientLp x else 0) =
      if 0 < φ x then PParabolic.FunctionSpaces.smoothSpatialGradient φ x else 0
    rw [hux, hgx]
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (φ x)
  have hψ (k : ℕ) : ContDiff ℝ ∞ (ψ k) :=
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 (δ k)).comp hφ
  have hsψ (k : ℕ) : tsupport (ψ k) ⊆ tsupport φ :=
    tsupport_comp_subset (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero 0 (δ k)) φ
  have hcψ (k : ℕ) : HasCompactSupport (ψ k) :=
    hc.mono' (fun x hx => hsψ k (subset_tsupport (ψ k) hx))
  let ws : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (ψ k) (hψ k) (hcψ k) ((hsψ k).trans hs)
  have hgrad : Tendsto (fun k => eLpNorm (fun x =>
      PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k) x - PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 φ (PParabolic.FunctionSpaces.smoothSpatialGradient φ) x)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    have hgm := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hc
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ k) (hcψ k)).aestronglyMeasurable)
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hφ.continuous.aestronglyMeasurable hgm 0) hgm
    · intro k
      filter_upwards with x
      rw [smoothSpatialGradient_centeredApprox φ hφ (δ k) x, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 (δ k) (φ x))]
      exact (mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 (δ k) (φ x))
        (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards with x
      have ht := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := 0) hδ hδlim (φ x)).smul_const (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
      dsimp only [ψ]
      simp_rw [smoothSpatialGradient_centeredApprox φ hφ]
      by_cases hx : 0 < φ x
      · simpa only [if_pos hx, one_smul, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hx, ite_true] using ht
      · simpa only [if_neg hx, zero_smul, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hx, ite_false] using ht
  have hw : Tendsto ws atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hclass : Tendsto (fun k => (ws k).gradientLp) atTop (𝓝 v.gradientLp) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
      apply hgrad.congr
      intro k
      apply eLpNorm_congr_ae
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_gradient_ae (hn := hn) (hb := hb)
        (ψ k) (hψ k) (hcψ k) ((hsψ k).trans hs), hvg] with x hk hx
      exact (congrArg₂ (fun a b : PParabolic.HilbertVec n => a - b) hk hx).symm
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hclass)
  apply mem_closure_of_tendsto hw
  exact Eventually.of_forall fun k =>
    ⟨ψ k, hψ k, hcψ k, (hsψ k).trans hs,
      fun x => centeredApprox_zero_nonneg (hδ k) (φ x), rfl⟩

/-- Every nonnegative original Dirichlet test is a strong limit of genuine
nonnegative compact smooth tests. No positivity-preserving approximation data
are assumed from the caller. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_nonneg_supportedSmooth_tendsto (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.scalarLp x) :
    ∃ (φ : ℕ → PParabolic.Space n → ℝ)
      (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
      (hc : ∀ k, HasCompactSupport (φ k))
      (hs : ∀ k, tsupport (φ k) ⊆ D),
      (∀ k x, 0 ≤ φ k x) ∧
      Tendsto (fun k => PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p)
        (ho := ho) (hb := hb) (φ k) (hφ k) (hc k) (hs k)) atTop (𝓝 v) := by
  classical
  let S : Set (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := {w |
    ∃ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
      (hsψ : tsupport ψ ⊆ D), (∀ x, 0 ≤ ψ x) ∧
      w = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ}
  obtain ⟨φ, hφ, hc, hs, hlim⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_supportedSmooth_tendsto v
  let us : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (φ k) (hφ k) (hc k) (hs k)
  choose vs hvs hgs hnorm hH using fun k =>
    PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt (us k) (le_refl (0 : ℝ))
  have hvpos : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (v.scalarLp x - 0) 0 := by
    filter_upwards [hv] with x hx
    rw [sub_zero, max_eq_left hx]
  have hvlim : Tendsto vs atTop (𝓝 v) :=
    PParabolic.FunctionSpaces.DirichletSpace.tendsto_positivePartAt (le_refl 0) hlim hvs hvpos
  have hvclosure : v ∈ closure S := isClosed_closure.mem_of_tendsto hvlim
    (Eventually.of_forall fun k =>
      Wiener.LocalEnergy.Weak.Testing.positivePart_supportedSmooth_mem_closure (φ k) (hφ k) (hc k) (hs k) (vs k) (hvs k))
  obtain ⟨ws, hws, hw⟩ := mem_closure_iff_seq_limit.mp hvclosure
  choose ψ hψ hcψ hsψ hψ0 heq using hws
  refine ⟨ψ, hψ, hcψ, hsψ, hψ0, ?_⟩
  apply hw.congr
  intro k
  exact heq k

/-- A continuous spatial testing inequality on nonnegative compact smooth
functions extends to every actual nonnegative Dirichlet Sobolev test. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.nonpos_on_dirichlet_of_nonpos_on_nonneg_supportedSmooth
    {L : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → ℝ} (hL : Continuous L)
    (h : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D), (∀ x, 0 ≤ φ x) →
      L (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs) ≤ 0)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.scalarLp x) : L v ≤ 0 := by
  obtain ⟨φ, hφ, hc, hs, hφ0, hlim⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_nonneg_supportedSmooth_tendsto v hv
  exact le_of_tendsto ((hL.tendsto v).comp hlim)
    (Eventually.of_forall fun k => h (φ k) (hφ k) (hc k) (hs k) (hφ0 k))

end Wiener.LocalEnergy.Weak.Testing
