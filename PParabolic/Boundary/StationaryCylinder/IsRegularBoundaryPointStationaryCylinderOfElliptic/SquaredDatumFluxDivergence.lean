/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Explicit.SquaredRadialFlux
import PParabolic.Equation.Operator.SpatialDivergence

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredRadialDatum
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
noncomputable section

open MeasureTheory
open Filter Asymptotics Topology

namespace PParabolic.Internal.TierE

/-- The physical
`p`-flux of the squared datum's gradient. -/
def te_e2a_flux {n : ℕ} (p : PParabolic.Exponent) (x : Space n) :
    HilbertVec n :=
  PParabolic.Equation.pFlux p ((2 : ℝ) • HilbertVec.ofVec x)

/-- The classical
coordinate divergence of the physical flux. -/
def te_e2a_fluxDivergence {n : ℕ} (p : PParabolic.Exponent)
    (x : Space n) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y : Space n => te_e2a_flux p y i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)

private theorem te_e2a_flux_eq_radial {n : ℕ} (p : PParabolic.Exponent)
    (x : Space n) :
    te_e2a_flux p x =
      (2 ^ (p.val - 1) * PParabolic.spatialLength x ^ (p.val - 2)) •
        HilbertVec.ofVec x := by
  rw [te_e2a_flux,
    PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p
      (by norm_num : (0 : ℝ) < 2),
    PParabolic.Equation.pFlux,
    ← PParabolic.Analysis.spatialLength_eq_norm x,
    smul_smul]

/-- Away from the origin,
the physical flux has the stated classical divergence. -/
theorem te_e2a_fluxDivergence_formula_off_origin {n : ℕ}
    (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (x : Space n) (hx : x ≠ 0) :
    te_e2a_fluxDivergence p x =
      2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := @PParabolic.Elliptic.squared_radial_flux_divergence_of_ne_zero n _hn p _hp x hx


private theorem c_e2a_zeroInst_eq {α : Type*} (z₁ z₂ : Zero α)
    (h : z₁.zero = z₂.zero) : z₁ = z₂ := by
  cases z₁
  cases z₂
  simp_all

private def c_te_e2a_scaledOfVecL {n : ℕ} : Space n →L[ℝ] HilbertVec n :=
  { toLinearMap :=
      { toFun := fun x => (2 : ℝ) • HilbertVec.ofVec x
        map_add' := by intro x y; simp [smul_add]
        map_smul' := by intro c x; simp [smul_smul, mul_comm] }
    cont := by
      have hc : Continuous (fun x : Space n => HilbertVec.ofVec x) :=
        PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
      simpa [Function.comp_def] using (continuous_const_smul (2 : ℝ)).comp hc }

private theorem c_te_e2a_flux_contDiff {n : ℕ} (p : Exponent) (hp : 2 < p.val) :
    ContDiff ℝ 1 (te_e2a_flux (n := n) p) := by
  change ContDiff ℝ 1 (PParabolic.Equation.pFlux (n := n) p ∘ c_te_e2a_scaledOfVecL)
  exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).comp
    c_te_e2a_scaledOfVecL.contDiff

private theorem c_te_e2a_flux_little_o {n : ℕ} (p : Exponent) (hp : 2 < p.val) :
    (fun x : Space n => te_e2a_flux p x) =o[ℝ; 𝓝 (0 : Space n)] (fun x => x) := by
  have houter :=
    PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source (n := n) p hp
  have hout : (PParabolic.Equation.pFlux p) =o[ℝ; 𝓝 (0 : HilbertVec n)] id := by
    have hh := houter.isLittleOTVS
    convert hh using 1
    all_goals
      ext
      simp [PParabolic.Equation.Internal.pFlux_zero]
  have hcomp : (fun x : Space n => PParabolic.Equation.pFlux p (c_te_e2a_scaledOfVecL x)) =o[ℝ; 𝓝 0]
      (fun x => c_te_e2a_scaledOfVecL x) :=
    hout.comp_tendsto (by
      simpa [c_te_e2a_scaledOfVecL] using
        c_te_e2a_scaledOfVecL.continuous.tendsto (0 : Space n))
  have hbig : (fun x : Space n => c_te_e2a_scaledOfVecL x) =O[ℝ; 𝓝 0] id :=
    c_te_e2a_scaledOfVecL.isBigOTVS_id
  have hsmall := hcomp.trans_isBigOTVS hbig
  have heq : (fun x : Space n => PParabolic.Equation.pFlux p (c_te_e2a_scaledOfVecL x)) =
      fun x => te_e2a_flux p x := by
    funext x
    rfl
  convert hsmall using 1
  all_goals first
  | exact c_e2a_zeroInst_eq _ _ (by simp)
  | (ext; rfl)

private theorem c_te_e2a_flux_component_fderiv_zero {n : ℕ} (p : Exponent) (hp : 2 < p.val) (i : Fin n) :
    fderiv ℝ (fun x : Space n => te_e2a_flux p x i) (0 : Space n) = 0 := by
  have hsmall := c_te_e2a_flux_little_o (n := n) p hp
  let e : HilbertVec n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap
  have hbig : (fun x : Space n => e (te_e2a_flux p x)) =O[ℝ; 𝓝 0]
      (fun x : Space n => te_e2a_flux p x) := e.isBigOTVS_fun_comp
  have hcoord : (fun x : Space n => e (te_e2a_flux p x)) =
      fun x => te_e2a_flux p x i := by
    funext x
    rfl
  have hsmall_i : (fun x : Space n => te_e2a_flux p x i) =o[ℝ; 𝓝 0] id := by
    have hh := hbig.trans_isLittleOTVS hsmall
    convert hh using 1 <;> (try ext <;> rfl) <;> try exact c_e2a_zeroInst_eq _ _ (by simp)
  have hderiv : HasFDerivAt (fun x : Space n => te_e2a_flux p x i)
      (0 : Space n →L[ℝ] ℝ) 0 := by
    apply HasFDerivAt.of_isLittleOTVS
    convert hsmall_i using 1
    all_goals first
    | (ext; simp [te_e2a_flux, PParabolic.Equation.Internal.pFlux_zero])
    | exact c_e2a_zeroInst_eq _ _ (by simp)
  exact hderiv.fderiv


private noncomputable def c_te_e2a_componentCLM {n : ℕ} (i : Fin n) :
    HilbertVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap

private theorem c_te_e2a_supported_smooth_green {n : ℕ} {D : Set (Space n)}
    {F : Space n → HilbertVec n} (hF : ContDiff ℝ 1 F)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) :
    (∫ x, (-PParabolic.Equation.spatialDivergence F x) * φ x ∂FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x)
        ∂FunctionSpaces.spatialMeasure D := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hFdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hterm (i : Fin n) :
      ∫ x, φ x * fderiv ℝ (fun y : Space n => F y i) x
          (FunctionSpaces.Internal.basisVec i) ∂volume =
        -∫ x, (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) * (F x i) ∂volume := by
    let e := c_te_e2a_componentCLM i
    have hFi := PParabolic.Equation.contDiff_spatialFlux_component hF i
    have hFi' : Continuous
        (fun x : Space n => fderiv ℝ (fun y : Space n => F y i) x
          (FunctionSpaces.Internal.basisVec i)) :=
      (hFi.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hφ' : Continuous
        (fun x : Space n => fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : Integrable (fun x : Space n =>
        (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) * (F x i)) volume := by
      exact (hφ'.mul (e.continuous.comp hF.continuous)).integrable_of_hasCompactSupport
        (hcφ.fderiv_apply (𝕜 := ℝ) (FunctionSpaces.Internal.basisVec i)).mul_right
    have h2 : Integrable (fun x : Space n => φ x *
        fderiv ℝ (fun y : Space n => F y i) x
          (FunctionSpaces.Internal.basisVec i)) volume := by
      exact (hφ.continuous.mul hFi').integrable_of_hasCompactSupport hcφ.mul_right
    have h3 : Integrable (fun x : Space n => φ x * (F x i)) volume := by
      exact (hφ.continuous.mul (e.continuous.comp hF.continuous)).integrable_of_hasCompactSupport
        hcφ.mul_right
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      h1 h2 h3 (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
      (fun x _ => (hFi.differentiable (by norm_num)).differentiableAt)
    exact hparts
  have hA (i : Fin n) : Integrable (fun x : Space n =>
      φ x * fderiv ℝ (fun y : Space n => F y i) x
        (FunctionSpaces.Internal.basisVec i)) volume := by
    have hFi := PParabolic.Equation.contDiff_spatialFlux_component hF i
    have hFi' : Continuous
        (fun x : Space n => fderiv ℝ (fun y : Space n => F y i) x
          (FunctionSpaces.Internal.basisVec i)) :=
      (hFi.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hφ.continuous.mul hFi').integrable_of_hasCompactSupport hcφ.mul_right
  have hB (i : Fin n) : Integrable (fun x : Space n =>
      (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) * (F x i)) volume := by
    let e := c_te_e2a_componentCLM i
    have hφ' : Continuous
        (fun x : Space n => fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hφ'.mul (e.continuous.comp hF.continuous)).integrable_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (FunctionSpaces.Internal.basisVec i)).mul_right
  have hglobal :
      (∫ x, (-PParabolic.Equation.spatialDivergence F x) * φ x ∂volume) =
        ∫ x, inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x) ∂volume := by
    calc
      (∫ x, (-PParabolic.Equation.spatialDivergence F x) * φ x ∂volume) =
          ∫ x, -(∑ i : Fin n, φ x * fderiv ℝ (fun y : Space n => F y i) x
            (FunctionSpaces.Internal.basisVec i)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [PParabolic.Equation.spatialDivergence]
          rw [neg_mul]
          rw [Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = -∫ x, ∑ i : Fin n, φ x * fderiv ℝ (fun y : Space n => F y i) x
            (FunctionSpaces.Internal.basisVec i) ∂volume := integral_neg _
      _ = -(∑ i : Fin n, ∫ x, φ x * fderiv ℝ (fun y : Space n => F y i) x
            (FunctionSpaces.Internal.basisVec i) ∂volume) := by
          rw [integral_finsetSum Finset.univ (fun i hi => hA i)]
      _ = ∑ i : Fin n, ∫ x, (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) *
            (F x i) ∂volume := by
          calc
            -∑ i : Fin n, ∫ x, φ x * fderiv ℝ (fun y : Space n => F y i) x
                (FunctionSpaces.Internal.basisVec i) ∂volume =
              ∑ i : Fin n, -(∫ x, φ x * fderiv ℝ (fun y : Space n => F y i) x
                (FunctionSpaces.Internal.basisVec i) ∂volume) := by simp
            _ = ∑ i : Fin n, ∫ x, (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) *
                (F x i) ∂volume := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hterm i]
              simp
      _ = ∫ x, ∑ i : Fin n,
            (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) * (F x i) ∂volume := by
          symm
          exact integral_finsetSum Finset.univ (fun i hi => hB i)
      _ = ∫ x, inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [FunctionSpaces.smoothSpatialGradient, HilbertVec.ofVec,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hzleft : ∀ x, x ∉ D →
      (-PParabolic.Equation.spatialDivergence F x) * φ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsφ h)), mul_zero]
  have hzright : ∀ x, x ∉ D →
      inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x) = 0 := by
    intro x hx
    have hi (i : Fin n) :
        fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i) = 0 := by
      have hzero : fderiv ℝ φ x = 0 :=
        fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) (x := x)
          (fun h => hx (hsφ h))
      rw [hzero]
      simp
    apply inner_eq_zero_of_right
    rw [norm_eq_zero]
    apply PiLp.ext
    intro i
    simp only [FunctionSpaces.smoothSpatialGradient, HilbertVec.ofVec, PiLp.toLp_apply]
    exact hi i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzright]
  exact hglobal



/-- The coordinate
derivative of each flux component vanishes at the origin. -/
theorem te_e2a_fluxDivergence_origin {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    te_e2a_fluxDivergence (n := n) p (0 : Space n) = 0 := @PParabolic.Elliptic.squared_radial_flux_divergence_zero n p hp


/-- The classical
divergence formula holds at every point, including the origin. -/
theorem te_e2a_fluxDivergence_formula {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (x : Space n) :
    te_e2a_fluxDivergence p x =
      2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := @PParabolic.Elliptic.squared_radial_flux_divergence_eq n hn p hp x


/-- The physical flux
divergence is nonnegative everywhere. -/
theorem te_e2a_fluxDivergence_nonneg {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (x : Space n) :
    0 ≤ te_e2a_fluxDivergence p x := @PParabolic.Elliptic.squared_radial_flux_divergence_nonneg n hn p hp x


/-- The signed
distributional divergence identity for compact smooth tests. -/
theorem te_e2a_flux_green_identity {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (_hD : IsOpen D) (φ : Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D) :
    (∫ x, inner ℝ (te_e2a_flux p x)
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, te_e2a_fluxDivergence p x * φ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := @PParabolic.Elliptic.integral_squared_radial_flux_inner_gradient n p hp D _hD φ hφ hcφ hsφ


/-- The complete
pointwise and distributional divergence statement for the squared datum. -/
theorem te_e2a_radial_flux {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    (∀ x : Space n,
      te_e2a_fluxDivergence p x =
        2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
          PParabolic.spatialLength x ^ (p.val - 2)) ∧
    (∀ x : Space n, 0 ≤ te_e2a_fluxDivergence p x) ∧
    (∀ (D : Set (Space n)) (_hD : IsOpen D) (φ : Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x, inner ℝ (te_e2a_flux p x)
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, te_e2a_fluxDivergence p x * φ x
          ∂PParabolic.FunctionSpaces.spatialMeasure D)) := @PParabolic.Elliptic.squared_radial_flux_spec n hn p hp


end PParabolic.Internal.TierE
