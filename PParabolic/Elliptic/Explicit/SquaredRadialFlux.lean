/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import PParabolic.Analysis.Euclidean
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.Operator.SpatialDivergence
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer

/-! Flux, divergence, and weak subsolution identities for the squared radial datum. -/

@[expose] public section
noncomputable section

namespace PParabolic.Elliptic

section
open MeasureTheory
open Filter Asymptotics Topology


/-- The physical
`p`-flux of the squared datum's gradient. -/
def squaredRadialFlux {n : ℕ} (p : PParabolic.Exponent) (x : Space n) :
    HilbertVec n :=
  PParabolic.Equation.pFlux p ((2 : ℝ) • HilbertVec.ofVec x)

end

section
open MeasureTheory
open Filter Asymptotics Topology


/-- The classical
coordinate divergence of the physical flux. -/
def squaredRadialFluxDivergence {n : ℕ} (p : PParabolic.Exponent)
    (x : Space n) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y : Space n => PParabolic.Elliptic.squaredRadialFlux p y i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)

end

section
open MeasureTheory
open Filter Asymptotics Topology


private theorem flux_eq_radial {n : ℕ} (p : PParabolic.Exponent)
    (x : Space n) :
    PParabolic.Elliptic.squaredRadialFlux p x =
      (2 ^ (p.val - 1) * PParabolic.spatialLength x ^ (p.val - 2)) •
        HilbertVec.ofVec x := by
  rw [PParabolic.Elliptic.squaredRadialFlux,
    PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p
      (by norm_num : (0 : ℝ) < 2),
    PParabolic.Equation.pFlux,
    ← PParabolic.Analysis.spatialLength_eq_norm x,
    smul_smul]

end

section
open MeasureTheory
open Filter Asymptotics Topology


/-- Away from the origin,
the physical flux has the stated classical divergence. -/
theorem squared_radial_flux_divergence_of_ne_zero {n : ℕ}
    (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (x : Space n) (hx : x ≠ 0) :
    PParabolic.Elliptic.squaredRadialFluxDivergence p x =
      2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := by
  have hr : 0 < PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply norm_pos_iff.mpr
    intro hvec
    have hxvec : x = 0 := by
      funext i
      have hi := congrArg (fun z : HilbertVec n => z i) hvec
      simpa [HilbertVec.ofVec] using hi
    exact hx hxvec
  let c : ℝ := 2 ^ (p.val - 1)
  let A : ℝ → ℝ := fun r => c * r ^ (p.val - 2)
  have hA : HasDerivAt A
      (c * (p.val - 2) * PParabolic.spatialLength x ^ (p.val - 3))
      (PParabolic.spatialLength x) := by
    dsimp [A]
    have hexp : p.val - 2 - 1 = p.val - 3 := by ring
    simpa only [hexp, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := p.val - 2)
        (Or.inl (ne_of_gt hr))).const_mul c
  have hrad :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient
      (A := A) (ad := c * (p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 3)) hr hA
  have hcoord (i : Fin n) :
      (fun y : Space n => PParabolic.Elliptic.squaredRadialFlux p y i) =
        fun y => A (PParabolic.spatialLength y) * y i := by
    funext y
    rw [flux_eq_radial]
    simp [A, c, HilbertVec.ofVec, PiLp.smul_apply]
  rw [PParabolic.Elliptic.squaredRadialFluxDivergence]
  simp_rw [hcoord]
  have hpow :
      PParabolic.spatialLength x ^ (p.val - 3) *
          PParabolic.spatialLength x =
        PParabolic.spatialLength x ^ (p.val - 2) := by
    calc
      _ = PParabolic.spatialLength x ^ (p.val - 3) *
          PParabolic.spatialLength x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = PParabolic.spatialLength x ^
          ((p.val - 3) + 1) :=
            (Real.rpow_add hr _ _).symm
      _ = _ := by
        congr 1
        ring
  rw [hrad]
  calc
    c * (p.val - 2) * PParabolic.spatialLength x ^ (p.val - 3) *
          PParabolic.spatialLength x +
        (n : ℝ) * (c * PParabolic.spatialLength x ^ (p.val - 2)) =
      c * (p.val - 2) *
          (PParabolic.spatialLength x ^ (p.val - 3) *
            PParabolic.spatialLength x) +
        (n : ℝ) * (c * PParabolic.spatialLength x ^ (p.val - 2)) := by ring
    _ = c * (p.val - 2) * PParabolic.spatialLength x ^ (p.val - 2) +
        (n : ℝ) * (c * PParabolic.spatialLength x ^ (p.val - 2)) := by rw [hpow]
    _ = 2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := by dsimp [c]; ring

end

section
open MeasureTheory
open Filter Asymptotics Topology


private theorem zero_inst_eq {α : Type*} (z₁ z₂ : Zero α)
    (h : z₁.zero = z₂.zero) : z₁ = z₂ := by
  cases z₁
  cases z₂
  simp_all

end

section
open MeasureTheory
open Filter Asymptotics Topology


private def twoSmulOfVecL {n : ℕ} : Space n →L[ℝ] HilbertVec n :=
  { toLinearMap :=
      { toFun := fun x => (2 : ℝ) • HilbertVec.ofVec x
        map_add' := by intro x y; simp [smul_add]
        map_smul' := by intro c x; simp [smul_smul, mul_comm] }
    cont := by
      have hc : Continuous (fun x : Space n => HilbertVec.ofVec x) :=
        PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
      simpa [Function.comp_def] using (continuous_const_smul (2 : ℝ)).comp hc }

end

section
open MeasureTheory
open Filter Asymptotics Topology


private theorem flux_cont_diff {n : ℕ} (p : Exponent) (hp : 2 < p.val) :
    ContDiff ℝ 1 (PParabolic.Elliptic.squaredRadialFlux (n := n) p) := by
  change ContDiff ℝ 1 (PParabolic.Equation.pFlux (n := n) p ∘ twoSmulOfVecL)
  exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).comp
    twoSmulOfVecL.contDiff

end

section
open MeasureTheory
open Filter Asymptotics Topology


private theorem flux_little_o {n : ℕ} (p : Exponent) (hp : 2 < p.val) :
    (fun x : Space n => PParabolic.Elliptic.squaredRadialFlux p x) =o[ℝ; 𝓝 (0 : Space n)] (fun x => x) := by
  have houter :=
    PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source (n := n) p hp
  have hout : (PParabolic.Equation.pFlux p) =o[ℝ; 𝓝 (0 : HilbertVec n)] id := by
    have hh := houter.isLittleOTVS
    convert hh using 1
    all_goals
      ext
      simp [PParabolic.Equation.Internal.pFlux_zero]
  have hcomp : (fun x : Space n => PParabolic.Equation.pFlux p (twoSmulOfVecL x)) =o[ℝ; 𝓝 0]
      (fun x => twoSmulOfVecL x) :=
    hout.comp_tendsto (by
      simpa [twoSmulOfVecL] using
        twoSmulOfVecL.continuous.tendsto (0 : Space n))
  have hbig : (fun x : Space n => twoSmulOfVecL x) =O[ℝ; 𝓝 0] id :=
    twoSmulOfVecL.isBigOTVS_id
  have hsmall := hcomp.trans_isBigOTVS hbig
  have heq : (fun x : Space n => PParabolic.Equation.pFlux p (twoSmulOfVecL x)) =
      fun x => PParabolic.Elliptic.squaredRadialFlux p x := by
    funext x
    rfl
  convert hsmall using 1
  all_goals first
  | exact zero_inst_eq _ _ (by simp)
  | (ext; rfl)

end

section
open MeasureTheory
open Filter Asymptotics Topology


private theorem flux_component_fderiv_zero {n : ℕ} (p : Exponent) (hp : 2 < p.val) (i : Fin n) :
    fderiv ℝ (fun x : Space n => PParabolic.Elliptic.squaredRadialFlux p x i) (0 : Space n) = 0 := by
  have hsmall := flux_little_o (n := n) p hp
  let e : HilbertVec n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap
  have hbig : (fun x : Space n => e (PParabolic.Elliptic.squaredRadialFlux p x)) =O[ℝ; 𝓝 0]
      (fun x : Space n => PParabolic.Elliptic.squaredRadialFlux p x) := e.isBigOTVS_fun_comp
  have hcoord : (fun x : Space n => e (PParabolic.Elliptic.squaredRadialFlux p x)) =
      fun x => PParabolic.Elliptic.squaredRadialFlux p x i := by
    funext x
    rfl
  have hsmall_i : (fun x : Space n => PParabolic.Elliptic.squaredRadialFlux p x i) =o[ℝ; 𝓝 0] id := by
    have hh := hbig.trans_isLittleOTVS hsmall
    convert hh using 1 <;> (try ext <;> rfl) <;> try exact zero_inst_eq _ _ (by simp)
  have hderiv : HasFDerivAt (fun x : Space n => PParabolic.Elliptic.squaredRadialFlux p x i)
      (0 : Space n →L[ℝ] ℝ) 0 := by
    apply HasFDerivAt.of_isLittleOTVS
    convert hsmall_i using 1
    all_goals first
    | (ext; simp [PParabolic.Elliptic.squaredRadialFlux, PParabolic.Equation.Internal.pFlux_zero])
    | exact zero_inst_eq _ _ (by simp)
  exact hderiv.fderiv

end

section
open MeasureTheory
open Filter Asymptotics Topology


private noncomputable def c_te_e2a_componentCLM {n : ℕ} (i : Fin n) :
    HilbertVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap

end

section
open MeasureTheory
open Filter Asymptotics Topology


private theorem supported_smooth_green {n : ℕ} {D : Set (Space n)}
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

end

section
open MeasureTheory
open Filter Asymptotics Topology




/-- The coordinate
derivative of each flux component vanishes at the origin. -/
theorem squared_radial_flux_divergence_zero {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    PParabolic.Elliptic.squaredRadialFluxDivergence (n := n) p (0 : Space n) = 0 := by
  rw [PParabolic.Elliptic.squaredRadialFluxDivergence]
  apply Finset.sum_eq_zero
  intro i hi
  rw [flux_component_fderiv_zero p hp i]
  simp

end

section
open MeasureTheory
open Filter Asymptotics Topology


/-- The classical
divergence formula holds at every point, including the origin. -/
theorem squared_radial_flux_divergence_eq {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (x : Space n) :
    PParabolic.Elliptic.squaredRadialFluxDivergence p x =
      2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := by
  by_cases hx : x = 0
  · subst x
    rw [PParabolic.Elliptic.squared_radial_flux_divergence_zero (n := n) p hp]
    have hlength : PParabolic.spatialLength (0 : Space n) = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simp [HilbertVec.ofVec]
    rw [hlength]
    rw [Real.zero_rpow (sub_pos.mpr hp).ne']
    ring
  · exact PParabolic.Elliptic.squared_radial_flux_divergence_of_ne_zero hn p hp x hx

end

section
open MeasureTheory
open Filter Asymptotics Topology


/-- The physical flux
divergence is nonnegative everywhere. -/
theorem squared_radial_flux_divergence_nonneg {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (x : Space n) :
    0 ≤ PParabolic.Elliptic.squaredRadialFluxDivergence p x := by
  rw [PParabolic.Elliptic.squared_radial_flux_divergence_eq hn p hp x]
  have hlen : 0 ≤ PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hpow : 0 ≤ PParabolic.spatialLength x ^ (p.val - 2) :=
    Real.rpow_nonneg hlen _
  have hconst : 0 ≤ (2 : ℝ) ^ (p.val - 1) := by positivity
  have hdim : 0 ≤ (n : ℝ) + p.val - 2 := by
    have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [p.one_lt]
  exact mul_nonneg (mul_nonneg hconst hdim) hpow

end

section
open MeasureTheory
open Filter Asymptotics Topology


/-- The signed
distributional divergence identity for compact smooth tests. -/
theorem integral_squared_radial_flux_inner_gradient {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (Space n)) (_hD : IsOpen D) (φ : Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D) :
    (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hF := flux_cont_diff (n := n) p hp
  have h := supported_smooth_green
    (F := PParabolic.Elliptic.squaredRadialFlux p) hF φ hφ hcφ hsφ
  calc
    _ = ∫ x, (-PParabolic.Elliptic.squaredRadialFluxDivergence p x) * φ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      simpa [PParabolic.Equation.spatialDivergence, PParabolic.Elliptic.squaredRadialFluxDivergence] using h.symm
    _ = -(∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

end

section
open MeasureTheory
open Filter Asymptotics Topology


/-- The complete
pointwise and distributional divergence statement for the squared datum. -/
theorem squared_radial_flux_spec {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    (∀ x : Space n,
      PParabolic.Elliptic.squaredRadialFluxDivergence p x =
        2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
          PParabolic.spatialLength x ^ (p.val - 2)) ∧
    (∀ x : Space n, 0 ≤ PParabolic.Elliptic.squaredRadialFluxDivergence p x) ∧
    (∀ (D : Set (Space n)) (_hD : IsOpen D) (φ : Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ x
          ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact PParabolic.Elliptic.squared_radial_flux_divergence_eq hn p hp x
  · intro x
    exact PParabolic.Elliptic.squared_radial_flux_divergence_nonneg hn p hp x
  · intro D _hD φ hφ hcφ hsφ
    exact PParabolic.Elliptic.integral_squared_radial_flux_inner_gradient p hp D _hD φ hφ hcφ hsφ

end

section
open MeasureTheory Filter
open scoped ENNReal Topology


set_option linter.style.haveILetI false in
private theorem radial_subsolution_tendsto_integral_bilin
    {α E Q : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {μ : Measure α} (p : PParabolic.Exponent)
    (B : E →L[ℝ] Q →L[ℝ] ℝ)
    (f : α → E) (hf : MemLp f (ENNReal.ofReal p.conjugate) μ)
    (g : α → Q) (hg : MemLp g p.q μ)
    (gs : ℕ → α → Q) (hgs : ∀ k, MemLp (gs k) p.q μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => gs k x - g x) p.q μ)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, B (f x) (gs k x) ∂μ) atTop
      (𝓝 (∫ x, B (f x) (g x) ∂μ)) := by
  letI c_te_e2a_radial_subsolution_holderConjugate :
      ENNReal.HolderConjugate (ENNReal.ofReal p.conjugate) p.q :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal.symm
  letI c_te_e2a_radial_subsolution_holderFact :
      Fact (1 ≤ ENNReal.ofReal p.conjugate) :=
    ⟨ENNReal.one_le_ofReal.mpr
      (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le⟩
  let P := B.lpPairing μ (ENNReal.ofReal p.conjugate) p.q
  have hclass := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs hgs g hg).2 ht
  have hlim := ((P (hf.toLp f)).continuous.tendsto (hg.toLp g)).comp hclass
  have he (v : α → Q) (hv : MemLp v p.q μ) :
      P (hf.toLp f) (hv.toLp v) = ∫ x, B (f x) (v x) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  simpa only [Function.comp_def, he] using hlim

end

section
open MeasureTheory Filter
open scoped ENNReal Topology


private theorem radial_subsolution_divergence_continuous
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    Continuous (PParabolic.Elliptic.squaredRadialFluxDivergence (n := n) p) := by
  have hlength : Continuous (PParabolic.spatialLength : Space n → ℝ) := by
    have heq : PParabolic.spatialLength = fun x : Space n =>
        ‖PParabolic.HilbertVec.ofVecL n x‖ := by
      funext x
      exact PParabolic.Analysis.spatialLength_eq_norm x
    rw [heq]
    exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hexp : 0 ≤ p.val - 2 := le_of_lt (sub_pos.mpr hp)
  have hpow : Continuous
      (fun x : Space n => PParabolic.spatialLength x ^ (p.val - 2)) :=
    (Real.continuous_rpow_const hexp).comp hlength
  have hformula : PParabolic.Elliptic.squaredRadialFluxDivergence (n := n) p =
      fun x => 2 ^ (p.val - 1) * ((n : ℝ) + p.val - 2) *
        PParabolic.spatialLength x ^ (p.val - 2) := by
    funext x
    exact (PParabolic.Elliptic.squared_radial_flux_spec hn p hp).1 x
  rw [hformula]
  exact continuous_const.mul hpow

end

section
open MeasureTheory Filter
open scoped ENNReal Topology


set_option linter.style.haveILetI false in
private theorem radial_subsolution_divergence_mem_lp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    MemLp (PParabolic.Elliptic.squaredRadialFluxDivergence (n := n) p)
      (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  letI c_te_e2a_radial_subsolution_divergence_finiteMeasure : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hcont := radial_subsolution_divergence_continuous hn p hp
  have hcompact : IsCompact (closure D) := hDb.isCompact_closure
  have himage : IsCompact
      (PParabolic.Elliptic.squaredRadialFluxDivergence (n := n) p '' closure D) := hcompact.image hcont
  obtain ⟨C, hC⟩ := himage.isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ᵐ x ∂μ,
      PParabolic.Elliptic.squaredRadialFluxDivergence p x ∈ Set.Icc (-C) C := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hximage : PParabolic.Elliptic.squaredRadialFluxDivergence p x ∈
        Metric.closedBall (0 : ℝ) C :=
      hC ⟨x, subset_closure hx, rfl⟩
    have habs : |PParabolic.Elliptic.squaredRadialFluxDivergence p x| ≤ C := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hximage
    exact abs_le.mp habs
  have hsm : AEStronglyMeasurable
      (PParabolic.Elliptic.squaredRadialFluxDivergence (n := n) p) μ := hcont.aestronglyMeasurable.restrict
  exact MeasureTheory.memLp_of_bounded hbound hsm (ENNReal.ofReal p.conjugate)

end

section
open MeasureTheory Filter
open scoped ENNReal Topology


set_option linter.style.haveILetI false in
private theorem radial_subsolution_signed {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (φ : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
        (PParabolic.HilbertVec.ofVec (φ.grad x))
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ.toFun x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  letI c_te_e2a_radial_subsolution_test_finiteMeasure : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨_, _, _, _, _, hdatum⟩ := PParabolic.Elliptic.squared_radial_datum_spec (n := n)
  obtain ⟨g, _, hg⟩ := hdatum p D hD hDb
  have hgLp : MemLp (fun x => PParabolic.HilbertVec.ofVec (g.grad x)) p.q μ :=
    MemLp.of_eval_piLp g.gradMemLp
  have hdatumSm : AEStronglyMeasurable
      (fun x => (2 : ℝ) • PParabolic.HilbertVec.ofVec x) μ :=
    hgLp.aestronglyMeasurable.congr (ae_of_all μ fun x => hg x)
  have hgradDatumLp : MemLp
      (fun x => (2 : ℝ) • PParabolic.HilbertVec.ofVec x) p.q μ :=
    hgLp.congr_norm hdatumSm
      (ae_of_all μ fun x => congrArg norm (hg x))
  have hfluxLp : MemLp (fun x => PParabolic.Elliptic.squaredRadialFlux p x)
      (ENNReal.ofReal p.conjugate) μ :=
    PParabolic.Equation.Internal.memLp_pFlux p hgradDatumLp
  have hφgradLp : MemLp
      (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) p.q μ :=
    MemLp.of_eval_piLp φ.gradMemLp
  have happGradLp (k : ℕ) : MemLp
      (PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k)) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
      (φ.approx_smooth k) (φ.approx_hasCompactSupport k)
  have hgradCoord (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k) x i -
          PParabolic.HilbertVec.ofVec (φ.grad x) i) p.q μ)
      atTop (𝓝 0) := by
    simpa only [PParabolic.FunctionSpaces.smoothSpatialGradient,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using φ.tendsto_approx_grad i
  have hgradConv : Tendsto
      (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k) x -
          PParabolic.HilbertVec.ofVec (φ.grad x)) p.q μ)
      atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => (happGradLp k).sub hφgradLp |>.aestronglyMeasurable) hgradCoord
  have hfluxLimit := radial_subsolution_tendsto_integral_bilin p
    (innerSL ℝ) (fun x => PParabolic.Elliptic.squaredRadialFlux p x) hfluxLp
    (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) hφgradLp
    (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k))
    happGradLp hgradConv
  have hdivLp := radial_subsolution_divergence_mem_lp hn p hp hD hDb
  letI c_te_e2a_radial_subsolution_holderTriple :
      ENNReal.HolderTriple (ENNReal.ofReal p.conjugate) p.q 1 :=
    p.real_holder_conjugate.symm.ennrealOfReal
  have happValLp (k : ℕ) : MemLp (φ.approx k) p.q μ :=
    ((φ.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (φ.approx_hasCompactSupport k)).restrict D
  have hvalueLimit := radial_subsolution_tendsto_integral_bilin p
    (ContinuousLinearMap.mul ℝ ℝ)
    (PParabolic.Elliptic.squaredRadialFluxDivergence p) hdivLp
    φ.toFun φ.memLp (fun k => φ.approx k) happValLp φ.tendsto_approx
  have hvalueLimit' : Tendsto
      (fun k => ∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ.approx k x ∂μ)
      atTop (𝓝 (∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ.toFun x ∂μ)) := by
    simpa only [ContinuousLinearMap.mul_apply', one_mul] using hvalueLimit
  have hsource (k : ℕ) := PParabolic.Elliptic.integral_squared_radial_flux_inner_gradient p hp D hD
    (φ.approx k) (φ.approx_smooth k) (φ.approx_hasCompactSupport k)
    (φ.approx_support_subset k)
  have hleftLimit : Tendsto
      (fun k => ∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
        (PParabolic.FunctionSpaces.smoothSpatialGradient (φ.approx k) x) ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
        (PParabolic.HilbertVec.ofVec (φ.grad x)) ∂μ)) := by
    apply hfluxLimit.congr
    intro k
    apply integral_congr_ae
    filter_upwards [] with x
    exact innerSL_apply_apply ℝ _ _
  have hsigned : (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
      (PParabolic.HilbertVec.ofVec (φ.grad x)) ∂μ) =
      -(∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ.toFun x ∂μ) := by
    apply tendsto_nhds_unique
      (Tendsto.congr' (Eventually.of_forall fun k => hsource k) hleftLimit)
      hvalueLimit'.neg
  exact hsigned

end

section
open MeasureTheory Filter
open scoped ENNReal Topology


/-- The signed distributional identity
for the squared datum holds for every zero-trace Sobolev test, and every
nonnegative such test gives the weak subsolution inequality. -/
theorem squared_radial_datum_weak_subsolution {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
          (PParabolic.HilbertVec.ofVec (φ.grad x))
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, PParabolic.Elliptic.squaredRadialFluxDivergence p x * φ.toFun x
          ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      0 ≤ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ.toFun →
      (∫ x, inner ℝ (PParabolic.Elliptic.squaredRadialFlux p x)
          (PParabolic.HilbertVec.ofVec (φ.grad x))
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro φ
    exact radial_subsolution_signed hn p hp hD hDb φ
  · intro φ hφ
    rw [radial_subsolution_signed hn p hp hD hDb φ]
    exact neg_nonpos.mpr (integral_nonneg_of_ae (hφ.mono fun x hx =>
      mul_nonneg (PParabolic.Elliptic.squared_radial_flux_divergence_nonneg hn p hp x) hx))

end
end PParabolic.Elliptic

end
