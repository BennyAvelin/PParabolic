/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Operator.SpatialDivergence
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
public import PParabolic.Equation.Weak.Testing.SpatialFluxTransport
import PParabolic.Equation.Weak.Trace.TestDensity
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.GeneralReference.ReferenceDomain
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Spatial flux Green identities for Dirichlet tests and space-time profiles. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
open PParabolic.Equation.Internal.LocalEnergy.Weak

private local instance PParabolic.Equation.Internal.dualHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

namespace PParabolic.Equation.Internal
private theorem supported_smooth_green {n : ℕ} {D : Set (Space n)}
    {F : Space n → HilbertVec n} (hF : ContDiff ℝ 1 F)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) :
    (∫ x, (-_root_.PParabolic.Equation.spatialDivergence F x) * φ x ∂FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x)
        ∂FunctionSpaces.spatialMeasure D := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hFdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hterm (i : Fin n) :
      ∫ x, φ x * fderiv ℝ (fun y : Space n => F y i) x
          (FunctionSpaces.Internal.basisVec i) ∂volume =
        -∫ x, (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) * (F x i) ∂volume := by
    let e := _root_.PParabolic.Equation.componentCLM i
    have hFi := _root_.PParabolic.Equation.contDiff_spatialFlux_component hF i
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
    have hFi := _root_.PParabolic.Equation.contDiff_spatialFlux_component hF i
    have hFi' : Continuous
        (fun x : Space n => fderiv ℝ (fun y : Space n => F y i) x
          (FunctionSpaces.Internal.basisVec i)) :=
      (hFi.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hφ.continuous.mul hFi').integrable_of_hasCompactSupport hcφ.mul_right
  have hB (i : Fin n) : Integrable (fun x : Space n =>
      (fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) * (F x i)) volume := by
    let e := _root_.PParabolic.Equation.componentCLM i
    have hφ' : Continuous
        (fun x : Space n => fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hφ'.mul (e.continuous.comp hF.continuous)).integrable_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (FunctionSpaces.Internal.basisVec i)).mul_right
  have hglobal :
      (∫ x, (-_root_.PParabolic.Equation.spatialDivergence F x) * φ x ∂volume) =
        ∫ x, inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x) ∂volume := by
    calc
      (∫ x, (-_root_.PParabolic.Equation.spatialDivergence F x) * φ x ∂volume) =
          ∫ x, -(∑ i : Fin n, φ x * fderiv ℝ (fun y : Space n => F y i) x
            (FunctionSpaces.Internal.basisVec i)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [_root_.PParabolic.Equation.spatialDivergence]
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
      (-_root_.PParabolic.Equation.spatialDivergence F x) * φ x = 0 := by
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
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
/-- The fixed Lᵖ′ representative of an ambient C¹ spatial flux on a bounded
reference domain. -/
noncomputable def spatialFluxClass {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (F : Space n → HilbertVec n)
    (hF : ContDiff ℝ 1 F) :
    Lp (HilbertVec n) p.dual.q (FunctionSpaces.spatialMeasure D.carrier) := by
  let hmem : MemLp F p.dual.q (FunctionSpaces.spatialMeasure D.carrier) := by
    apply MemLp.of_eval_piLp
    intro i
    exact _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain
      p.dual D.geometry.1 D.geometry.2.2.1 (fun x => F x i)
      ((_root_.PParabolic.Equation.contDiff_spatialFlux_component hF i).continuous)
  exact hmem.toLp F
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
/-- The fixed Lᵖ′ representative of minus the classical divergence of an
ambient C¹ spatial flux. -/
noncomputable def spatialFluxReactionClass {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (F : Space n → HilbertVec n) (hF : ContDiff ℝ 1 F) :
    Lp ℝ p.dual.q (FunctionSpaces.spatialMeasure D.carrier) := by
  let R : Space n → ℝ := fun x => -_root_.PParabolic.Equation.spatialDivergence F x
  let hmem : MemLp R p.dual.q (FunctionSpaces.spatialMeasure D.carrier) :=
    _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain
      p.dual D.geometry.1 D.geometry.2.2.1 R
      (continuous_neg.comp (_root_.PParabolic.Equation.continuous_spatialDivergence hF))
  exact hmem.toLp R
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
private theorem spatial_flux_green_identity {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) (D : GeneralReference.ReferenceDomain n)
    (F : Space n → HilbertVec n) (hF : ContDiff ℝ 1 F) :
    ∀ η : FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
      Integrable (fun x => (-_root_.PParabolic.Equation.spatialDivergence F x) * η.scalarLp x)
        (FunctionSpaces.spatialMeasure D.carrier) ∧
      Integrable (fun x => inner ℝ (F x) (η.gradientLp x))
        (FunctionSpaces.spatialMeasure D.carrier) ∧
      (∫ x, (-_root_.PParabolic.Equation.spatialDivergence F x) * η.scalarLp x
          ∂FunctionSpaces.spatialMeasure D.carrier) =
        ∫ x, inner ℝ (F x) (η.gradientLp x)
          ∂FunctionSpaces.spatialMeasure D.carrier := by
  let μ := FunctionSpaces.spatialMeasure D.carrier
  let R : Space n → ℝ := fun x => -_root_.PParabolic.Equation.spatialDivergence F x
  have hRmem : MemLp R p.dual.q μ := by
    exact _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain
      p.dual D.geometry.1 D.geometry.2.2.1 R
      (continuous_neg.comp (_root_.PParabolic.Equation.continuous_spatialDivergence hF))
  have hFmem : MemLp F p.dual.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain
      p.dual D.geometry.1 D.geometry.2.2.1 (fun x => F x i)
      ((_root_.PParabolic.Equation.contDiff_spatialFlux_component hF i).continuous)
  let Rlp : Lp ℝ p.dual.q μ := _root_.PParabolic.Equation.Internal.spatialFluxReactionClass p D F hF
  let Flp : Lp (HilbertVec n) p.dual.q μ := _root_.PParabolic.Equation.Internal.spatialFluxClass p D F hF
  have hdualFun : (fun η : FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 =>
      FunctionSpaces.DirichletSpace.reactionDensityToDual Rlp η) =
      fun η => FunctionSpaces.DirichletSpace.fluxDensityToDual Flp η := by
    exact Equation.Internal.LocalEnergy.Weak.Trace.eq_on_dirichlet_of_eq_on_supportedSmooth
      (FunctionSpaces.DirichletSpace.reactionDensityToDual Rlp).continuous
      (FunctionSpaces.DirichletSpace.fluxDensityToDual Flp).continuous (by
        intro φ hφ hc hs
        rw [FunctionSpaces.DirichletSpace.reactionDensityToDual_apply,
          FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
        have hsmooth := _root_.PParabolic.Equation.Internal.supported_smooth_green hF φ hφ hc hs
        have hRae : (Rlp : Space n → ℝ) =ᵐ[μ] R := by
          change (hRmem.toLp R : Space n → ℝ) =ᵐ[μ] R
          exact hRmem.coeFn_toLp
        have hFae : (Flp : Space n → HilbertVec n) =ᵐ[μ] F := by
          change (hFmem.toLp F : Space n → HilbertVec n) =ᵐ[μ] F
          exact hFmem.coeFn_toLp
        have hvalue :
            ((FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
              φ hφ hc hs).scalarLp : Space n → ℝ) =ᵐ[μ] φ := by
          exact ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D.carrier).coeFn_toLp
        have hgrad :
            ((FunctionSpaces.DirichletSpace.ofSupportedSmooth
              (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
              φ hφ hc hs).gradientLp : Space n → HilbertVec n) =ᵐ[μ]
              FunctionSpaces.smoothSpatialGradient φ := by
          change ((FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).toLp
            (FunctionSpaces.smoothSpatialGradient φ) :
              Lp (HilbertVec n) p.q μ) =ᵐ[μ] FunctionSpaces.smoothSpatialGradient φ
          exact (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).coeFn_toLp
        calc
          ∫ x, (Rlp : Space n → ℝ) x *
              (FunctionSpaces.DirichletSpace.ofSupportedSmooth
                (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
                φ hφ hc hs).scalarLp x ∂μ =
            ∫ x, R x * φ x ∂μ := by
              apply integral_congr_ae
              filter_upwards [hRae, hvalue] with x hRx hx
              rw [hRx, hx]
          _ = ∫ x, inner ℝ (F x) (FunctionSpaces.smoothSpatialGradient φ x) ∂μ := by
            simpa only [R] using hsmooth
          _ = ∫ x, inner ℝ (Flp x)
              ((FunctionSpaces.DirichletSpace.ofSupportedSmooth
                (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
                φ hφ hc hs).gradientLp x) ∂μ := by
              apply integral_congr_ae
              filter_upwards [hFae, hgrad] with x hFx hx
              rw [← hFx, ← hx])
  have hdual :
      FunctionSpaces.DirichletSpace.reactionDensityToDual
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) Rlp =
        FunctionSpaces.DirichletSpace.fluxDensityToDual
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) Flp := by
    ext η
    exact congrFun hdualFun η
  intro η
  have hRη : Integrable (fun x => R x * η.scalarLp x) μ :=
    hRmem.integrable_mul (Lp.memLp η.scalarLp)
  have hFη : Integrable (fun x => inner ℝ (F x) (η.gradientLp x)) μ :=
    _root_.PParabolic.Analysis.Internal.integrable_dual_inner p hFmem (Lp.memLp η.gradientLp)
  have heq := congrArg (fun L => L η) hdual
  rw [FunctionSpaces.DirichletSpace.reactionDensityToDual_apply,
    FunctionSpaces.DirichletSpace.fluxDensityToDual_apply] at heq
  have hRae : (Rlp : Space n → ℝ) =ᵐ[μ] R := by
    change (hRmem.toLp R : Space n → ℝ) =ᵐ[μ] R
    exact hRmem.coeFn_toLp
  have hFae : (Flp : Space n → HilbertVec n) =ᵐ[μ] F := by
    change (hFmem.toLp F : Space n → HilbertVec n) =ᵐ[μ] F
    exact hFmem.coeFn_toLp
  refine ⟨hRη, hFη, ?_⟩
  calc
    ∫ x, R x * η.scalarLp x ∂μ =
        ∫ x, (Rlp : Space n → ℝ) x * η.scalarLp x ∂μ := by
          apply integral_congr_ae
          filter_upwards [hRae] with x hx
          rw [← hx]
    _ = ∫ x, inner ℝ (Flp x) (η.gradientLp x) ∂μ := heq
    _ = ∫ x, inner ℝ (F x) (η.gradientLp x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hFae] with x hx
        rw [← hx]
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
/-- The Dirichlet functional of minus the spatial divergence agrees with the flux functional. -/
theorem reactionDensityToDual_neg_spatialDivergence_eq_fluxDensityToDual {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) (D : GeneralReference.ReferenceDomain n)
    (F : Space n → HilbertVec n) (hF : ContDiff ℝ 1 F) :
    FunctionSpaces.DirichletSpace.reactionDensityToDual
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (_root_.PParabolic.Equation.Internal.spatialFluxReactionClass p D F hF) =
      FunctionSpaces.DirichletSpace.fluxDensityToDual
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (_root_.PParabolic.Equation.Internal.spatialFluxClass p D F hF) := by
  apply ContinuousLinearMap.ext
  intro η
  rw [FunctionSpaces.DirichletSpace.reactionDensityToDual_apply,
    FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  let μ := FunctionSpaces.spatialMeasure D.carrier
  let R : Space n → ℝ := fun x => -_root_.PParabolic.Equation.spatialDivergence F x
  have hRmem : MemLp R p.dual.q μ :=
    _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain
      p.dual D.geometry.1 D.geometry.2.2.1 R
      (continuous_neg.comp (_root_.PParabolic.Equation.continuous_spatialDivergence hF))
  have hFmem : MemLp F p.dual.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain
      p.dual D.geometry.1 D.geometry.2.2.1 (fun x => F x i)
      ((_root_.PParabolic.Equation.contDiff_spatialFlux_component hF i).continuous)
  have hRae :
      (_root_.PParabolic.Equation.Internal.spatialFluxReactionClass p D F hF : Space n → ℝ) =ᵐ[μ] R := by
    change (hRmem.toLp R : Space n → ℝ) =ᵐ[μ] R
    exact hRmem.coeFn_toLp
  have hFae :
      (_root_.PParabolic.Equation.Internal.spatialFluxClass p D F hF : Space n → HilbertVec n) =ᵐ[μ] F := by
    change (hFmem.toLp F : Space n → HilbertVec n) =ᵐ[μ] F
    exact hFmem.coeFn_toLp
  obtain ⟨_hR, _hF, heq⟩ :=
    _root_.PParabolic.Equation.Internal.spatial_flux_green_identity hn p _hp D F hF η
  calc
    ∫ x, (_root_.PParabolic.Equation.Internal.spatialFluxReactionClass p D F hF : Space n → ℝ) x *
        η.scalarLp x ∂μ = ∫ x, R x * η.scalarLp x ∂μ := by
          apply integral_congr_ae
          filter_upwards [hRae] with x hx
          rw [hx]
    _ = ∫ x, inner ℝ (F x) (η.gradientLp x) ∂μ := heq
    _ = ∫ x, inner ℝ (_root_.PParabolic.Equation.Internal.spatialFluxClass p D F hF x)
        (η.gradientLp x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hFae] with x hx
          rw [← hx]
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
/-- The fixed spacetime Lᵖ′ class of minus the spatial divergence. Joint C¹ regularity supplies product
measurability and compact support of the derivative. -/
noncomputable def spacetimeReactionClass {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b τ : ℝ) (_hbt : b < τ)
    (F : Space n × ℝ → HilbertVec n) (hF : ContDiff ℝ 1 F)
    (hcF : HasCompactSupport F) :
    Lp ℝ p.dual.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
  let R : Space n × ℝ → ℝ := fun z => -_root_.PParabolic.Equation.Internal.spaceTimeSpatialDivergence F z
  have hRcont : Continuous R := by
    exact continuous_neg.comp (_root_.PParabolic.Equation.Internal.continuous_spaceTimeSpatialDivergence hF)
  have hcR : HasCompactSupport R := by
    exact (_root_.PParabolic.Equation.Internal.hasCompactSupport_spaceTimeSpatialDivergence hF hcF).neg
  let hmem : MemLp R p.dual.q volume := hRcont.memLp_of_hasCompactSupport hcR
  let hres := hmem.restrict (D.carrier ×ˢ Set.Ioo b τ)
  exact Lp.compMeasurePreserving _root_.PParabolic.Equation.Internal.cylinderProductToSpaceTime
    (_root_.PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    (hres.toLp R)
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
private theorem spacetime_reaction_class_ae {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b τ : ℝ) (_hbt : b < τ)
    (F : Space n × ℝ → HilbertVec n) (hF : ContDiff ℝ 1 F)
    (hcF : HasCompactSupport F) :
    (_root_.PParabolic.Equation.Internal.spacetimeReactionClass p D b τ _hbt F hF hcF :
      Space n × FunctionSpaces.Evolution.Time b τ → ℝ) =ᵐ[
        FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ]
      fun z => -_root_.PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (z.1, z.2.val) := by
  let R : Space n × ℝ → ℝ := fun z => -_root_.PParabolic.Equation.Internal.spaceTimeSpatialDivergence F z
  have hRcont : Continuous R := by
    exact continuous_neg.comp (_root_.PParabolic.Equation.Internal.continuous_spaceTimeSpatialDivergence hF)
  have hcR : HasCompactSupport R := by
    exact (_root_.PParabolic.Equation.Internal.hasCompactSupport_spaceTimeSpatialDivergence hF hcF).neg
  let hmem : MemLp R p.dual.q volume := hRcont.memLp_of_hasCompactSupport hcR
  let hres := hmem.restrict (D.carrier ×ˢ Set.Ioo b τ)
  let u := hres.toLp R
  let mp := _root_.PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ
  change (Lp.compMeasurePreserving _root_.PParabolic.Equation.Internal.cylinderProductToSpaceTime mp u :
      Space n × FunctionSpaces.Evolution.Time b τ → ℝ) =ᵐ[
        FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ] _
  have hu := mp.quasiMeasurePreserving.ae hres.coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving u mp, hu] with z hcomp hres
  exact hcomp.trans hres
end PParabolic.Equation.Internal

namespace PParabolic.Equation.Internal
/-- For every ambient compact `C¹` space-time flux, every slice and every exact
zero-trace Dirichlet test have integrable Green pairings with equal integrals. The
same result gives equality in the exact time-dual `Lp` space for the fixed reaction
map and the norm-at-most-one flux map.
-/
theorem spatial_flux_dual_eq_neg_divergence_pairing {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (D : GeneralReference.ReferenceDomain n)
    (F : Space n × ℝ → HilbertVec n) (hF : ContDiff ℝ 1 F)
    (hcF : HasCompactSupport F) (b τ : ℝ) (hbt : b < τ) :
    (∀ t, ∀ η : FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
      Integrable (fun x =>
        (-_root_.PParabolic.Equation.spatialDivergence (fun x => F (x, t)) x) * η.scalarLp x)
        (FunctionSpaces.spatialMeasure D.carrier) ∧
      Integrable (fun x => inner ℝ (F (x, t)) (η.gradientLp x))
        (FunctionSpaces.spatialMeasure D.carrier) ∧
      (∫ x, (-_root_.PParabolic.Equation.spatialDivergence (fun x => F (x, t)) x) * η.scalarLp x
          ∂FunctionSpaces.spatialMeasure D.carrier) =
        ∫ x, inner ℝ (F (x, t)) (η.gradientLp x)
          ∂FunctionSpaces.spatialMeasure D.carrier) ∧
    _root_.PParabolic.Equation.Internal.spatialReactionFunctional hn p D.geometry.1 D.geometry.2.2.1 b τ
        (_root_.PParabolic.Equation.Internal.spacetimeReactionClass p D b τ hbt F hF hcF) =
      _root_.PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1
        D.geometry.2.2.1 b τ
          (_root_.PParabolic.Equation.Internal.spacetimeFluxClass p D b τ hbt F hF hcF) := by
  have hslice (t : ℝ) : ContDiff ℝ 1 (fun x : Space n => F (x, t)) := by
    have he : ContDiff ℝ 1 (fun x : Space n => (x, t)) := by fun_prop
    exact hF.comp he
  refine ⟨?_, ?_⟩
  · intro t η
    exact _root_.PParabolic.Equation.Internal.spatial_flux_green_identity hn p hp D (fun x => F (x, t)) (hslice t) η
  · let μD := FunctionSpaces.spatialMeasure D.carrier
    let μQ := FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
    let ν := FunctionSpaces.Evolution.timeMeasure b τ
    let Flp := _root_.PParabolic.Equation.Internal.spacetimeFluxClass p D b τ hbt F hF hcF
    let Rlp := _root_.PParabolic.Equation.Internal.spacetimeReactionClass p D b τ hbt F hF hcF
    let : IsFiniteMeasure μD :=
      isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
    let hExist := Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      (b := b) (T := τ)
    let AF := Classical.choose hExist
    let AR := Classical.choose (Classical.choose_spec hExist)
    have hspec := Classical.choose_spec (Classical.choose_spec hExist)
    rcases hspec with ⟨_, _, hRest⟩
    have htime := (hRest Flp Rlp).2
    have hFrep := _root_.PParabolic.Equation.coe_spacetimeFluxClass_ae_eq p D b τ hbt F hF hcF
    have hRrep := _root_.PParabolic.Equation.Internal.spacetime_reaction_class_ae p D b τ hbt F hF hcF
    have hFsec := _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hFrep
    have hRsec := _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hRrep
    have hmap : AF = _root_.PParabolic.Equation.Internal.fluxFunctionalMap
        hn p D.geometry.1 D.geometry.2.2.1 b τ := rfl
    rw [← hmap]
    change AR Rlp = AF Flp
    apply Lp.ext
    filter_upwards [htime, hFsec, hRsec] with t ht hFt hRt
    apply ContinuousLinearMap.ext
    intro η
    rcases ht η with ⟨_, _, hFlux, hReact, _, _⟩
    have hGreen := _root_.PParabolic.Equation.Internal.spatial_flux_green_identity hn p hp D
      (fun x => F (x, t.val)) (hslice t.val) η
    calc
      AR Rlp t η = ∫ x, Rlp (x, t) * η.scalarLp x ∂μD := hReact
      _ = ∫ x,
          (-_root_.PParabolic.Equation.spatialDivergence (fun x => F (x, t.val)) x) * η.scalarLp x
          ∂μD := by
            apply integral_congr_ae
            filter_upwards [hRt] with x hx
            rw [hx, _root_.PParabolic.Equation.spaceTimeSpatialDivergence_eq_spatialFluxDivergence_slice hF t.val x]
      _ = ∫ x, inner ℝ (F (x, t.val)) (η.gradientLp x) ∂μD := hGreen.2.2
      _ = ∫ x, inner ℝ (Flp (x, t)) (η.gradientLp x) ∂μD := by
            symm
            apply integral_congr_ae
            filter_upwards [hFt] with x hx
            rw [hx]
      _ = AF Flp t η := hFlux.symm
end PParabolic.Equation.Internal
