/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.LocalEnergy
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Path
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.Weak
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.DifferenceTestIdentity
import PParabolic.Regularity.Continuity.Argument.LocalGradientStability.GradientCauchy
import PParabolic.Dirichlet.Resolutivity.Argument.LocalGradientStability.GradientSource
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.GradientCauchy
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.LimitEquation
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.Equation.Weak.JointTest
public import PParabolic.Analysis.StrongDualNormedSpace
public section
noncomputable section

namespace Wiener.Resolutivity.Dirichlet

open Set MeasureTheory Filter Topology Wiener Wiener.LocalEnergy.Weak
  Wiener.Resolutivity.Dirichlet Wiener.Resolutivity.Argument
open Wiener.Evolution
open scoped ENNReal NNReal

/-- A separable cutoff determined by a compact spatial core and compact time core. -/
private theorem dd51_difference_test_cutoff_exists {n : ℕ}
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T) :
    ∃ chi : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ B ∧ (∀ x, chi x ∈ Icc 0 1) ∧
      (∀ x ∈ K, chi x = 1) ∧
    ∃ eta : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo b T ∧ (∀ t, eta t ∈ Icc 0 1) ∧
      (∀ t ∈ J, eta t = 1) := by
  obtain ⟨chi, hchi, hcchi, hsχ, hχrange, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hB hKB
  obtain ⟨eta, heta, hceta, hsη, hηrange, hηone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hJ isOpen_Ioo hJT
  refine ⟨chi, hchi, hcchi, hsχ, hχrange, ?_, eta, heta, hceta, hsη,
    hηrange, ?_⟩
  · intro x hx
    have hlocal : ∀ᶠ y in 𝓝 x, chi y = 1 :=
      (eventually_nhdsSet_iff_forall.mp hχone) x hx
    have hconstant : Tendsto chi (𝓝 x) (𝓝 (1 : ℝ)) :=
      Tendsto.congr' (hlocal.mono fun _ h => h.symm) tendsto_const_nhds
    exact tendsto_nhds_unique (hchi.continuous.continuousAt.tendsto) hconstant
  · intro t ht
    have hlocal : ∀ᶠ s in 𝓝 t, eta s = 1 :=
      (eventually_nhdsSet_iff_forall.mp hηone) t ht
    have hconstant : Tendsto eta (𝓝 t) (𝓝 (1 : ℝ)) :=
      Tendsto.congr' (hlocal.mono fun _ h => h.symm) tendsto_const_nhds
    exact tendsto_nhds_unique (heta.continuous.continuousAt.tendsto) hconstant

/-- The difference test on the source data uses the same separable cutoff, chosen
from the compact cores, in both the weak equation and the integral identity. -/
private theorem dd51_tensor_identity_from_raw_reused
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} {B : Set (PParabolic.Space n)}
    (hBb : Bornology.IsBounded B) {b T : ℝ}
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ) (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
        (volume.restrict U) ∧
      (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0)
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hHrawEq : ∀ y, Hraw y = PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val))-PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val)))
    (hzrawEq : ∀ y, zraw y = u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val))
    (hHrawMem : MemLp Hraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (hzrawMem : MemLp zraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hHsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => Hraw (x,t))
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => zraw (x,t)) :
    ∀ (g : PParabolic.Space n → ℝ) (_hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (_hgc : HasCompactSupport g) (_hgs : tsupport g ⊆ B)
      (theta : ℝ → ℝ) (_htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
      (_htc : HasCompactSupport theta) (_hts : tsupport theta ⊆ Ioo b T),
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, deriv theta t.val * (∫ x, z t x * g x
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  intro g hg hgc hgs theta htheta htc hts
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest g theta
  have hphi : ContDiff ℝ (⊤ : ℕ∞) phi := PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hg htheta
  have hphiC : HasCompactSupport phi := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hgc htc
  have hphiB : tsupport phi ⊆ PParabolic.spaceTimeCylinder B b T := by
    intro y hy
    have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset g theta hy
    exact ⟨hgs hp.1, hts hp.2⟩
  have hphiU : tsupport phi ⊆ U := fun y hy =>
    hsubset (subset_closure (hphiB hy))
  let testU : PParabolic.Analysis.smoothTestSubmodule U := ⟨phi, hphi, hphiC, hphiU⟩
  let F : PParabolic.Space n × ℝ → ℝ := fun y =>
    -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y +
      inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    inner ℝ (Hraw y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (y.1,y.2.val))
  let C : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    zraw y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (y.1,y.2.val)
  have hFweak (y : PParabolic.Space n × ℝ) :
      F y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ phi y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ phi y := by
    simp [F, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring
  have hFzeroU : ∀ y ∉ U, F y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport phi := fun hp => hy (hphiU hp)
    rw [hFweak y,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₁ G₁ phi hnot,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₂ G₂ phi hnot]
    simp
  have hFzeroB : ∀ y ∉ PParabolic.spaceTimeCylinder B b T, F y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport phi := fun hp => hy (hphiB hp)
    rw [hFweak y,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₁ G₁ phi hnot,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u₂ G₂ phi hnot]
    simp
  have hUintegral : (∫ y in U, F y) = 0 := by
    simpa [F] using (hweak testU).2
  have hfull : (∫ y, F y ∂(volume.prod volume)) = 0 := by
    calc
      _ = ∫ y in U, F y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hFzeroU).symm
      _ = 0 := hUintegral
  have hBint : (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) = 0 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    calc
      _ = ∫ y, F y ∂(volume.prod volume) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hFzeroB
      _ = 0 := hfull
  have hSTint : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      F (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) = 0 := by
    calc
      _ = ∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure B b T F
      _ = 0 := hBint
  have hFiniteB : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hFiniteT : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hFiniteCylinder : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    change IsFiniteMeasure ((volume.restrict B).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hphiGrad := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hphi hphiC p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T)
  have hphiTime := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hphi hphiC p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T)
  have hphiGradST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (y.1,y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hphiGrad
  have hphiTimeST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (y.1,y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hphiTime
  have hAint : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (Hraw y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (y.1,y.2.val)))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hHrawMem hphiGradST
  have hHolder : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have hCint : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      zraw y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
    have haux := hzrawMem.integrable_mul hphiTimeST
    convert haux using 1
    rfl
  have hsumInt : (∫ y, A y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) -
      (∫ y, C y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) = 0 := by
    have hFsum (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
        F (y.1,y.2.val) = A y - C y := by
      simp [F, A, C, phi,
        PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hg.of_le (by simp)) (htheta.of_le (by simp)),
        PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hg.of_le (by simp)) (htheta.of_le (by simp)),
        hHrawEq y, hzrawEq y]
      ring
    have hsum : (∫ y, (A y - C y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) = 0 := by
      calc
        _ = ∫ y, F (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T := by
          apply integral_congr_ae
          exact ae_of_all _ (fun y => (hFsum y).symm)
        _ = 0 := hSTint
    calc
      _ = ∫ y, (A y - C y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T :=
        (integral_sub hAint hCint).symm
      _ = 0 := hsum
  have hAprod := integral_prod_symm A hAint
  have hCprod := integral_prod_symm C hCint
  have hiter : (∫ t, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
    rw [← hAprod, ← hCprod]
    exact hsumInt
  have hFluxSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B) = ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    filter_upwards [hHsec] with t ht
    calc
      theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, theta t.val * inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B := (integral_const_mul _ _).symm
      _ = ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        simp [A, phi, PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest
          (hg.of_le (by simp)) (htheta.of_le (by simp)), hx, inner_smul_right]
  have hValueSection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    filter_upwards [hzsec] with t ht
    calc
      deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B) =
        ∫ x, deriv theta t.val * (z t x * g x) ∂PParabolic.FunctionSpaces.spatialMeasure B :=
          (integral_const_mul _ _).symm
      _ = ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        simp [C, phi, PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest
          (hg.of_le (by simp)) (htheta.of_le (by simp)), hx]
        ring
  have hFluxOuter :
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x) (PParabolic.FunctionSpaces.smoothSpatialGradient g x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hFluxSection
  have hValueOuter :
      (∫ t, deriv theta t.val * (∫ x, z t x * g x
        ∂PParabolic.FunctionSpaces.spatialMeasure B) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, C (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hValueSection
  rw [hFluxOuter, hValueOuter]
  exact hiter

private theorem dd51_difference_of_fixed_gradients {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁)
    (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (fun y => -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (volume.restrict U) ∧
        (∫ y in U, -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0 := by
  have equation (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hu : PParabolic.IsWeakSolution p U u)
      (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
    obtain ⟨H, hH, heq⟩ := hu.2
    obtain ⟨A, _hA, _hAE, _hiA, hunique⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
    intro φ
    have h₁ := (hunique H hH.1 hH.2).2 φ
      φ.property.1 φ.property.2.1 φ.property.2.2
    have h₂ := (hunique G hG.1 hG.2).2 φ
      φ.property.1 φ.property.2.1 φ.property.2.2
    exact ⟨h₂.1, h₂.2.2.symm.trans (h₁.2.2.trans (heq φ))⟩
  have hEq₁ := equation u₁ G₁ hu₁ hG₁
  have hEq₂ := equation u₂ G₂ hu₂ hG₂
  intro φ
  have hpoint (y : PParabolic.Space n × ℝ) :
      -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ φ y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ φ y := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    rw [inner_sub_left]
    ring
  have hInt : Integrable
      (fun y => -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
      (volume.restrict U) := by
    exact ((hEq₁ φ).1.sub (hEq₂ φ).1).congr
      (Filter.Eventually.of_forall fun y => (hpoint y).symm)
  refine ⟨hInt, ?_⟩
  calc
    (∫ y in U, -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) =
      ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ φ y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ φ y :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ φ y) -
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ φ y) :=
        integral_sub (hEq₁ φ).1 (hEq₂ φ).1
    _ = 0 := by rw [(hEq₁ φ).2, (hEq₂ φ).2]; ring


private theorem dd51_difference_test_with_gradients {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} {J : Set ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (_hchiNonneg : ∀ x, 0 ≤ chi x)
    (hchiBound : ∀ x, ‖chi x‖ ≤ 1)
    (_hchiOne : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaSupport : tsupport eta ⊆ Ioo b T)
    (_hetaNonneg : ∀ t, 0 ≤ eta t)
    (hetaBound : ∀ t, ‖eta t‖ ≤ 1)
    (_hetaOne : ∀ t ∈ J, eta t = 1) :
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (volume.restrict U) ∧
        (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
      (∫ t, ∫ x,
        eta t.val ^ 2 * chi x ^ 2 *
          inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
            (G₁ (x,t.val) - G₂ (x,t.val))
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, ∫ x,
        deriv eta t.val * eta t.val * chi x ^ 2 *
          (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      2 * (∫ t, ∫ x,
        eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
          inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hweak := dd51_difference_of_fixed_gradients p hU u₁ u₂ hu₁ hu₂ G₁ G₂ hG₁ hG₂
  let HrawReal : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)
  let zrawReal : PParabolic.Space n × ℝ → ℝ := fun y => u₁ y - u₂ y
  let Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    HrawReal (y.1,y.2.val)
  let zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    zrawReal (y.1,y.2.val)
  let Graw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    G₁ (y.1,y.2.val) - G₂ (y.1,y.2.val)
  let μ := (PParabolic.FunctionSpaces.spatialMeasure B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := inferInstance
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    change IsFiniteMeasure ((volume.restrict B).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hE₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u₁ G₁ :=
    hG₁.2 B hB b T hbt hcompact hsubset
  have hE₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u₂ G₂ :=
    hG₂.2 B hB b T hbt hcompact hsubset
  have hFlux₁ : MemLp (fun y => PParabolic.Equation.pFlux p (G₁ y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := PParabolic.Equation.Internal.memLp_pFlux p hE₁.gradient_memLp
  have hFlux₂ : MemLp (fun y => PParabolic.Equation.pFlux p (G₂ y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := PParabolic.Equation.Internal.memLp_pFlux p hE₂.gradient_memLp
  have hHraw : MemLp Hraw p.dual.q μ := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      HrawReal (y.1,y.2.val)) p.dual.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 (hFlux₁.sub hFlux₂)
  have hGraw : MemLp Graw p.q μ := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      (fun y : PParabolic.Space n × ℝ => G₁ y - G₂ y) (y.1,y.2.val)) p.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 (hE₁.gradient_memLp.sub hE₂.gradient_memLp)
  have hZboundCyl : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖zrawReal y‖ ≤ 2 * M := by
    filter_upwards [hbounded] with y hy
    calc
      ‖zrawReal y‖ ≤ ‖u₁ y‖ + ‖u₂ y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hy.1 hy.2
      _ = 2 * M := by ring
  have hZrawCyl : MemLp zrawReal p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    apply MemLp.of_bound
      ((hE₁.value_memLp.sub hE₂.value_memLp).aestronglyMeasurable) (2 * M)
    exact hZboundCyl
  have hZraw : MemLp zraw p.dual.q μ := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      zrawReal (y.1,y.2.val)) p.dual.q μ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hZrawCyl
  have hZbound : ∀ᵐ y ∂μ, ‖zraw y‖ ≤ 2 * M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).2 hZboundCyl
  obtain ⟨H, z, hH, hz, hHsec, hzsec⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_spaceTime_profiles p hBb b T Hraw hHraw zraw
      hZraw.aestronglyMeasurable (2 * M) hZbound
  obtain ⟨v, _hG₁', _hG₂', hv, _hvL2, hpathRaw⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_original_difference_path p hB hBb b T hbt hcompact hsubset
      u₁ u₂ G₁ G₂ hG₁ hG₂ M hM hbounded chi (hchi.of_le (by norm_num))
      hchiCompact hchiSupport hchiBound eta (heta.of_le (by norm_num))
      hetaCompact hetaBound
  obtain ⟨f, hf, hfFormula⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m2_dual_derivative p hB chi hchi
    hchiCompact eta heta hetaCompact H hH z hz
  have hTensor := dd51_tensor_identity_from_raw_reused p hBb hsubset u₁ u₂ G₁ G₂
    hweak Hraw zraw
    (by intro y; rfl) (by intro y; rfl) hHraw hZraw H z hHsec hzsec
  have hpathProfile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x := by
    filter_upwards [hpathRaw, hzsec] with t hform hzt
    filter_upwards [hform.1, hzt] with x hvx hzx
    calc
      (v t).val.snd x = eta t.val * chi x * zraw (x,t) := hvx
      _ = eta t.val * chi x * z t x := by rw [hzx]
  have hA3weak := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m3_sourceA3_weak p hB chi hchi hchiCompact
    hchiSupport eta heta hetaSupport H hH z hz hTensor v hpathProfile f hf hfFormula
  have hEnergyZero := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_energy_zero p hB hbt chi eta hetaCompact hetaSupport
    z v hpathProfile hv f hf hA3weak
  have hPair := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_pairing_expand p hB chi hchi hchiCompact eta heta
    hetaCompact H z Hraw zraw Graw hHsec hzsec v hpathRaw f hfFormula
  have hIterPair :
      (∫ t, f t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x,
        -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
          (eta t.val • (chi x • Graw (x,t) +
            zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * zraw (x,t) -
            inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * zraw (x,t)))
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    integral_congr_ae hPair
  let aCoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 ^ 2
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    aCoeff y * inner ℝ (Hraw y) (Graw y)
  let Bfun : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2 * zraw y * zraw y
  let gradChi : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1
  let cCoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 * zraw y
  let Cfun : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    cCoeff y * inner ℝ (Hraw y) (gradChi y)
  let timeVal : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => y.2.val
  let spaceVal : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n := fun y => y.1
  have htimeCont : Continuous timeVal := continuous_subtype_val.comp continuous_snd
  have hspaceCont : Continuous spaceVal := continuous_fst
  have hEtaCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => eta y.2.val) :=
    heta.continuous.comp htimeCont
  have hChiCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => chi y.1) :=
    hchi.continuous.comp hspaceCont
  have hACoeffCont : Continuous aCoeff := by
    dsimp [aCoeff]
    exact hEtaCont.pow 2 |>.mul (hChiCont.pow 2)
  have hACoeffBound : ∀ y, ‖aCoeff y‖ ≤ 1 := by
    intro y
    have he := hetaBound y.2.val
    have hc := hchiBound y.1
    have he2 : ‖eta y.2.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (eta y.2.val)]
    have hc2 : ‖chi y.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (chi y.1)]
    change |eta y.2.val ^ 2 * chi y.1 ^ 2| ≤ 1
    calc
      |eta y.2.val ^ 2 * chi y.1 ^ 2| =
          |eta y.2.val| ^ 2 * |chi y.1| ^ 2 := by
            rw [abs_mul, abs_pow, abs_pow]
      _ ≤ 1 := by
        change |eta y.2.val| ≤ 1 at he
        change |chi y.1| ≤ 1 at hc
        have heSq : |eta y.2.val| ^ 2 ≤ 1 := by
          simpa [Real.norm_eq_abs] using he2
        have hcSq : |chi y.1| ^ 2 ≤ 1 := by
          simpa [Real.norm_eq_abs] using hc2
        calc
          |eta y.2.val| ^ 2 * |chi y.1| ^ 2 ≤ 1 * 1 :=
            mul_le_mul heSq hcSq (sq_nonneg _) (by norm_num)
          _ = 1 := by norm_num
  have hACoeff : MemLp aCoeff ∞ μ :=
    MemLp.of_bound hACoeffCont.aestronglyMeasurable 1
      (ae_of_all _ hACoeffBound)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hAWeightedG : MemLp (fun y => aCoeff y • Graw y) p.q μ :=
    hGraw.smul (p := ∞) (q := p.q) (r := p.q) hACoeff
  have hAInner : Integrable (fun y => inner ℝ (Hraw y)
      (aCoeff y • Graw y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hHraw hAWeightedG
  have hAeq (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      A y = inner ℝ (Hraw y) (aCoeff y • Graw y) := by
    dsimp [A]
    rw [inner_smul_right]
  have hA : Integrable A μ :=
    hAInner.congr (ae_of_all _ fun y => (hAeq y).symm)
  have hEtaDerivCont : Continuous (deriv eta) :=
    heta.continuous_deriv (by norm_num)
  have hEtaDerivCompact : HasCompactSupport (deriv eta) := hetaCompact.deriv
  let Ceta := (hEtaDerivCont.norm.bddAbove_range_of_hasCompactSupport
    hEtaDerivCompact.norm).choose
  have hCetaUpper : Ceta ∈ upperBounds (range fun t => ‖deriv eta t‖) :=
    (hEtaDerivCont.norm.bddAbove_range_of_hasCompactSupport
      hEtaDerivCompact.norm).choose_spec
  have hCeta0 : 0 ≤ Ceta := le_trans (norm_nonneg (deriv eta 0))
    (hCetaUpper (Set.mem_range_self 0))
  have hCetaBound (t : ℝ) : ‖deriv eta t‖ ≤ Ceta :=
    hCetaUpper (Set.mem_range_self t)
  have hBCoeffCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2) := by
    exact (hEtaDerivCont.comp htimeCont).mul hEtaCont |>.mul (hChiCont.pow 2)
  have hBCoeffBound : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ ≤ Ceta := by
    intro y
    calc
      ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ =
          ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ * ‖chi y.1‖ ^ 2 := by
            simp only [norm_mul, norm_pow]
      _ ≤ Ceta := by
        have he := hetaBound y.2.val
        have hc := hchiBound y.1
        have hc2 : ‖chi y.1‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (chi y.1)]
        have hde : ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ ≤ Ceta := by
          calc
            _ ≤ Ceta * 1 :=
              mul_le_mul (hCetaBound y.2.val) he (norm_nonneg _) hCeta0
            _ = Ceta := by ring
        calc
          ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ * ‖chi y.1‖ ^ 2 ≤
              Ceta * 1 :=
            mul_le_mul hde hc2 (sq_nonneg _) hCeta0
          _ = Ceta := by ring
  have hZ2Meas : AEStronglyMeasurable (fun y => zraw y * zraw y) μ :=
    hZraw.aestronglyMeasurable.mul hZraw.aestronglyMeasurable
  have hBMeas : AEStronglyMeasurable Bfun μ :=
    (hBCoeffCont.aestronglyMeasurable.mul hZ2Meas).congr
      (ae_of_all _ (fun y => by simp [Bfun, mul_assoc]))
  have hBBound : ∀ᵐ y ∂μ,
      ‖Bfun y‖ ≤ Ceta * (2 * M) ^ 2 := by
    filter_upwards [hZbound] with y hy
    calc
      ‖Bfun y‖ =
          ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ *
            ‖zraw y‖ * ‖zraw y‖ := by simp [Bfun, norm_mul]
      _ ≤ Ceta * (2 * M) * (2 * M) := by
        have hz0 : 0 ≤ ‖zraw y‖ := norm_nonneg _
        have hcoeff := hBCoeffBound y
        have hfirst :
            ‖deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2‖ * ‖zraw y‖ ≤
              Ceta * ‖zraw y‖ :=
          mul_le_mul hcoeff le_rfl hz0 hCeta0
        calc
          _ ≤ Ceta * ‖zraw y‖ * ‖zraw y‖ :=
            mul_le_mul hfirst le_rfl hz0 (mul_nonneg hCeta0 hz0)
          _ ≤ Ceta * (2 * M) * (2 * M) := by
            have hM' : 0 ≤ 2 * M := by positivity
            calc
              Ceta * ‖zraw y‖ * ‖zraw y‖ ≤
                  Ceta * (2 * M) * ‖zraw y‖ :=
                mul_le_mul (mul_le_mul le_rfl hy hz0 hCeta0) le_rfl hz0
                  (mul_nonneg hCeta0 hM')
              _ ≤ Ceta * (2 * M) * (2 * M) :=
                mul_le_mul le_rfl hy hz0 (mul_nonneg hCeta0 hM')
      _ = Ceta * (2 * M) ^ 2 := by ring
  have hBMem : MemLp Bfun 1 μ :=
    MemLp.of_bound hBMeas (Ceta * (2 * M) ^ 2) hBBound
  have hBint : Integrable Bfun μ := hBMem.integrable le_rfl
  have hgradCont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hgradCompact : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  let Cgrad := (hgradCont.norm.bddAbove_range_of_hasCompactSupport
    hgradCompact.norm).choose
  have hCgradUpper : Cgrad ∈ upperBounds (range fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖) :=
    (hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradCompact.norm).choose_spec
  have hCgrad0 : 0 ≤ Cgrad := le_trans
    (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient chi 0))
    (hCgradUpper (Set.mem_range_self 0))
  have hCgradBound (x : PParabolic.Space n) : ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cgrad :=
    hCgradUpper (Set.mem_range_self x)
  have hCCoeffCont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      eta y.2.val ^ 2 * chi y.1) := by
    exact hEtaCont.pow 2 |>.mul hChiCont
  have hCCoeffBound : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖eta y.2.val ^ 2 * chi y.1‖ ≤ 1 := by
    intro y
    change |eta y.2.val ^ 2 * chi y.1| ≤ 1
    calc
      |eta y.2.val ^ 2 * chi y.1| =
          |eta y.2.val| ^ 2 * |chi y.1| := by
            rw [abs_mul, abs_pow]
      _ ≤ 1 * 1 := by
        have he : |eta y.2.val| ^ 2 ≤ 1 := by
          simpa [Real.norm_eq_abs] using
            (show ‖eta y.2.val‖ ^ 2 ≤ 1 by
              nlinarith [hetaBound y.2.val, norm_nonneg (eta y.2.val)])
        have hc : |chi y.1| ≤ 1 := by
          simpa [Real.norm_eq_abs] using hchiBound y.1
        exact mul_le_mul he hc (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hCCoeffMeas : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      eta y.2.val ^ 2 * chi y.1 * zraw y) μ := by
    exact (hCCoeffCont.aestronglyMeasurable.mul hZraw.aestronglyMeasurable)
  have hGradChiMeas : AEStronglyMeasurable gradChi μ :=
    hgradCont.comp_aestronglyMeasurable (continuous_fst.aestronglyMeasurable)
  have hCGradMeas : AEStronglyMeasurable (fun y => cCoeff y • gradChi y) μ := by
    exact hCCoeffMeas.smul hGradChiMeas
  have hCGradMem : MemLp (fun y => cCoeff y • gradChi y) p.q μ :=
    MemLp.of_bound hCGradMeas ((2 * M) * Cgrad) (by
      filter_upwards [hZbound] with y hy
      have hgrad := hCgradBound y.1
      dsimp [cCoeff, gradChi]
      rw [norm_smul]
      calc
        ‖eta y.2.val ^ 2 * chi y.1 * zraw y‖ *
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖ ≤ (2 * M) * Cgrad := by
          have hcoeff : ‖eta y.2.val ^ 2 * chi y.1 * zraw y‖ ≤ 2 * M := by
            rw [norm_mul]
            calc
              ‖eta y.2.val ^ 2 * chi y.1‖ * ‖zraw y‖ ≤ 1 * (2 * M) := by
                exact mul_le_mul (hCCoeffBound y) hy (norm_nonneg _) (by positivity)
              _ = 2 * M := by ring
          exact mul_le_mul hcoeff hgrad (norm_nonneg _) (by positivity))
  have hCInner : Integrable (fun y => inner ℝ (Hraw y)
      (cCoeff y • gradChi y)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hHraw hCGradMem
  have hCeq (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      Cfun y = inner ℝ (Hraw y) (cCoeff y • gradChi y) := by
    dsimp [Cfun]
    rw [inner_smul_right]
  have hCint : Integrable Cfun μ :=
    hCInner.congr (ae_of_all _ fun y => (hCeq y).symm)
  have hTargetEq (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      (-(eta y.2.val * chi y.1) * inner ℝ (Hraw y)
          (eta y.2.val • (chi y.1 • Graw y +
            zraw y • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1))
        + ((deriv eta y.2.val * chi y.1 * zraw y -
            inner ℝ (Hraw y) (eta y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) *
          (eta y.2.val * chi y.1 * zraw y))) =
      -A y + Bfun y - Cfun y - Cfun y := by
    dsimp [A, aCoeff, Bfun, Cfun, cCoeff]
    simp only [inner_smul_right, inner_add_right]
    ring
  let target : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n → ℝ := fun t x =>
    -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
        (eta t.val • (chi x • Graw (x,t) +
          zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
      + ((deriv eta t.val * chi x * zraw (x,t) -
          inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
        (eta t.val * chi x * zraw (x,t)))
  have hTargetIterZero :
      (∫ t, ∫ x, target t x ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
    rw [← hIterPair]
    exact hEnergyZero
  have hSumInt : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      -A y + Bfun y - Cfun y - Cfun y) μ :=
    ((hA.neg.add hBint).sub hCint).sub hCint
  have hTargetFun :
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => target y.2 y.1) =ᵐ[μ]
        (fun y => -A y + Bfun y - Cfun y - Cfun y) := by
    filter_upwards [] with y
    exact hTargetEq y
  have hTargetIntegrable : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      target y.2 y.1) μ := hSumInt.congr hTargetFun.symm
  have hTargetProd := integral_prod_symm
    (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => target y.2 y.1) hTargetIntegrable
  have hZeroProduct :
      (∫ y, target y.2 y.1 ∂μ) = 0 := by
    calc
      _ = ∫ t, ∫ x, target t x ∂PParabolic.FunctionSpaces.spatialMeasure B
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hTargetProd
      _ = 0 := hTargetIterZero
  have hZeroSum :
      (∫ y, -A y + Bfun y - Cfun y - Cfun y ∂μ) = 0 := by
    calc
      _ = ∫ y, target y.2 y.1 ∂μ := integral_congr_ae hTargetFun.symm
      _ = 0 := hZeroProduct
  have hAlgebra := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_integral_algebra μ A Bfun Cfun hA hBint hCint hZeroSum
  have hAProd := integral_prod_symm A hA
  have hBProd := integral_prod_symm Bfun hBint
  have hCProd := integral_prod_symm Cfun hCint
  have hresult : (∫ t, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, ∫ x, Bfun (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      2 * (∫ t, ∫ x, Cfun (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    calc
      _ = ∫ y, A y ∂μ := hAProd.symm
      _ = (∫ y, Bfun y ∂μ) - 2 * (∫ y, Cfun y ∂μ) := hAlgebra
      _ = _ := by rw [hBProd, hCProd]
  refine ⟨hweak, ?_⟩
  convert hresult using 1
  simp only [Bfun, Cfun, cCoeff, gradChi, Hraw, HrawReal,
    zraw, zrawReal, pow_two, mul_assoc]

private theorem dd51_difference_test_node {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} (_hK : IsCompact K) (_hKB : K ⊆ B)
    {J : Set ℝ} (_hJ : IsCompact J) (_hJT : J ⊆ Ioo b T)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcc : HasCompactSupport chi) (hcs : tsupport chi ⊆ B)
    (hcr : ∀ x, chi x ∈ Icc 0 1) (hco : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hec : HasCompactSupport eta) (hes : tsupport eta ⊆ Ioo b T)
    (her : ∀ t, eta t ∈ Icc 0 1) (heo : ∀ t ∈ J, eta t = 1) :
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (G₁ (x,t.val) - G₂ (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  exact dd51_difference_test_with_gradients hn p hU hB hBb hbt hcompact hsubset u₁ u₂ hu₁ hu₂
    G₁ G₂ hG₁ hG₂ M hM hbounded chi hchi hcc hcs
    (fun x => (hcr x).1)
    (fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hcr x).1], (hcr x).2⟩)
    hco eta heta hec hes (fun t => (her t).1)
    (fun t => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(her t).1], (her t).2⟩)
    heo

private theorem dd51_difference_m1_path
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) (hqone : ∀ x, ‖q x‖ ≤ 1)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hηbound : ∀ t, ‖η t‖ ≤ 1) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁ ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂ ∧
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val * q x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
        (((v t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val • (q x • (G₁ (x,t.val)-G₂ (x,t.val)) +
            (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x)) := by
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_original_difference_path p hD hDb b T hbt hcompact hsubset u₁ u₂ G₁ G₂
    hG₁ hG₂ M hM hbounded q hq hcq hsq hqone η hη hcη hηbound

private theorem dd51_difference_m2_derivative {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi)
    {b T : ℝ} (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB),
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
        f t psi =
          -(∫ x, eta t.val * inner ℝ (H t x)
              (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          + ∫ x, (deriv eta t.val * (z t x *
              (chi x * psi.val.fst.val.fst x)) -
              eta t.val * inner ℝ (H t x)
                (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
              ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m2_dual_derivative p hB chi hchi hchiCompact eta heta hetaCompact H hH z hz

private theorem dd51_difference_pairing_expansion {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi)
    (eta : ℝ → ℝ) (_heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (_hetaCompact : HasCompactSupport eta)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (Graw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hHsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => Hraw (x,t))
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => zraw (x,t))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * zraw (x,t)) ∧
      ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val • (chi x • Graw (x,t) +
          zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hfFormula : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
        f t psi =
          -(∫ x, eta t.val * inner ℝ (H t x)
              (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          + ∫ x, (deriv eta t.val * (z t x *
              (chi x * psi.val.fst.val.fst x)) -
              eta t.val * inner ℝ (H t x)
                (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
              ∂PParabolic.FunctionSpaces.spatialMeasure B) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      f t (v t) = ∫ x,
        -(eta t.val * chi x) * inner ℝ (Hraw (x,t))
          (eta t.val • (chi x • Graw (x,t) +
            zraw (x,t) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * zraw (x,t) -
            inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * zraw (x,t))) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_pairing_expand p hB chi hchi hchiCompact eta _heta _hetaCompact
    H z Hraw zraw Graw hHsec hzsec v hpath f hfFormula

private theorem dd51_difference_a3_representative
    {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃! U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
          ∫ τ, f τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  exact PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent _hn p D hD _hDb hab hu hf hweak

/-- Assuming `hpath` gives the cutoff path, `hV` identifies its continuous representative,
and `hweak` gives the weak derivative identity, the representative vanishes at both
endpoints and the total derivative work is zero. -/
private theorem dd51_difference_a3_endpoints_and_zero {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ} (hbt : b < T)
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ) (hceta : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (psi : PParabolic.MixedGraph p hB) (phi : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioo b T →
      (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B))
    (hV : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 ∧
      (∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  have hends := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_zero_sourceA3_endpoints p hB hbt chi eta hceta
    hetaSupport z v hpath V hV
  exact ⟨hends.1, hends.2,
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_energy_zero p hB hbt chi eta hceta hetaSupport z v hpath hv f hf hweak⟩

private theorem dd51_difference_time_margin {b T : ℝ} (hbt : b < T)
    {eta : ℝ → ℝ} (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) :
    ∃ δ : ℝ, 0 < δ ∧ b + δ ≤ T - δ ∧
      tsupport eta ⊆ Ioo (b + δ) (T - δ) := by
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).2)
  let δ : ℝ := min (min a z / 2) ((T - b) / 4)
  have hmin : 0 < min a z := lt_min ha hz
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ < a := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hmina : min a z ≤ a := min_le_left _ _
    dsimp [δ] at hδle
    nlinarith
  have hδz : δ < z := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hminz : min a z ≤ z := min_le_right _ _
    dsimp [δ] at hδle
    nlinarith
  have hδlen : δ ≤ (T - b) / 4 := min_le_right _ _
  refine ⟨δ, hδ, ?_, ?_⟩
  · dsimp [δ] at hδlen ⊢
    nlinarith
  · intro x hx
    have h₁ := hla x hx
    have h₂ := hlz x hx
    change a ≤ x - b at h₁
    change z ≤ T - x at h₂
    constructor <;> dsimp [δ] at * <;> nlinarith

private instance dd51_dualHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

private theorem dd51_norm_lpPairing_le_one {E F α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) (B : E →L[ℝ] F →L[ℝ] ℝ) (hB : ‖B‖ ≤ 1) :
    ‖B.lpPairing μ p.dual.q p.q‖ ≤ 1 := by
  let H := B.holderL μ p.dual.q p.q 1
  have hH : ‖H‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le B).trans hB
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hI : ‖I‖ ≤ 1 := L1.norm_Integral_le_one
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖I (H f g)‖ ≤ (1 * ‖f‖) * ‖g‖
  calc
    _ ≤ 1 * ‖H f g‖ := I.le_of_opNorm_le hI _
    _ ≤ 1 * ((1 * ‖f‖) * ‖g‖) := mul_le_mul_of_nonneg_left
      ((H f).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right
        (H.le_of_opNorm_le hH f) (norm_nonneg g))) zero_le_one
    _ = _ := one_mul _

/-- Holder's two-term estimate for the weighted flux and scalar profiles. -/
private theorem dd51_difference_holder_bound {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (a : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (ψ : PParabolic.MixedGraph p hB) :
    |-(∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
      ∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B| ≤
      ‖F‖ * ‖ψ.val.fst.val.snd‖ + ‖a‖ * ‖ψ.val.fst.val.fst‖ := by
  let PF := PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure B) (n := n) p
  let PA := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure B) p.dual.q p.q
  have hPF : ‖PF‖ ≤ 1 := by
    change ‖(innerSL ℝ (E := PParabolic.HilbertVec n)).lpPairing
      (PParabolic.FunctionSpaces.spatialMeasure B) p.dual.q p.q‖ ≤ 1
    exact dd51_norm_lpPairing_le_one _ p
      (innerSL ℝ (E := PParabolic.HilbertVec n)) (norm_innerSL_le ℝ)
  have hPA : ‖PA‖ ≤ 1 :=
    dd51_norm_lpPairing_le_one _ p _ (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hF : ‖PF F ψ.val.fst.val.snd‖ ≤ ‖F‖ * ‖ψ.val.fst.val.snd‖ := by
    calc
      _ ≤ ‖PF F‖ * ‖ψ.val.fst.val.snd‖ := (PF F).le_opNorm _
      _ ≤ (1 * ‖F‖) * ‖ψ.val.fst.val.snd‖ :=
        mul_le_mul_of_nonneg_right (PF.le_of_opNorm_le hPF F) (norm_nonneg _)
      _ = _ := by rw [one_mul]
  have hA : ‖PA a ψ.val.fst.val.fst‖ ≤ ‖a‖ * ‖ψ.val.fst.val.fst‖ := by
    calc
      _ ≤ ‖PA a‖ * ‖ψ.val.fst.val.fst‖ := (PA a).le_opNorm _
      _ ≤ (1 * ‖a‖) * ‖ψ.val.fst.val.fst‖ :=
        mul_le_mul_of_nonneg_right (PA.le_of_opNorm_le hPA a) (norm_nonneg _)
      _ = _ := by rw [one_mul]
  have hFi : (∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      PF F ψ.val.fst.val.snd := (PParabolic.Analysis.Internal.fluxLpPairing_apply p F ψ.val.fst.val.snd).symm
  have hAi : (∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B) =
      PA a ψ.val.fst.val.fst := by
    symm
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure B)
      p.dual.q p.q) a ψ.val.fst.val.fst = _
    exact ContinuousLinearMap.lpPairing_eq_integral _ _ _
  rw [hFi, hAi, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖-PF F ψ.val.fst.val.snd‖ + ‖PA a ψ.val.fst.val.fst‖ := norm_add_le _ _
    _ = ‖PF F ψ.val.fst.val.snd‖ + ‖PA a ψ.val.fst.val.fst‖ := by rw [norm_neg]
    _ ≤ _ := add_le_add hF hA

/-- Poincare for the value and gradient in the bounded-open source graph. -/
private theorem dd51_difference_poincare {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B) :
    ∃ R : ℝ, 0 < R ∧ ∀ ψ : PParabolic.MixedGraph p hB,
      ‖ψ.val.fst.val.fst‖ ≤ R * ‖ψ.val.fst.val.snd‖ := by
  obtain ⟨R, hR, _hbox, _hpoint, _hsmooth, hgraph⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hB hBb
  refine ⟨R, hR, ?_⟩
  intro ψ
  simpa only [Lp.norm_def] using hgraph ψ

/-- Holder and the source Poincare inequality bound the action on each test. -/
private theorem dd51_difference_holder_poincare {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
        (a : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (ψ : PParabolic.MixedGraph p hB),
        |-(∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B| ≤
          C * (‖F‖ + ‖a‖) * ‖ψ‖ := by
  obtain ⟨R, hR, hP⟩ := dd51_difference_poincare hn p hB hBb
  let C : ℝ := max 1 R
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCR : R ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC1
  refine ⟨C, hC, ?_⟩
  intro F a ψ
  have hgrad : ‖ψ.val.fst.val.snd‖ ≤ ‖ψ‖ := by
    have hg : ‖ψ.val.fst.val.snd‖ ≤ ‖ψ.val.fst‖ := by
      exact WithLp.norm_snd_le _ ψ.val.fst.val
    rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hB ψ]
    exact hg.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hpair := dd51_difference_holder_bound p hB F a ψ
  have hvalue := hP ψ
  have hsum : ‖F‖ * ‖ψ.val.fst.val.snd‖ +
      ‖a‖ * ‖ψ.val.fst.val.fst‖ ≤
      (‖F‖ + R * ‖a‖) * ‖ψ.val.fst.val.snd‖ := by
    have h := mul_le_mul_of_nonneg_left hvalue (norm_nonneg a)
    nlinarith only [h]
  have hfactor : ‖F‖ + R * ‖a‖ ≤ C * (‖F‖ + ‖a‖) := by
    have h1 := mul_le_mul_of_nonneg_right hC1 (norm_nonneg F)
    have h2 := mul_le_mul_of_nonneg_right hCR (norm_nonneg a)
    nlinarith only [h1, h2]
  calc
    _ ≤ ‖F‖ * ‖ψ.val.fst.val.snd‖ +
        ‖a‖ * ‖ψ.val.fst.val.fst‖ := hpair
    _ ≤ (‖F‖ + R * ‖a‖) * ‖ψ.val.fst.val.snd‖ := hsum
    _ ≤ (C * (‖F‖ + ‖a‖)) * ‖ψ‖ :=
      mul_le_mul hfactor hgrad (norm_nonneg _)
        (mul_nonneg hC.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- A pointwise source-dual bound gives the corresponding operator norm bound. -/
private theorem dd51_difference_operator_norm_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StrongDual ℝ E)
    (C : ℝ) (hC : 0 ≤ C) (hpoint : ∀ ψ : E, ‖f ψ‖ ≤ C * ‖ψ‖) :
    ‖f‖ ≤ C := by
  exact f.opNorm_le_bound hC hpoint

/-- The fixed cutoff path has zero value classes on both endpoint neighborhoods. -/
private theorem dd51_difference_zero_near_endpoints {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ} (hbt : b < T)
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ) (hceta : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x) :
    ∃ δ : ℝ, 0 < δ ∧ b + δ ≤ T - δ ∧
      (∀ t ∈ Ioo b (b + δ), eta t = 0) ∧
      (∀ t ∈ Ioo (T - δ) T, eta t = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ∈ Ioo b (b + δ) → (v t).val.snd = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ∈ Ioo (T - δ) T → (v t).val.snd = 0) := by
  obtain ⟨δ, hδ, hgap, hmargin⟩ :=
    dd51_difference_time_margin hbt hceta hetaSupport
  have hleft : ∀ t ∈ Ioo b (b + δ), eta t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hm := hmargin hs
    linarith [ht.2, hm.1]
  have hright : ∀ t ∈ Ioo (T - δ) T, eta t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hm := hmargin hs
    linarith [ht.1, hm.2]
  refine ⟨δ, hδ, hgap, hleft, hright, ?_, ?_⟩
  · filter_upwards [hpath] with t ht htime
    apply Lp.ext
    filter_upwards [ht, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B)] with x hx hzero
    rw [hx, hzero, hleft t.val htime]
    simp
  · filter_upwards [hpath] with t ht htime
    apply Lp.ext
    filter_upwards [ht, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure B)] with x hx hzero
    rw [hx, hzero, hright t.val htime]
    simp

/-- The actual flux-difference and value-difference profiles on the source cylinder. -/
private theorem dd51_difference_actual_profiles {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {B : Set (PParabolic.Space n)}
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ) (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂) (M : ℝ)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M) :
    let Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
      PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val));
    let zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
      u₁ (y.1,y.2.val) - u₂ (y.1,y.2.val);
    MemLp Hraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp zraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, ‖zraw y‖ ≤ 2 * M) ∧
    ∃ H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B),
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => Hraw (x,t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => zraw (x,t)) := by
  let Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val))-PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val))
  let zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) := isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure B).prod (volume.restrict (Ioo b T))))
  have hE₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u₁ G₁ := hG₁.2 B hB b T hbt hcompact hsubset
  have hE₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u₂ G₂ := hG₂.2 B hB b T hbt hcompact hsubset
  have hHraw : MemLp Hraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      (fun y : PParabolic.Space n × ℝ => PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (y.1,y.2.val))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      ((PParabolic.Equation.Internal.memLp_pFlux p hE₁.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hE₂.gradient_memLp))
  have hZboundCyl : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖(fun y : PParabolic.Space n × ℝ => u₁ y-u₂ y) y‖ ≤ 2 * M := by
    filter_upwards [hbounded] with y hy
    calc
      ‖u₁ y-u₂ y‖ ≤ ‖u₁ y‖+‖u₂ y‖ := norm_sub_le _ _
      _ ≤ M+M := add_le_add hy.1 hy.2
      _ = 2*M := by ring
  have hzrawCyl : MemLp (fun y : PParabolic.Space n × ℝ => u₁ y-u₂ y)
      p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) :=
    MemLp.of_bound ((hE₁.value_memLp.sub hE₂.value_memLp).aestronglyMeasurable)
      (2*M) hZboundCyl
  have hzraw : MemLp zraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      (fun y : PParabolic.Space n × ℝ => u₁ y-u₂ y) (y.1,y.2.val))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hzrawCyl
  have hZbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, ‖zraw y‖ ≤ 2*M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).2 hZboundCyl
  obtain ⟨H, z, hH, hz, hHsec, hzsec⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_spaceTime_profiles p hBb b T Hraw hHraw zraw hzraw.aestronglyMeasurable
      (2*M) hZbound
  exact ⟨hHraw, hzraw, hZbound, H, z, hH, hz, hHsec, hzsec⟩

private theorem dd51_difference_m3_weak {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hTensor : ∀ (g : PParabolic.Space n → ℝ)
      (_hg : ContDiff ℝ (⊤ : ℕ∞) g) (_hgc : HasCompactSupport g)
      (_hgs : tsupport g ⊆ B)
      (theta : ℝ → ℝ) (_htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
      (_hthetaCompact : HasCompactSupport theta)
      (_hthetaSupport : tsupport theta ⊆ Ioo b T),
      (∫ t, theta t.val * (∫ x, inner ℝ (H t x)
          (PParabolic.FunctionSpaces.smoothSpatialGradient g x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        (∫ t, deriv theta t.val * (∫ x, z t x * g x ∂PParabolic.FunctionSpaces.spatialMeasure B)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * z t x)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hfFormula : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (psi : PParabolic.MixedGraph p hB),
        f t psi =
          -(∫ x, eta t.val * inner ℝ (H t x)
              (chi x • psi.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B)
          + ∫ x, (deriv eta t.val * (z t x *
              (chi x * psi.val.fst.val.fst x)) -
              eta t.val * inner ℝ (H t x)
                (psi.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
              ∂PParabolic.FunctionSpaces.spatialMeasure B) :
    ∀ (psi : PParabolic.MixedGraph p hB) (phi : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
        tsupport phi ⊆ Ioo b T →
        (∫ t, f t psi * phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB psi) * deriv phi t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_m3_sourceA3_weak p hB chi hchi hchiCompact hchiSupport eta heta
    hetaSupport H hH z hz hTensor v hpath f hf hfFormula

/-- Assuming `hzsec` identifies `z` with `zraw` and `hpath` gives the cutoff representation of `v`, its value profile agrees almost everywhere with the cutoff product formed using `z`. -/
private theorem dd51_difference_path_profile {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ)
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hzsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => zraw (x,t))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => eta t.val * chi x * zraw (x,t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => eta t.val * chi x * z t x := by
  filter_upwards [hpath, hzsec] with t hform hzt
  filter_upwards [hform, hzt] with x hvx hzx
  calc
    (v t).val.snd x = eta t.val * chi x * zraw (x,t) := hvx
    _ = eta t.val * chi x * z t x := by rw [hzx]

private theorem dd51_toLp_norm_le_of_pointwise {α E F : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (u : Lp E r μ) (f : α → F) (hf : MemLp f r μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hpoint : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖u x‖) :
    ‖hf.toLp f‖ ≤ C * ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hmono := eLpNorm_mono_ae_real (p := r) hpoint
  have htop : eLpNorm (fun x => C * ‖u x‖) r μ ≠ ∞ := by
    have hmem : MemLp (fun x => C * ‖u x‖) r μ := by
      have hconst := (Lp.memLp u).norm.const_smul C
      convert hconst using 1
      ext x
      simp [smul_eq_mul]
    exact hmem.eLpNorm_ne_top
  calc
    _ ≤ (eLpNorm (fun x => C * ‖u x‖) r μ).toReal :=
      ENNReal.toReal_mono htop hmono
    _ = C * (eLpNorm u r μ).toReal := by
      rw [show (fun x => C * ‖u x‖) = C • (fun x => ‖u x‖) by
        funext x
        simp [smul_eq_mul], eLpNorm_const_smul, eLpNorm_norm]
      simp [Real.norm_eq_abs, abs_of_nonneg hC]

/-- The right hand side of the source dual estimate is time integrable. -/
private theorem dd51_difference_dual_bound_time_memLp {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} {b T : ℝ}
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (C : ℝ) :
    MemLp (fun t => C * (‖H t‖ + ‖z t‖)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  convert (hH.norm.add hz.norm).const_smul C using 1
  funext t
  rfl

/-- The two weighted coefficients satisfy the source's pointwise bound. -/
private theorem dd51_difference_weighted_holder_poincare {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (hBb : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
        (a : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (ψ : PParabolic.MixedGraph p hB),
        |-(∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B| ≤
          (‖F‖ + C * ‖a‖) * ‖ψ.val.fst.val.snd‖ := by
  obtain ⟨C, hC, hP⟩ := dd51_difference_poincare hn p hB hBb
  refine ⟨C, hC, ?_⟩
  intro F a ψ
  have hh := dd51_difference_holder_bound p hB F a ψ
  have hp := mul_le_mul_of_nonneg_left (hP ψ) (norm_nonneg a)
  nlinarith only [hh, hp]

/-- Fubini supplies time-integrable spatial coefficient classes with their sections. -/
private theorem dd51_difference_weighted_sections {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hBb : Bornology.IsBounded B) (b T : ℝ)
    (Fraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (araw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : MemLp Fraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (ha : MemLp araw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)) :
    ∃ (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)),
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp a p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => Fraw (x,t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => araw (x,t)) := by
  obtain ⟨eF, heF, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hBb b T (p := p.dual) (E := PParabolic.HilbertVec n)
  obtain ⟨ea, hea, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hBb b T (p := p.dual) (E := ℝ)
  let Flp := hF.toLp Fraw
  let alp := ha.toLp araw
  let Ft := eF Flp
  let aval := ea alp
  refine ⟨fun t => Ft t, fun t => aval t, Lp.memLp Ft, Lp.memLp aval, ?_, ?_⟩
  · filter_upwards [heF Flp, Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure B)).quasiMeasurePreserving.ae hF.coeFn_toLp)] with t h1 h2
    exact h1.trans h2
  · filter_upwards [hea alp, Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure B)).quasiMeasurePreserving.ae ha.coeFn_toLp)] with t h1 h2
    exact h1.trans h2

/-- Bounded cutoff coefficients preserve the space-time integrability of both
    terms in the derivative. -/
private theorem dd51_difference_weighted_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    (H : α → PParabolic.HilbertVec n) (z q r : α → ℝ) (v : α → PParabolic.HilbertVec n)
    (hH : MemLp H p.dual.q μ) (hz : MemLp z p.dual.q μ)
    (hq : AEStronglyMeasurable q μ) (hr : AEStronglyMeasurable r μ)
    (hv : AEStronglyMeasurable v μ)
    (Cq Cr Cv : ℝ) (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hrbound : ∀ x, ‖r x‖ ≤ Cr) (hvbound : ∀ x, ‖v x‖ ≤ Cv) :
    MemLp (fun x => q x • H x) p.dual.q μ ∧
      MemLp (fun x => r x * z x - inner ℝ (H x) (v x)) p.dual.q μ := by
  have hqH : MemLp (fun x => q x • H x) p.dual.q μ := by
    apply hH.of_le_mul (c := Cq) (hq.smul hH.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖q x • H x‖ ≤ Cq * ‖H x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hqbound x) (norm_nonneg _)
  have hrz : MemLp (fun x => r x * z x) p.dual.q μ := by
    apply hz.of_le_mul (c := Cr) (hr.mul hz.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖r x * z x‖ ≤ Cr * ‖z x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hrbound x) (norm_nonneg _)
  have hHv : MemLp (fun x => inner ℝ (H x) (v x)) p.dual.q μ := by
    apply hH.of_le_mul (c := Cv) (hH.aestronglyMeasurable.inner hv)
    filter_upwards [] with x
    calc
      ‖inner ℝ (H x) (v x)‖ ≤ ‖H x‖ * ‖v x‖ := norm_inner_le_norm _ _
      _ ≤ Cv * ‖H x‖ := by
        rw [mul_comm Cv]
        exact mul_le_mul_of_nonneg_left (hvbound x) (norm_nonneg _)
  exact ⟨hqH, hrz.sub hHv⟩

/-- The actual separable cutoff gives both coefficient fields in space-time Lp. -/
private theorem dd51_difference_cutoff_coefficients_memLp {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiRange : ∀ x, chi x ∈ Icc 0 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaRange : ∀ t, eta t ∈ Icc 0 1)
    (H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)) :
    MemLp (fun y => (eta y.2.val * chi y.1) • H y) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
      MemLp (fun y => (deriv eta y.2.val * chi y.1) * z y -
        inner ℝ (H y) (eta y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
  have hc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hccompact := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  obtain ⟨Cg, hCg⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hccompact.norm
  obtain ⟨Ct, hCt⟩ := (heta.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    hetaCompact.deriv.norm
  have hχ : ∀ x, ‖chi x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hchiRange x).1]
    exact (hchiRange x).2
  have hη : ∀ t, ‖eta t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hetaRange t).1]
    exact (hetaRange t).2
  have hηc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => eta y.2.val) :=
    heta.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hχc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => chi y.1) :=
    hchi.continuous.comp continuous_fst
  have hdc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => deriv eta y.2.val) :=
    (heta.continuous_deriv (by norm_num)).comp (continuous_subtype_val.comp continuous_snd)
  have hgc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1) :=
    hc.comp continuous_fst
  apply dd51_difference_weighted_memLp p H z
    (fun y => eta y.2.val * chi y.1) (fun y => deriv eta y.2.val * chi y.1)
    (fun y => eta y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1) hH hz
    (hηc.mul hχc).aestronglyMeasurable (hdc.mul hχc).aestronglyMeasurable
    (hηc.smul hgc).aestronglyMeasurable 1 Ct Cg
  · intro y
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖chi y.1‖ := mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)
      _ ≤ 1 := by simpa using hχ y.1
  · intro y
    rw [norm_mul]
    calc
      _ ≤ ‖deriv eta y.2.val‖ * 1 := mul_le_mul_of_nonneg_left (hχ _) (norm_nonneg _)
      _ ≤ Ct := by simpa using hCt (mem_range_self y.2.val)
  · intro y
    rw [norm_smul]
    calc
      _ ≤ 1 * ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1‖ :=
        mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)
      _ ≤ Cg := by simpa using hCg (mem_range_self y.1)

/-- The derivative action is the pairing with those very weighted sections. -/
private theorem dd51_difference_weighted_action {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ)
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => Hraw (x,t))
    (hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => zraw (x,t))
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => (eta t.val * chi x) • Hraw (x,t))
    (ha : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => (deriv eta t.val * chi x) * zraw (x,t) -
        inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
      f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
        (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
        ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
          eta t.val * inner ℝ (H t x)
            (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ ψ : PParabolic.MixedGraph p hB,
      f t ψ = -(∫ x, inner ℝ (F t x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
        ∫ x, a t x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B := by
  filter_upwards [hH, hz, hF, ha] with t hHt hzt hFt hat
  intro ψ
  rw [hf t ψ]
  congr 1
  · congr 1
    apply integral_congr_ae
    filter_upwards [hHt, hFt] with x hx hFx
    rw [hx, hFx, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    ring
  · apply integral_congr_ae
    filter_upwards [hHt, hzt, hat] with x hx hzx hax
    rw [hx, hzx, hax, inner_smul_right, inner_smul_right]
    ring

/-- A gradient-seminorm action estimate implies the mixed-graph dual norm estimate. -/
private theorem dd51_difference_gradient_action_operator_norm {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (f : StrongDual ℝ (PParabolic.MixedGraph p hB)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ ψ : PParabolic.MixedGraph p hB,
      |f ψ| ≤ C * ‖ψ.val.fst.val.snd‖) : ‖f‖ ≤ C := by
  apply dd51_difference_operator_norm_bound f C hC
  intro ψ
  have hgrad : ‖ψ.val.fst.val.snd‖ ≤ ‖ψ‖ := by
    have hg : ‖ψ.val.fst.val.snd‖ ≤ ‖ψ.val.fst‖ :=
      WithLp.norm_snd_le _ ψ.val.fst.val
    rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hB ψ]
    exact hg.trans (le_add_of_nonneg_right (norm_nonneg _))
  rw [Real.norm_eq_abs]
  exact (hf ψ).trans (mul_le_mul_of_nonneg_left hgrad hC)

/-- The pointwise weighted bound gives the corresponding dual norm bound. -/
private theorem dd51_difference_weighted_operator_norm {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ ψ : PParabolic.MixedGraph p hB,
      |f t ψ| ≤ (‖F t‖ + C * ‖a t‖) * ‖ψ.val.fst.val.snd‖) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ ‖F t‖ + C * ‖a t‖ := by
  filter_upwards [hf] with t ht
  exact dd51_difference_gradient_action_operator_norm p hB (f t) _
    (add_nonneg (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))) ht
/-- The same source derivative has the explicit weighted dual bound, whose
    coefficient norm is time-integrable by Fubini. -/
private theorem dd51_difference_cutoff_dual_bound {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    (C : ℝ) (_hC : 0 < C)
    (hP : ∀ (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
        (a : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (ψ : PParabolic.MixedGraph p hB),
        |-(∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B| ≤
          (‖F‖ + C * ‖a‖) * ‖ψ.val.fst.val.snd‖)
    {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiRange : ∀ x, chi x ∈ Icc 0 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaRange : ∀ t, eta t ∈ Icc 0 1)
    (Hraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (zraw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hHraw : MemLp Hraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (hzraw : MemLp zraw p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => Hraw (x,t))
    (hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => zraw (x,t))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
      f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
        (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
        ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
          eta t.val * inner ℝ (H t x)
            (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) :
    ∃ (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)),
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp a p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (eta t.val * chi x) • Hraw (x,t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (deriv eta t.val * chi x) * zraw (x,t) -
          inner ℝ (Hraw (x,t)) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∧
      MemLp (fun t => ‖F t‖ + C * ‖a t‖) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ ψ : PParabolic.MixedGraph p hB,
        |f t ψ| ≤ (‖F t‖ + C * ‖a t‖) * ‖ψ.val.fst.val.snd‖) := by
  obtain ⟨hFraw, haraw⟩ := dd51_difference_cutoff_coefficients_memLp p chi hchi
    hchiCompact hchiRange eta heta hetaCompact hetaRange Hraw zraw hHraw hzraw
  obtain ⟨F, a, hF, ha, hFsec, hasec⟩ := dd51_difference_weighted_sections p hBb b T
    _ _ hFraw haraw
  have hmem : MemLp (fun t => ‖F t‖ + C * ‖a t‖) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    convert hF.norm.add (ha.norm.const_smul C) using 1
    funext t
    rfl
  have haction := dd51_difference_weighted_action p hB chi eta Hraw zraw H z F a
    hH hz hFsec hasec f hf
  refine ⟨F, a, hF, ha, hFsec, hasec, hmem, ?_⟩
  filter_upwards [haction] with t ht ψ
  rw [ht ψ]
  exact hP (F t) (a t) ψ

private theorem dd51_difference_test_path_node {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcc : HasCompactSupport chi) (hcs : tsupport chi ⊆ B)
    (hcr : ∀ x, chi x ∈ Icc 0 1) (hco : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hec : HasCompactSupport eta) (hes : tsupport eta ⊆ Ioo b T)
    (her : ∀ t, eta t ∈ Icc 0 1) (heo : ∀ t ∈ J, eta t = 1) :
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (G₁ (x,t.val) - G₂ (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
          ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val • (chi x • (G₁ (x,t.val)-G₂ (x,t.val)) +
              (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))) := by
  obtain ⟨hweak, hidentity⟩ :=
    dd51_difference_test_node hn p hU hB hBb hbt hcompact hsubset u₁ u₂
      hu₁ hu₂ G₁ G₂ hG₁ hG₂ M hM hbounded hK hKB hJ hJT
      chi hchi hcc hcs hcr hco eta heta hec hes her heo
  have hcb (x : PParabolic.Space n) : ‖chi x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hcr x).1]
    exact (hcr x).2
  have heb (t : ℝ) : ‖eta t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (her t).1]
    exact (her t).2
  obtain ⟨v, _, _, hv, hv₂, hpath⟩ := dd51_difference_m1_path p hB hBb b T hbt
    hcompact hsubset u₁ u₂ G₁ G₂ hG₁ hG₂ M hM hbounded chi
    (hchi.of_le (by norm_num)) hcc hcs hcb eta (heta.of_le (by norm_num)) hec heb
  exact ⟨hweak, hidentity, v, hv, hv₂, hpath⟩

/-- Assuming `hpath`, `hv`, `hf`, and `hweak`, there is a continuous representative with the endpoint identity and zero total work. -/
private theorem dd51_difference_a3_package {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ) (hetaCompact : HasCompactSupport eta)
    (hetaSupport : tsupport eta ⊆ Ioo b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB)
    (hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] fun x => eta t.val * chi x * z t x)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (ψ : PParabolic.MixedGraph p hB) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, f t ψ * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB ψ) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B),
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 - (1 / 2 : ℝ) * ‖V s‖ ^ 2 =
          ∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 ∧
      (∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  have hrep := @dd51_difference_a3_representative n hn p B hB hBb b T hbt v f hv hf hweak
  obtain ⟨V, hV, _⟩ := hrep
  have he := dd51_difference_a3_endpoints_and_zero p hB hbt chi eta hetaCompact
    hetaSupport z v hpath hv f hf hweak V hV.1
  exact ⟨V, hV.1, hV.2.1, hV.2.2, he.1, he.2.1, he.2.2⟩

/-- The derivative and its actual source flux/value profiles, for one cutoff. -/
private theorem dd51_difference_source_derivative {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {B : Set (PParabolic.Space n)} (hB : IsOpen B)
    (hBb : Bornology.IsBounded B) {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ) (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂) (M : ℝ)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) :
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    ∃ (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => u₁ (x,t.val)-u₂ (x,t.val)) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
        f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) := by
  have hactual := @dd51_difference_actual_profiles n p U B hB hBb b T hbt hcompact
    hsubset u₁ u₂ G₁ G₂ hG₁ hG₂ M hbounded
  obtain ⟨hHraw, hzraw, _, H, z, hH, hz, hHsec, hzsec⟩ := hactual
  have hder := @dd51_difference_m2_derivative n p B hB chi hchi
    hchiCompact b T eta heta hetaCompact H hH z hz
  obtain ⟨f, hf, hfFormula⟩ := hder
  exact ⟨hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula⟩


private theorem dd51_difference_test_path_derivative_node {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcc : HasCompactSupport chi) (hcs : tsupport chi ⊆ B)
    (hcr : ∀ x, chi x ∈ Icc 0 1) (hco : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hec : HasCompactSupport eta) (hes : tsupport eta ⊆ Ioo b T)
    (her : ∀ t, eta t ∈ Icc 0 1) (heo : ∀ t ∈ J, eta t = 1) :
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (G₁ (x,t.val) - G₂ (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
          ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val • (chi x • (G₁ (x,t.val)-G₂ (x,t.val)) +
              (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    ∃ (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => u₁ (x,t.val)-u₂ (x,t.val)) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
        f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) ) := by
  have hfirst := @dd51_difference_test_path_node n hn p U hU B hB hBb b T hbt
    hcompact hsubset u₁ u₂ hu₁ hu₂ G₁ G₂ hG₁ hG₂ M hM hbounded K hK hKB J hJ hJT
      chi hchi hcc hcs hcr hco eta heta hec hes her heo
  obtain ⟨hweak, hidentity, v, hv, hv₂, hpath⟩ := hfirst
  have hder := @dd51_difference_source_derivative n p U B hB hBb b T hbt hcompact
    hsubset u₁ u₂ G₁ G₂ hG₁ hG₂ M hbounded chi hchi hcc eta heta hec
  exact ⟨hweak, hidentity, v, hv, hv₂, hpath, hder⟩

private theorem dd51_difference_test_path_weak_node {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcc : HasCompactSupport chi) (hcs : tsupport chi ⊆ B)
    (hcr : ∀ x, chi x ∈ Icc 0 1) (hco : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hec : HasCompactSupport eta) (hes : tsupport eta ⊆ Ioo b T)
    (her : ∀ t, eta t ∈ Icc 0 1) (heo : ∀ t ∈ J, eta t = 1) :
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (G₁ (x,t.val) - G₂ (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
          ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val • (chi x • (G₁ (x,t.val)-G₂ (x,t.val)) +
              (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    ∃ (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => u₁ (x,t.val)-u₂ (x,t.val)) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
        f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) ∧
      (∀ (ψ : PParabolic.MixedGraph p hB) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t, f t ψ * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB ψ) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ) := by
  have hfirst := @dd51_difference_test_path_derivative_node n hn p U hU B hB hBb b T hbt
    hcompact hsubset u₁ u₂ hu₁ hu₂ G₁ G₂ hG₁ hG₂ M hM hbounded K hK hKB J hJ hJT
      chi hchi hcc hcs hcr hco eta heta hec hes her heo
  obtain ⟨hweak, hidentity, v, hv, hv₂, hpath,
    hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula⟩ := hfirst
  have hpathValue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val)) :=
    hpath.mono fun _ h => h.1
  have hprofile := @dd51_difference_path_profile n p B hB b T chi eta
    (fun y => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) z hzsec v hpathValue
  have htensor := @dd51_tensor_identity_from_raw_reused n p U B hBb b T hsubset
    u₁ u₂ G₁ G₂ hweak
    (fun y => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val))-PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val)))
    (fun y => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val))
    (fun _ => rfl) (fun _ => rfl) hHraw hzraw H z hHsec hzsec
  have hA3weak := @dd51_difference_m3_weak n p B hB b T chi hchi hcc hcs eta heta
    hes H hH z hz htensor v hprofile f hf hfFormula
  exact ⟨hweak, hidentity, v, hv, hv₂, hpath,
    hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula, hA3weak⟩

private theorem dd51_difference_test_path_a3_node {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcc : HasCompactSupport chi) (hcs : tsupport chi ⊆ B)
    (hcr : ∀ x, chi x ∈ Icc 0 1) (hco : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hec : HasCompactSupport eta) (hes : tsupport eta ⊆ Ioo b T)
    (her : ∀ t, eta t ∈ Icc 0 1) (heo : ∀ t ∈ J, eta t = 1) :
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (G₁ (x,t.val) - G₂ (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
          ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val • (chi x • (G₁ (x,t.val)-G₂ (x,t.val)) +
              (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    ∃ (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => u₁ (x,t.val)-u₂ (x,t.val)) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
        f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) ∧
      (∀ (ψ : PParabolic.MixedGraph p hB) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t, f t ψ * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB ψ) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∃ V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B),
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 - (1 / 2 : ℝ) * ‖V s‖ ^ 2 =
          ∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 ∧
      (∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 ) ) := by
  have hfirst := @dd51_difference_test_path_weak_node n hn p U hU B hB hBb b T hbt
    hcompact hsubset u₁ u₂ hu₁ hu₂ G₁ G₂ hG₁ hG₂ M hM hbounded K hK hKB J hJ hJT
      chi hchi hcc hcs hcr hco eta heta hec hes her heo
  obtain ⟨hweak, hidentity, v, hv, hv₂, hpath,
    hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula, hA3weak⟩ := hfirst
  have hpathValue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val)) :=
    hpath.mono fun _ h => h.1
  have hprofile := @dd51_difference_path_profile n p B hB b T chi eta
    (fun y => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) z hzsec v hpathValue
  have hA3 := @dd51_difference_a3_package n hn p B hB hBb b T hbt chi eta hec hes
    z v hprofile hv f hf hA3weak
  exact ⟨hweak, hidentity, v, hv, hv₂, hpath,
    hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula, hA3weak, hA3⟩

private theorem dd51_coeff_norm_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent)
    (H F : Lp (PParabolic.HilbertVec n) p.dual.q μ) (z a : Lp ℝ p.dual.q μ)
    (q r : α → ℝ) (v : α → PParabolic.HilbertVec n)
    (hr : AEStronglyMeasurable r μ) (hv : AEStronglyMeasurable v μ)
    (Cq Cr Cv : ℝ) (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hrbound : ∀ x, ‖r x‖ ≤ Cr) (hvbound : ∀ x, ‖v x‖ ≤ Cv)
    (hF : (F : α → PParabolic.HilbertVec n) =ᵐ[μ] fun x => q x • H x)
    (ha : (a : α → ℝ) =ᵐ[μ] fun x => r x * z x - inner ℝ (H x) (v x)) :
    ‖F‖ ≤ Cq * ‖H‖ ∧ ‖a‖ ≤ Cr * ‖z‖ + Cv * ‖H‖ := by
  have hFbound : ‖F‖ ≤ Cq * ‖H‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF] with x hx
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hqbound x) (norm_nonneg _)
  have hrz : MemLp (fun x => r x * z x) p.dual.q μ := by
    apply (Lp.memLp z).of_le_mul (c := Cr) (hr.mul (Lp.memLp z).aestronglyMeasurable)
    filter_upwards [] with x
    change ‖r x * z x‖ ≤ Cr * ‖z x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hrbound x) (norm_nonneg _)
  have hHv : MemLp (fun x => inner ℝ (H x) (v x)) p.dual.q μ := by
    apply (Lp.memLp H).of_le_mul (c := Cv) ((Lp.memLp H).aestronglyMeasurable.inner hv)
    filter_upwards [] with x
    calc
      ‖inner ℝ (H x) (v x)‖ ≤ ‖H x‖ * ‖v x‖ := norm_inner_le_norm _ _
      _ ≤ Cv * ‖H x‖ := by
        rw [mul_comm Cv]
        exact mul_le_mul_of_nonneg_left (hvbound x) (norm_nonneg _)
  let R : Lp ℝ p.dual.q μ := hrz.toLp _
  let V : Lp ℝ p.dual.q μ := hHv.toLp _
  have haeq : a = R - V := by
    apply Lp.ext
    filter_upwards [ha, hrz.coeFn_toLp, hHv.coeFn_toLp, Lp.coeFn_sub R V] with x hax hrx hvx hout
    change a x = (R - V) x
    rw [hout, Pi.sub_apply, hrx, hvx, hax]
  have hR : ‖R‖ ≤ Cr * ‖z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hrz.coeFn_toLp] with x hx
    change ‖R x‖ ≤ Cr * ‖z x‖
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hrbound x) (norm_nonneg _)
  have hV : ‖V‖ ≤ Cv * ‖H‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hHv.coeFn_toLp] with x hx
    change ‖V x‖ ≤ Cv * ‖H x‖
    rw [hx]
    calc
      _ ≤ ‖H x‖ * ‖v x‖ := norm_inner_le_norm _ _
      _ ≤ Cv * ‖H x‖ := by
        rw [mul_comm Cv]
        exact mul_le_mul_of_nonneg_left (hvbound x) (norm_nonneg _)
  exact ⟨hFbound, by rw [haeq]; exact (norm_sub_le R V).trans (add_le_add hR hV)⟩

private theorem dd51_cutoff_unweighted_bound {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiRange : ∀ x, chi x ∈ Icc 0 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaRange : ∀ t, eta t ∈ Icc 0 1)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => (eta t.val * chi x) • H t x)
    (ha : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => (deriv eta t.val * chi x) * z t x -
        inner ℝ (H t x) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
    (hop : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ ‖F t‖ + C * ‖a t‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ D * (‖H t‖ + ‖z t‖) := by
  have hc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hccompact := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  obtain ⟨Cg, hCg⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hccompact.norm
  obtain ⟨Ct, hCt⟩ := (heta.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    hetaCompact.deriv.norm
  have hCg0 : 0 ≤ Cg := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient chi 0)).trans (hCg (mem_range_self 0))
  have hCt0 : 0 ≤ Ct := (norm_nonneg (deriv eta 0)).trans (hCt (mem_range_self 0))
  have hχ : ∀ x, ‖chi x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hchiRange x).1]
    exact (hchiRange x).2
  have hη : ∀ t, ‖eta t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hetaRange t).1]
    exact (hetaRange t).2
  let D : ℝ := max 1 (max (1 + C * Cg) (C * Ct))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDg : 1 + C * Cg ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDt : C * Ct ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, lt_of_lt_of_le (by norm_num) hD1, ?_⟩
  filter_upwards [hF, ha, hop] with t hFt hat hft
  have hr : AEStronglyMeasurable (fun x => deriv eta t.val * chi x) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (hchi.continuous.const_mul _).aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun x => eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
      (PParabolic.FunctionSpaces.spatialMeasure B) := by
    have heq : (fun x : PParabolic.Space n => eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) =
        eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi := by
      funext x
      rfl
    rw [heq]
    exact (hc.const_smul (eta t.val)).aestronglyMeasurable
  have hqbound (x : PParabolic.Space n) : ‖eta t.val * chi x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)).trans (by simpa using hχ x)
  have hrbound (x : PParabolic.Space n) : ‖deriv eta t.val * chi x‖ ≤ Ct := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hχ x) (norm_nonneg _)).trans (by simpa using hCt (mem_range_self t.val))
  have hvbound (x : PParabolic.Space n) : ‖eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cg := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)).trans (by simpa using hCg (mem_range_self x))
  have hnorm := @dd51_coeff_norm_bound (PParabolic.Space n) _ (PParabolic.FunctionSpaces.spatialMeasure B) n p
    (H t) (F t) (z t) (a t)
    (fun x => eta t.val * chi x) (fun x => deriv eta t.val * chi x)
    (fun x => eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) hr hv 1 Ct Cg
    hqbound hrbound hvbound hFt hat
  have hprod := mul_le_mul_of_nonneg_left hnorm.2 hC
  have h1 := mul_le_mul_of_nonneg_right hDg (norm_nonneg (H t))
  have h2 := mul_le_mul_of_nonneg_right hDt (norm_nonneg (z t))
  nlinarith only [hft, hnorm.1, hprod, h1, h2]

private theorem dd51_cutoff_explicit_bound {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (_hchiCompact : HasCompactSupport chi) (hchiRange : ∀ x, chi x ∈ Icc 0 1)
    (eta : ℝ → ℝ) (_heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (_hetaCompact : HasCompactSupport eta) (hetaRange : ∀ t, eta t ∈ Icc 0 1)
    (Cg Ct : ℝ)
    (hCg : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cg)
    (hCt : ∀ t, ‖deriv eta t‖ ≤ Ct)
    (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => (eta t.val * chi x) • H t x)
    (ha : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
      fun x => (deriv eta t.val * chi x) * z t x -
        inner ℝ (H t x) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
    (hop : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ ‖F t‖ + C * ‖a t‖) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤
      (max 1 (max (1 + C * Cg) (C * Ct))) * (‖H t‖ + ‖z t‖) := by
  have hc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hχ : ∀ x, ‖chi x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hchiRange x).1]
    exact (hchiRange x).2
  have hη : ∀ t, ‖eta t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hetaRange t).1]
    exact (hetaRange t).2
  let D : ℝ := max 1 (max (1 + C * Cg) (C * Ct))
  have hDg : 1 + C * Cg ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDt : C * Ct ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ D * (‖H t‖ + ‖z t‖)
  filter_upwards [hF, ha, hop] with t hFt hat hft
  have hr : AEStronglyMeasurable (fun x => deriv eta t.val * chi x) (PParabolic.FunctionSpaces.spatialMeasure B) :=
    (hchi.continuous.const_mul _).aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun x => eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
      (PParabolic.FunctionSpaces.spatialMeasure B) := by
    have heq : (fun x : PParabolic.Space n => eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) =
        eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi := by
      funext x
      rfl
    rw [heq]
    exact (hc.const_smul (eta t.val)).aestronglyMeasurable
  have hqbound (x : PParabolic.Space n) : ‖eta t.val * chi x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)).trans (by simpa using hχ x)
  have hrbound (x : PParabolic.Space n) : ‖deriv eta t.val * chi x‖ ≤ Ct := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hχ x) (norm_nonneg _)).trans (by simpa using hCt t.val)
  have hvbound (x : PParabolic.Space n) : ‖eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cg := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hη _) (norm_nonneg _)).trans (by simpa using hCg x)
  have hnorm := @dd51_coeff_norm_bound (PParabolic.Space n) _ (PParabolic.FunctionSpaces.spatialMeasure B) n p
    (H t) (F t) (z t) (a t)
    (fun x => eta t.val * chi x) (fun x => deriv eta t.val * chi x)
    (fun x => eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) hr hv 1 Ct Cg
    hqbound hrbound hvbound hFt hat
  have hprod := mul_le_mul_of_nonneg_left hnorm.2 hC
  have h1 := mul_le_mul_of_nonneg_right hDg (norm_nonneg (H t))
  have h2 := mul_le_mul_of_nonneg_right hDt (norm_nonneg (z t))
  nlinarith only [hft, hnorm.1, hprod, h1, h2]

private theorem dd51_difference_test_fixed_cutoff {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T)
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hcc : HasCompactSupport chi) (hcs : tsupport chi ⊆ B)
    (hcr : ∀ x, chi x ∈ Icc 0 1) (hco : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hec : HasCompactSupport eta) (hes : tsupport eta ⊆ Ioo b T)
    (her : ∀ t, eta t ∈ Icc 0 1) (heo : ∀ t ∈ J, eta t = 1)
    (C : ℝ) (hC : 0 < C)
    (hP : ∀ (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
        (a : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (ψ : PParabolic.MixedGraph p hB),
        |-(∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B| ≤
          (‖F‖ + C * ‖a‖) * ‖ψ.val.fst.val.snd‖)
    (Cg Ct : ℝ) (hCg : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cg)
    (hCt : ∀ t, ‖deriv eta t‖ ≤ Ct) :
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -(u₁ y-u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p (G₁ y)-PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (G₁ (x,t.val) - G₂ (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            (u₁ (x,t.val) - u₂ (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * (u₁ (x,t.val) - u₂ (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G₁ (x,t.val)) - PParabolic.Equation.pFlux p (G₂ (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
          ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val • (chi x • (G₁ (x,t.val)-G₂ (x,t.val)) +
              (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    ∃ (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => u₁ (x,t.val)-u₂ (x,t.val)) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
        f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) ∧
      (∀ (ψ : PParabolic.MixedGraph p hB) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t, f t ψ * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB ψ) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∃ V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B),
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 - (1 / 2 : ℝ) * ‖V s‖ ^ 2 =
          ∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 ∧
      (∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 ) ∧
      (∃ C : ℝ, 0 < C ∧
    ∃ (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)),
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp a p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (eta t.val * chi x) • (PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val)))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (deriv eta t.val * chi x) * (u₁ (x,t.val)-u₂ (x,t.val)) -
          inner ℝ ((PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val)))) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∧
      MemLp (fun t => ‖F t‖ + C * ‖a t‖) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ ψ : PParabolic.MixedGraph p hB,
        |f t ψ| ≤ (‖F t‖ + C * ‖a t‖) * ‖ψ.val.fst.val.snd‖) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ ‖F t‖ + C * ‖a t‖) ) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ‖f t‖ ≤ (max 1 (max (1 + C * Cg) (C * Ct))) * (‖H t‖ + ‖z t‖)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      f t (v t) = ∫ x,
        -(eta t.val * chi x) * inner ℝ ((PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val))))
          (eta t.val • (chi x • (G₁ (x,t.val)-G₂ (x,t.val)) +
            (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val)) -
            inner ℝ ((PParabolic.Equation.pFlux p (G₁ (x,t.val))-PParabolic.Equation.pFlux p (G₂ (x,t.val)))) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val)))) ∂PParabolic.FunctionSpaces.spatialMeasure B ) ∧
      (∃ δ : ℝ, 0 < δ ∧ b + δ ≤ T - δ ∧
      (∀ t ∈ Ioo b (b + δ), eta t = 0) ∧
      (∀ t ∈ Ioo (T - δ) T, eta t = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ∈ Ioo b (b + δ) → (v t).val.snd = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ∈ Ioo (T - δ) T → (v t).val.snd = 0) ) ) := by
  have hfirst := @dd51_difference_test_path_a3_node n hn p U hU B hB hBb b T hbt
    hcompact hsubset u₁ u₂ hu₁ hu₂ G₁ G₂ hG₁ hG₂ M hM hbounded K hK hKB J hJ hJT
      chi hchi hcc hcs hcr hco eta heta hec hes her heo
  obtain ⟨hweak, hidentity, v, hv, hv₂, hpath,
    hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula, hA3weak, hA3⟩ := hfirst
  have hpathValue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => eta t.val * chi x * (u₁ (x,t.val)-u₂ (x,t.val)) :=
    hpath.mono fun _ h => h.1
  have hprofile := @dd51_difference_path_profile n p B hB b T chi eta
    (fun y => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)) z hzsec v hpathValue
  have hbound := @dd51_difference_cutoff_dual_bound n hn p B hB hBb C hC hP b T
    chi hchi hcc hcr eta heta hec her
    (fun y => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val))-PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val)))
    (fun y => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val))
    hHraw hzraw H z hHsec hzsec f hfFormula
  obtain ⟨F, a, hF, ha, hFsec, hasec, hmem, hpw⟩ := hbound
  have hop := @dd51_difference_weighted_operator_norm n p B hB b T f F a C hC.le hpw
  have hFactual : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (eta t.val * chi x) • H t x := by
    filter_upwards [hFsec, hHsec] with t hFt hHt
    filter_upwards [hFt, hHt] with x hx hy
    rw [hx, hy]
  have haactual : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (deriv eta t.val * chi x) * z t x -
          inner ℝ (H t x) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) := by
    filter_upwards [hasec, hHsec, hzsec] with t hat hHt hzt
    filter_upwards [hat, hHt, hzt] with x hx hy hz'
    rw [hx, hy, hz']
  have hunweighted := @dd51_cutoff_explicit_bound n p B hB b T chi hchi hcc hcr
    eta heta hec her Cg Ct hCg hCt H z F a f C hC.le hFactual haactual hop
  have hpair := @dd51_difference_pairing_expansion n p B hB b T chi hchi hcc eta heta hec
    H z (fun y => PParabolic.Equation.pFlux p (G₁ (y.1,y.2.val))-PParabolic.Equation.pFlux p (G₂ (y.1,y.2.val)))
    (fun y => u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val))
    (fun y => G₁ (y.1,y.2.val)-G₂ (y.1,y.2.val)) hHsec hzsec v hpath f hfFormula
  have hends := @dd51_difference_zero_near_endpoints n p B hB b T hbt chi eta hec hes z v hprofile
  exact ⟨hweak, hidentity, v, hv, hv₂, hpath,
    hHraw, hzraw, H, z, f, hH, hz, hHsec, hzsec, hf, hfFormula, hA3weak, hA3,
    ⟨C, hC, F, a, hF, ha, hFsec, hasec, hmem, hpw, hop⟩, hunweighted, hpair, hends⟩

private theorem dd51_geometry_witnesses {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T) :
    ∃ (chi : PParabolic.Space n → ℝ) (eta : ℝ → ℝ) (C Cg Ct : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ B ∧ (∀ x, chi x ∈ Icc 0 1) ∧ (∀ x ∈ K, chi x = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo b T ∧ (∀ t, eta t ∈ Icc 0 1) ∧ (∀ t ∈ J, eta t = 1) ∧
      0 < C ∧ (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cg) ∧
      (∀ t, ‖deriv eta t‖ ≤ Ct) ∧
      ∀ (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
        (a : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)) (ψ : PParabolic.MixedGraph p hB),
        |-(∫ x, inner ℝ (F x) (ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, a x * ψ.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure B| ≤
          (‖F‖ + C * ‖a‖) * ‖ψ.val.fst.val.snd‖ := by
  have hcut := @dd51_difference_test_cutoff_exists n B hB b T K hK hKB J hJ hJT
  obtain ⟨chi, hchi, hcc, hcs, hcr, hco, eta, heta, hec, hes, her, heo⟩ := hcut
  have hpoin := @dd51_difference_weighted_holder_poincare n hn p B hB hBb
  obtain ⟨C, hC, hP⟩ := hpoin
  have hc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hccompact := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcc
  obtain ⟨Cg, hCg⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hccompact.norm
  obtain ⟨Ct, hCt⟩ := (heta.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    hec.deriv.norm
  exact ⟨chi, eta, C, Cg, Ct, hchi, hcc, hcs, hcr, hco, heta, hec, hes, her, heo,
    hC, (fun x => hCg (mem_range_self x)), (fun t => hCt (mem_range_self t)), hP⟩

private theorem dd51_difference_test_node_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T) :
    ∃ chi : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ B ∧ (∀ x, chi x ∈ Icc 0 1) ∧ (∀ x ∈ K, chi x = 1) ∧
    ∃ eta : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo b T ∧ (∀ t, eta t ∈ Icc 0 1) ∧ (∀ t ∈ J, eta t = 1) ∧
    ∃ (C Cg Ct : ℝ), 0 < C ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cg) ∧
      (∀ t, ‖deriv eta t‖ ≤ Ct) ∧
    ∀ (M : ℝ), 0 ≤ M → ∀ (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.IsWeakSolution p U ((u j))) →
      (∀ j, ∀ᵐ y ∂volume.restrict U, ‖(u j) y‖ ≤ M) →
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j)) ∧
      ∀ j k : ℕ,
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (fun y => -((u j) y-(u k) y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p ((G j) y)-PParabolic.Equation.pFlux p ((G k) y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
            (volume.restrict U) ∧
          (∫ y in U, -((u j) y-(u k) y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
            inner ℝ (PParabolic.Equation.pFlux p ((G j) y)-PParabolic.Equation.pFlux p ((G k) y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0) ∧
        (∫ t, ∫ x,
          eta t.val ^ 2 * chi x ^ 2 *
            inner ℝ (PParabolic.Equation.pFlux p ((G j) (x,t.val)) - PParabolic.Equation.pFlux p ((G k) (x,t.val)))
              ((G j) (x,t.val) - (G k) (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t, ∫ x,
          deriv eta t.val * eta t.val * chi x ^ 2 *
            ((u j) (x,t.val) - (u k) (x,t.val)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        2 * (∫ t, ∫ x,
          eta t.val ^ 2 * chi x * ((u j) (x,t.val) - (u k) (x,t.val)) *
            inner ℝ (PParabolic.Equation.pFlux p ((G j) (x,t.val)) - PParabolic.Equation.pFlux p ((G k) (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
          ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hB,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val * chi x * ((u j) (x,t.val)-(u k) (x,t.val))) ∧
          ((v t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
            fun x => eta t.val • (chi x • ((G j) (x,t.val)-(G k) (x,t.val)) +
              ((u j) (x,t.val)-(u k) (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p ((G j) (y.1,y.2.val)) - PParabolic.Equation.pFlux p ((G k) (y.1,y.2.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (u j) (y.1,y.2.val)-(u k) (y.1,y.2.val)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    ∃ (H : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.MixedGraph p hB)),
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Equation.pFlux p ((G j) (x,t.val))-PParabolic.Equation.pFlux p ((G k) (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (u j) (x,t.val)-(u k) (x,t.val)) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ψ : PParabolic.MixedGraph p hB),
        f t ψ = -(∫ x, eta t.val * inner ℝ (H t x)
          (chi x • ψ.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure B) +
          ∫ x, (deriv eta t.val * (z t x * (chi x * ψ.val.fst.val.fst x)) -
            eta t.val * inner ℝ (H t x)
              (ψ.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∂PParabolic.FunctionSpaces.spatialMeasure B) ∧
      (∀ (ψ : PParabolic.MixedGraph p hB) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t, f t ψ * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB ψ) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∃ V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp B),
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hB (v t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hB (V s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 - (1 / 2 : ℝ) * ‖V s‖ ^ 2 =
          ∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 ∧
      (∫ τ, f τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 ) ∧
      (∃ C : ℝ, 0 < C ∧
    ∃ (F : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B))
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure B)),
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp a p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (eta t.val * chi x) • (PParabolic.Equation.pFlux p ((G j) (x,t.val))-PParabolic.Equation.pFlux p ((G k) (x,t.val)))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => (deriv eta t.val * chi x) * ((u j) (x,t.val)-(u k) (x,t.val)) -
          inner ℝ ((PParabolic.Equation.pFlux p ((G j) (x,t.val))-PParabolic.Equation.pFlux p ((G k) (x,t.val)))) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) ∧
      MemLp (fun t => ‖F t‖ + C * ‖a t‖) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ ψ : PParabolic.MixedGraph p hB,
        |f t ψ| ≤ (‖F t‖ + C * ‖a t‖) * ‖ψ.val.fst.val.snd‖) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ ‖F t‖ + C * ‖a t‖) ) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ‖f t‖ ≤ (max 1 (max (1 + C * Cg) (C * Ct))) * (‖H t‖ + ‖z t‖)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      f t (v t) = ∫ x,
        -(eta t.val * chi x) * inner ℝ ((PParabolic.Equation.pFlux p ((G j) (x,t.val))-PParabolic.Equation.pFlux p ((G k) (x,t.val))))
          (eta t.val • (chi x • ((G j) (x,t.val)-(G k) (x,t.val)) +
            ((u j) (x,t.val)-(u k) (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x))
        + ((deriv eta t.val * chi x * ((u j) (x,t.val)-(u k) (x,t.val)) -
            inner ℝ ((PParabolic.Equation.pFlux p ((G j) (x,t.val))-PParabolic.Equation.pFlux p ((G k) (x,t.val)))) (eta t.val • PParabolic.FunctionSpaces.smoothSpatialGradient chi x)) *
          (eta t.val * chi x * ((u j) (x,t.val)-(u k) (x,t.val)))) ∂PParabolic.FunctionSpaces.spatialMeasure B ) ∧
      (∃ δ : ℝ, 0 < δ ∧ b + δ ≤ T - δ ∧
      (∀ t ∈ Ioo b (b + δ), eta t = 0) ∧
      (∀ t ∈ Ioo (T - δ) T, eta t = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ∈ Ioo b (b + δ) → (v t).val.snd = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t.val ∈ Ioo (T - δ) T → (v t).val.snd = 0) ) ) := by
  have hgeometry := @dd51_geometry_witnesses n hn p B hB hBb b T K hK hKB J hJ hJT
  obtain ⟨chi, eta, C, Cg, Ct, hchi, hcc, hcs, hcr, hco, heta, hec, hes, her, heo,
    hC, hCg', hCt', hP⟩ := hgeometry
  refine ⟨chi, hchi, hcc, hcs, hcr, hco, eta, heta, hec, hes, her, heo,
    C, Cg, Ct, hC, hCg', hCt', ?_⟩
  intro M hM u hu hbound
  have hG : ∀ j, ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) G :=
    fun j => ⟨Classical.choose (hu j).2, (Classical.choose_spec (hu j).2).1⟩
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose (hG j)
  have hGs : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) :=
    fun j => Classical.choose_spec (hG j)
  refine ⟨G, hGs, ?_⟩
  intro j k
  have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T = volume.restrict (PParabolic.spaceTimeCylinder B b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hsource : PParabolic.spaceTimeCylinder B b T ⊆ U := fun x hx => hsubset (subset_closure hx)
  have hj : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u j y‖ ≤ M := by
    rw [hμeq]
    exact ae_mono (Measure.restrict_mono hsource le_rfl) (hbound j)
  have hk : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u k y‖ ≤ M := by
    rw [hμeq]
    exact ae_mono (Measure.restrict_mono hsource le_rfl) (hbound k)
  have hpair : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u j y‖ ≤ M ∧ ‖u k y‖ ≤ M :=
    hj.and hk
  exact @dd51_difference_test_fixed_cutoff n hn p U hU B hB hBb b T hbt
    hcompact hsubset (u j) (u k) (hu j) (hu k) (G j) (G k) (hGs j) (hGs k)
    M hM hpair K hK hKB J hJ hJT
    chi hchi hcc hcs hcr hco eta heta hec hes her heo C hC hP Cg Ct hCg' hCt' 

end Wiener.Resolutivity.Dirichlet
end
