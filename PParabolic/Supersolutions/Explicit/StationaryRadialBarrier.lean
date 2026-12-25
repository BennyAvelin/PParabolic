/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Barriers.SingularRadialProfile
public import PParabolic.Elliptic.Barriers.SingularRadialFlux
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Supersolutions.Classes
import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
import PParabolic.Equation.Weak.WeakMinLimit
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import Mathlib.Tactic.Ring

/-! Stationary singular radial barriers for the parabolic equation.-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace PParabolic.Supersolutions.Comparison

/-- the fixed stationary profile has
local Bochner energy and the coherent gradient given by its actual weak-test
spatial gradient on all of spacetime.-/
theorem stationarySingularRadialProfile_localBochnerSobolev_and_coherentGradient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        Set.univ (PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Set.univ
        (PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A)) := by
  obtain ⟨_, _, _, hW, _⟩ := PParabolic.Elliptic.singularRadialProfile_gradient_and_contDiff hn p hp2 A hA
  exact PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers
    p Set.univ hW

private theorem stationary_flux_at {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z) =
      PParabolic.Elliptic.singularRadialFlux p A z.1 := by
  have hgrad := (PParabolic.Elliptic.singularRadialProfile_gradient_and_contDiff hn p hp2 A hA).2.2.2.2
  have hgrad0 := hgrad (z.1, 0)
  have hgradEq :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) (z.1, 0) := by
    rw [hgrad z, hgrad0]
  rw [hgradEq]
  exact ((PParabolic.Elliptic.singularRadialFlux_fderiv_and_contDiff hn p hp2 A hA).2.2.2.2 z.1).symm

private theorem stationary_flux_coordinate_contDiff {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (i : Fin n) :
    ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ =>
      PParabolic.Elliptic.singularRadialFlux p A z.1 i) := by
  let e := PParabolic.HilbertVec.continuousLinearEquivVec n
  have hF : ContDiff ℝ 1
      (PParabolic.Elliptic.singularRadialFlux (n := n) p A ∘ Prod.fst) :=
    (PParabolic.Elliptic.singularRadialFlux_fderiv_and_contDiff hn p hp2 A hA).1.comp
      (show ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => z.1) from contDiff_fst)
  change ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ =>
    (e (PParabolic.Elliptic.singularRadialFlux p A z.1)) i)
  exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp (e.contDiff.comp hF)

private theorem stationary_coordinate_pairing_integrable {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (i : Fin n) :
    Integrable (fun z : PParabolic.Space n × ℝ =>
      PParabolic.Elliptic.singularRadialFlux p A z.1 i *
        fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (volume : Measure (PParabolic.Space n × ℝ)) := by
  exact (((stationary_flux_coordinate_contDiff hn p hp2 A hA i).continuous.mul
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply (𝕜 := ℝ)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)).mul_left))

private theorem stationary_coordinate_parts {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (i : Fin n) :
    (∫ z : PParabolic.Space n × ℝ,
      PParabolic.Elliptic.singularRadialFlux p A z.1 i *
        fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) =
      -(∫ z : PParabolic.Space n × ℝ,
        (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i * φ z) := by
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.Elliptic.singularRadialFlux p A z.1 i
  have hf : ContDiff ℝ 1 f := stationary_flux_coordinate_contDiff hn p hp2 A hA i
  have hparts := PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts
    f φ hf hφ hc (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have hderiv (z : PParabolic.Space n × ℝ) :
      fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
        (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i := by
    have hF := (PParabolic.Elliptic.singularRadialFlux_fderiv_and_contDiff hn p hp2 A hA).2.1 z.1
    have hcomp := hF.comp z hasFDerivAt_fst
    let e := PParabolic.HilbertVec.continuousLinearEquivVec n
    let proj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => ℝ) i).comp e.toContinuousLinearMap
    have hproj := proj.hasFDerivAt.comp z hcomp
    have heq := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hproj.fderiv
    change fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
        (PParabolic.FunctionSpaces.Internal.basisVec i)) i at heq
    exact heq
  change (∫ z, f z * fderiv ℝ φ z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) =
    -(∫ z, fderiv ℝ f z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) * φ z) at hparts
  simpa only [hderiv] using hparts

private theorem stationary_pairing_eq_coordinates {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (φ : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) :
    inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) =
      ∑ i, PParabolic.Elliptic.singularRadialFlux p A z.1 i *
        fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.sum_coordinates_eq_inner]
  rw [stationary_flux_at hn p hp2 A hA z]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient]

private theorem stationary_coordinate_derivative_integrable {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (i : Fin n) :
    Integrable (fun z : PParabolic.Space n × ℝ =>
      (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
        (PParabolic.FunctionSpaces.Internal.basisVec i)) i * φ z)
      (volume : Measure (PParabolic.Space n × ℝ)) := by
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.Elliptic.singularRadialFlux p A z.1 i
  have hf : ContDiff ℝ 1 f := stationary_flux_coordinate_contDiff hn p hp2 A hA i
  have hderiv (z : PParabolic.Space n × ℝ) :
      fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
        (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i := by
    have hF := (PParabolic.Elliptic.singularRadialFlux_fderiv_and_contDiff hn p hp2 A hA).2.1 z.1
    have hcomp := hF.comp z hasFDerivAt_fst
    let e := PParabolic.HilbertVec.continuousLinearEquivVec n
    let proj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => ℝ) i).comp e.toContinuousLinearMap
    have hproj := proj.hasFDerivAt.comp z hcomp
    have heq := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hproj.fderiv
    change fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
        (PParabolic.FunctionSpaces.Internal.basisVec i)) i at heq
    exact heq
  have hdf : Continuous (fun z : PParabolic.Space n × ℝ =>
      fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
  have hint : Integrable (fun z : PParabolic.Space n × ℝ =>
      fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) * φ z)
      (volume : Measure (PParabolic.Space n × ℝ)) :=
    (hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  simpa only [hderiv] using hint

private theorem stationary_pairing_integrable {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun z : PParabolic.Space n × ℝ =>
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z))
      (volume : Measure (PParabolic.Space n × ℝ)) := by
  have hcoord (i : Fin n) :=
    stationary_coordinate_pairing_integrable hn p hp2 A hA φ hφ hc i
  have hEq (z : PParabolic.Space n × ℝ) :=
    stationary_pairing_eq_coordinates hn p hp2 A hA φ z
  simp_rw [hEq]
  exact (integrable_finsetSum Finset.univ (fun i _ => hcoord i))

private theorem stationary_pairing_integral_eq_divergence {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ z : PParabolic.Space n × ℝ,
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) =
      ∫ z : PParabolic.Space n × ℝ,
        ((n : ℝ) * PParabolic.Elliptic.singularRadialFluxCoefficient (n := n) p A *
          PParabolic.Elliptic.singularRadialBase p z.1 ^ (-(n : ℝ) / PParabolic.Exponent.conjugate p - 1)) * φ z := by
  have hcoord (i : Fin n) :=
    stationary_coordinate_pairing_integrable hn p hp2 A hA φ hφ hc i
  have hparts (i : Fin n) :=
    stationary_coordinate_parts hn p hp2 A hA φ hφ hc i
  have hdivcoord (i : Fin n) :=
    stationary_coordinate_derivative_integrable hn p hp2 A hA φ hφ hc i
  have hpair := stationary_pairing_eq_coordinates hn p hp2 A hA φ
  rw [show (fun z : PParabolic.Space n × ℝ =>
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) =
      (fun z => ∑ i, PParabolic.Elliptic.singularRadialFlux p A z.1 i *
        fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) by
    funext z
    exact hpair z]
  rw [integral_finsetSum _ (fun i _ => hcoord i)]
  have hdiv (z : PParabolic.Space n × ℝ) :=
    (PParabolic.Elliptic.singularRadialFlux_divergence_formula_and_nonpos hn p hp2 A hA).1 z.1
  have hsum : ∀ z : PParabolic.Space n × ℝ,
      (∑ i, PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
        (PParabolic.FunctionSpaces.Internal.basisVec i) i) =
        -(n : ℝ) * PParabolic.Elliptic.singularRadialFluxCoefficient (n := n) p A *
          PParabolic.Elliptic.singularRadialBase p z.1 ^ (-(n : ℝ) / PParabolic.Exponent.conjugate p - 1) :=
    fun z => (hdiv z).1
  calc
    _ = ∑ i : Fin n, -(∫ z : PParabolic.Space n × ℝ,
        (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i * φ z) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hparts i
    _ = -(∑ i : Fin n, ∫ z : PParabolic.Space n × ℝ,
        (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i * φ z) := by
      rw [Finset.sum_neg_distrib]
    _ = -(∫ z : PParabolic.Space n × ℝ,
        ∑ i : Fin n, (PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i)) i * φ z) := by
      rw [integral_finsetSum _ (fun i _ => hdivcoord i)]
    _ = ∫ z : PParabolic.Space n × ℝ,
        -((∑ i : Fin n, PParabolic.Elliptic.singularRadialFluxDerivative p A z.1
          (PParabolic.FunctionSpaces.Internal.basisVec i) i) * φ z) := by
      rw [← integral_neg]
      congr 1
      funext z
      rw [Finset.sum_mul]
    _ = _ := by
      congr 1
      funext z
      rw [hsum z]
      ring

/-- the actual spatial
Hilbert pairing is integrable and its integral equals the nonnegative integral
of minus the divergence of the fixed radial flux against a nonnegative test.-/
theorem stationarySingularRadialProfile_spatial_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hφ_nonneg : ∀ z, 0 ≤ φ z) :
    Integrable (fun z : PParabolic.Space n × ℝ =>
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z))
      (volume : Measure (PParabolic.Space n × ℝ)) ∧
    (∫ z : PParabolic.Space n × ℝ,
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) =
      ∫ z : PParabolic.Space n × ℝ,
        ((n : ℝ) * PParabolic.Elliptic.singularRadialFluxCoefficient (n := n) p A *
          PParabolic.Elliptic.singularRadialBase p z.1 ^ (-(n : ℝ) / PParabolic.Exponent.conjugate p - 1)) * φ z ∧
    0 ≤ ∫ z : PParabolic.Space n × ℝ,
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) := by
  refine ⟨stationary_pairing_integrable hn p hp2 A hA φ hφ hc,
    stationary_pairing_integral_eq_divergence hn p hp2 A hA φ hφ hc, ?_⟩
  rw [stationary_pairing_integral_eq_divergence hn p hp2 A hA φ hφ hc]
  apply integral_nonneg
  intro z
  have hcpos := (PParabolic.Elliptic.singularRadialProfile_pFlux_eq hn p hp2 A hA).1
  obtain ⟨_, _, _, _, _, _, hbase, _, _, _, _⟩ :=
    PParabolic.Elliptic.singularRadialProfile_properties hn p hp2 A hA
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hcpos.le)
    (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one (hbase z.1))) _))
    (hφ_nonneg z)

private theorem stationary_time_derivative_zero {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A) (z : PParabolic.Space n × ℝ) :
    fderiv ℝ (PParabolic.Elliptic.stationarySingularRadialProfile p A) z (0, 1) = 0 := by
  obtain ⟨_, _, hprofile, _, _⟩ := PParabolic.Elliptic.singularRadialProfile_gradient_and_contDiff hn p hp2 A hA
  have hderiv := (hprofile.differentiable one_ne_zero z.1).hasFDerivAt
  have hcomp := hderiv.comp z hasFDerivAt_fst
  have hfun : PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A =
      PParabolic.Elliptic.singularRadialProfile (n := n) p A ∘ Prod.fst := rfl
  rw [hfun, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hfst : (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) (0, 1) =
      (0 : PParabolic.Space n) := by simp
  rw [hfst, map_zero]

/-- for the fixed stationary
radial profile and every compactly supported smooth spacetime test, the time
term is integrable and its full-space integral vanishes.-/
theorem stationarySingularRadialProfile_time_test {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (A : ℝ) (hA : 0 < A)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable
        (fun z => -PParabolic.Elliptic.singularRadialProfile p A z.1 *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z)
        (volume : Measure (PParabolic.Space n × ℝ)) ∧
      (∫ z, -PParabolic.Elliptic.singularRadialProfile p A z.1 *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z
        ∂(volume : Measure (PParabolic.Space n × ℝ))) = 0 := by
  obtain ⟨_, _, _, hstationary, _⟩ := PParabolic.Elliptic.singularRadialProfile_gradient_and_contDiff hn p hp2 A hA
  let f := PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A
  have htimeInt : Integrable
      (fun z => -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z)
      (volume : Measure (PParabolic.Space n × ℝ)) :=
    (hstationary.continuous.neg.mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (0, 1)).mul_left
  have hparts :=
    PParabolic.Equation.Internal.Comparison.compact_test_integration_by_parts
      f φ hstationary hφ hc (0, 1)
  change (∫ z, f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
      -(∫ z, fderiv ℝ f z (0, 1) * φ z) at hparts
  have hparts' :
      (∫ z, f z * fderiv ℝ φ z (0, 1)) =
        -(∫ z, fderiv ℝ f z (0, 1) * φ z) := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using hparts
  have hzero : ∀ z, fderiv ℝ f z (0, 1) = 0 := by
    intro z
    dsimp [f]
    exact stationary_time_derivative_zero hn p hp2 A hA z
  have htimeZero :
      (∫ z, -f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z
        ∂(volume : Measure (PParabolic.Space n × ℝ))) = 0 := by
    calc
      _ = ∫ z, -(f z * fderiv ℝ φ z (0, 1)) := by
        congr 1
        funext z
        simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, neg_mul]
      _ = -(∫ z, f z * fderiv ℝ φ z (0, 1)) := integral_neg _
      _ = -(-(∫ z, fderiv ℝ f z (0, 1) * φ z)) := by rw [hparts']
      _ = 0 := by simp [hzero]
  refine ⟨?_, ?_⟩
  · simpa [f, PParabolic.Elliptic.stationarySingularRadialProfile] using htimeInt
  · simpa [f, PParabolic.Elliptic.stationarySingularRadialProfile] using htimeZero

/-- the fixed singular radial profile, made
stationary in time, is a weak supersolution on all spacetime with its actual
weak-test spatial gradient.-/
theorem isWeakSupersolution_stationarySingularRadialProfile {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    PParabolic.IsWeakSupersolution p Set.univ
      (PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A) := by
  obtain ⟨hEnergy, hGradient⟩ := stationarySingularRadialProfile_localBochnerSobolev_and_coherentGradient hn p hp2 A hA
  refine ⟨hEnergy, ?_⟩
  refine ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A), hGradient, ?_⟩
  intro φ hφ_nonneg
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ.val := φ.property.1
  have hφ_compact : HasCompactSupport φ.val := φ.property.2.1
  have htime := stationarySingularRadialProfile_time_test hn p hp2 A hA φ.val hφ hφ_compact
  have hspace := stationarySingularRadialProfile_spatial_test hn p hp2 A hA φ.val hφ hφ_compact
    hφ_nonneg
  let timeTerm : PParabolic.Space n × ℝ → ℝ := fun z =>
    -PParabolic.Elliptic.singularRadialProfile p A z.1 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
  let spaceTerm : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Elliptic.stationarySingularRadialProfile p A) z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
  have htime_integrable : Integrable timeTerm volume := by
    simpa [timeTerm] using htime.1
  have hspace_integrable : Integrable spaceTerm volume := by
    simpa [spaceTerm] using hspace.1
  have htime_zero : (∫ z, timeTerm z ∂volume) = 0 := by
    simpa [timeTerm] using htime.2
  have hspace_nonneg : 0 ≤ ∫ z, spaceTerm z ∂volume := by
    simpa [spaceTerm] using hspace.2.2
  have hdecomp (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Elliptic.stationarySingularRadialProfile p A)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Elliptic.stationarySingularRadialProfile p A)) φ.val z =
        timeTerm z + spaceTerm z := by
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
      PParabolic.Elliptic.stationarySingularRadialProfile, timeTerm, spaceTerm]
  rw [Measure.restrict_univ]
  calc
    0 ≤ ∫ z, timeTerm z + spaceTerm z ∂volume := by
      rw [integral_add htime_integrable hspace_integrable, htime_zero]
      simpa using hspace_nonneg
    _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Elliptic.stationarySingularRadialProfile p A)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Elliptic.stationarySingularRadialProfile p A)) φ.val z ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => (hdecomp z).symm)

/-- the actual continuous stationary radial
profile is superparabolic on full spacetime, including at the spatial center.-/
theorem isSuperparabolic_stationarySingularRadialProfile {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (A : ℝ) (hA : 0 < A) :
    PParabolic.IsSuperparabolic p Set.univ
      (fun z => (PParabolic.Elliptic.stationarySingularRadialProfile (n := n) p A z : EReal)) := by
  have hweak := isWeakSupersolution_stationarySingularRadialProfile hn p hp2 A hA
  obtain ⟨_, _, _, hstationaryContDiff, _⟩ :=
    PParabolic.Elliptic.singularRadialProfile_gradient_and_contDiff hn p hp2 A hA
  obtain ⟨_, _, _, _, _, _, _, hprofilePos, _, _, hstationary⟩ :=
    PParabolic.Elliptic.singularRadialProfile_properties hn p hp2 A hA
  have hLower : ∀ z ∈ (Set.univ : Set (PParabolic.Space n × ℝ)),
      ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Set.univ).restrict V,
          m ≤ PParabolic.Elliptic.stationarySingularRadialProfile p A y := by
    intro z hz
    refine ⟨Set.univ, univ_mem, 0, ?_⟩
    filter_upwards [] with y
    rw [hstationary y]
    exact le_of_lt (hprofilePos y.1)
  obtain ⟨vcan, hcan, hcanSuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf
      hn p Set.univ isOpen_univ (PParabolic.Elliptic.stationarySingularRadialProfile p A) hweak hLower
  have hcanEq : EqOn vcan
      (fun z => (PParabolic.Elliptic.stationarySingularRadialProfile p A z : EReal)) Set.univ := by
    intro z hz
    rw [hcan ⟨z, hz⟩]
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      Set.univ isOpen_univ (PParabolic.Elliptic.stationarySingularRadialProfile p A) ⟨z, hz⟩
      (hstationaryContDiff.continuous.continuousAt)
  exact PParabolic.IsSuperparabolic.congr_on hcanSuper hcanEq

end PParabolic.Supersolutions.Comparison

end
