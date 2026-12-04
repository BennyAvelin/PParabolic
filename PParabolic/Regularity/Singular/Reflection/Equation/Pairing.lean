/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Sobolev
import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The exact adjoint and nonlinear flux pairing for reflected cap tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}

/-- The physical nonlinear flux is equivariant under the actual orthogonal map. -/
private theorem pFlux_normalReflection (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (ξ : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he ξ) = PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.Equation.pFlux p ξ) := by
  simp only [PParabolic.Equation.pFlux, (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).norm_map, map_smul]

/-- Reflection is self adjoint on the physical Hilbert carrier. -/
private theorem inner_normalReflection (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (ξ η : PParabolic.HilbertVec n) :
    inner ℝ ξ (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he η) = inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he ξ) η := by
  have h := (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).inner_map_map ξ (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he η)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection_involutive e he η] at h
  exact h.symm

/-- Integrating a literal reflected indicator reduces to the actual cap integral. -/
private theorem integral_reflected_indicator {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a) {f g : PParabolic.Space n → ℝ}
    (hf : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a).indicator (g ∘ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)) :
    (∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) =
      ∫ x, g x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPreimage_cap_subset_ball hR e he ha) hf]
  exact (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage e he a (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)).integral_comp
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a).measurableEmbedding g

/-- Actual L² adjointness against every fixed cap Dirichlet test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflection_inner_test
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    (u : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a)) :
    inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha u) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) =
      inner ℝ u ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v)) hp)) := by
  rw [L2.inner_def, L2.inner_def]
  have hr : (∫ x, inner ℝ (u x) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v)) hp x))
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) =
      ∫ x, inner ℝ (u (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x))
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) := by
    apply Wiener.LocalEnergy.Singular.integral_reflected_indicator hR e he ha
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest_toValueLp_ae hp hR e he ha v] with x hx
    rw [hx]
    by_cases hxU : x ∈ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      simp only [Function.comp_apply, PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a x]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_right]
  rw [hr]
  apply integral_congr_ae
  filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capReflectionL2 hR e he ha u] with x hx
  rw [hx]

/-- Actual nonlinear flux pairings, on one fixed test, with its reflected
zero extension into the original ball. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflection_flux_pairing {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a)) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x))
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha z).val.snd x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) := by
  have hr : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x))
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (z.gradientLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) := by
    apply Wiener.LocalEnergy.Singular.integral_reflected_indicator hR e he ha
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest_gradientLp_ae hR e he ha v] with x hx
    rw [hx]
    by_cases hxU : x ∈ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      simp only [Function.comp_apply, PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a x,
        Wiener.LocalEnergy.Singular.pFlux_normalReflection, Wiener.LocalEnergy.Singular.inner_normalReflection]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_right]
  rw [hr]
  apply integral_congr_ae
  filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev_gradient_ae hR e he ha z] with x hx
  rw [hx]

end Wiener.LocalEnergy.Singular
