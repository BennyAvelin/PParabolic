/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.EulerComparison
public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothGraph

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

theorem torus_euler_constant {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) (lam c : ℝ) :
    ∃ v : Graph n ℓ p,
      ((value2 v : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (fun _ => c)) ∧
      gradient v = 0 ∧ EulerHolds lam (value2 v) v := by
  obtain ⟨v, _, hgrad, hvalue2⟩ :=
    PParabolic.FunctionSpaces.Internal.Periodic.exists_smooth_graph p
      (f := fun _ : FlatTorus n ℓ => c) (by fun_prop)
  have hperiodicGrad : periodicGradient ℓ (fun _ : FlatTorus n ℓ => c) = 0 := by
    ext i
    simp [periodicGradient, Function.comp_def]
  have hgrad0 : gradient v = 0 := by
    apply Lp.ext
    filter_upwards [hgrad] with z hz
    simpa [hperiodicGrad] using hz
  refine ⟨v, hvalue2, hgrad0, ?_⟩
  intro w
  simp [hgrad0]

theorem torus_euler_abs_le {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam M : ℝ} (hlam : 0 < lam) {g : ValueL2 n ℓ} {u : Graph n ℓ p}
    (hu : EulerHolds lam g u) (hdata : ∀ᵐ z ∂torusVolume n ℓ, |g z| ≤ M) :
    ∀ᵐ z ∂torusVolume n ℓ, |value2 u z| ≤ M := by
  have hzero : EulerHolds lam (0 : ValueL2 n ℓ) (0 : Graph n ℓ p) := by
    intro w
    simp [EulerHolds, value2, gradient, PParabolic.Equation.Internal.pFlux_zero]
  have hcmp := torus_euler_contraction hlam hu hzero (by
    filter_upwards [hdata] with z hz
    simpa using hz)
  simpa [value2] using hcmp

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
