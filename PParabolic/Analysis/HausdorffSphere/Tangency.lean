/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
namespace SpherePolar
end SpherePolar

public section
noncomputable section
open Set Metric Module MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal
open Set
open scoped InnerProductSpace
namespace SpherePolar
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem _root_.PParabolic.Analysis.Internal.SpherePolar.tangent_of_unit_norm {f : D → E} {U : Set D} {u : D}
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hs : ∀ x ∈ U, ‖f x‖ = 1) (w : D) :
    ⟪f u, fderiv ℝ f u w⟫_ℝ = 0 := by
  have he : (fun x => ⟪f x, f x⟫_ℝ) =ᶠ[nhds u] (fun _ => (1 : ℝ)) := by
    filter_upwards [hU.mem_nhds hu] with x hx
    simp [hs x hx]
  have hd := hf.hasFDerivAt.inner ℝ hf.hasFDerivAt
  have hz := hd.congr_of_eventuallyEq he.symm
  have hh := hz.unique (hasFDerivAt_const (1 : ℝ) u)
  have h := congrArg (fun L => L w) hh
  simp [fderivInnerCLM_apply, real_inner_comm] at h
  linarith
end SpherePolar
