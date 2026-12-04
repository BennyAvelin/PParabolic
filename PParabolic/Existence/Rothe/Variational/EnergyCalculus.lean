/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Identification of the manuscript's Euclidean power gradient. -/
module

public import PParabolic.Analysis.NormalizedMidpoint
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
namespace Wiener
end Wiener


/-! The normalized energy has the actual Euclidean p-flux as its gradient, including zero. -/

public section

open InnerProductSpace

namespace Wiener

/-- Frechet differentiability identifies the genuine normalized power gradient
at every vector, including the origin when p lies between one and two. -/
theorem _root_.PParabolic.Existence.Internal.hasGradientAt_euclideanPEnergy {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n) :
    HasGradientAt (PParabolic.Analysis.Internal.euclideanPEnergy p) (PParabolic.Equation.pFlux p x) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hd := (hasFDerivAt_norm_rpow x p.one_lt).const_smul p.val⁻¹
  convert! hd using 1
  · funext y
    simp only [PParabolic.Analysis.Internal.euclideanPEnergy, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · ext y
    simp only [toDual_apply_apply, PParabolic.Equation.pFlux, inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
    field_simp [p.pos.ne']

/-- The actual Mathlib gradient of the normalized power is the p-flux. -/
private theorem gradient_euclideanPEnergy {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n) :
    gradient (PParabolic.Analysis.Internal.euclideanPEnergy p) x = PParabolic.Equation.pFlux p x :=
  (PParabolic.Existence.Internal.hasGradientAt_euclideanPEnergy p x).gradient

/-- The complete finite-dimensional Euclidean power-calculus input used by the
source graph: continuity, homogeneity, and the genuine gradient at all vectors. -/
private theorem euclidean_power_calculus {n : ℕ} (p : PParabolic.Exponent) :
    Continuous (PParabolic.Analysis.Internal.euclideanPEnergy (n := n) p) ∧
    (∀ c : ℝ, ∀ x : PParabolic.HilbertVec n,
      PParabolic.Analysis.Internal.euclideanPEnergy p (c • x) = |c| ^ p.val * PParabolic.Analysis.Internal.euclideanPEnergy p x) ∧
    (∀ x : PParabolic.HilbertVec n, HasGradientAt (PParabolic.Analysis.Internal.euclideanPEnergy p) (PParabolic.Equation.pFlux p x) x) ∧
    gradient (PParabolic.Analysis.Internal.euclideanPEnergy (n := n) p) 0 = 0 ∧
    Continuous (fun x : PParabolic.HilbertVec n => ‖x‖ ^ p.val) ∧
    (∀ c : ℝ, ∀ x : PParabolic.HilbertVec n,
      ‖c • x‖ ^ p.val = |c| ^ p.val * ‖x‖ ^ p.val) := by
  refine ⟨PParabolic.Analysis.Internal.continuous_euclideanPEnergy p, PParabolic.Analysis.Internal.euclideanPEnergy_smul p,
    PParabolic.Existence.Internal.hasGradientAt_euclideanPEnergy p, ?_,
    (Real.continuous_rpow_const p.pos.le).comp continuous_norm,
    PParabolic.Analysis.Internal.euclidean_norm_rpow_smul p⟩
  rw [gradient_euclideanPEnergy, PParabolic.Equation.Internal.pFlux_zero]

end Wiener
