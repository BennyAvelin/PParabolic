/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Differentiation of the actual spatial reaction energy. -/
module

public import PParabolic.Equation.Operator.Reaction.ReactionEnergy
public import Mathlib.Analysis.Calculus.ParametricIntegral
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction


/-! The derivative and its integrable domination follow from the actual reaction/L2 data. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

/-- Differentiate the literal primitive integral along an actual L2 variation.
The common scalar good set supplies the pointwise FTC and the uniform derivative
bound; finite-measure L2 membership supplies its integrable domination. -/
private theorem IsBoundedNonincreasingReaction.hasDerivAt_integral_primitive {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u v : PParabolic.Space n → ℝ} (hu : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : MemLp v 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    HasDerivAt (fun t : ℝ => ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x + t * v x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (∫ x, f x (u x) * v x ∂PParabolic.FunctionSpaces.spatialMeasure D) 0 := by
  let B : PParabolic.Space n → ℝ := fun x => |M| * |v x|
  have hB : Integrable B (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hv.integrable (by norm_num)).norm.const_mul |M|
  have hmeas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x + t * v x))
        (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply Eventually.of_forall
    intro t
    apply (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_comp_aestronglyMeasurable (hf := hf))
    exact hu.aestronglyMeasurable.add (hv.aestronglyMeasurable.const_mul t)
  have hint : Integrable (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x + (0 : ℝ) * v x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [zero_mul, add_zero] using (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hu)
  have hdmeas : AEStronglyMeasurable (fun x => f x (u x + (0 : ℝ) * v x) * v x)
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [zero_mul, add_zero] using
      ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_value (hf := hf) hu.aestronglyMeasurable hv)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ t ∈ (Set.univ : Set ℝ),
      ‖f x (u x + t * v x) * v x‖ ≤ B x := by
    filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hf := hf))] with x hx
    intro t _ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((hx.2.1 (u x + t * v x)).trans (le_abs_self M)) (abs_nonneg (v x))
  have hdiff : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ => PParabolic.Equation.Internal.reactionPrimitive f x (u x + s * v x))
        (f x (u x + t * v x) * v x) t := by
    filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hf := hf))] with x hx
    intro t _ht
    exact PParabolic.Equation.Internal.scalarPrimitive_hasDerivAt_affine hx.1 (u x) (v x) t
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => PParabolic.Equation.Internal.reactionPrimitive f x (u x + t * v x))
    (F' := fun t x => f x (u x + t * v x) * v x) (bound := B)
    (s := Set.univ) (x₀ := (0 : ℝ)) Filter.univ_mem hmeas hint hdmeas hbound hB hdiff
  simpa only [zero_mul, add_zero] using hd.2

/-- The actual L2-class reaction energy has the same directional derivative. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.hasDerivAt_reactionEnergy_line {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.ValueLp D) :
    HasDerivAt (fun t : ℝ => PParabolic.Equation.Internal.reactionEnergy f (u + t • v))
      (∫ x, f x (u x) * v x ∂PParabolic.FunctionSpaces.spatialMeasure D) 0 := by
  have heq : (fun t : ℝ => PParabolic.Equation.Internal.reactionEnergy f (u + t • v)) =
      (fun t : ℝ => ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x + t * v x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    funext t
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u (t • v), Lp.coeFn_smul t v] with x hx hy
    rw [hx, Pi.add_apply, hy, Pi.smul_apply]
    rfl
  rw [heq]
  exact (Wiener.IsBoundedNonincreasingReaction.hasDerivAt_integral_primitive (hf := hf) (Lp.memLp u) (Lp.memLp v))

end Wiener
