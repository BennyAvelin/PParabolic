/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
import Mathlib.Tactic
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A difference quotient of a continuous L² path is bounded and belongs to
any finite-time Bochner Lᵖ space, independently of its weak derivative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_path_quotient_memLp {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : PParabolic.Exponent) (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hs : h < ρ) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j Z hρ hh hs t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
  let sc : Set.Icc (0+ρ) (T-ρ) → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun t =>
    ⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hρ, hh, hs]⟩
  let bc : Set.Icc (0+ρ) (T-ρ) → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hρ]⟩
  have hsc : Continuous sc := (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbc : Continuous bc := continuous_subtype_val.subtype_mk _
  have hp : Continuous (fun t : Set.Icc (0+ρ) (T-ρ) => Z (sc t)-Z (bc t)) :=
    (Z.continuous.comp hsc).sub (Z.continuous.comp hbc)
  have hscalar : Continuous (fun _ : Set.Icc (0+ρ) (T-ρ) => (h⁻¹ : ℝ)) := continuous_const
  let G : C(Set.Icc (0+ρ) (T-ρ), StrongDual ℝ V) :=
    ⟨fun t => h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z (sc t)-Z (bc t)),
      hscalar.smul ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp hp)⟩
  obtain ⟨C,hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  let pr : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → Set.Icc (0+ρ) (T-ρ) :=
    fun t => ⟨t.val,t.property.1.le,t.property.2.le⟩
  have hc : Continuous pr := continuous_subtype_val.subtype_mk _
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j Z hρ hh hs t) = fun t => G (pr t) := by
    funext t
    rfl
  rw [heq]
  exact MemLp.of_bound (G.continuous.comp hc).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC _ (mem_range_self (pr t)))

end Wiener.Resolutivity.Dirichlet
end
