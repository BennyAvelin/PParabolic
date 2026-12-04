/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedDifferenceMeasurable
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
import Mathlib.Tactic
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed-cutoff spatial primitive quotient of a continuous L² path is
measurable in time for every admissible positive time step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_middle_quotient_measurable {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {a T : ℝ} (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ)
    (H : ℝ → ℝ) (hH : Continuous H)
    {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hs : h < ρ) :
    AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) =>
      ∫ x in D, φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) *
        ((H (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t) x) -
          H (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x)) / h))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
  let v : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t)
  let w : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.FunctionSpaces.ValueLp D := fun t =>
    Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t))
  have hvcont : Continuous v := Z.continuous.comp
    ((continuous_subtype_val.add continuous_const).subtype_mk _)
  have hwcont : Continuous w := Z.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hv : MemLp v 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) :=
    MemLp.of_bound hvcont.aestronglyMeasurable ‖Z‖
      (Eventually.of_forall fun t => Z.norm_coe_le_norm (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hs t))
  have hw : MemLp w 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) :=
    MemLp.of_bound hwcont.aestronglyMeasurable ‖Z‖
      (Eventually.of_forall fun t => Z.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)))
  let ψ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → ℝ := fun z => φ (z.1,a+z.2.val)
  have hψ : Continuous ψ := hφ.comp (continuous_fst.prodMk (continuous_const.add
    (continuous_subtype_val.comp continuous_snd)))
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_weighted_difference_measurable hDb v w hv hw H hH h ψ hψ

end Wiener.Resolutivity.Dirichlet
end
