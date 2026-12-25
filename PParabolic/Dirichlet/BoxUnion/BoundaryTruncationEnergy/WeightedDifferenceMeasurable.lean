/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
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

/-- Spatial integration of the weighted difference of a continuous scalar
composition is measurable for two given Bochner L² paths. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_weighted_difference_measurable {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {b T : ℝ}
    (v w : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : MemLp v 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (H : ℝ → ℝ) (hH : Continuous H) (c : ℝ)
    (ψ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hψ : Continuous ψ) :
    AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      ∫ x, ψ (x,t) * ((H (v t x) - H (w t x)) / c) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨V,hV,hVs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_L2_representative hDb v hv
  obtain ⟨W,hW,hWs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_L2_representative hDb w hw
  have hdiff := (hH.comp_aestronglyMeasurable hV.aestronglyMeasurable).sub (hH.comp_aestronglyMeasurable hW.aestronglyMeasurable)
  have hc : AEStronglyMeasurable (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => c⁻¹)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := aestronglyMeasurable_const
  have hm : AEStronglyMeasurable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      ψ z * ((H (V z) - H (W z)) / c)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    by
      convert hψ.aestronglyMeasurable.mul (hdiff.mul hc) using 1
      funext z
      simp only [Pi.mul_apply, Pi.sub_apply, div_eq_mul_inv]
  have hi := hm.prod_swap.integral_prod_right'
  apply hi.congr
  filter_upwards [hVs,hWs] with t ht hu
  apply integral_congr_ae
  filter_upwards [ht,hu] with x hx hy
  rw [hx,hy]
  rfl

end Wiener.Resolutivity.Dirichlet
end
