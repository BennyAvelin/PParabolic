/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointTimeNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Strong convergence of identified joint fields is exactly strong
convergence of their Bochner-valued spatial sections. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_time_eLpNorm_limit {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤) {ι : Type*} {l : Filter ι}
    (v : ι → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → E)
    (w : ι → PParabolic.FunctionSpaces.Evolution.Time a b → Lp E r (PParabolic.FunctionSpaces.spatialMeasure D))
    (hdata : ∀ᶠ i in l, MemLp (v i) r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp (w i) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v i (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w i t))
    (hlim : Tendsto (fun i => eLpNorm (v i) r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (w i) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) l (𝓝 0) := by
  apply hlim.congr'
  filter_upwards [hdata] with i hi
  exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_time_eLpNorm_eq D a b r hrt (v i) hi.1 (w i) hi.2.1 hi.2.2).symm
end Wiener.Resolutivity.Dirichlet
end
