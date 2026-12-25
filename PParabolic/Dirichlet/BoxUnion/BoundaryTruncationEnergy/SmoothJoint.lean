/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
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

/-- The actual graph value and gradient admit joint representatives whose
smooth bounded-derivative composition and chain gradient are both in Lp. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_joint_fields {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (hzero : h 0 = 0)
    (C : ℝ) (hbound : ∀ r, |deriv h r| ≤ C) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) ∧
      MemLp (fun z => h (v z)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp (fun z => deriv h (v z) • G z) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  obtain ⟨v, G, hv, hG, hvs, hGs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_joint_value_gradient p hD hDb a b q hq
  exact ⟨v, G, hv, hG, hvs, hGs,
    PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hv hc hzero hbound,
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.aestronglyMeasurable hG hc hbound⟩

end Wiener.Resolutivity.Dirichlet
end
