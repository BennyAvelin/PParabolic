/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointLevelZero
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

/-- The source value and gradient have joint Lp representatives with an
actually measurable value and gradient zero on each specified level. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_measurable_graph_joint_level_zero {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (c : ℝ) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      Measurable v ∧ MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) ∧
      (∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, v z = c → G z = 0) := by
  obtain ⟨v,G,hv,hG,hvs,hGs,hlevel⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_joint_level_zero p hD hDb a b q hq c
  let V := hv.aestronglyMeasurable.mk v
  have hvV : v =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] V := hv.aestronglyMeasurable.ae_eq_mk
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hvV)
  have hVsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := by
    filter_upwards [hsec,hvs] with t h1 h2
    exact h1.symm.trans h2
  refine ⟨V,G,hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable,hv.ae_eq hvV,hG,hVsec,hGs,?_⟩
  filter_upwards [hvV,hlevel] with z hz hl he
  exact hl (hz.trans he)
end Wiener.Resolutivity.Dirichlet
end
