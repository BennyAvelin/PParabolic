/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothJoint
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

/-- The actual source graph has joint representatives whose gradient
vanishes on every prescribed level of the same value representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_joint_level_zero {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (c : ℝ) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) ∧
      (∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, v z = c → G z = 0) := by
  obtain ⟨v,G,hv,hG,hvs,hGs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_joint_value_gradient p hD hDb a b q hq
  let V := hv.aestronglyMeasurable.mk v
  let H := hG.aestronglyMeasurable.mk G
  have hvEq : v =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] V := hv.aestronglyMeasurable.ae_eq_mk
  have hGEq : G =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] H := hG.aestronglyMeasurable.ae_eq_mk
  have hV : StronglyMeasurable V := hv.aestronglyMeasurable.stronglyMeasurable_mk
  have hH : StronglyMeasurable H := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hvSec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t) := by
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hvEq)
  have hGSec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => H (x,t) := by
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGEq)
  have hVS : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := by
    filter_upwards [hvSec,hvs] with t ht hs
    exact ht.symm.trans hs
  have hHS : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => H (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd := by
    filter_upwards [hGSec,hGs] with t ht hs
    exact ht.symm.trans hs
  refine ⟨V,H,hv.ae_eq hvEq,hG.ae_eq hGEq,hVS,hHS,?_⟩
  have hm : MeasurableSet {z | V z = c → H z = 0} := by
    classical
    have he : {z | V z = c → H z = 0} = ({z | V z = c}ᶜ ∪ {z | H z = 0}) := by ext z; simp [imp_iff_not_or]
    rw [he]
    exact ((measurableSet_eq_fun hV.measurable measurable_const).compl).union
      (measurableSet_eq_fun hH.measurable measurable_const)
  apply (Measure.ae_prod_iff_ae_ae hm).2
  apply (Measure.ae_ae_comm hm).2
  filter_upwards [hVS,hHS] with t ht hg
  obtain ⟨w,hw,hwg⟩ := (q t).val.fst.property
  have hcoh : ((q t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((q t).val.snd : PParabolic.Space n → ℝ) := (q t).property
  have hzero := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hDb p w.toW1pFunction {c} (measure_singleton c)
  filter_upwards [ht,hg,hw,hwg,hcoh,hzero] with x htx hgx hwx hwgx hcx hzx hx
  have hwvalue : w.toFun x = c := hwx.symm.trans (hcx.trans (htx.symm.trans hx))
  have hgrad := hzx (show w.toW1pFunction.toFun x ∈ ({c} : Set ℝ) from hwvalue)
  rw [hgx, hwgx]
  apply PiLp.ext
  intro i
  exact congrFun hgrad i
end Wiener.Resolutivity.Dirichlet
end
