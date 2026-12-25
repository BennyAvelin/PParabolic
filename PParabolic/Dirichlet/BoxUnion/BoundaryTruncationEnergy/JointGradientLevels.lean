/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropySlopeDerivative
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

/-- A measurable joint source representative has zero gradient at every
specified level, derived from its identified graph time sections. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_source_gradient_level {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (hv : Measurable v)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n) (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (hvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd)
    (hGs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd)
    (c : ℝ) : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, v z = c → G z = 0 := by
  let H := hG.aestronglyMeasurable.mk G
  have hGH : G =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] H := hG.aestronglyMeasurable.ae_eq_mk
  have hHs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => H (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd := by
    have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, G (x,t) = H (x,t) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGH)
    filter_upwards [hrep,hGs] with t hr hs
    have hr' : (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) := hr
    exact hr'.symm.trans hs
  have hm : MeasurableSet {z | v z = c → H z = 0} := by
    classical
    have he : {z | v z = c → H z = 0} = ({z | v z = c}ᶜ ∪ {z | H z = 0}) := by ext z; simp [imp_iff_not_or]
    rw [he]
    exact (measurableSet_eq_fun hv measurable_const).compl.union
      (measurableSet_eq_fun hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const)
  have hlevel : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, v z = c → H z = 0 := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    apply (Measure.ae_ae_comm hm).2
    filter_upwards [hvs,hHs] with t hvt hgt
    obtain ⟨u,hu,hug⟩ := (q t).val.fst.property
    have hc : ((q t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((q t).val.snd : PParabolic.Space n → ℝ) := (q t).property
    have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hDb p u.toW1pFunction {c} (measure_singleton c)
    filter_upwards [hvt,hgt,hu,hug,hc,hz] with x hvx hgx hux hugx hcx hzx he
    have hv' : u.toFun x = c := hux.symm.trans (hcx.trans (hvx.symm.trans he))
    have hgrad := hzx (show u.toW1pFunction.toFun x ∈ ({c} : Set ℝ) from hv')
    rw [hgx,hugx]
    apply PiLp.ext
    intro i
    exact congrFun hgrad i
  filter_upwards [hGH,hlevel] with z hGz hz hvz
  exact hGz.trans (hz hvz)
end Wiener.Resolutivity.Dirichlet
end
