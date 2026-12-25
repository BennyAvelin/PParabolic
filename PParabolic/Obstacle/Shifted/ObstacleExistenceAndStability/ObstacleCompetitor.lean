/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open PParabolic.Obstacle.Internal.Resolutivity.Obstacle
open PParabolic.Existence.Internal.Resolutivity.Obstacle
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local irreducible] PParabolic.MixedGraph

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_obstacle_competitor
    {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) :
    ∃ v : d.X, (maps.P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[cDataProductMeasure d] d.psiExtension ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (v.1 t).val.fst.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) := by
  obtain ⟨_hsmooth, _hcompact, _hsupport, u, h, _g, _G, hdata⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3_obstacle_admissibility_step_one d
  let μ := cDataProductMeasure d
  haveI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  haveI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hP : AEStronglyMeasurable (maps.P u : PParabolic.Space n × ℝ → ℝ) μ :=
    (Lp.memLp (maps.P u)).aestronglyMeasurable
  have hPsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        maps.P u (x,t) = hP.mk (maps.P u) (x,t) := by
    have hswap := (Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae
        hP.ae_eq_mk
    exact Measure.ae_ae_of_ae_prod hswap
  have hGraph : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) x = d.psiExtension (x,t) := by
    filter_upwards [hdata.2.2.1, hdata.2.2.2.1] with t htEq htPsi
    have hInclusion :
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
            fun x => d.psiExtension (x,t) := by
      have hEqFun := congrArg (fun z : d.H => (z : PParabolic.Space n → ℝ)) htEq
      have hEqAE : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u.1 t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] h t := by
        filter_upwards [] with x
        exact (congrFun hEqFun x).symm
      exact hEqAE.trans htPsi
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue
      p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u.1 t)).symm.trans hInclusion
  have hMapSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        maps.P u (x,t) = d.psiExtension (x,t) := by
    filter_upwards [sections.value_sections.holds u, hGraph] with t hsec hgraph
    filter_upwards [hsec, hgraph] with x hsec hgraph
    exact hsec.trans hgraph
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      hP.mk (maps.P u) y = d.psiExtension y} :=
    hP.stronglyMeasurable_mk.measurableSet_eq_fun d.psiExtension_smooth.continuous.stronglyMeasurable
  have hRepSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        hP.mk (maps.P u) (x,t) = d.psiExtension (x,t) := by
    filter_upwards [hPsection, hMapSections] with t hrep hmap
    filter_upwards [hrep, hmap] with x hrep hmap
    exact hrep.symm.trans hmap
  have hRepProduct :
      (hP.mk (maps.P u) : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] d.psiExtension := by
    have hSpaceTime := (Measure.ae_ae_comm hset).mpr hRepSections
    exact (Measure.ae_prod_iff_ae_ae hset).2 hSpaceTime
  have hProduct : (maps.P u : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] d.psiExtension := by
    filter_upwards [hP.ae_eq_mk, hRepProduct] with y h₁ h₂
    exact h₁.trans h₂
  have hzero := hdata.2.2.2.2.1
  exact ⟨u, hProduct, hzero⟩

end Wiener.Resolutivity.Obstacle
end
