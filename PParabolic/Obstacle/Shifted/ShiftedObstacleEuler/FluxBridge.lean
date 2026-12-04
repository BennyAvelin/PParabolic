/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208iC6XNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208iC6XSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208iC6XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn208iC6XSpace d).toModule

/-- A source Euler flux representative is identified with the joint flux map at
its actual time-dependent affine path.  The proof passes through the source
section identities before returning to product measure. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheC6_flux_joint_representation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (barX : d.X)
    (hbar : (barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hflux : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u (x,t)) :
    (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap barX y) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfluxSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u (x,t) := hflux
  have hbarSections : ∀ᵐ t ∂ν,
      barX.val t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t := by
    filter_upwards [hbar] with t ht
    exact ht
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (Gmap barX (x,t)) := by
    filter_upwards [hfluxSections, hG barX, hbarSections] with t hf hg hb
    have hgradLp : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (barX.val t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t) :=
      congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hb
    have hgrad := Lp.ext_iff.mp hgradLp
    filter_upwards [hf, hg, hgrad] with x hf hg hgrad
    have htoPath : Gmap barX (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t) x := hg.trans hgrad
    change (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = _
    calc
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u (x,t) := hf
      _ = PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (Gmap barX (x,t)) := by
          unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux
          exact (congrArg (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) ·) htoPath).symm
  have hgradProduct : Gmap barX = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d barX :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity d Gmap hG barX
  have hgradAE : (Gmap barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :=
    Lp.ext_iff.mp hgradProduct
  have hproductFlux : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap barX y) := by
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d barX, hgradAE] with y hf hg
    exact hf.trans (congrArg (fun z => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) hg.symm)
  have hproductFluxSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (Gmap barX (x,t)) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hproductFlux)
  have hsectionsToProduct : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) := by
    filter_upwards [hsections, hproductFluxSections] with t hleft hright
    filter_upwards [hleft, hright] with x hx hy
    exact hx.trans hy.symm
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y =
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable flux).measurable
      (Lp.stronglyMeasurable (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d barX)).measurable
  have hfluxC10 : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d barX : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :=
    (Measure.ae_prod_iff_ae_ae hset).mpr
      ((Measure.ae_ae_comm hset).mpr hsectionsToProduct)
  exact hfluxC10.trans hproductFlux

end Wiener.Resolutivity.Obstacle
end
