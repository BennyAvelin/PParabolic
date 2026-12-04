/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerProductFields
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.JointMapData
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Identify a joint Euler flux representative through its source sections. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.c6FluxBridgeVSpace d)
    ⟨p.q_one_lt.le⟩

private theorem c6FluxBridge_ae_product_of_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      f (x,t) = g (x,t)) :
    f =ᵐ[PParabolic.Existence.Rothe.productMeasure d] g := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ | f y = g y} :=
    measurableSet_eq_fun hf hg
  exact (Measure.ae_prod_iff_ae_ae hset).mpr
    ((Measure.ae_ae_comm hset).mpr h)

/-- Identify an Euler flux representative with the abstract field at the
joint gradient map, using the bar-path identity and the source section map. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6_flux_joint_representation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (barX : d.X)
    (hbar : (barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hG : ∀ w : d.X,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Gmap w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.val t) x)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (hflux : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u (x,t)) :
    (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.RotheData.fullF d y (Gmap barX y) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hbarSections : ∀ᵐ t ∂ν,
      barX.val t = PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t := by
    filter_upwards [hbar] with t ht
    exact ht
  have heulerGradientSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u (x,t) =
        PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t) x := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_source d N hN u))
  let gradientMem := PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_memLp d N hN u
  let gradientLp : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) :=
    gradientMem.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u)
  have hgradientLpSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (gradientLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
        PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        gradientMem.coeFn_toLp)
  have hgradientSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      Gmap barX (x,t) = (gradientLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) := by
    filter_upwards [hG barX, hbarSections, heulerGradientSections,
      hgradientLpSections] with t hGbar hbar hgrad hgradRep
    have hgradLp : PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (barX.val t) =
        PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t) :=
      congrArg (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) hbar
    have hgradAE := Lp.ext_iff.mp hgradLp
    filter_upwards [hGbar, hgradAE, hgrad, hgradRep] with x hGx hbarx hgradx hgradRepx
    exact hGx.trans (hbarx.trans (hgradx.symm.trans hgradRepx.symm))
  have hgradientProduct := Wiener.Existence.Rothe.c6FluxBridge_ae_product_of_sections d
      (fun y => Gmap barX y) (gradientLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (Lp.stronglyMeasurable (Gmap barX)).measurable
      (Lp.stronglyMeasurable gradientLp).measurable
      hgradientSections
  have hfieldProduct :
      (fun y => PParabolic.RotheData.fullF d y (Gmap barX y)) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
        (fun y => PParabolic.RotheData.fullF d y (gradientLp y)) := by
    filter_upwards [hgradientProduct] with y hy
    exact congrArg (PParabolic.RotheData.fullF d y) hy
  have hgradientToPath :
      (gradientLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
        (fun y => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) :=
    gradientMem.coeFn_toLp.trans (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_source d N hN u)
  have hfieldPath :
      (fun y => PParabolic.RotheData.fullF d y (gradientLp y)) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u := by
    filter_upwards [hgradientToPath] with y hy
    exact congrArg (PParabolic.RotheData.fullF d y) hy
  let fluxMem := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceFluxProduct_memLp d N hN u
  let fluxLp : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    fluxMem.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u)
  have hfluxLpSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (fluxLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        fluxMem.coeFn_toLp)
  have hfluxSectionsToLp : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) =
        (fluxLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) := by
    filter_upwards [hflux, hfluxLpSections] with t hflux hfluxLp
    filter_upwards [hflux, hfluxLp] with x hflux hfluxLp
    exact hflux.trans hfluxLp.symm
  have hfluxProduct := Wiener.Existence.Rothe.c6FluxBridge_ae_product_of_sections d
      (fun y => (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y)
      (fluxLp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (Lp.stronglyMeasurable flux).measurable
      (Lp.stronglyMeasurable fluxLp).measurable hfluxSectionsToLp
  exact hfluxProduct.trans
    (fluxMem.coeFn_toLp.trans (hfieldProduct.trans hfieldPath).symm)

end Wiener.Existence.Rothe
end
