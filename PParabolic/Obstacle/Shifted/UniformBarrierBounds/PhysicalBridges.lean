/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.ValueLimits
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.OrderedRegularizedSolutions
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSelectedSupport
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedSolutionBarrier
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28PhysicalXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c28_regularized_carrier_barriers {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ z.base.maps.P z.base.objects.w y ∧
      z.base.maps.P z.base.objects.w y ≤ 0 ∧
      -y.2 * ‖d.q‖ ≤ z.base.maps.P z.base.objects.w y := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_barrier_from_C14Witness d z.base.maps z.base.map_sections
    z.base.objects.w z.base.objects.derivative z.c14.reaction _
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_c14_witness_of_carrier d z)

private theorem c28_base_value_is_selected {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    z.base.maps.P z.base.objects.w = z.maps.P z.lim.u := by
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields d z
  exact (congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P z.base.objects.w) hf.1).trans
    (congrArg z.maps.P hf.2.1)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_value_sections {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) (F.valueMap g) :=
  ⟨F.valueSections g⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_gradient_sections {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientMap p g) (hG : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g G) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) G := by
  refine ⟨?_⟩
  intro u
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  change ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure g.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure g.D,
    G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x
  filter_upwards [hG u] with t ht
  filter_upwards [ht] with x hx
  have heq := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (u.1 t)
  have hev : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x = (u.1 t).val.fst.val.snd x :=
    congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) heq
  exact hx.trans hev.symm

private theorem c28_physical_value_map_agrees {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) (u : g.X p) :
    F.valueMap g u = z.maps.P u := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_value_maps_unique (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) (F.valueMap g) z.maps.P
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_value_sections F g data b δ) z.sections.value_sections u

private theorem c28_physical_base_value {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) :
    z.base.maps.P z.base.objects.w = F.valueMap g z.lim.u := by
  have hn := c28_base_value_is_selected (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z
  have hp := c28_physical_value_map_agrees F g data b δ z z.lim.u
  exact hn.trans hp.symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_barriers {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ)) :
    ∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g z.lim.u y ∧
      F.valueMap g z.lim.u y ≤ 0 ∧ -(y.2 * ‖data.q‖) ≤ F.valueMap g z.lim.u y := by
  have hb := Wiener.Resolutivity.Obstacle.c28_regularized_carrier_barriers (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z
  have hp := Wiener.Resolutivity.Obstacle.c28_physical_base_value F g data b δ z
  filter_upwards [hb, Lp.ext_iff.mp hp] with y hy heq
  refine ⟨hy.1.trans_eq heq, heq.symm.le.trans hy.2.1, ?_⟩
  have h3 : -y.2 * ‖data.q‖ ≤ F.valueMap g z.lim.u y := hy.2.2.trans_eq heq
  exact (neg_mul y.2 ‖data.q‖).symm.le.trans h3

/-- The actual two physical solutions use the same background and delta. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_physical_regularized_order {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data1 data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (hq : data1.q = data2.q) (horder : ∀ y ∈ g.Q, data1.psi y ≤ data2.psi y)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (z1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data1 b δ))
    (z2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data2 b δ)) :
    ∀ᵐ y ∂g.μ, F.valueMap g z1.lim.u y ≤ F.valueMap g z2.lim.u y := by
  rcases data1 with ⟨q1, hq1, psi1, hs1, hc1, hsp1, hn1⟩
  rcases data2 with ⟨q2, hq2, psi2, hs2, hc2, hsp2, hn2⟩
  change q1 = q2 at hq
  cases hq
  let data1 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := ⟨q1, hq1, psi1, hs1, hc1, hsp1, hn1⟩
  let data2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := ⟨q1, hq2, psi2, hs2, hc2, hsp2, hn2⟩
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data1 b δ
  have hQ : MeasurableSet d.Q := by
    change MeasurableSet (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain g.center g.radius ×ˢ Set.Ioo 0 g.T)
    exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen g.center g.radius).measurableSet.prod measurableSet_Ioo
  have hAE : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y := by
    have hm : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
    rw [← hm]
    filter_upwards [ae_restrict_mem hQ] with y hy
    exact horder y hy
  have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_regsol_C18_order d psi2 hs2 hc2 hsp2 hn2 z1 z2 hAE
  have hp1 := Wiener.Resolutivity.Obstacle.c28_physical_base_value F g data1 b δ z1
  have hp2 := Wiener.Resolutivity.Obstacle.c28_physical_base_value F g data2 b δ z2
  filter_upwards [hb, Lp.ext_iff.mp hp1, Lp.ext_iff.mp hp2] with y hy heq1 heq2
  exact heq1.symm.le.trans (hy.trans heq2.le)

end Wiener.Resolutivity.Obstacle
end
