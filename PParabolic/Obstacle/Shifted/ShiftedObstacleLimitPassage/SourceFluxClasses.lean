/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedFluxLimits
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private theorem c29_source_flux_ae {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (G : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
    let Z : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
    Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val (fun x => a.coefficient x) y (G y) := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
  have hz := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).coeFn_toLp
  filter_upwards [hz, a.memLp.coeFn_toLp] with y hy ha
  exact hy.trans (congrArg (fun v : PParabolic.HilbertVec n =>
    PParabolic.Equation.Internal.regularizedFlux p δ.val (v + G y) - PParabolic.Equation.Internal.regularizedFlux p δ.val v) ha.symm)

/-- For a physical source background, the regularized flux class agrees almost
everywhere with its raw representatives and satisfies the stated regularization error bound. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_regularized_flux_class {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (G : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
    let Z : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
    (Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y)) ∧
    (Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val (fun x => a.coefficient x) y (G y)) ∧
    ‖Z - PParabolic.Obstacle.Internal.shiftedFluxLp p a.coefficient G‖ ≤
      2 * (2 : ℝ) ^ (2 - p.val) * g.μ.real Set.univ ^ (1 / p.conjugate) *
        (δ.val : ℝ) ^ (p.val - 1) := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure g.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure g.μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
    infer_instance
  let Z : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
  have hz : Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d G).coeFn_toLp
  have ha : Z =ᵐ[g.μ] fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val (fun x => a.coefficient x) y (G y) :=
    Wiener.Resolutivity.Obstacle.c29_source_flux_ae p g data a δ G
  exact ⟨hz, ha, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_shifted_flux_error p hp g.dim_pos a.coefficient G δ.val Z ha).2⟩

/-- A difference of two actual Lp classes has exactly the raw difference norm. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_norm_raw_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] (p : PParabolic.Exponent) (f g : Lp E p.q μ) :
    (eLpNorm (fun y => f y - g y) p.q μ).toReal = ‖f-g‖ := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub f g)).symm

/-- The two source raw flux representatives have exactly the norm of the
crossed-error class; both factors use the same given joint gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_crossed_flux_norm {n : ℕ} (p : PParabolic.Exponent)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (G : Lp (PParabolic.HilbertVec n) p.q g.μ) :
    let da := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
    let db := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
    let ZA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp da G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
    let ZB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp db G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G y))
    (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y) -
      PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G y)) p.dual.q g.μ).toReal = ‖ZA-ZB‖ := by
  let da := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ
  let db := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  let ZA : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp da G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y))
  let ZB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp db G).toLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G y))
  have hza := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp da G).coeFn_toLp
  have hzb := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp db G).coeFn_toLp
  have hae : (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val a.field y (G y) -
      PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (G y)) =ᵐ[g.μ] (ZA-ZB : Lp (PParabolic.HilbertVec n) p.dual.q g.μ) := by
    filter_upwards [hza, hzb, Lp.coeFn_sub ZA ZB] with y ha hb hs
    simp only [Pi.sub_apply] at hs
    exact (congrArg₂ (fun x z : PParabolic.HilbertVec n => x-z) ha hb).symm.trans hs.symm
  exact (congrArg ENNReal.toReal (eLpNorm_congr_ae hae)).trans (Lp.norm_def _).symm

end Wiener.Resolutivity.Obstacle
end
