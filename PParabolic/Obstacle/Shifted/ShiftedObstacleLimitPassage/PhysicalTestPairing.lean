/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceTimePairing
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.TimeProduct
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedEquation
import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Equation.Weak.Basic.Integrability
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
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c29_regsol_limit_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    z.lim.U t = z.ULimit t.val := by
  have h₁ := z.selected.base.objects_are_c11_limits
  have h₂ := z.selected.base_c11Limits
  have hobj : z.selected.base.objects =
      (⟨z.lim.u, z.lim.du, z.lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
    h₁.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
      (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) h₂)
  have hu : z.selected.base.objects.U t = z.lim.U t :=
    congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.U t) hobj
  exact hu.symm.trans (z.selected.base_path t)

private theorem c29_path_identification {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) z = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a δ z := by
  apply ContinuousMap.ext
  intro t
  exact (c29_regsol_limit_path (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data a δ) z t).symm

private theorem c29PT_scalar_formula {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (fun y => -f y + g y - h y) μ ∧
    (∫ y, -f y + g y - h y ∂μ) = -(∫ y, f y ∂μ) + (∫ y, g y ∂μ) - ∫ y, h y ∂μ := by
  have h1 := integral_sub (hf.neg.add hg) hh
  have h2 := integral_add hf.neg hg
  have h3 := integral_neg (μ := μ) f
  simp only [Pi.add_apply,Pi.neg_apply] at h1 h2 h3
  refine ⟨(hf.neg.add hg).sub hh,?_⟩
  linarith only [h1,h2,h3]

/-- The measure on the source cylinder equals the product measure. -/
private theorem c29_source_measure_eq {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    volume.restrict g.Q = g.μ := by
  change volume.restrict (g.D ×ˢ Ioo 0 g.T) =
    (PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T)
  rw [PParabolic.FunctionSpaces.spatialMeasure,PParabolic.FunctionSpaces.timeMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_measure_finite {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) :
    IsFiniteMeasure g.μ := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure g.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_domain_bounded g).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure g.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure g.D).prod (PParabolic.FunctionSpaces.timeMeasure g.T))
  infer_instance

/-- The source `q` has an integrable pairing with every smooth test. -/
private theorem c29_source_q_test_integrable {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    Integrable (fun y => data.q y * φ.val y) g.μ := by
  let _ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_measure_finite g
  have hq : MemLp (data.q : PParabolic.Space n × ℝ → ℝ) ∞ g.μ := by
    rw [← c29_source_measure_eq g]
    exact Lp.memLp data.q
  have ht : MemLp φ.val 1 g.μ :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  exact hq.integrable_mul ht

/-- For the specified limit `w`, the source residual is integrable against each
smooth test and has the stated decomposition into time, flux, and source terms. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_distribution_formula {n : ℕ} (p : PParabolic.Exponent) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    let w := F.limit g data a
    Integrable (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val) g.μ ∧
    (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ.val y ∂g.μ) =
      -(∫ y, F.valueMap g w.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ) +
      (∫ y, inner ℝ (PParabolic.Obstacle.Internal.shiftedFluxLp p a (w.G w.u) y)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ) -
      ∫ y, data.q y * φ.val y ∂g.μ := by
  let _ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_measure_finite g
  have ht := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_product_integrable p g (F.valueMap g) (F.limit g data a).u φ
  have hg := PParabolic.Analysis.Internal.integrable_dual_inner p
    (Lp.memLp (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data a).G (F.limit g data a).u)))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q g.μ)
  have hq := Wiener.Resolutivity.Obstacle.c29_source_q_test_integrable g data φ
  have h := Wiener.Resolutivity.Obstacle.c29PT_scalar_formula g.μ
    (fun y => F.valueMap g (F.limit g data a).u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
    (fun y => inner ℝ (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data a).G (F.limit g data a).u) y)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y))
    (fun y => data.q y * φ.val y) ht hg hq
  change Integrable (fun y => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a
    (F.limit g data a) φ.val y) g.μ ∧ _
  dsimp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution]
  simpa only [neg_mul] using h

/-- Assuming `hQd` identifies the derivative of `Q` with the test's time
derivative, the product-space pairing with the regularized solution equals the
time pairing with its path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_time_product_identity {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ))
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) (Q : ℝ → PParabolic.FunctionSpaces.ValueLp g.D)
    (hQd : ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp g.D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure g.D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) :
    Integrable (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) g.μ ∧
    (∫ y, z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (deriv Q τ.val)
        ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ z).interior τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  let φd : PParabolic.Analysis.smoothTestSubmodule d.Q := φ
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_time_product_identity d z φd Q hQd
  have he := congrArg (fun U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T =>
    ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (deriv Q τ.val) (U.interior τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T)
    (Wiener.Resolutivity.Obstacle.c29_path_identification g data b δ z)
  exact ⟨h.1,h.2.trans he⟩

/-- For each admissible regularization parameter, the residual against a smooth
test is integrable and decomposes into time, flux, and source pairings. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_distribution_formula {n : ℕ} {p : PParabolic.Exponent}
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ))
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    Integrable (fun y => -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - data.q y * φ.val y) g.μ ∧
    (∫ y, -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - data.q y * φ.val y ∂g.μ) =
      -(∫ y, z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂g.μ) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂g.μ) -
      ∫ y, data.q y * φ.val y ∂g.μ := by
  let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
  let φd : PParabolic.Analysis.smoothTestSubmodule d.Q := φ
  have he := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_joint_equation d z φd
  have hq := Wiener.Resolutivity.Obstacle.c29_source_q_test_integrable g data φ
  have h := Wiener.Resolutivity.Obstacle.c29PT_scalar_formula g.μ
    (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ.val b.field y (z.maps.G z.lim.u y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y))
    (fun y => data.q y * φ.val y) he.2.1 he.2.2.1 hq
  simpa only [neg_mul] using h

end Wiener.Resolutivity.Obstacle
end
