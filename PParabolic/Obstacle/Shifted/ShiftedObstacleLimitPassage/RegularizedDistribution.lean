/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedEquation
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.Reaction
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
open MeasureTheory Filter Set Wiener
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c29RD_scalar {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h m : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (_hm : Integrable m μ)
    (he : -(∫ y, f y ∂μ) + (∫ y, g y ∂μ) = (∫ y, h y ∂μ) + ∫ y, m y ∂μ) :
    Integrable (fun y => -f y + g y - h y) μ ∧
      (∫ y, -f y + g y - h y ∂μ) = ∫ y, m y ∂μ := by
  have hi := integral_sub (hf.neg.add hg) hh
  have ha := integral_add hf.neg hg
  have hn := integral_neg (μ := μ) f
  simp only [Pi.add_apply,Pi.neg_apply] at hi ha hn
  refine ⟨(hf.neg.add hg).sub hh,?_⟩
  linarith only [hi,ha,hn,he]

private theorem c29RD_q_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
    ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact Lp.memLp d.q

/-- For every regularized solution and compactly supported smooth spacetime
test, the residual is integrable and its integral equals the reaction pairing. -/
private theorem c29_regsol_test_residual_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
    Integrable (fun y => -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ y, -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = ∫ y, z.lim.mu y * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ := hfinite
  have ht : MemLp φ.val 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  have hq := (c29RD_q_memLp d).integrable_mul ht
  have hm := (Lp.memLp z.lim.mu).integrable_mul ht
  have hE := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_joint_equation d z φ
  have hsplit : (∫ y, (d.q y + z.lim.mu y) * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, d.q y * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      ∫ y, z.lim.mu y * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    calc
      _ = ∫ y, d.q y * φ.val y + z.lim.mu y * φ.val y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun _ => add_mul _ _ _)
      _ = _ := integral_add hq hm
  have h := c29RD_scalar (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (fun y => z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y))
    (fun y => d.q y * φ.val y) (fun y => z.lim.mu y * φ.val y)
    hE.2.1 hE.2.2.1 hq hm (hE.2.2.2.2.trans hsplit)
  simpa only [neg_mul] using h

/-- Assuming `hφ` makes the test nonnegative, the residual is integrable and its
integral is nonnegative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_test_inequality {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q)
    (hφ : ∀ y, 0 ≤ φ.val y) :
    Integrable (fun y => -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    0 ≤ ∫ y, -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have h := Wiener.Resolutivity.Obstacle.c29_regsol_test_residual_identity d z φ
  have hmu := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d z).2.2.2.2.2.1
  refine ⟨h.1,?_⟩
  rw [h.2]
  apply integral_nonneg_of_ae
  exact hmu.mono (fun y hy => mul_nonneg hy.1 (hφ y))

private theorem c29RD_off_support {n : ℕ}
    (u q φ : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport φ) :
    -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
      inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) - q y * φ y = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hy
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hd,zero_apply]
  have hφ := image_eq_zero_of_notMem_tsupport hy
  simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hd,zero_apply,hg,hφ,
    inner_zero_right,mul_zero,zero_add,sub_zero]

/-- Assuming `hO` places `O` inside the cylinder, `hM` gives
`d.T * ‖d.q‖ < M`, and `hconst` makes the obstacle equal to `-M` on `O`, the
residual integral vanishes for every smooth test supported in `O`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_test_equality_on {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (O : Set (PParabolic.Space n × ℝ)) (_hOopen : IsOpen O) (hO : O ⊆ d.Q)
    (M : ℝ) (hM : d.T * ‖d.q‖ < M) (hconst : ∀ y ∈ O, d.psiExtension y = -M)
    (φ : PParabolic.Analysis.smoothTestSubmodule O) :
    Integrable (fun y => -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y)
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict O) ∧
    (∫ y, -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y
      ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict O) = 0 := by
  let φQ : PParabolic.Analysis.smoothTestSubmodule d.Q :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hO⟩
  have hid := Wiener.Resolutivity.Obstacle.c29_regsol_test_residual_identity d z φQ
  have hz := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_strict_separation d z O hO M hM hconst).2.2.2
  have hm : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z.lim.mu y * φ.val y = 0 := by
    filter_upwards [hz] with y hy
    by_cases hyO : y ∈ O
    · rw [hy hyO,zero_mul]
    · have hzero : φ.val y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs => hyO (φ.property.2.2 hs))
      rw [hzero,mul_zero]
  let f : PParabolic.Space n × ℝ → ℝ := fun y =>
    -z.maps.P z.lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) - d.q y * φ.val y
  have hf : Integrable f (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hid.1
  have hzero : (∫ y, f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = 0 :=
    hid.2.trans (integral_eq_zero_of_ae hm)
  have ho : (∫ y, f y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict O) =
      ∫ y, f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact Wiener.Resolutivity.Obstacle.c29RD_off_support (z.maps.P z.lim.u) d.q φ.val
      (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z.maps.G z.lim.u y))
      (fun hs => hy (φ.property.2.2 hs))
  exact ⟨hf.mono_measure Measure.restrict_le_self,ho.trans hzero⟩

end Wiener.Resolutivity.Obstacle
end
