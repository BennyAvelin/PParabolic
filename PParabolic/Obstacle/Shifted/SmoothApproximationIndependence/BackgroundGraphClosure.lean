/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SourceGraphClosure
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.DegenerateCauchy
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SingularCauchy
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private theorem c26_sequence_stability_estimates {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) :
    let U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := fun k => (smooth (seq.fields k)).U
    let G : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u
    let E : ℕ × ℕ → ℝ := fun ij =>
      ‖PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.1).coefficient + G ij.2) -
        PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.1).coefficient -
        PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.2).coefficient + G ij.2) +
        PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.2).coefficient‖
    ∃ B C Z : ℝ, 0 ≤ B ∧ 0 < C ∧
      (∀ k, ‖(seq.fields k).coefficient‖ ≤ B) ∧ (∀ k, ‖G k‖ ≤ Z) ∧
      (∀ ij, ‖U ij.1 - U ij.2‖ ^ 2 +
        ‖G ij.1 - G ij.2‖ ^ (if p.val ≤ 2 then (2 : ℝ) else p.val) ≤
          C * E ij ^ (if p.val ≤ 2 then (2 : ℝ) else p.dual.val)) ∧
      Tendsto E (atTop ×ˢ atTop) (𝓝 0) := by
  by_cases hp : p.val ≤ 2
  · simp only [if_pos hp, Real.rpow_two]
    let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_singular_approximation_cauchy d r smooth pin (hp) a seq
    let B : ℝ := Classical.choose result
    have hAfterB := Classical.choose_spec result
    let C : ℝ := Classical.choose hAfterB
    have hBody := Classical.choose_spec hAfterB
    have hLimits := hBody.2.2.2.2.2.2.2
    let Ulim := Classical.choose hLimits
    have hAfterU := Classical.choose_spec hLimits
    let Glim := Classical.choose hAfterU
    have hLim := Classical.choose_spec hAfterU
    let Z : ℝ := Classical.choose hLim.2.2.2
    have hZ := Classical.choose_spec hLim.2.2.2
    exact ⟨B, C, Z, hBody.1, hBody.2.1, hBody.2.2.1, hZ,
      hBody.2.2.2.1, hBody.2.2.2.2.1⟩
  · simp only [if_neg hp]
    let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_approximation_cauchy d r smooth pin (lt_of_not_ge hp) a seq
    let B : ℝ := Classical.choose result
    have hAfterB := Classical.choose_spec result
    let C : ℝ := Classical.choose hAfterB
    have hBody := Classical.choose_spec hAfterB
    have hLimits := hBody.2.2.2.2.2.2.2
    let Ulim := Classical.choose hLimits
    have hAfterU := Classical.choose_spec hLimits
    let Glim := Classical.choose hAfterU
    have hLim := Classical.choose_spec hAfterU
    let Z : ℝ := Classical.choose hLim.2.2.2
    have hZ := Classical.choose_spec hLim.2.2.2
    exact ⟨B, C, Z, hBody.1, hBody.2.1, hBody.2.2.1, hZ,
      hBody.2.2.2.1, hBody.2.2.2.2.1⟩

/-- For the actual canonical smooth-background family, the
comparison estimates give Cauchy convergence, and closedness in source-X
identifies the zero trace, coherent gradient, continuous path and initial value. -/
private theorem c26_step2_background_source_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) :
    let U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := fun k => (smooth (seq.fields k)).U
    let G : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u
    let E : ℕ × ℕ → ℝ := fun ij =>
      ‖PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.1).coefficient + G ij.2) -
        PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.1).coefficient -
        PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.2).coefficient + G ij.2) +
        PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.2).coefficient‖
    ∃ B C Z : ℝ, 0 ≤ B ∧ 0 < C ∧
      (∀ k, ‖(seq.fields k).coefficient‖ ≤ B) ∧ (∀ k, ‖G k‖ ≤ Z) ∧
      (∀ ij, ‖U ij.1 - U ij.2‖ ^ 2 +
        ‖G ij.1 - G ij.2‖ ^ (if p.val ≤ 2 then (2 : ℝ) else p.val) ≤
          C * E ij ^ (if p.val ≤ 2 then (2 : ℝ) else p.dual.val)) ∧
      Tendsto E (atTop ×ˢ atTop) (𝓝 0) ∧
      CauchySeq U ∧ CauchySeq G ∧
      ∃ w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d,
        Tendsto (fun k => (smooth (seq.fields k)).u) atTop (𝓝 w.u) ∧
        Tendsto U atTop (𝓝 w.U) ∧ Tendsto G atTop (𝓝 (w.G w.u)) ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d w.u w.U ∧
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity d (w.U, w.G w.u) ∧
        w.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          w.G w.u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.u.1 t) x) := by
  let result := c26_sequence_stability_estimates d r smooth pin a seq
  let B : ℝ := Classical.choose result
  have hAfterB := Classical.choose_spec result
  let C : ℝ := Classical.choose hAfterB
  have hAfterC := Classical.choose_spec hAfterB
  let Z : ℝ := Classical.choose hAfterC
  have hEst := Classical.choose_spec hAfterC
  let cauchyResult := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_approximation_cauchy_limits d r smooth pin a seq
  let out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose cauchyResult.2.2
  have hLimits :
      Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 out.1) ∧
      Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
        atTop (𝓝 out.2) ∧ out.1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 :=
    Classical.choose_spec cauchyResult.2.2
  let s : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d := fun k => smooth (seq.fields k)
  have hClosure := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_smooth_sequence_source_graph_closure d s
    (fun k => (pin (seq.fields k)).1) (fun k => (pin (seq.fields k)).2.1)
    out.1 out.2 hLimits.1 hLimits.2.1
  let u : d.X := Classical.choose hClosure
  have hAfterU := Classical.choose_spec hClosure
  let grad : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d := Classical.choose hAfterU
  have hIdent :
      Tendsto (fun k => (smooth (seq.fields k)).u) atTop (𝓝 u) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d grad ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u out.1 ∧
      grad u = out.2 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        grad u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :=
    Classical.choose_spec hAfterU
  clear_value grad u out
  let w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d := ⟨u, out.1, grad⟩
  have hGrad : Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
      atTop (𝓝 (grad u)) :=
    Eq.mpr (congrArg
      (fun L : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
        Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
          atTop (𝓝 L)) hIdent.2.2.2.1) hLimits.2.1
  have hRegular : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity d (w.U, w.G w.u) :=
    ⟨⟨u, grad, hIdent.2.1, hIdent.2.2.1, rfl⟩, hLimits.2.2⟩
  exact ⟨B, C, Z, hEst.1, hEst.2.1, hEst.2.2.1, hEst.2.2.2.1,
    hEst.2.2.2.2.1, hEst.2.2.2.2.2, cauchyResult.1, cauchyResult.2.1,
    w, hIdent.1, hLimits.1, hGrad, hIdent.2.1, hIdent.2.2.1,
    hRegular, hLimits.2.2, hIdent.2.2.2.2⟩

/-- The source limit witness for any given approximation. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_approximation_source_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) :
    ∃ w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d,
      Tendsto (fun k => (smooth (seq.fields k)).u) atTop (𝓝 w.u) ∧
      Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 w.U) ∧
      Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
        atTop (𝓝 (w.G w.u)) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d w.u w.U ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity d (w.U, w.G w.u) ∧
      w.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        w.G w.u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.u.1 t) x) := by
  let result := Wiener.Resolutivity.Obstacle.c26_step2_background_source_closure d r smooth pin a seq
  let B : ℝ := Classical.choose result
  have hAfterB := Classical.choose_spec result
  let C : ℝ := Classical.choose hAfterB
  have hAfterC := Classical.choose_spec hAfterB
  let Z : ℝ := Classical.choose hAfterC
  have hBody := Classical.choose_spec hAfterC
  exact hBody.2.2.2.2.2.2.2.2

end Wiener.Resolutivity.Obstacle
end
