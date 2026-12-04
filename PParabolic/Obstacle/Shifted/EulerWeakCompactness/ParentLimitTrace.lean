/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentLimitDerivative
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentUniformTraceBound
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TraceOfWeakLimits
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

private theorem c11Parent_C7_trace_fields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U) :
    ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
    (∀ (w : d.V) (phi : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * phi t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv phi t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hC7
  exact ⟨hC7.1, hC7.2.1, hC7.2.2.1, hC7.2.2.2.1⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_fixed_limit_trace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (_hC10 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full d)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (_hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (_hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (_hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k))
    (_hC9 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d (epsilon k) (u k) (mu k) R)
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (hStep1Body : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body d u du xi mu R
      uLimit duLimit xiLimit muLimit sigma) :
    (∃ ULimit : ℝ → d.H,
    ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
      Tendsto (fun k => L (U (sigma k) t)) atTop (𝓝 (L (ULimit t))))) := by
  have hFields (k : ℕ) := Wiener.Resolutivity.Obstacle.c11Parent_C7_trace_fields d
    (epsilon k) (u k) (du k) (U k) (hC7 k)
  have hWeak := hStep1Body
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body at hWeak
  have hDerivative := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_fixed_limit_derivative d _hC10 epsilon hepsilon hepsilon_zero u du U xi mu R _hR _hXi _hMu hC7 _hC9 uLimit duLimit xiLimit muLimit sigma hStep1Body
  have hBoundExists := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_uniform_trace_bound d epsilon hepsilon hepsilon_zero
    u du U hC7
  let B : ℝ := Classical.choose hBoundExists
  have hBound := Classical.choose_spec hBoundExists
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_of_source_limits d (fun j => u (sigma j)) (fun j => du (sigma j))
    (fun j => U (sigma j)) uLimit duLimit B
    (fun j => (hFields (sigma j)).1) (fun j => (hFields (sigma j)).2.1)
    (fun j => (hFields (sigma j)).2.2.1) (fun j => (hFields (sigma j)).2.2.2)
    hWeak.2.1 hWeak.2.2.1 hDerivative (fun j => hBound (sigma j))

end Wiener.Resolutivity.Obstacle
end
