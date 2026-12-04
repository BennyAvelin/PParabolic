/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.EquationBridge
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentPath
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentSourceDerivative
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

private theorem c11ParentC10_sum_bound (s a b x m C s' x' m' : ℝ)
    (hs : s' = s) (hx : x' = x) (hm : m' = m)
    (h : s + a + b + x + m ≤ C) : s' + a + b + x' + m' ≤ C := by
  rw [hs, hx, hm]
  exact h

private theorem c11ParentC10_beta_eq {α : Type*} (epsilon : ℝ)
    (h₀ h₁ : α → ℝ) (y : α) (s₀ s₁ : ℝ)
    (hh : h₀ y = h₁ y) (hs : s₀ = s₁) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h₀ y s₀ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h₁ y s₁ :=
  congrArg₂ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon) hh hs

private theorem c11ParentC10_C7Trace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U) :
    ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hC7
  exact ⟨hC7.1, hC7.2.1, hC7.2.2.1⟩

private theorem c11ParentC10_path_statement_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (J : ℝ → d.H)
    (V : ContinuousMap (Set.Icc (0 : ℝ) d.T) d.H) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_representative_statement d J V =
      (J =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
        V (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full_of_source_data {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full d := by
  let C := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_uniform_penalty_estimates d)
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full
  refine ⟨C, ?_⟩
  intro epsilon he he1 u du U xi mu hC7 hXi hMu
  have hTrace := Wiener.Resolutivity.Obstacle.c11ParentC10_C7Trace d epsilon u du U hC7
  have hCont := hTrace.1
  have hzero := hTrace.2.1
  have hRep := hTrace.2.2
  let h := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  let F := Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hRawEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentC10RawEquation_of_C7 d epsilon he u du U h F hC7
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_penalty_coefficient d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_q_representative d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_penalty_value_sections d)
  let UPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_of_continuous d U hCont
  have hUPathZero := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_zero d U hCont hzero
  have hUPathRepFolded := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_representative d U
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u)
    UPath (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_value d U hCont t) hRep
  have hUPathRep := Eq.mp (Wiener.Resolutivity.Obstacle.c11ParentC10_path_statement_eq d
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u) UPath)
    hUPathRepFolded
  have hEstimate :=
    (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_uniform_penalty_estimates d)).2
      epsilon he he1 u du UPath hUPathZero hUPathRep
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_derivative d epsilon u du U hC7) hRawEquation
  let muC := Classical.choose hEstimate
  have hEstimateFields := Classical.choose_spec hEstimate
  have hmuC := hEstimateFields.1
  have hBoundC := hEstimateFields.2
  have hGradId := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d) u
  have hXiEq : xi = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u := by
    apply Lp.ext
    filter_upwards [hXi, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u, Lp.ext_iff.mp hGradId]
      with y hxi hf hg
    exact hxi.trans ((congrArg (fun z => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) hg).trans hf.symm)
  have hValueAE := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections d u
    (F.toLinearMap.toFun u) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_penalty_value_sections d u) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d u)
  have hMuEq : muC = mu := by
    apply Lp.ext
    filter_upwards [hmuC, hMu, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_penalty_coefficient d, hValueAE]
      with y hc hm hh hu
    have hh' : h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := hh
    have hBeta := Wiener.Resolutivity.Obstacle.c11ParentC10_beta_eq epsilon h
      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      ((F.toLinearMap.toFun u) y - d.psiExtension y)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) hh'
      (congrArg (fun z : ℝ => z - d.psiExtension y) hu)
    exact hc.trans ((congrArg (fun z : ℝ => -z) hBeta).trans hm.symm)
  exact Wiener.Resolutivity.Obstacle.c11ParentC10_sum_bound
    ‖UPath‖ ‖u‖ ‖du‖ ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ‖muC‖ C
    (⨆ t : Set.Icc (0 : ℝ) d.T, ‖U t.1‖) ‖xi‖ ‖mu‖
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_norm d U hCont).symm
    (congrArg (fun z : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => ‖z‖) hXiEq)
    (congrArg (fun z : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => ‖z‖) hMuEq.symm)
    hBoundC

end Wiener.Resolutivity.Obstacle
end
