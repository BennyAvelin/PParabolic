/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerUniformOperator
import PParabolic.Obstacle.Shifted.EulerUniformGradient
import PParabolic.Obstacle.Shifted.EulerUniformFlux
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformOperatorGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformOperatorGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformOperatorDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformOperatorDualNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformOperatorCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

private instance eulerUniformOperatorDualHolder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

private theorem norm_lpPairing_le_one {E F α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) (B : E →L[ℝ] F →L[ℝ] ℝ) (hB : ‖B‖ ≤ 1) :
    ‖B.lpPairing μ p.dual.q p.q‖ ≤ 1 := by
  let H := B.holderL μ p.dual.q p.q 1
  have hH : ‖H‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le B).trans hB
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hI : ‖I‖ ≤ 1 := L1.norm_Integral_le_one
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖I (H f g)‖ ≤ (1 * ‖f‖) * ‖g‖
  calc
    _ ≤ 1 * ‖H f g‖ := I.le_of_opNorm_le hI _
    _ ≤ 1 * ((1 * ‖f‖) * ‖g‖) := mul_le_mul_of_nonneg_left
      ((H f).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right
        (H.le_of_opNorm_le hH f) (norm_nonneg g))) zero_le_one
    _ = _ := one_mul _

private theorem eulerUniformPValueNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤ ‖v‖ := by
  change ‖v.val.fst.val.fst‖ ≤ ‖v‖
  have h : ‖v.val.fst.val.fst‖ ≤ ‖v.val.fst‖ := WithLp.norm_fst_le _ v.val.fst.val
  have he : ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  rw [he]
  linarith only [h, norm_nonneg v.val.snd]

private theorem eulerUniformPrecomposeNorm {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] StrongDual ℝ Y) (G : V →L[ℝ] Y)
    (hB : ‖B‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ ‖v‖) :
    ‖((ContinuousLinearMap.compL ℝ V Y ℝ).flip G).comp B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro v
  change ‖B x (G v)‖ ≤ ‖x‖ * ‖v‖
  calc
    _ ≤ ‖B x‖ * ‖G v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 * ‖x‖) * ‖v‖ := mul_le_mul (B.le_of_opNorm_le hB x)
      (hG v) (norm_nonneg _) (by positivity)
    _ = _ := by rw [one_mul]


private theorem eulerUniformSpatialFluxMapNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d‖ ≤ 1 := by
  let : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
  let : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  have hP : ‖PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (n := n) p‖ ≤ 1 :=
    norm_lpPairing_le_one _ p (innerSL ℝ) (norm_innerSL_le ℝ)
  have hG := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGradientMap_pointwise d
  have h := eulerUniformPrecomposeNorm (PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (n := n) p)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hP hG
  exact h

private theorem eulerUniformPenaltyMapNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))).comp
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
    ‖P‖ ≤ 1 := by
  let : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
  let : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let R := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q
  have hR : ‖R‖ ≤ 1 := norm_lpPairing_le_one _ p _ (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hG := eulerUniformPValueNorm d
  have h := eulerUniformPrecomposeNorm R (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hR hG
  exact h

private theorem eulerUniformCombine {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ) (hH : 0 ≤ H)
    (hF : ‖F‖ ≤ 1) (hP : ‖P‖ ≤ 1) (f : V → X) (q : V → Y)
    (hf : ∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) (hq : ∀ v, ‖q v‖ ≤ H) :
    ∀ v, ‖F (f v) + P (q v)‖ ≤ (K + H) * (1 + ‖v‖ ^ r) := by
  intro v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ 1 * (K * (1 + ‖v‖ ^ r)) + 1 * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add ((F.le_of_opNorm_le hF _).trans (by simpa only [one_mul] using hf v))
        ((P.le_of_opNorm_le hP _).trans (by simpa only [one_mul] using (hq v).trans hh))
    _ = _ := by ring

/-- The flux-plus-penalty operator has a growth constant fixed before the data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformCommonOperatorGrowth {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta H : ℝ) (hA : 0 ≤ A)
    (hDelta : 0 ≤ Delta) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta → ∀ (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
      (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.aExtension (x,t)‖ ≤ A) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H) →
      ∀ v : d.V, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤
        M * (1 + ‖v‖ ^ (p.val - 1)) := by
  obtain ⟨K, hK, hflux⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceFluxGrowth p center radius A Delta hA hDelta
  let H0 := H * (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ ^ (1 / p.dual.val)
  have hH0 : 0 ≤ H0 := by positivity
  refine ⟨K + H0, add_nonneg hK hH0, ?_⟩
  intro d hc hr hdel epsilon he t ht ha hh v
  let : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
  let : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))).comp
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d
  have hf : ‖F‖ ≤ 1 := Wiener.Resolutivity.Obstacle.eulerUniformSpatialFluxMapNorm d
  have hp : ‖P‖ ≤ 1 := Wiener.Resolutivity.Obstacle.eulerUniformPenaltyMapNorm d
  have hpen : ∀ w, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht w‖ ≤ H0 := by
    intro w
    have h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht H hH hh w
    have hmu : PParabolic.FunctionSpaces.spatialMeasure d.D = PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
      change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) = _
      rw [hc, hr]
    simpa only [H0, hmu] using h
  have hflux' := hflux d hc hr hdel t ht ha
  have hcombine := @Wiener.Resolutivity.Obstacle.eulerUniformCombine d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) inferInstance inferInstance
    inferInstance inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    F P (p.val - 1) K H0 hH0 hf hp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht)
    hflux' hpen v
  change ‖F (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v) + P (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v)‖ ≤ _
  exact hcombine


end Wiener.Resolutivity.Obstacle
end
