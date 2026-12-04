/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformOperator
public import PParabolic.Existence.Rothe.EulerUniformGradient
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Operator norm inputs for the Euler flux and capped penalty. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorDualNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorDualHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.norm_lpPairing_le_one {E F α : Type*}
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

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPValueNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤ ‖v‖ := by
  change ‖v.val.fst.val.fst‖ ≤ ‖v‖
  have h : ‖v.val.fst.val.fst‖ ≤ ‖v.val.fst‖ :=
    WithLp.norm_fst_le _ v.val.fst.val
  have he : ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  rw [he]
  linarith only [h, norm_nonneg v.val.snd]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPrecomposeNorm {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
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

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSpatialFluxMapNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : ‖PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d‖ ≤ 1 := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hP :
      ‖PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (n := n) p‖ ≤ 1 :=
    PParabolic.Existence.Internal.Existence.Rothe.norm_lpPairing_le_one _ p (innerSL ℝ) (norm_innerSL_le ℝ)
  have hG := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformGradientMap_pointwise d
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPrecomposeNorm d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p hD)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p hD)
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (n := n) p)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) hP hG
  exact h

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPenaltyMapNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
    let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ]
        StrongDual ℝ (PParabolic.MixedGraph p hD) :=
      (PParabolic.Existence.Internal.Existence.Rothe.eulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD)).comp
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing
          (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
    ‖P‖ ≤ 1 := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let R := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q
  have hR : ‖R‖ ≤ 1 :=
    PParabolic.Existence.Internal.Existence.Rothe.norm_lpPairing_le_one _ p _ (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hG := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPValueNorm d
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerUniformPrecomposeNorm (PParabolic.MixedGraph p hD)
    (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p hD)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p hD)
    inferInstance inferInstance inferInstance inferInstance
    R
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD) hR hG
  exact h

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformCombine {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ) (hH : 0 ≤ H)
    (hF : ‖F‖ ≤ 1) (hP : ‖P‖ ≤ 1) (f : V → X) (q : V → Y)
    (hf : ∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r))
    (hq : ∀ v, ‖q v‖ ≤ H) :
    ∀ v, ‖F (f v) + P (q v)‖ ≤ (K + H) * (1 + ‖v‖ ^ r) := by
  intro v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ 1 * (K * (1 + ‖v‖ ^ r)) + 1 * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add
        ((F.le_of_opNorm_le hF _).trans (by simpa only [one_mul] using hf v))
        ((P.le_of_opNorm_le hP _).trans
          (by simpa only [one_mul] using (hq v).trans hh))
    _ = _ := by ring

end Wiener.Existence.Rothe
end
