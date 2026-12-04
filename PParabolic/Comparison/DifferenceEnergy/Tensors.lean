/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
public import PParabolic.Comparison.DifferenceEnergy.PositiveTime
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

local instance _root_.PParabolic.Comparison.Internal.tensorGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
  inferInstance
local instance _root_.PParabolic.Comparison.Internal.tensorGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
  inferInstance

/-- Scalar tensors on an arbitrary normed real space. -/
@[expose] def _root_.PParabolic.Comparison.Internal.scalarTimeTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PParabolic.Exponent) (b T : ℝ) : E →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
        Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip.compLpL₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

/-- Literal scalar-in-time times spatial-graph tensor as a continuous bilinear map. -/
@[expose] def _root_.PParabolic.Comparison.Internal.graphTimeTensor {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (b T : ℝ) :
    PParabolic.Comparison.Internal.zeroTraceL2Graph p hD →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
        Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  exact @PParabolic.Comparison.Internal.scalarTimeTensor (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) inferInstance inferInstance p b T

/-- The actual scalar class of a smooth compact time function. -/
@[expose] def _root_.PParabolic.Comparison.Internal.smoothTimeClass (p : PParabolic.Exponent) (b T : ℝ) (a : ℝ → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hc : HasCompactSupport a) :
    Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
    ((ha.continuous.memLp_of_hasCompactSupport hc).restrict (Ioo b T))).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => a t.val)

/-- Products of the actual positive factors are genuine joint compact smooth tests. -/
private theorem positive_tensor_joint_test {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (psi : PParabolic.Space n → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) psi) (hcp : HasCompactSupport psi)
    (hsp : tsupport psi ⊆ D) (hp0 : ∀ x, 0 ≤ psi x)
    (theta : ℝ → ℝ) (ht : ContDiff ℝ (⊤ : ℕ∞) theta) (hct : HasCompactSupport theta)
    (hst : tsupport theta ⊆ Ioo b T) (ht0 : ∀ t, 0 ≤ theta t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : PParabolic.Space n × ℝ => theta y.2*psi y.1) ∧
      HasCompactSupport (fun y : PParabolic.Space n × ℝ => theta y.2*psi y.1) ∧
      tsupport (fun y : PParabolic.Space n × ℝ => theta y.2*psi y.1) ⊆ D ×ˢ Ioo b T ∧
      ∀ y : PParabolic.Space n × ℝ, 0 ≤ theta y.2*psi y.1 := by
  have hs : Function.support (fun y : PParabolic.Space n × ℝ => theta y.2*psi y.1) ⊆
      tsupport psi ×ˢ tsupport theta := by
    intro y hy
    exact ⟨subset_tsupport psi (Function.mem_support.mpr (right_ne_zero_of_mul hy)),
      subset_tsupport theta (Function.mem_support.mpr (left_ne_zero_of_mul hy))⟩
  have hts := closure_minimal hs (isClosed_closure.prod isClosed_closure)
  exact ⟨(ht.comp contDiff_snd).mul (hp.comp contDiff_fst),
    (hcp.prod hct).of_isClosed_subset isClosed_closure hts,
    hts.trans (prod_mono hsp hst),fun y => mul_nonneg (ht0 y.2) (hp0 y.1)⟩

/-- Actual representatives of generic scalar tensors. -/
theorem _root_.PParabolic.Comparison.Internal.scalarTimeTensor_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PParabolic.Exponent) (b T : ℝ) (v : E)
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.Comparison.Internal.scalarTimeTensor p b T v (ha.toLp a) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun t => a t • v := by
  let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have he := (B v).coeFn_compLp (ha.toLp a)
  filter_upwards [he,ha.coeFn_toLp] with t ht hat
  change (B v).compLp (ha.toLp a) t = a t • v
  rw [ht,hat]
  rfl

end Wiener
