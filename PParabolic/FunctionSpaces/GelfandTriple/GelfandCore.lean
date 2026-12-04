/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.EnergyDiagonal
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


@[expose] public section

noncomputable section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Pull back the literal real L² inner product along the actual value map.
The definition acts on the whole H carrier and makes no choice of a dual witness. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  ((ContinuousLinearMap.compL ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (PParabolic.FunctionSpaces.ValueLp D) ℝ).flip
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp)).comp (innerSL ℝ)

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (q : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp q v = inner ℝ q ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) := rfl

/-- The bound uses the norm of J in the actual source gradient norm. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_hToDual_apply_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp q‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp‖ * ‖q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖inner ℝ q ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))‖ ≤ _
  calc
    _ ≤ ‖q‖ * ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp v‖ := norm_inner_le_norm _ _
    _ ≤ ‖q‖ * (‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- A uniform operator bound, including the case of trivial H. -/
private theorem norm_hToDual_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (PParabolic.FunctionSpaces.DirichletSpace.norm_hToDual_apply_le hp)

/-- Actual density of J separates all L² data; no density premise is supplied. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.hToDual_injective
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    Function.Injective (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp) := by
  intro q₁ q₂ he
  apply (innerSL_inj (𝕜 := ℝ)).mp
  apply ContinuousLinearMap.ext
  have hforms := (PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap
    (hn := hn) (ho := ho) (hb := hb) hp).equalizer
    (innerSL ℝ q₁).continuous (innerSL ℝ q₂).continuous
    (funext fun v => congrArg (fun d : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) => d v) he)
  exact congrFun hforms

end Wiener.DirichletSpace
end
