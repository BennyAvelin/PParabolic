/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.Analysis.LpDuality.InnerPairing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Measure.NullMeasurable
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Literal bounded spatial flux and reaction maps into the original gradient-norm dual. They implement the finite-density-to-dual step; no evolution or compactness assertion is made.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

private instance dualHolder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

/-- The actual scalar projection, continuous by Poincaré in the source norm.
-/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  ⟨PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear, PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap_apply (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap v = v.scalarLp := rfl

/-- The geometry-dependent reaction constant, fixed before the densities.
-/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) : ℝ :=
  ‖PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap (hn := hn) (p := p) (ho := ho) (hb := hb)‖

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant_nonneg : 0 ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb := norm_nonneg _

/-- The literal flux pairing composed with the original gradient projection.
-/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  (ContinuousLinearMap.precompR (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (PParabolic.Analysis.Internal.fluxLpPairing p)).flip PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap

/-- The scalar Hölder integral pairing composed with the original value projection.
-/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := by
  letI := p.holder_conjugate.symm
  exact (ContinuousLinearMap.precompR (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q)).flip
      PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual F v = ∫ x, inner ℝ (F x) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
  PParabolic.Analysis.Internal.fluxLpPairing_apply p F v.gradientLp

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual_apply (R : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual R v = ∫ x, R x * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  exact ContinuousLinearMap.lpPairing_eq_integral _ _ _

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_fluxDensity (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => inner ℝ (F x) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F) (Lp.memLp v.gradientLp)

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_reactionDensity (R : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => R x * v.scalarLp x) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact (Lp.memLp R).integrable_mul (Lp.memLp v.scalarLp)

private theorem reactionDensityToDual_apply_toValueLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual R v = ∫ x, R x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [v.toValueLp_ae hp] with x hx
  rw [hx]

private theorem integrable_reactionDensity_toValueLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => R x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  apply (PParabolic.FunctionSpaces.DirichletSpace.integrable_reactionDensity R v).congr
  filter_upwards [v.toValueLp_ae hp] with x hx
  rw [hx]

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

/-- Flux has operator norm at most one, also for the trivial Dirichlet space.
-/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_le :
    ‖PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)‖ ≤ 1 := by
  have hP : ‖PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure D) (n := n) p‖ ≤ 1 :=
    Wiener.DirichletSpace.norm_lpPairing_le_one _ p (innerSL ℝ) (norm_innerSL_le ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro v
  change ‖PParabolic.Analysis.Internal.fluxLpPairing p F v.gradientLp‖ ≤ ‖F‖ * ‖v‖
  calc
    _ ≤ ‖PParabolic.Analysis.Internal.fluxLpPairing p F‖ * ‖v.gradientLp‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 * ‖F‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      ((PParabolic.Analysis.Internal.fluxLpPairing p).le_of_opNorm_le hP F) (norm_nonneg _)
    _ = _ := by rw [one_mul]

/-- Reaction is bounded by the norm of the literal scalar projection.
-/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_reactionDensityToDual_le :
    ‖PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)‖ ≤
      PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q
  have hP : ‖P‖ ≤ 1 := Wiener.DirichletSpace.norm_lpPairing_le_one _ p _
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro R
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg R))
  intro v
  change ‖P R v.scalarLp‖ ≤ (‖PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap‖ * ‖R‖) * ‖v‖
  calc
    _ ≤ ‖P R‖ * ‖v.scalarLp‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 * ‖R‖) * (‖PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap‖ * ‖v‖) := mul_le_mul
      (P.le_of_opNorm_le hP R) (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.le_opNorm v)
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_apply_le
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ‖PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb) F‖ ≤ ‖F‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_le (norm_nonneg F)).trans_eq
      (one_mul _))

private theorem norm_reactionDensityToDual_apply_le (R : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ‖PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (ho := ho) (hb := hb) R‖ ≤
      PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * ‖R‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right PParabolic.FunctionSpaces.DirichletSpace.norm_reactionDensityToDual_le (norm_nonneg R))

end Wiener.DirichletSpace
end
