/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.WeakDual
public import PParabolic.Regularity.Singular.Extinction.TimeCalculus
import PParabolic.Equation.Scaling.Definitions
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The explicit torsion tensor satisfies its literal forced weak equation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

private theorem pFlux_smul_nonneg {n : ℕ} (p : PParabolic.Exponent) {B : ℝ} (hB : 0 ≤ B)
    (g : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (B • g) = B ^ (p.val - 1) • PParabolic.Equation.pFlux p g := by
  rcases eq_or_lt_of_le hB with h | h
  · subst B
    rw [zero_smul, PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne', zero_smul]
  · exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p h g

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_tensor_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R R₁ : ℝ) (hR : 0 < R) (hR₁ : R < R₁) (M B : ℝ) (hB : 0 ≤ B)
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall R)) :
    ((-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p / M) * B ^ (p.val - 1)) • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue p R R₁)) w +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((B • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass p hp2 R R₁ hR hR₁).val.snd x))
          (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      ∫ x, (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B ^ (p.val - 1) * (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x / M)) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
  let D := PParabolic.euclideanBall (n := n) R
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top⟩
  have hI : Integrable ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp))).integrable (by norm_num)
  have hIF : Integrable (fun x => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x))
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_memLp p R R₁ 2).integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)))
  have hF : inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue p R R₁) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) =
      ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae (n := n) p R R₁] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hscalar : (∫ x, w.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    integral_congr_ae (w.toValueLp_ae hp).symm
  have hflux : (∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((B • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass p hp2 R R₁ hR hR₁).val.snd x))
      (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      B ^ (p.val - 1) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * ∫ x, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    calc
      _ = ∫ x, B ^ (p.val - 1) * inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x))
          (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul B (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass p hp2 R R₁ hR hR₁).val.snd,
          PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass_gradient_ae p hp2 R R₁ hR hR₁] with x hx hg
        change inner ℝ (PParabolic.Equation.pFlux p ((B • (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass p hp2 R R₁ hR hR₁).val.snd) x)) _ = _
        rw [hx, Pi.smul_apply, hg, Wiener.LocalEnergy.Singular.pFlux_smul_nonneg p hB]
        simp only [inner_smul_left, conj_trivial]
      _ = _ := by
        rw [integral_const_mul, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_dirichlet_identity hn p hp2 R R₁ hR hR₁, hscalar]
        ring
  have hRHS : (∫ x, (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B ^ (p.val - 1) *
        (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x / M)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B ^ (p.val - 1)) * (∫ x, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p / M * B ^ (p.val - 1)) *
        (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hI.const_mul _) (hIF.const_mul _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  change (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p / M) * B ^ (p.val - 1)) *
    inner ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue p R R₁) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) + _ = _
  rw [hF, hflux, hRHS]
  ring

end Wiener.LocalEnergy.Singular
