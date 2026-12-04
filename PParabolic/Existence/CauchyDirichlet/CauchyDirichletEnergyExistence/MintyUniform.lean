/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLiftBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Time integrability of the actual source shifted operator. -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_uniform_operator_bound_of_growth
    {T V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p C G : ℝ) (hp : 1 < p) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (M : V →L[ℝ] W) (g : T → W) (B : T → V → StrongDual ℝ V)
    (hg : ∀ t, ‖g t‖ ≤ G)
    (hgrowth : ∀ t v z,
      ‖B t v z‖ ≤ C * (‖g t‖ + ‖M v‖) ^ (p - 1) * ‖M z‖) :
    ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ t v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb := by
  intro R hR
  let Cb := C * (G + ‖M‖ * R) ^ (p - 1) * ‖M‖
  have hsum : 0 ≤ G + ‖M‖ * R := add_nonneg hG (mul_nonneg (norm_nonneg M) hR)
  have hpow : 0 ≤ (G + ‖M‖ * R) ^ (p - 1) := Real.rpow_nonneg hsum _
  have hCb : 0 ≤ Cb := mul_nonneg (mul_nonneg hC hpow) (norm_nonneg M)
  refine ⟨Cb, hCb, ?_⟩
  intro t v hv
  apply ContinuousLinearMap.opNorm_le_bound _ hCb
  intro z
  have hmv : ‖M v‖ ≤ ‖M‖ * R :=
    (M.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg M))
  have hsumle : ‖g t‖ + ‖M v‖ ≤ G + ‖M‖ * R := add_le_add (hg t) hmv
  have hpower := Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
    hsumle (by linarith : 0 ≤ p - 1)
  calc
    ‖B t v z‖ ≤ C * (‖g t‖ + ‖M v‖) ^ (p - 1) * ‖M z‖ := hgrowth t v z
    _ ≤ C * (G + ‖M‖ * R) ^ (p - 1) * ‖M z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hC) (norm_nonneg _)
    _ ≤ C * (G + ‖M‖ * R) ^ (p - 1) * (‖M‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm z) (mul_nonneg hC hpow)
    _ = Cb * ‖z‖ := by dsimp [Cb]; ring

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12MintyIntegrableGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- The source operator is uniformly bounded on bounded graph sets. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_uniform {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
        ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v‖ ≤ Cb := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  let c := Classical.choose H
  let HC := Classical.choose_spec H
  let C := Classical.choose HC
  have hspec := Classical.choose_spec HC
  have hdata := hspec.2.2 D hD hDb a b F
  have hgrowth := hdata.2.2.2.2.2.2.2.2.1
  obtain ⟨G, hG, hg⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_gradientLp_uniform hn p hD hDb F
  have hgrowth' : ∀ t v z, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z‖ ≤ C *
      (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ + ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^
        (p.val - 1) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ := by
    intro t v z
    rw [Real.norm_eq_abs]
    exact hgrowth t v z
  exact Wiener.Resolutivity.Dirichlet.dd12_uniform_operator_bound_of_growth p.val C G p.one_lt
    hspec.2.1.le hG (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F)
    hg hgrowth'

end Wiener.Resolutivity.Dirichlet
end
