/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Euler-family estimates for the Dirichlet evolution. -/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerFiniteSequence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Integrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.UniqueSource
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
open MeasureTheory Filter Set Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EulerSupportGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EulerSupportGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EulerSupportDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EulerSupportDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
private theorem dd12_parent_euler_cell {T V H : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (Jstar : H →L[ℝ] StrongDual ℝ V)
    (hstar : ∀ h v, Jstar h v = inner ℝ h (J v))
    (τ : ℝ) (hτ : τ ≠ 0) (μ : Measure T) (x v : V)
    (B q : T → StrongDual ℝ V) (hB : Integrable B μ) (hq : Integrable q μ)
    (he : (τ⁻¹ : ℝ) • Jstar (J x) + (τ⁻¹ : ℝ) • (∫ t, B t ∂μ) =
      (τ⁻¹ : ℝ) • (∫ t, q t ∂μ)) :
    inner ℝ (J x) (J v) + (∫ t, B t v ∂μ) = ∫ t, q t v ∂μ := by
  have h := congrArg (fun A : StrongDual ℝ V => A v) he
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rw [hstar, ContinuousLinearMap.integral_apply hB v,
    ContinuousLinearMap.integral_apply hq v] at h
  have ht := congrArg (fun x : ℝ => τ * x) h
  simpa only [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ, one_mul] using ht


theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_euler_integral_family {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD,
      (∀ N, knots N 0 = 0) ∧
      ∀ (N : ℕ) (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
        (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ) := by
  let H := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_finite_sequence hn p hD hDb hab F
  let knots := Classical.choose H
  have hsteps := Classical.choose_spec H
  refine ⟨knots, fun N => (hsteps N).1, ?_⟩
  intro N k v
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)
  let B := fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ)
  let q := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F
  have hB : Integrable B μ :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable p hD hn hDb F (knots N k.succ)).mono_measure
      (show μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b from Measure.restrict_le_self)
  have hq : Integrable q μ :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable hn p hD hDb F).mono_measure
      (show μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b from Measure.restrict_le_self)
  exact Wiener.Resolutivity.Dirichlet.dd12_parent_euler_cell (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD)
    (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2 (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos N)).ne' μ
    (knots N k.succ - knots N k.castSucc) v B q hB hq ((hsteps N).2 k)


end Wiener.Resolutivity.Dirichlet
end
