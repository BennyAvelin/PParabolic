/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Reaction.DiscreteEuler
public import PParabolic.Existence.Rothe.Variational.EulerProductProfiles
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Exact finite Euler energy on the actual product cylinder. The source
reaction work is retained, rather than replaced by its coarse uniform bound.
This is the discrete input to the actual Minty diagonal passage. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution

/-- An integrable finite collection of raw spatial coefficients has the exact
product integral with the physical cell length on the original open interval. -/
private theorem integral_cellwise_spatial_function
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (a : Fin K → α → ℝ) (ha : ∀ k, Integrable (a k) μ) :
    Integrable (fun y : α × PParabolic.FunctionSpaces.Evolution.Time b T => a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∫ y : α × PParabolic.FunctionSpaces.Evolution.Time b T, a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1
      ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ∫ x, a k x ∂μ := by
  classical
  have heq : (fun y : α × PParabolic.FunctionSpaces.Evolution.Time b T => a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1) =
      fun y => ∑ k : Fin K, {s : α × PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK s.2 = k}.indicator
        (fun s => a k s.1) y := by
    funext y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2)]
    · exact (if_pos rfl).symm
    · intro k _ hk
      exact if_neg (Ne.symm hk)
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hi : Integrable
      (fun y : α × PParabolic.FunctionSpaces.Evolution.Time b T => a (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
    rw [heq]
    exact integrable_finsetSum _ fun k _ =>
      ((ha k).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).indicator
        ((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK k).preimage measurable_snd)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  change (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => ∫ x, a k x ∂μ) t
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  simpa only [smul_eq_mul] using
    PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile hbt hK (fun k => ∫ x, a k x ∂μ)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}

/-- The exact finite energy identity for the SAME actual H knots and V states.
The two product integrals retain the actual Euclidean gradient and reaction work. -/
private theorem finite_euler_product_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (u : Fin (K+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : Fin K → PParabolic.Space n → ℝ → ℝ)
    (hf : ∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k))
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp))
    (heq : ∀ k, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
      (u k.castSucc) (f k) (w k)) :
    ‖u (Fin.last K)‖^2 / 2 + (∑ k : Fin K, ‖u k.succ - u k.castSucc‖^2) / 2 +
      (∫ y, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w y‖^p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
    ‖u 0‖^2 / 2 +
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1 (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2).succ y.1) *
          PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  classical
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hstep (k : Fin K) := PParabolic.Existence.Internal.dirichlet_euler_energy_step hn ho hb p hp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK) (u k.castSucc) (f k) (w k) (heq k)
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun k _ => hstep k)
  simp only [← huw _] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have ht : (∑ k : Fin K, ‖u k.succ‖^2) -
      (∑ k : Fin K, ‖u k.castSucc‖^2) = ‖u (Fin.last K)‖^2 - ‖u 0‖^2 := by
    have hs := Fin.sum_univ_succ (fun k => ‖u k‖^2)
    have hl := Fin.sum_univ_castSucc (fun k => ‖u k‖^2)
    linarith only [hs, hl]
  have hgrad := PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_eq_sum hbt hK w
  obtain ⟨_, hreaction⟩ := integral_cellwise_spatial_function (μ := PParabolic.FunctionSpaces.spatialMeasure D) hbt hK
    (fun k x => f k x (u k.succ x) * u k.succ x)
    (fun k => (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_value (hf := (hf k)) (Lp.memLp (u k.succ)).aestronglyMeasurable (Lp.memLp (u k.succ))))
  change (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
    f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1 (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2).succ y.1) *
      PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = _ at hreaction
  linarith only [hsum, ht, hgrad, hreaction]

/-- Dropping the nonnegative squared jumps gives the exact source inequality,
without replacing the true reaction work by an a priori bound. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.finite_euler_product_energy_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (u : Fin (K+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : Fin K → PParabolic.Space n → ℝ → ℝ)
    (hf : ∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k))
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp))
    (heq : ∀ k, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)
      (u k.castSucc) (f k) (w k)) :
    ‖u (Fin.last K)‖^2 / 2 +
      (∫ y, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w y‖^p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
    ‖u 0‖^2 / 2 +
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2) y.1 (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK y.2).succ y.1) *
          PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt hK u y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hid := Wiener.Evolution.finite_euler_product_energy_identity hp hbt hK u w f hf huw heq
  have hnonneg : 0 ≤ ∑ k : Fin K, ‖u k.succ - u k.castSucc‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hid, hnonneg]

end Wiener.Evolution
end
