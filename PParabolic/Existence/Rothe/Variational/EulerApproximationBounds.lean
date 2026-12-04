/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
public import PParabolic.Existence.Rothe.Variational.EulerStepProfiles
import Mathlib.Topology.Order.LiminfLimsup
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Elementary bounds and identifications used by the original-data Euler family.
No compactness or limiting evolution is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

/-- The actual positive meshes, with no restriction on the coarse mesh. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos {b T : ℝ} (hbt : b < T) (j : ℕ) :
    0 < PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (Nat.succ_pos j)

/-- The source mesh tends to zero along all natural indices. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ (b T : ℝ) :
    Tendsto (fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) atTop (𝓝 0) := by
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, Nat.cast_add, Nat.cast_one, mul_zero, mul_one_div] using
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

/-- A convergent weighted energy has a global nonnegative bound, including
its finite initial segment. This never bounds the unweighted initial V norm. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_nonneg_bound_of_tendsto_zero {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, a j ≤ B := by
  obtain ⟨B, hB⟩ := ha.bddAbove_range
  exact ⟨max 0 B, le_max_left _ _, fun j => (hB (Set.mem_range_self j)).trans (le_max_right _ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every actual affine profile belongs to every Bochner Lr, by a finite knot bound. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.memLp_affineProfile {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (r : ℝ≥0∞) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hm := ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).comp
    (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  apply MemLp.of_bound hm (∑ k, ‖u k‖)
  exact Eventually.of_forall fun t => PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt hK u
    (fun j => Finset.single_le_sum (fun k _ => norm_nonneg (u k)) (Finset.mem_univ j)) _

/-- The coefficient-one bound holds at every closed time, including the initial endpoint. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.sq_norm_affineProfile_le {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ k, ‖u k‖ ^ 2 ≤ A) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t‖ ^ 2 ≤ A := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt hK u
    (fun k => (Real.le_sqrt (norm_nonneg _) hA).mpr (hu k)) t
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg A)).mpr h |>.trans_eq (Real.sq_sqrt hA)

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)

/-- All-test action identifies the produced Euler duals with the canonical slopes. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.affineDualSlopes_eq_of_action {b T : ℝ} {K : ℕ}
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (d : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : ∀ k v, d k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
      inner ℝ (u k.succ - u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) :
    PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T u = d := by
  funext k
  ext v
  exact (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply hn p ho hb hp u k v).trans (hd k v).symm

/-- The same produced dual step profile is the exact distributional derivative. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.hasDistributionalTimeDerivative_of_euler_action {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (d : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : ∀ k v, d k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
      inner ℝ (u k.succ - u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d) := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb hp hbt hK u
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative, PParabolic.Existence.Internal.Evolution.affineDualSlopes_eq_of_action hn p ho hb hp u d hd] at h
  exact h

/-- Literal V knots have the specified initial V value and the same positive Euler witnesses. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.map_affineProfile_euler_knots {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (v₀ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (hzero : u 0 = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v₀) hp))
    (hw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (Fin.cases v₀ w) t)) hp) = PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u t := by
  change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
    (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (Fin.cases v₀ w) t) = _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · exact hzero.symm
  · exact (hw k).symm

/-- The affine V estimate uses only the weighted initial energy and the same positive knots. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_rpow_affine_euler_knots_le {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (v₀ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    {B A : ℝ} (hi : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖v₀‖ ^ p.val ≤ B)
    (hw : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k, ‖w k‖ ^ p.val) ≤ A) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (Fin.cases v₀ w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (2 : ℝ) ^ (p.val - 1) * (B + 2 * A) := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial p hbt hK (Fin.cases v₀ w)
  simp only [Fin.cases_zero, Fin.cases_succ] at h
  calc
    _ ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        (‖v₀‖ ^ p.val + 2 * ∑ k, ‖w k‖ ^ p.val) := h
    _ = (2 : ℝ) ^ (p.val - 1) *
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ‖v₀‖ ^ p.val + 2 * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖w k‖ ^ p.val)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hi (mul_le_mul_of_nonneg_left hw (by norm_num)))
      (Real.rpow_nonneg (by norm_num) _)

end Wiener.Evolution
end
