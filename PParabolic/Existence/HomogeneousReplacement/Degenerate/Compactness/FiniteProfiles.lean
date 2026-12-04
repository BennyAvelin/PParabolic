/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerTimeTranslations
public import PParabolic.Existence.Rothe.Variational.EulerGapConvergence
public import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Generic inputs for discrete compactness.
The positive knots are actual V elements. The first knot is literally zero.
The three budgets below are explicit premises of the source discrete
compactness lemma; this file does not produce the shifted Euler estimates. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators ENNReal

namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Source zero datum, followed by the actual finite V chain. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Fin (K + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := Fin.cases 0 w

/-- The H knots are images of the same V knots under the original inclusion. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D :=
  fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k)) hp)

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots_zero {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w 0 = 0 := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots_succ {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (k : Fin K) : PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.succ = w k := rfl

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_zero (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w 0 = 0 :=
  (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).map_zero

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_succ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (k : Fin K) :
    PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp) := rfl

/-- Every H chain sharing these V witnesses and zero initial datum is exactly
the constructed H chain, including both closed endpoints. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.eq_valueKnots (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {K : ℕ} (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (hzero : u 0 = 0) (hshare : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)) :
    u = PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w := by
  funext k
  exact Fin.cases (hzero.trans (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_zero hp w).symm) hshare k

/-- The step V budget gives the affine V budget without initial approximation. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.affine_V_budget (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {A : ℝ}
    (hA : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖w k‖ ^ p.val ≤ A) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (2 : ℝ) ^ (p.val - 1) * (2 * A) := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial p hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w)
  simp only [PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots_zero, PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots_succ, norm_zero, Real.zero_rpow p.pos.ne',
    zero_add] at h
  exact h.trans (by
    calc
      _ = (2 : ℝ) ^ (p.val - 1) * (2 * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k, ‖w k‖ ^ p.val)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by norm_num))
        (Real.rpow_nonneg (by norm_num) _))

/-- The common H translation modulus is derived from the original finite
V and canonical V-star derivative budgets. No modulus is assumed. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.translation_modulus (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (A B : ℝ)
    (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖PParabolic.Existence.Internal.Evolution.affineTimeTranslation hbt (Nat.succ_pos j)
          (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) hρ.le t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η :=
  PParabolic.Existence.Internal.Evolution.uniform_affineTimeTranslation_H_modulus hn p ho hb hp hbt
    (fun j => PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots (w j)) ((2 : ℝ) ^ (p.val - 1) * (2 * A)) B
    (fun j => PParabolic.Existence.Internal.Replacement.Compactness.affine_V_budget hbt (Nat.succ_pos j) (w j) (hV j)) hD

/-- The same finite H and jump budgets force the actual affine-step gap to
vanish in every finite time exponent. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.affine_step_gap (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (E J : ℝ)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E)
    (hJ : ∀ j, (∑ k : Fin (j + 1), ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.succ -
      PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.castSucc‖ ^ 2) ≤ J)
    (r : ℝ) (hr : 1 ≤ r) :
    Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.succ) t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) :=
  PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero hbt (fun j => PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j))
    E J hH hJ r hr

/-- The finite affine path has the actual inverse-step H-slope distributional
derivative, independently of its shifted equation. -/
private theorem finite_distributional_derivative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w))
      (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w)) :=
  PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w)

/-- The canonical dual affine-step gap vanishes from the original derivative
budget. The actual mesh and original V-star norm are retained. -/
private theorem dual_affine_step_gap_zero
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (B : ℝ)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t)‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
  have hupper : Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) ^ p.conjugate * B)
      atTop (𝓝 0) := by
    simpa only [PParabolic.Exponent.dual_val, Real.zero_rpow (show p.conjugate ≠ 0 from p.dual.pos.ne'), zero_mul] using
      ((PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).rpow_const (Or.inr p.dual.pos.le)).mul_const B
  apply squeeze_zero (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun j => ?_) hupper
  exact (PParabolic.Existence.Internal.Evolution.integral_rpow_hToDual_affinePath_sub_step_le hbt (Nat.succ_pos j) hn p ho hb hp
    (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j))).trans (mul_le_mul_of_nonneg_left (hD j)
      (Real.rpow_nonneg (PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos hbt j).le _))

end Wiener.Replacement.Compactness
