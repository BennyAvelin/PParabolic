/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Finite-dimensional time compactness for interval averages. The compact coefficient
image argument follows PParabolic.Analysis.FiniteCellCompactness, adapted to
vector coefficients and arbitrary finite p > 1. Mathlib is Apache-2.0. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Total boundedness of the Lp classes of bounded finite-dimensional time
families under a uniform positive interior L¹ translation modulus. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b T : ℝ}

/-- The actual Lp class of a literal source step profile. -/
private def uniformStepLp (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (a : Fin N → E) : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN a p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN a)

private def uniformStepLpLinearMap (p : PParabolic.Exponent) (hbt : b < T)
    {N : ℕ} (hN : 0 < N) : (Fin N → E) →ₗ[ℝ] Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) where
  toFun := uniformStepLp p hbt hN
  map_add' a c := by
    exact MemLp.toLp_add (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN a p.q)
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN c p.q)
  map_smul' r a := by
    exact MemLp.toLp_const_smul r (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN a p.q)

/-- Finite-dimensional coefficient dependence is continuous in the actual Lp space. -/
private theorem continuous_uniformStepLp [FiniteDimensional ℝ E]
    (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N) :
    Continuous (uniformStepLp (E := E) p hbt hN) :=
  (uniformStepLpLinearMap (E := E) p hbt hN).continuous_of_finiteDimensional

/-- A fixed mesh has totally bounded average range, from the original uniform
bound. No coefficient bound or compactness witness is an input. -/
private theorem totallyBounded_range_uniformTimeAverageLp [FiniteDimensional ℝ E]
    {J : Type*} (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : J → PParabolic.FunctionSpaces.Evolution.Time b T → E) {K : ℝ} (hb : ∀ j t, ‖f j t‖ ≤ K) :
    TotallyBounded (range fun j => uniformStepLp p hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN (f j))) := by
  have hc : IsCompact {a : Fin N → E | ∀ k, ‖a k‖ ≤ K} := by
    convert isCompact_pi_infinite (fun _ : Fin N => isCompact_closedBall (0 : E) K) using 1
    ext a
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  have hi := (hc.image (continuous_uniformStepLp p hbt hN)).totallyBounded
  apply hi.subset
  rintro y ⟨j, rfl⟩
  exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN (f j), fun k => PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le hbt hN (hb j) k, rfl⟩

omit [NormedSpace ℝ E] in
private theorem norm_power_le (p : PParabolic.Exponent) {x : E} {B : ℝ} (hb : ‖x‖ ≤ B) :
    ‖x‖ ^ p.val ≤ B ^ (p.val - 1) * ‖x‖ := by
  calc
    _ = ‖x‖ ^ ((p.val - 1) + 1) := by rw [sub_add_cancel]
    _ = ‖x‖ ^ (p.val - 1) * ‖x‖ :=
      Real.rpow_add_one' (norm_nonneg x) (by linarith only [p.one_lt])
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg x) hb (sub_nonneg.mpr p.one_lt.le)) (norm_nonneg x)

/-- The L¹ approximation theorem upgrades to the genuine p-seminorm of the
original error for every finite p > 1, including 1 < p < 2. -/
private theorem exists_uniformTimeAverageProfile_eLpNorm_error_lt [CompleteSpace E]
    {J : Type*} (p : PParabolic.Exponent) (hbt : b < T) (f : J → PParabolic.FunctionSpaces.Evolution.Time b T → E) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hb : ∀ j t, ‖f j t‖ ≤ K)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 0 < N, ∀ j,
      eLpNorm (fun t => f j t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (f j) t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
  let B := 2 * max K 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let C := B ^ (p.val - 1)
  have hC : 0 < C := Real.rpow_pos_of_pos hB _
  have hη : 0 < ε ^ p.val / C := div_pos (Real.rpow_pos_of_pos hε _) hC
  obtain ⟨N, hN, herror⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_uniformTimeAverageProfile_integral_error_lt
    hbt f hm hb htrans hη
  refine ⟨N, hN, fun j => ?_⟩
  let d := fun t => f j t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (f j) t
  have hdm : MemLp d p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).sub (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN _ p.q)
  have hdi : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hdm.integrable (show 1 ≤ p.q from (inferInstance : Fact (1 ≤ p.q)).out)
  have hbound (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖d t‖ ≤ B := by
    calc
      _ ≤ ‖f j t‖ + ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (f j) t‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add (hb j t) (PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverageProfile_le hbt hN (hb j) t)
      _ ≤ B := by dsimp [B]; have := le_max_left K 0; linarith only [this]
  have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hqtop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hpowi : Integrable (fun t => ‖d t‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using hdm.integrable_norm_rpow hq0 hqtop
  have hmoment : (∫ t, ‖d t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ε ^ p.val := by
    calc
      _ ≤ C * ∫ t, ‖d t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        rw [← integral_const_mul]
        exact integral_mono hpowi (hdi.norm.const_mul C) (fun t => norm_power_le p (hbound t))
      _ < C * (ε ^ p.val / C) := mul_lt_mul_of_pos_left (herror j) hC
      _ = _ := mul_div_cancel₀ _ hC.ne'
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hq0 hqtop hdm, PParabolic.Exponent.q_toReal]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  have hr := Real.rpow_lt_rpow (integral_nonneg (fun t => Real.rpow_nonneg (norm_nonneg _) _))
    hmoment (inv_pos.mpr p.pos)
  have heq : (ε ^ p.val) ^ p.val⁻¹ = ε := by
    rw [← Real.rpow_mul hε.le, mul_inv_cancel₀ p.pos.ne', Real.rpow_one]
  exact hr.trans_eq heq

/-- A bounded measurable family with a uniform positive interior translation
modulus has totally bounded range of its original Lp classes. Membership is
produced internally. Only the fixed finite-dimensional time criterion is claimed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.totallyBounded_range_timeLp_of_translation [FiniteDimensional ℝ E]
    {J : Type*} (p : PParabolic.Exponent) (hbt : b < T) (f : J → PParabolic.FunctionSpaces.Evolution.Time b T → E) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hb : ∀ j t, ‖f j t‖ ≤ K)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) :
    TotallyBounded (range fun j => (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).toLp (f j)) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨N, hN, herr⟩ := Wiener.Evolution.exists_uniformTimeAverageProfile_eLpNorm_error_lt p hbt f hm hb htrans
    (show 0 < ε / 2 by positivity)
  obtain ⟨s, hsfin, hscover⟩ := Metric.totallyBounded_iff.mp
    (Wiener.Evolution.totallyBounded_range_uniformTimeAverageLp p hbt hN f hb) (ε / 2) (by positivity)
  refine ⟨s, hsfin, ?_⟩
  rintro y ⟨j, rfl⟩
  let u := (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).toLp (f j)
  let a := Wiener.Evolution.uniformStepLp p hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN (f j))
  have hdist : dist u a < ε / 2 := by
    dsimp only [u, a, Wiener.Evolution.uniformStepLp]
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    simp only [Pi.sub_def]
    have hi := (ENNReal.toReal_lt_toReal (ne_of_lt ((herr j).trans (by finiteness)))
      ENNReal.ofReal_ne_top).mpr (herr j)
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, ENNReal.toReal_ofReal (show 0 ≤ ε / 2 by positivity)] using hi
  have ha := hscover (mem_range_self j)
  simp only [mem_iUnion, Metric.mem_ball] at ha ⊢
  obtain ⟨z, hzs, hza⟩ := ha
  exact ⟨z, hzs, (dist_triangle u a z).trans_lt (by linarith only [hdist, hza])⟩

end Wiener.Evolution
end
