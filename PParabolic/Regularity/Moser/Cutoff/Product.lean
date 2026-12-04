/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Spatial
public import PParabolic.Regularity.Moser.Cutoff.Time
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Product cutoffs with the actual derivatives used by the weak equation. -/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff {n : ℕ} (r R a b : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spaceTimeCutoff (n : ℕ) (r R a b : ℝ) :
    ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff (n := n) r R a b) :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R) (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bounds {n : ℕ} (r R a b : ℝ) (y : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b y ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b y ≤ 1 := by
  have hx := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R y.1
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b y.2
  exact ⟨mul_nonneg hx.1 ht.1, mul_le_one₀ hx.2 ht.1 ht.2⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_one {n : ℕ} {r R a b : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hab : a < b) {y : PParabolic.Space n × ℝ} (hx : PParabolic.spatialLength y.1 ≤ r) (ht : b ≤ y.2) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b y = 1 := by
  change PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R y.1 * PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b y.2 = 1
  rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one hr hR hx, PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab ht, mul_one]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_zero {n : ℕ} {r R a b : ℝ} (hab : a < b)
    {y : PParabolic.Space n × ℝ} (ht : y.2 ≤ (a + b) / 2) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b y = 0 := by
  change PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R y.1 * PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b y.2 = 0
  rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hab ht, mul_zero]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice {n : ℕ} {r R : ℝ} (hr : 0 ≤ r)
    (hR : r < R) (a b t : ℝ) :
    tsupport (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b (x,t)) ⊆ PParabolic.euclideanBall R :=
  tsupport_mul_subset_left.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset hr hR)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spaceTimeCutoff_slice {n : ℕ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (a b t : ℝ) :
    HasCompactSupport (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b (x,t)) :=
  (PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff hr hR).mul_right

private theorem testSpatialGradient_spaceTimeCutoff {n : ℕ} (r R a b : ℝ)
    (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b) y =
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) y.1 :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R) (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b) y

private theorem testTimeDerivative_spaceTimeCutoff {n : ℕ} (r R a b : ℝ)
    (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b) y =
      PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R y.1 * deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) y.2 :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R) (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b) y

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_testSpatialGradient_spaceTimeCutoff_le {n : ℕ} {K r R a b : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ K)
    (hr : 0 ≤ r) (hR : r < R) (y : PParabolic.Space n × ℝ) :
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b) y‖ ≤ 8 * K / (R - r) := by
  rw [Wiener.LocalEnergy.Moser.testSpatialGradient_spaceTimeCutoff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b y.2).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b y.2).2).trans
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK0 hK hr hR y.1)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_testTimeDerivative_spaceTimeCutoff_le {n : ℕ} {K r R a b : ℝ}
    (hK : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ K) (hab : a < b)
    (y : PParabolic.Space n × ℝ) :
    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b) y| ≤ 2 * K / (b - a) := by
  rw [Wiener.LocalEnergy.Moser.testTimeDerivative_spaceTimeCutoff, abs_mul,
    abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R y.1).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R y.1).2).trans
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le hab hK y.2)

/-- The spatial and temporal profiles and their constant are chosen before all radii. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_quantitative_cutoffs (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r R a b : ℝ, 0 ≤ r → r < R → a < b →
      ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) ∧
      HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) ∧
      tsupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) ⊆ PParabolic.euclideanBall R ∧
      (∀ x : PParabolic.Space n, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x ≤ 1) ∧
      (∀ x : PParabolic.Space n, x ∈ PParabolic.euclideanBall r → PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x = 1) ∧
      (∀ x : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) x‖ ≤ C / (R - r)) ∧
      ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) ∧
      (∀ t, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t ≤ 1) ∧
      (∀ t, t ≤ a → PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t = 0) ∧
      (∀ t, b ≤ t → PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t = 1) ∧
      (∀ t, |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t| ≤ C / (b - a)) := by
  obtain ⟨K, hK0, hK⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨8 * K, mul_nonneg (by norm_num) hK0, ?_⟩
  intro r R a b hr hR hab
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R, PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff hr hR,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset hr hR, PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R, ?_,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK0 hK hr hR,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b, PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b, ?_, ?_, ?_⟩
  · intro x hx
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one hr hR (le_of_lt hx)
  · intro t ht
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hab (ht.trans (by linarith only [hab]))
  · intro t ht
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab ht
  · intro t
    exact (PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le hab hK t).trans
      (div_le_div_of_nonneg_right (by linarith only [hK0]) (sub_nonneg.mpr hab.le))

end Wiener.LocalEnergy.Moser
