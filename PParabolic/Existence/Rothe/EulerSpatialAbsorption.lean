/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergySums
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Prefix energy budgets for the abstract Euler evolution. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

/-- The spatially and temporally integrated constant coercivity defect on an Euler cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) : ℝ :=
  ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
    ∫ _x, d.C * d.B ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T

/-- Integrating the constant coercivity defect over a spatial section. -/
private theorem eulerBackgroundSpatialIntegral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    (∫ _x : PParabolic.Space n, d.C * d.B ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  rw [integral_const]
  simp only [Measure.real, smul_eq_mul]

/-- The constant coercivity defect has an exact cell integral. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B)) := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground
  rw [show (fun t : ℝ => ∫ x, d.C * d.B ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      fun _ => (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B) from
    funext (fun _ => Wiener.Existence.Rothe.eulerBackgroundSpatialIntegral d)]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegral_const d N hN k
    ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B))

/-- The coercivity defect is bounded almost everywhere by its constant value. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBackgroundProductBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, d.C * d.B ≤ M := by
  refine ⟨d.C * d.B, mul_nonneg d.C_pos.le d.B_nonneg, ?_⟩
  filter_upwards [] with _
  exact le_rfl

/-- The abstract coercivity defect is integrable on the product cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBackgroundProductIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Integrable (fun _y : PParabolic.Space n × ℝ => d.C * d.B) (PParabolic.Existence.Rothe.productMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  exact integrable_const _

/-- The constant coercivity defect contributes a uniform budget on every cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBackgroundCellBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * B := by
  let B := (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B)
  have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg d.C_pos.le d.B_nonneg)
  refine ⟨B, hB, ?_⟩
  intro N hN k
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground_eq]

/-- A common coercivity-defect budget for records with fixed geometry and
uniform bounds on the two defect constants. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformBackgroundCell {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius C₀ B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hB₀ : 0 ≤ B₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (d : PParabolic.RotheData n p),
      d.center = center → d.radius = radius → d.C ≤ C₀ → d.B ≤ B₀ →
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * B := by
  let B := (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ * (C₀ * B₀)
  have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hC₀ hB₀)
  refine ⟨B, hB, ?_⟩
  intro d hc hr hC hD N hN k
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground_eq]
  have hprod : d.C * d.B ≤ C₀ * B₀ :=
    mul_le_mul hC hD d.B_nonneg hC₀
  have hmeasure : (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ =
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ := by
    congr 1
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) = _
    rw [hc, hr]
  rw [hmeasure]
  dsimp [B]
  have hτ : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hfactor : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ :=
    mul_nonneg hτ ENNReal.toReal_nonneg
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
        ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ * (d.C * d.B)) =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ) * (d.C * d.B) := by ring
    _ ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ) * (C₀ * B₀) :=
      mul_le_mul_of_nonneg_left hprod hfactor
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
        ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ * (C₀ * B₀)) := by ring

/-- Sum a nonnegative uniform per-cell budget over any finite prefix. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteBudgetBound {N : ℕ} (τ B : ℝ)
    (hτ : 0 ≤ τ) (hB : 0 ≤ B) (L : Fin N → ℝ)
    (hL : ∀ k, L k ≤ τ * B) (j : Fin (N + 1)) :
    (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, L k) ≤ (N : ℝ) * τ * B := by
  calc
    _ ≤ ∑ _k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, τ * B :=
      Finset.sum_le_sum (fun k _ => hL k)
    _ ≤ ∑ _k : Fin N, τ * B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg hτ hB)
    _ = (N : ℝ) * τ * B := by simp [mul_assoc]

/-- Absorb half of the coercive gradient term into its scalar load bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbScalars (E τ cp G A L K : ℝ)
    (h : E + τ * (cp * G) ≤ A + L)
    (hL : L ≤ τ * (cp / 2 * G + K)) :
    E + τ * (cp / 2 * G) ≤ A + τ * K := by
  nlinarith only [h, hL]

/-- A one-cell energy estimate with half of the gradient contribution absorbed. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedCellEstimate {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hload : PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K := by
  have hcoerc := PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityIntegral d epsilon he (u k.succ) N hN k
  have hlo : PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect] using hcoerc
  have hdisplay := PParabolic.Existence.Internal.Existence.Rothe.eulerDisplayedCellEstimate d epsilon he N hN u k hstep hlo
  have hload' : PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K) := by
    calc
      _ ≤ ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
        hload
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN *
          (d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K) :=
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegral_const d N hN k _
  have hdisplay' : PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground] using hdisplay
  have hresult := PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbScalars
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k) (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) d.c
    (‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) (PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k) K hdisplay' hload'
  simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell] using hresult

/-- Rearrange a cell energy difference into a prefix-ready inequality. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPrefixRearrange (a b j v l : ℝ)
    (h : (a - b + j) / 2 + v ≤ l) :
    a / 2 + j / 2 + v ≤ b / 2 + l := by
  linarith only [h]

/-- Absorbed cell estimates sum to every finite energy prefix. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedFinitePrefixes {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp K : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V)
    (hbudget : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K) :
    ∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 +
        ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
          (PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K) := by
  apply PParabolic.Existence.Internal.Replacement.finite_energy_prefix
  intro k
  have hb := hbudget k
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy_eq_halves] at hb
  have hpre :
      ((2 * PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.succ -
        2 * PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.castSucc +
        2 * PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) / 2) + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K := by
    nlinarith only [hb]
  have hr := PParabolic.Existence.Internal.Existence.Rothe.eulerPrefixRearrange
    (2 * PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.succ) (2 * PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.castSucc)
    (2 * PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K) hpre
  have hprefix :
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.succ + PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u k.castSucc +
          (PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K) := by
    nlinarith only [hr]
  exact hprefix

/-- A background cell estimate under a pointwise product bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformFinitePrefixes {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hbudget : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K)
    (hbackground : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * B) :
    ∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + d.T * (B + K) := by
  have hprefix := PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedFinitePrefixes d cp K N hN u hbudget
  have hτ : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hL : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (B + K) := by
    intro k
    calc
      _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * B + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K :=
        add_le_add (hbackground k) le_rfl
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (B + K) := by ring
  have hsum := PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteBudgetBound (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) (B + K) hτ
    (add_nonneg hB hK) (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K)
    hL
  have hmul := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  intro j
  calc
    _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 +
        ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
          (PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K) := hprefix j
    _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (B + K) :=
      add_le_add le_rfl (hsum j)
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + d.T * (B + K) := by rw [hmul]

/-- Every nonnegative summand under an energy prefix bound is bounded by the
same total budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBoundsOfPrefixes {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp : ℝ) (hcp : 0 ≤ cp)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (W : ℝ)
    (hpref : ∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ W) :
    (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ W) ∧
      (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ W ∧
      (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ W := by
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerBoundsOfPrefixes (PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u) (PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u) W
  · intro j
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf
    positivity
  · intro k
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf
    positivity
  · intro k
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell
    have hτ : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
      (div_pos d.T_pos (by exact_mod_cast hN)).le
    exact mul_nonneg hτ (mul_nonneg (div_nonneg hcp (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _))
  · exact hpref

/-- A cellwise energy estimate follows from the Euler equation, coercivity,
and the physical-load bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedSequence {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hload : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
        ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * K := by
  intro k
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedCellEstimate d K epsilon he N hN u k
    (hstep k) (hload k)

/-- The Euler equation and cell estimates yield a common energy bound on all
finite prefixes. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSequencePrefixes {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hload : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
        ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hbackground : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * B) :
    ∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) +
        (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 + d.T * (B + K) := by
  have hbudget := PParabolic.Existence.Internal.Existence.Rothe.eulerAbsorbedSequence d K epsilon he N hN u hstep hload
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerUniformFinitePrefixes d d.c K B hK hB N hN u hbudget hbackground

/-- If the Euler sequence starts at zero, its knot, jump, and gradient budgets
are bounded by the common total energy. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSequenceBudgets {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hload : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
        ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hbackground : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * B)
    (hu0 : u 0 = 0) :
    (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d d.c N hN u k) ≤ d.T * (B + K) := by
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBoundsOfPrefixes d d.c d.c_pos.le N hN u (d.T * (B + K))
  intro j
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerSequencePrefixes d K B hK hB epsilon he N hN u
    hstep hload hbackground j
  have hz : PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u 0 = 0 := by
    change ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0)‖ ^ 2 / 2 = 0
    rw [hu0]
    simp
  rw [hz, zero_add] at h
  exact h

end Wiener.Existence.Rothe
end
