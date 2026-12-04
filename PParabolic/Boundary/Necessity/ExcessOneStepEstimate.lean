/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessBelowLevel
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.BoundaryTrace
namespace Wiener.Necessity

/-- Assuming the full-energy witness `_henergy`, forced equation `_hequ`,
initial trace `hinitial`, solution bound `hbound`, level bound `hHc`, and source
integrability and nonnegativity `_hf` and `hf0`, the solution stays below `c`
and its terminal excess is bounded by the source mass. -/
private theorem excess_branch_of_level_ge_height
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (_hp2 : p.val < 2)
    (theta : ℝ) (_htheta0 : 0 < theta) (_htheta1 : theta < 1)
    (C : ℝ) (hC : 0 < C)
    (R b S c H : ℝ) (hR : 0 < R) (hS : 0 < S) (_hc : 0 ≤ c) (hHc : H ≤ c)
    (u0 : PParabolic.Space n → ℝ)
    (_hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b + S))
    (zu : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
    (du : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b + S) → ℝ)
    (_henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) u zu du)
    (_hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) f zu du)
    (hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hS)) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + S),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ u.interior t x ∧ u.interior t x ≤ H)
    (_hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S),
      0 ≤ f y) :
    let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
    let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
    let cplus : ℝ := c + C *
      (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
        (S / R ^ p.val) ^ (1 / (2 - p.val)))
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + S), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      max (u t x - c) 0 = 0) ∧
    E0 = 0 ∧
    (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
      max (u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x - cplus) 0) ≤
      ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S) := by
  dsimp only
  let hbt : b < b + S := lt_add_of_pos_right b hS
  let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
  let cplus : ℝ := c + C *
    (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
      (S / R ^ p.val) ^ (1 / (2 - p.val)))
  have hinterval := PParabolic.FunctionSpaces.Evolution.HPath.interval_of_ae hbt
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) u H hbound
  have hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + S),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), max (u t x - c) 0 = 0 := by
    intro t
    filter_upwards [hinterval t] with x hx
    rw [max_eq_right (sub_nonpos.mpr (le_trans hx.2 hHc))]
  have hu0bound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u0 x ∧ u0 x ≤ H := by
    filter_upwards [hinterval (PParabolic.FunctionSpaces.Evolution.initialTime hbt), hinitial] with x hx htrace
    rw [← htrace]
    exact hx
  have hE0zero : (∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0) = 0 := by
    calc
      _ = ∫ x in PParabolic.euclideanBall (n := n) R, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hu0bound] with x hx
        rw [max_eq_right (sub_nonpos.mpr (le_trans hx.2 hHc))]
      _ = 0 := by simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpc0 : 0 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hp0 : 0 < p.val := hpc0.trans hp
  have hpcMul : 2 * (n : ℝ) < p.val * ((n : ℝ) + 1) :=
    (div_lt_iff₀ hden).mp hp
  have hlambda : 0 < lambda := by
    dsimp [lambda]
    nlinarith
  have hE0 : 0 ≤ E0 := le_of_eq hE0zero.symm
  have hterm1 : 0 ≤ S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hS _)) (Real.rpow_nonneg hE0 _)
  have hratio : 0 < S / R ^ p.val := by positivity
  have hterm2 : 0 ≤ (S / R ^ p.val) ^ (1 / (2 - p.val)) :=
    Real.rpow_nonneg (le_of_lt hratio) _
  have hbracket : 0 ≤
      S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
        (S / R ^ p.val) ^ (1 / (2 - p.val)) :=
    add_nonneg hterm1 hterm2
  have hcplus : c ≤ cplus := by
    dsimp [cplus]
    exact le_add_of_nonneg_right (mul_nonneg hC.le hbracket)
  have hterminal := hinterval (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
  have hterminalSmall : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R)),
      u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x ≤ cplus := by
    have hsmall : PParabolic.euclideanBall (n := n) (theta * R) ⊆ PParabolic.euclideanBall (n := n) R := by
      intro x hx
      have hthetaR : theta * R < R := by
        calc
          theta * R < 1 * R := mul_lt_mul_of_pos_right _htheta1 hR
          _ = R := one_mul R
      exact hx.trans hthetaR
    filter_upwards [ae_mono (Measure.restrict_mono hsmall le_rfl) hterminal] with x hx
    exact le_trans hx.2 (le_trans hHc hcplus)
  have hterminalZero : (fun x => max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R))] 0 := by
    filter_upwards [hterminalSmall] with x hx
    change max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) (0 : ℝ) = (0 : ℝ)
    rw [max_eq_right (sub_nonpos.mpr hx)]
  refine ⟨hzero, ?_, ?_⟩
  · exact hE0zero
  · calc
      _ = ∫ x, (0 : ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R)) :=
        integral_congr_ae hterminalZero
      _ = 0 := by simp
      _ ≤ ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S) :=
        integral_nonneg_of_ae hf0

/-- Assuming the full-energy witness `_henergy`, forced equation `_hequ`,
initial trace `_hinitial`, solution bound `_hbound`, and source integrability
and nonnegativity `_hf` and `_hf0`, the original forced solution satisfies a
one-step excess estimate whose initial excess is computed from its prescribed
`L²` trace. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_one_step_excess_estimate_from_source_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R b S c H : ℝ) (_hR : 0 < R) (hS : 0 < S) (_hc : 0 ≤ c)
        (u0 : PParabolic.Space n → ℝ)
        (_hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
        (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b + S))
        (zu : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
        (du : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
        (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b + S) → ℝ)
        (_henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) u zu du)
        (_hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) f zu du)
        (_hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hS)) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
        (_hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + S),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            0 ≤ u.interior t x ∧ u.interior t x ≤ H)
        (_hf : Integrable f
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)))
        (_hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S),
          0 ≤ f y),
        let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
        let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
        let cplus : ℝ := c + C *
          (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
            (S / R ^ p.val) ^ (1 / (2 - p.val)))
        (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
          max (u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x - cplus) 0) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S) := by
  obtain ⟨C, hC, hestimate⟩ := PParabolic.Boundary.Internal.Necessity.excess_below_level_from_original_data
    n hn p hp hp2 theta htheta0 htheta1
  refine ⟨C, hC, ?_⟩
  intro R b S c H hR hS hc u0 hu0 u zu du f henergy hequ hinitial hbound hf hf0
  dsimp only
  let hbt : b < b + S := lt_add_of_pos_right b hS
  by_cases hcH : c < H
  · have hmain := hestimate R b S c H hR hS hc hcH u0 hu0 u zu du f
      henergy hequ hinitial hbound hf hf0
    dsimp only at hmain
    rcases hmain with ⟨v, zv, dv, hrest⟩
    rcases hrest with ⟨_, hrest⟩
    rcases hrest with ⟨_, hrest⟩
    rcases hrest with ⟨_, hrest⟩
    rcases hrest with ⟨_, hrest⟩
    rcases hrest with ⟨_, hrest⟩
    rcases hrest with ⟨_, hfinal⟩
    exact hfinal
  · have hcase := Wiener.Necessity.excess_branch_of_level_ge_height n hn p hp hp2 theta htheta0 htheta1
      C hC R b S c H hR hS hc (le_of_not_gt hcH) u0 hu0 u zu du f henergy hequ
      hinitial hbound hf hf0
    dsimp only at hcase
    exact hcase.2.2

end Wiener.Necessity
