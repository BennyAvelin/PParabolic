/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.ExcessOneStepEstimateUse
public import PParabolic.Boundary.Necessity.IntrinsicRecurrence
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public import PParabolic.Boundary.Necessity.IntrinsicRadiusRatio
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
public import PParabolic.Boundary.Necessity.ExcessChooseNondecreasing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace Wiener.Necessity

/-- For positive `b` and `2n/(n+1) < p < 2`, the one-step excess estimate
determines a positive constant `Ctheta` for the intrinsic recurrence. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.iteration_recurrence_from_excess_constant
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (hC0 : 0 < C0)
    (b : ℤ → ℝ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧
    let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
    let Mbar : ℤ → ℝ := fun j =>
      if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
    let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
      PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
    (0 < Ctheta) ∧
      Mbar ((N : ℤ) - 2) = 0 ∧
      (∀ j, (N : ℤ) - 1 ≤ j → Mbar j = C0 * b j * r j ^ (n : ℝ)) ∧
      c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧
      Monotone c ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        0 ≤ c ⟨j, by omega⟩ - c ⟨j - 1, by omega⟩) ∧
      (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Ctheta *
          (Mbar (j - 1) ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) /
              (p.val + (n : ℝ) * (p.val - 2))) +
          (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p.val) ^ (1 / (2 - p.val)))) := by
  let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
  have htheta1 : theta < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 theta htheta0 htheta1
  let Ctheta : ℝ := Classical.choose hstep
  have hCtheta : 0 < Ctheta := (Classical.choose_spec hstep).1
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
  let Mbar : ℤ → ℝ := fun j =>
    if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
  let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
    PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  refine ⟨Ctheta, rfl, ?_⟩
  change (0 < Ctheta) ∧
    Mbar ((N : ℤ) - 2) = 0 ∧
    (∀ j, (N : ℤ) - 1 ≤ j → Mbar j = C0 * b j * r j ^ (n : ℝ)) ∧
    c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧
    Monotone c ∧
    (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      0 ≤ c ⟨j, by omega⟩ - c ⟨j - 1, by omega⟩) ∧
    (∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      c ⟨j, by omega⟩ = c ⟨j - 1, by omega⟩ + Ctheta *
        (Mbar (j - 1) ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) *
          (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) /
            (p.val + (n : ℝ) * (p.val - 2))) +
        (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p.val) ^ (1 / (2 - p.val))))
  have hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j := by
    intro j hj
    exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b j) j (hb j hj)
  have hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p.val = b j ^ (p.val - 2) * PParabolic.Capacity.Necessity.dyadicTime j := by
    intro j hj
    exact PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj)
  obtain ⟨hzero, hmono, _hnonneg, hrec, _hprefix⟩ :=
    PParabolic.Boundary.Internal.Necessity.infinite_intrinsic_recurrence_original n N p.val C0 Ctheta b r
      hn hpc hp2 hC0 hCtheta hb hr hintr
  refine ⟨hCtheta, ?_, ?_, hzero, hmono, ?_, ?_⟩
  · simp [Mbar]
  · intro j hj
    have hjne : j ≠ (N : ℤ) - 2 := by omega
    simp [Mbar, hjne]
  · intro j hj
    have hle : (⟨j - 1, by omega⟩ : {j : ℤ // (N : ℤ) - 2 ≤ j}) ≤
        ⟨j, by omega⟩ := by
      change j - 1 ≤ j
      omega
    have := hmono hle
    linarith
  · intro j hj
    have hmass : Mbar (j - 1) =
        (if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) := by
      by_cases hjfirst : j = (N : ℤ) - 1
      · subst j
        have hidx : (N : ℤ) - 1 - 1 = (N : ℤ) - 2 := by omega
        simp only [Mbar, if_pos hidx, if_true]
      · have hprev : j - 1 ≠ (N : ℤ) - 2 := by omega
        simp only [Mbar, if_neg hprev, if_neg hjfirst]
    change PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r ⟨j, by omega⟩ =
      PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r ⟨j - 1, by omega⟩ + Ctheta *
        (Mbar (j - 1) ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) *
          (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) /
            (p.val + (n : ℝ) * (p.val - 2))) +
        (2 * PParabolic.Capacity.Necessity.dyadicTime j / r j ^ p.val) ^ (1 / (2 - p.val)))
    rw [hrec j hj]
    rw [hmass]

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped ENNReal Topology BigOperators

namespace Wiener.Necessity

private theorem iteration_time_strict_mono (i : ℤ) :
    PParabolic.Boundary.Necessity.iterationTime i < PParabolic.Boundary.Necessity.iterationTime (i + 1) := by
  have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities (i + 1)
  have hidx : (i + 1 : ℤ) - 1 = i := by omega
  rw [hidx] at hid
  have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i + 1)
  rw [hid.1, hid.2.1]
  nlinarith

private theorem iteration_time_mono (i j : ℤ) (hij : i ≤ j) :
    PParabolic.Boundary.Necessity.iterationTime i ≤ PParabolic.Boundary.Necessity.iterationTime j := by
  have hstep (k : ℕ) : PParabolic.Boundary.Necessity.iterationTime i ≤ PParabolic.Boundary.Necessity.iterationTime (i + (k : ℤ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hidx : i + ((k + 1 : ℕ) : ℤ) = i + (k : ℤ) + 1 := by push_cast; omega
        rw [hidx]
        exact ih.trans (iteration_time_strict_mono (i + (k : ℤ))).le
  let k : ℕ := (j - i).toNat
  have hk : (k : ℤ) = j - i := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  have heq : i + (k : ℤ) = j := by omega
  rw [← heq]
  exact hstep k

private theorem iteration_time_negative (j : ℤ) : PParabolic.Boundary.Necessity.iterationTime j < 0 := by
  have hid := (PParabolic.Boundary.Internal.Necessity.iteration_time_identities j).2.1
  have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
  rw [hid]
  nlinarith

private theorem iteration_time_length (j : ℤ) :
    PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j = PParabolic.Boundary.Necessity.iterationTime j := by
  obtain ⟨hprev, hcurr, _hvol, _hdyadic⟩ := PParabolic.Boundary.Internal.Necessity.iteration_time_identities j
  rw [hprev, hcurr]
  ring

/-- Assuming `hEnergy`, `hEquation`, `htrace`, `hPbound`, `hballs`, `hfmeas`,
`hfbnd`, `hfnonneg`, and `hMassBudget`, the intrinsic levels satisfy the
recurrence and the slice-excess estimate on every iteration interval. -/
private theorem iteration_excess_by_induction_from_original_data
    (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (hC0 : 0 < C0)
    (b : ℤ → ℝ)
    (hb : ∀ j, (N : ℤ) - 1 ≤ j → 0 < b j)
    (hbratio : ∀ j, (N : ℤ) - 1 ≤ j →
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * b j ≤ b (j + 1) ∧
      b (j + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * b j)
    (a : ℝ) {D : Set (PParabolic.Space n)} (hoD : IsOpen D)
    (hbD : Bornology.IsBounded D)
    (haN : a ≤ PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2))
    (P : PParabolic.FunctionSpaces.Evolution.HPath D a 0)
    (z : PParabolic.FunctionSpaces.Evolution.Time a 0 → PParabolic.Sobolev p hoD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a 0 → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hEnergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hpc) P z d)
    (hEquation : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoD hbD
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hpc)
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a 0 => f (y.1, y.2.val)) z d)
    (tStart : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0)
    (htStart : tStart.val = PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2))
    (htrace : P tStart = 0)
    (H : ℝ)
    (hPbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x ∧ P t x ≤ H)
    (hballs : ∀ j, (N : ℤ) - 1 ≤ j →
      PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j) ⊆ D)
    (F : ℝ) (_hF : 0 ≤ F)
    (hfmeas : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j - 1))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j) => f (y.1, y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)))
    (hfbnd : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        |f (y.1, y.2.val)| ≤ F)
    (hfnonneg : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j),
        0 ≤ f (y.1, y.2.val))
    (hMassBudget : ∀ (j : ℤ) (_hj : (N : ℤ) - 1 ≤ j),
      (∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j))
        (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)) ≤
        C0 * b j * PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j ^ (n : ℝ)) :
    let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
      let Mbar : ℤ → ℝ := fun j =>
        if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
      let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
        PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
      let Mass : ℤ → ℝ := fun j =>
        ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          (PParabolic.euclideanBall (n := n) (r j))
          (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
      (Mbar ((N : ℤ) - 2) = 0 ∧
        c ⟨(N : ℤ) - 2, by omega⟩ = 0 ∧
        (∫ x in PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1)),
          max (P tStart x - c ⟨(N : ℤ) - 2, by omega⟩) 0) = 0 ∧
        Mass ((N : ℤ) - 1) ≤ Mbar ((N : ℤ) - 1) ∧
        r (N : ℤ) ≤ theta * r ((N : ℤ) - 1)) ∧
      ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
        ∃ tj : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0, tj.val = PParabolic.Boundary.Necessity.iterationTime j ∧
          (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
            max (P tj x - c ⟨j, by omega⟩) 0) ≤
          Mass j := by
  classical
  let theta : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
  have htheta1 : theta < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 theta htheta0 htheta1
  let Ctheta : ℝ := Classical.choose hstep
  have hCtheta : 0 < Ctheta := (Classical.choose_spec hstep).1
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
  let Mbar : ℤ → ℝ := fun j =>
    if j = (N : ℤ) - 2 then 0 else C0 * b j * r j ^ (n : ℝ)
  let c : {j : ℤ // (N : ℤ) - 2 ≤ j} → ℝ :=
    PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  let Mass : ℤ → ℝ := fun j =>
    ∫ y, f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
      (PParabolic.euclideanBall (n := n) (r j))
      (PParabolic.Boundary.Necessity.iterationTime (j - 1)) (PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j)
  have hr : ∀ j, (N : ℤ) - 1 ≤ j → 0 < r j := by
    intro j hj
    exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b j) j (hb j hj)
  have hintr : ∀ j, (N : ℤ) - 1 ≤ j →
      r j ^ p.val = b j ^ (p.val - 2) * PParabolic.Capacity.Necessity.dyadicTime j := by
    intro j hj
    exact PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj)
  have hinfinite := PParabolic.Boundary.Internal.Necessity.infinite_intrinsic_recurrence_original n N p.val C0 Ctheta b r
    hn hpc hp2 hC0 hCtheta hb hr hintr
  rcases hinfinite with ⟨hc0, hmono, hcAll, hrecurrence, _hprefix⟩
  have hMbar0 : Mbar ((N : ℤ) - 2) = 0 := by simp [Mbar]
  have hMbar : ∀ j, (N : ℤ) - 1 ≤ j → Mbar j = C0 * b j * r j ^ (n : ℝ) := by
    intro j hj
    have hjne : j ≠ (N : ℤ) - 2 := by omega
    simp [Mbar, hjne]
  have hcNonneg : ∀ (j : ℤ) (hj : (N : ℤ) - 2 ≤ j), 0 ≤ c ⟨j, hj⟩ := by
    intro j hj
    have hbase : c ⟨(N : ℤ) - 2, by omega⟩ ≤ c ⟨j, hj⟩ := by
      apply hmono
      exact show (⟨(N : ℤ) - 2, by omega⟩ : {j : ℤ // (N : ℤ) - 2 ≤ j}) ≤ ⟨j, hj⟩ from by
        change (N : ℤ) - 2 ≤ j
        exact hj
    change PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
        ⟨(N : ℤ) - 2, by omega⟩ ≤
      PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r ⟨j, hj⟩ at hbase
    rw [hc0] at hbase
    exact hbase
  let bShift : ℕ → ℝ := fun k => b ((N : ℤ) - 1 + (k : ℤ))
  have hbShift : ∀ k, 0 < bShift k := by
    intro k
    apply hb
    omega
  have hratioShift : ∀ k,
      (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) * bShift k ≤ bShift (k + 1) ∧
      bShift (k + 1) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ * bShift k := by
    intro k
    have h := hbratio ((N : ℤ) - 1 + (k : ℤ)) (by omega)
    have hk : ((N : ℤ) - 1 + (k : ℤ)) + 1 =
        (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    change (2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))) *
        b ((N : ℤ) - 1 + (k : ℤ)) ≤
        b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) ∧
      b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) ≤
        ((2 : ℝ) ^ ((-1 : ℝ) / (2 * (2 - p.val))))⁻¹ *
          b ((N : ℤ) - 1 + (k : ℤ))
    rw [← hk]
    exact h
  have hrShift := PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds ((N : ℤ) - 1) p.val p.pos hp2
    bShift hbShift hratioShift
  have hradStep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j),
      r (j + 1) ≤ theta * r j := by
    intro j hj
    let k : ℕ := (j - ((N : ℤ) - 1)).toNat
    have hk : (N : ℤ) - 1 + (k : ℤ) = j := by
      dsimp [k]
      omega
    have hk1 : (N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = j + 1 := by
      omega
    have hratio :
        PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)))
            ((N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) /
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (b ((N : ℤ) - 1 + (k : ℤ)))
            ((N : ℤ) - 1 + (k : ℤ)) ≤ (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)) := by
      simpa only [bShift, Nat.cast_add, Nat.cast_one] using (hrShift.1 k).2
    rw [hk, hk1] at hratio
    have hθeq : (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val)) = theta := rfl
    rw [hθeq] at hratio
    change r (j + 1) / r j ≤ theta at hratio
    exact (div_le_iff₀ (hr j hj)).mp hratio
  have htimeMono := iteration_time_mono
  have htimeNeg := iteration_time_negative
  have htimeLength := iteration_time_length
  have hsourceLower (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
      a ≤ PParabolic.Boundary.Necessity.iterationTime (j - 1) := by
    apply le_trans haN
    apply htimeMono
    omega
  have hsourceUpper (j : ℤ) : PParabolic.Boundary.Necessity.iterationTime j < 0 := htimeNeg j
  have hsourceEnd (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
      PParabolic.Boundary.Necessity.iterationTime (j - 1) + 2 * PParabolic.Capacity.Necessity.dyadicTime j ≤ 0 := by
    rw [htimeLength j]
    exact (hsourceUpper j).le
  have htimeEndpoint (j : ℤ) (hj : (N : ℤ) - 1 ≤ j) :
      ∃ tj : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0, tj.val = PParabolic.Boundary.Necessity.iterationTime j := by
    refine ⟨⟨PParabolic.Boundary.Necessity.iterationTime j, ⟨?_, (hsourceUpper j).le⟩⟩, rfl⟩
    apply le_trans haN
    apply htimeMono
    omega
  have hOneStep : ∀ (j : ℤ) (hj : (N : ℤ) - 1 ≤ j)
      (hprev : (∫ x in PParabolic.euclideanBall (n := n) (r j),
        max (P (⟨PParabolic.Boundary.Necessity.iterationTime (j - 1), ⟨hsourceLower j hj,
          (hsourceUpper (j - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
          c ⟨j - 1, by omega⟩) 0) ≤ Mbar (j - 1)),
      (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
        max (P (⟨PParabolic.Boundary.Necessity.iterationTime j, ⟨
          (le_trans haN (htimeMono ((N : ℤ) - 2) j (by omega))),
          (hsourceUpper j).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
          c ⟨j, by omega⟩) 0) ≤ Mass j := by
    intro j hj hprev
    let R := r j
    let S := 2 * PParabolic.Capacity.Necessity.dyadicTime j
    let tb := PParabolic.Boundary.Necessity.iterationTime (j - 1)
    have hR : 0 < R := hr j hj
    have hS : 0 < S := mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j)
    have htbs : tb + S = PParabolic.Boundary.Necessity.iterationTime j := by
      dsimp [tb, S]
      exact htimeLength j
    have hstart : a ≤ tb := hsourceLower j hj
    have hend : tb + S ≤ 0 := by rw [htbs]; exact (hsourceUpper j).le
    have hbt : tb < tb + S := lt_add_of_pos_right tb hS
    have hball := hballs j hj
    let Pwindow : PParabolic.FunctionSpaces.Evolution.HPath D tb (tb + S) :=
      PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hstart hend
    let Uwindow : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) tb (tb + S) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball Pwindow
    let zwindow : PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → PParabolic.Sobolev p hoD := fun t =>
      z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hstart hend t)
    let dwindow : PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD := fun t =>
      d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hstart hend t)
    let fwindow : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → ℝ := fun y => f (y.1, y.2.val)
    have hEnergyWindow : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc)
        Pwindow zwindow dwindow := by
      exact hEnergy.restrictWindow hstart hend
    have hEquationWindow : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoD hbD
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hpc)
        fwindow zwindow dwindow := by
      filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hstart hend).ae hEquation]
        with t ht
      exact ht
    have hpLocal : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
          2 * (n : ℝ) / ((n : ℝ) + 1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hpc
    have hrestricted :=
      PParabolic.Capacity.Internal.LocalEnergy.Singular.Comparison.restrict_forced_witness
        (hoU := PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (hbU := PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        hpLocal hball hEnergyWindow hEquationWindow
    let zlocal : PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → PParabolic.Sobolev p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) := fun t =>
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev
        p hoD (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) hball (zwindow t)
    let dlocal : PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) := fun t =>
      PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hball (dwindow t)
    have hEnergyLocal : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpLocal Uwindow zlocal dlocal := by
      simpa only [Uwindow, Pwindow, zlocal, dlocal] using hrestricted.1
    have hEquationLocal : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpLocal fwindow zlocal dlocal := by
      simpa only [zlocal, dlocal] using hrestricted.2
    have hboundLocal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure tb (tb + S),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          0 ≤ Uwindow.interior t x ∧ Uwindow.interior t x ≤ H := by
      apply Eventually.of_forall
      intro t
      have hglobal := hPbound (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hstart hend (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      have hsmall := ae_mono (Measure.restrict_mono hball le_rfl) hglobal
      have hrestrict := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hball (Pwindow.interior t)
      filter_upwards [hsmall, hrestrict] with x hx hval
      change Uwindow.interior t x = Pwindow.interior t x at hval
      rw [hval]
      exact hx
    let u0 : PParabolic.Space n → ℝ :=
      (Uwindow (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    have hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      Lp.memLp _
    have hinitial : (Uwindow (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0 :=
      Eventually.of_forall fun _ => rfl
    let flocal : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time tb (tb + S) → ℝ := fun y => f (y.1, y.2.val)
    have hfmeasLocal : AEStronglyMeasurable flocal
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) := by
      simpa only [flocal, R, S, tb] using hfmeas j hj
    have hμtime : IsFiniteMeasure
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) :=
      PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) tb (tb + S)
    have hfbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S),
        ‖flocal y‖ ≤ F := by
      filter_upwards [hfbnd j hj] with y hy
      change |f (y.1, y.2.val)| ≤ F at hy
      simpa only [flocal, Real.norm_eq_abs] using hy
    have hfint : Integrable flocal
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) := by
      exact @Integrable.of_bound (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time tb (tb + S)) ℝ _ inferInstance
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) tb (tb + S)) hμtime
        flocal hfmeasLocal F hfbound
    have hf0local : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (n := n) R) tb (tb + S), 0 ≤ flocal y := by
      simpa only [flocal, R, S, tb] using hfnonneg j hj
    have hprevEquality :
        (∫ x in PParabolic.euclideanBall (n := n) R,
          max (u0 x - c ⟨j - 1, by omega⟩) 0) =
        (∫ x in PParabolic.euclideanBall (n := n) R,
          max (P (⟨PParabolic.Boundary.Necessity.iterationTime (j - 1), ⟨hstart,
            (hsourceUpper (j - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
            c ⟨j - 1, by omega⟩) 0) := by
      apply integral_congr_ae
      have hrestrict := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hball
        (P (⟨PParabolic.Boundary.Necessity.iterationTime (j - 1), ⟨hstart,
          (hsourceUpper (j - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0))
      filter_upwards [hrestrict] with x hx
      change u0 x = P (⟨PParabolic.Boundary.Necessity.iterationTime (j - 1), ⟨hstart,
        (hsourceUpper (j - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x at hx
      rw [hx]
    have hE0bound :
        (∫ x in PParabolic.euclideanBall (n := n) R,
          max (u0 x - c ⟨j - 1, by omega⟩) 0) ≤ Mbar (j - 1) := by
      rw [hprevEquality]
      exact hprev
    have hcprev : 0 ≤ c ⟨j - 1, by omega⟩ :=
      hcNonneg (j - 1) (by omega)
    have hstepEstimate := (Classical.choose_spec hstep).2.1
    let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
    let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R,
      max (u0 x - c ⟨j - 1, by omega⟩) 0
    let cplus : ℝ := c ⟨j - 1, by omega⟩ + Ctheta *
      (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
        (S / R ^ p.val) ^ (1 / (2 - p.val)))
    have hEstimate := hstepEstimate R tb S (c ⟨j - 1, by omega⟩) H hR hS
      hcprev u0 hu0 Uwindow zlocal dlocal flocal hEnergyLocal hEquationLocal
      hinitial hboundLocal hfint hf0local
    have hcontract :
        (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
          max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) ≤ Mass j := by
      simpa only [lambda, E0, cplus, fwindow, flocal, R, S, tb] using hEstimate.1
    have hlambda : 0 < lambda := by
      simpa [lambda, add_comm] using PParabolic.Capacity.Internal.Necessity.lambda_pos n p.val hn hpc
    have halpha : 0 < p.val / lambda := div_pos p.pos hlambda
    have hbeta : 0 < 1 / (2 - p.val) := by positivity
    have hE0nonneg : 0 ≤ E0 := by
      apply integral_nonneg_of_ae
      exact Eventually.of_forall fun _ => le_max_right _ _
    have hMbarNonneg : 0 ≤ Mbar (j - 1) := by
      by_cases hfirst : j - 1 = (N : ℤ) - 2
      · simp [Mbar, hfirst]
      · rw [hMbar (j - 1) (by omega)]
        have hbprev := hb (j - 1) (by omega)
        have hrprev := hr (j - 1) (by omega)
        positivity
    have hE0Mbar : E0 ≤ Mbar (j - 1) := by
      exact hE0bound
    have hpow := Real.rpow_le_rpow hE0nonneg hE0Mbar halpha.le
    have hcoef : 0 ≤ S ^ (-(n : ℝ) / lambda) :=
      Real.rpow_nonneg hS.le _
    have hfirstTerm :
        S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) ≤
        S ^ (-(n : ℝ) / lambda) * Mbar (j - 1) ^ (p.val / lambda) :=
      mul_le_mul_of_nonneg_left hpow hcoef
    have hMbarEquation : Mbar (j - 1) =
        (if j = (N : ℤ) - 1 then 0 else C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) := by
      have hcond : j - 1 = (N : ℤ) - 2 ↔ j = (N : ℤ) - 1 := by omega
      simp [Mbar, hcond]
    have hfirstTermSource :
        S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) ≤
          (if j = (N : ℤ) - 1 then 0 else
            C0 * b (j - 1) * r (j - 1) ^ (n : ℝ)) ^
              (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (2 * PParabolic.Capacity.Necessity.dyadicTime j) ^ (-(n : ℝ) /
              ((n : ℝ) * (p.val - 2) + p.val)) := by
      calc
        _ ≤ S ^ (-(n : ℝ) / lambda) * Mbar (j - 1) ^ (p.val / lambda) :=
          hfirstTerm
        _ = _ := by
          rw [hMbarEquation]
          simp [S, lambda, add_comm, mul_comm]
    have hrecurrenceAt := hrecurrence j hj
    have hcplusLe : cplus ≤ c ⟨j, by omega⟩ := by
      dsimp [cplus, E0, lambda, c]
      rw [hrecurrenceAt]
      have heqExp : p.val + (n : ℝ) * (p.val - 2) =
          (n : ℝ) * (p.val - 2) + p.val := by ring
      rw [heqExp]
      have hnonnegCoef : 0 ≤ Ctheta := hCtheta.le
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hnonnegCoef
      exact add_le_add_left hfirstTermSource _
    have hballsmall : PParabolic.euclideanBall (n := n) (r (j + 1)) ⊆
        PParabolic.euclideanBall (n := n) (theta * R) := by
      intro x hx
      have hrad := hradStep j hj
      have hrad' : r (j + 1) ≤ theta * R := by simpa [R] using hrad
      exact hx.trans_le hrad'
    have hballtheta : PParabolic.euclideanBall (n := n) (theta * R) ⊆
        PParabolic.euclideanBall (n := n) R := by
      intro x hx
      have hthetaR : theta * R < R := by
        calc
          theta * R < 1 * R := mul_lt_mul_of_pos_right htheta1 hR
          _ = R := one_mul R
      exact hx.trans hthetaR
    let μR := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
    let μtheta := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R))
    let μsmall := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1)))
    have hμRfinite : IsFiniteMeasure μR :=
      isFiniteMeasure_restrict.mpr
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
    let cLp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) :=
      @Lp.const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite (c ⟨j, by omega⟩)
    let cplusLp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) :=
      @Lp.const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite cplus
    have hconst : (cLp : PParabolic.Space n → ℝ) =ᵐ[μR] fun _ => c ⟨j, by omega⟩ :=
      @Lp.coeFn_const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite
        (c ⟨j, by omega⟩)
    have hconstPlus : (cplusLp : PParabolic.Space n → ℝ) =ᵐ[μR] fun _ => cplus :=
      @Lp.coeFn_const (PParabolic.Space n) ℝ _ 2 μR inferInstance hμRfinite cplus
    have hterminalC : (fun x => max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x -
        c ⟨j, by omega⟩) 0) =ᵐ[μR]
        fun x => max ((Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cLp) x) 0 := by
      filter_upwards [Lp.coeFn_sub (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) cLp, hconst] with x hsub hc
      rw [hsub, ← hc]
      rfl
    have hterminalCplus : (fun x => max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) =ᵐ[μR]
        fun x => max ((Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cplusLp) x) 0 := by
      filter_upwards [Lp.coeFn_sub (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) cplusLp, hconstPlus]
        with x hsub hc
      rw [hsub, ← hc]
      rfl
    have hIntC := @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n
      (PParabolic.euclideanBall (n := n) R) hμRfinite (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cLp)
    have hIntCplus := @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n
      (PParabolic.euclideanBall (n := n) R) hμRfinite (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - cplusLp)
    have hsmallR : PParabolic.euclideanBall (n := n) (r (j + 1)) ⊆
        PParabolic.euclideanBall (n := n) R := hballsmall.trans hballtheta
    have hmeasureSmall : μsmall ≤ μR := by
      change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (j + 1))) ≤
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
      exact Measure.restrict_mono hsmallR le_rfl
    have hmeasureTheta : μtheta ≤ μR := by
      change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R)) ≤
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
      exact Measure.restrict_mono hballtheta le_rfl
    have hIntCsmall : Integrable
        (fun x => max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0) μsmall := by
      exact (hIntC.congr hterminalC.symm).mono_measure hmeasureSmall
    have hIntCplusTheta : Integrable
        (fun x => max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) μtheta := by
      exact (hIntCplus.congr hterminalCplus.symm).mono_measure hmeasureTheta
    have hpoint : ∀ᵐ x ∂μsmall,
        max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0 ≤
        max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 := by
      apply Eventually.of_forall
      intro x
      exact max_le_max_right 0
        (sub_le_sub_left hcplusLe (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x))
    have hnonnegPlus : ∀ᵐ x ∂μtheta,
        0 ≤ max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 :=
      Eventually.of_forall fun _ => le_max_right _ _
    have hmeasure : μsmall ≤ μtheta := Measure.restrict_mono hballsmall le_rfl
    have hcompareDomain :
        (∫ x, max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0 ∂μsmall) ≤
        ∫ x, max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μtheta := by
      calc
        _ ≤ ∫ x, max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μsmall :=
          integral_mono_ae hIntCsmall
            (hIntCplusTheta.mono_measure hmeasure) hpoint
        _ ≤ ∫ x, max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μtheta :=
          integral_mono_measure hmeasure hnonnegPlus hIntCplusTheta
    have hterminalAE :
        (fun x => max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0) =ᵐ[μsmall]
        fun x => max (P (⟨PParabolic.Boundary.Necessity.iterationTime j, ⟨
          le_trans haN (htimeMono ((N : ℤ) - 2) j (by omega)),
          (hsourceUpper j).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x - c ⟨j, by omega⟩) 0 := by
      let tjval : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0 := ⟨PParabolic.Boundary.Necessity.iterationTime j, ⟨
        le_trans haN (htimeMono ((N : ℤ) - 2) j (by omega)),
        (hsourceUpper j).le⟩⟩
      have hPwindowEnd : Pwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = P tjval := by
        dsimp [Pwindow, PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath]
        congr 1
        apply Subtype.ext
        change tb + S = PParabolic.Boundary.Necessity.iterationTime j
        exact htbs
      have hUend : Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hball (P tjval) := by
        change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hball
          (Pwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) = _
        rw [hPwindowEnd]
      have hrestrict := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hball (P tjval)
      have hsmallRestrict := ae_mono hmeasureSmall hrestrict
      filter_upwards [hsmallRestrict] with x hx
      have hvalue : Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x = P tjval x := by
        calc
          Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x =
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hball (P tjval)) x :=
            congrArg (fun u : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) => u x) hUend
          _ = P tjval x := hx
      rw [hvalue]
    calc
      (∫ x in PParabolic.euclideanBall (n := n) (r (j + 1)),
        max (P (⟨PParabolic.Boundary.Necessity.iterationTime j, ⟨
          le_trans haN (htimeMono ((N : ℤ) - 2) j (by omega)),
          (hsourceUpper j).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x - c ⟨j, by omega⟩) 0) =
          ∫ x, max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - c ⟨j, by omega⟩) 0 ∂μsmall := by
        rw [← integral_congr_ae hterminalAE]
      _ ≤ ∫ x, max (Uwindow (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 ∂μtheta := hcompareDomain
      _ ≤ Mass j := by
        simpa only [μtheta, Mass, R, S, tb] using hcontract

  have hsourceIndexBase (k : ℕ) : (N : ℤ) - 2 ≤ PParabolic.Capacity.Internal.Necessity.sourceIndex N k := by
    unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
    omega
  have hmain : ∀ k : ℕ,
      (∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1)),
        max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
          le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
          (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
          c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩) 0) ≤ Mass (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) := by
    intro k
    induction k with
    | zero =>
        have hidx : PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 = (N : ℤ) - 1 := by
          unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
          simp
        have hprevIdx : PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1 = (N : ℤ) - 2 := by omega
        let hj : (N : ℤ) - 1 ≤ PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 := by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega
        have hTraceEq :
            P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1), ⟨hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
              (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ :
              PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) = P tStart := by
          have htime :
              (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1),
                ⟨hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) = tStart := by
            apply Subtype.ext
            calc
              PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1) = PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2) :=
                congrArg PParabolic.Boundary.Necessity.iterationTime hprevIdx
              _ = tStart.val := htStart.symm
          exact congrArg P htime
        have hprevZero :
            (∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0)),
              max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1), ⟨
                hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ :
                PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x - c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩) 0) ≤
              Mbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1) := by
          have hzeroPath : P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1), ⟨
              hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
              (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ :
              PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) = 0 := by rw [hTraceEq, htrace]
          have hlevelBase :
              (⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩ :
                {j : ℤ // (N : ℤ) - 2 ≤ j}) = ⟨(N : ℤ) - 2, by omega⟩ := by
            apply Subtype.ext
            exact hprevIdx
          have hcprev : c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩ = 0 := by
            change PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
              ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩ = 0
            rw [hlevelBase]
            exact hc0
          have hzeroIntegrand :
              (fun x : PParabolic.Space n => max
                (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1), ⟨
                  hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                  c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩) 0) =ᵐ[
                PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0)))]
              fun _ => 0 := by
            have hzeroOuter :
                (fun x : PParabolic.Space n => P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1), ⟨
                  hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x) =ᵐ[
                  PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
              rw [hzeroPath]
              exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
            have hballMeasure :
                PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0))) ≤
                  PParabolic.FunctionSpaces.spatialMeasure D := by
              change volume.restrict (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0))) ≤
                volume.restrict D
              exact Measure.restrict_mono (hballs (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj) le_rfl
            have hzeroBall := hzeroOuter.filter_mono (ae_mono hballMeasure)
            filter_upwards [hzeroBall] with x hx
            rw [hx, hcprev]
            simp
          have hzeroIntegral :
              (∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0)),
                max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1), ⟨
                  hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj,
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                  c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N 0 - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩) 0) = 0 := by
            rw [integral_congr_ae hzeroIntegrand]
            simp
          rw [hzeroIntegral]
          simp [Mbar, hprevIdx]
        exact hOneStep (PParabolic.Capacity.Internal.Necessity.sourceIndex N 0) hj hprevZero
    | succ k ih =>
        have hj : (N : ℤ) - 1 ≤ PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) := by
          unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
          omega
        have hprevIdx : PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1 = PParabolic.Capacity.Internal.Necessity.sourceIndex N k := by
          unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
          omega
        have htprev :
            (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1), ⟨
              hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj,
              (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) =
            (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
              le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
              (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) := by
          apply Subtype.ext
          exact congrArg PParabolic.Boundary.Necessity.iterationTime hprevIdx
        have hprevRaw :
            (∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1))),
              max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1), ⟨
                hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj,
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩) 0) ≤
              Mbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1) := by
          have hmassPrev := hMassBudget (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)
          have hmassLeMbar : Mass (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) ≤ Mbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) := by
            rw [hMbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)]
            exact hmassPrev
          have hcurrentBall : PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1))) ⊆
              PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1)) := by
            have heq : PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) = PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1 := by
              unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
              omega
            rw [heq]
          have hballBig : PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1)) ⊆ D := by
            have heq : PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) = PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1 := by
              unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
              omega
            rw [← heq]
            exact hballs (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj
          have hrestrictPrev :
              (fun x => max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩) 0) =ᵐ[
                  PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1))))]
              fun x => max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1), ⟨
                hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj,
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩) 0 := by
            have hsamePath :
                (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                  le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)
                    (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) =
                (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1), ⟨
                  hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj,
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) :=
              htprev.symm
            rw [← hsamePath]
            have hlevelEq :
                (⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩ : {j : ℤ // (N : ℤ) - 2 ≤ j}) =
                ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩ := by
              apply Subtype.ext
              exact hprevIdx.symm
            have hlevels : c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩ =
                c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩ := by
              rw [hlevelEq]
            rw [hlevels]
          let μbig := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1)))
          have hμbig : IsFiniteMeasure μbig :=
            isFiniteMeasure_restrict.mpr
              (PParabolic.Analysis.isBounded_euclideanBall (n := n)
                (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1))).measure_lt_top.ne
          let cprevLp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1))) :=
            @Lp.const (PParabolic.Space n) ℝ _ 2 μbig inferInstance hμbig
              (c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩)
          have hIntBig := @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n
            (PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1))) hμbig
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hballBig
              (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)
                  (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0)) - cprevLp)
          have hprevIntegrand :
              (fun x => max
                (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                  le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)
                    (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                  c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩) 0) =ᵐ[μbig]
              fun x => max ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hballBig
                (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                  le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)
                    (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0)) - cprevLp) x) 0 := by
            have hvprev := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hballBig
              (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)
                  (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0))
            have hcprev := @Lp.coeFn_const (PParabolic.Space n) ℝ _ 2 μbig inferInstance hμbig
              (c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩)
            have hsub := Lp.coeFn_sub
              (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hballBig
                (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                  le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)
                    (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                  (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0)))
              cprevLp
            filter_upwards [hvprev, hcprev, hsub] with x hx hcx hsubx
            have hcval : cprevLp x = c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩ := by
              simpa only [Function.const_apply] using hcx
            rw [← hx, ← hcval, hsubx]
            rfl
          have hIntBigScalar := hIntBig.congr hprevIntegrand.symm
          have hmassRestrict := integral_mono_measure
            (Measure.restrict_mono hcurrentBall le_rfl)
            (Eventually.of_forall fun _ => le_max_right _ _) hIntBigScalar
          calc
            _ = ∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1))),
                  max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                    le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                    (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                    c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩) 0 := by
              exact integral_congr_ae hrestrictPrev.symm
            _ ≤ ∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N k + 1)),
                  max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N k), ⟨
                    le_trans haN (htimeMono ((N : ℤ) - 2) (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) (by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega)),
                    (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N k)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                    c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N k, hsourceIndexBase k⟩) 0 := hmassRestrict
            _ ≤ Mass (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) := ih
            _ ≤ Mbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N k) := hmassLeMbar
            _ = Mbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1) := by rw [hprevIdx]
        have hprevBound :
            (∫ x in PParabolic.euclideanBall (n := n) (r (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1))),
              max (P (⟨PParabolic.Boundary.Necessity.iterationTime (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1), ⟨
                hsourceLower (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj,
                (hsourceUpper (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1)).le⟩⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0) x -
                c ⟨PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1, by unfold PParabolic.Capacity.Internal.Necessity.sourceIndex; omega⟩) 0) ≤
              Mbar (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1) - 1) := by
          exact hprevRaw
        exact hOneStep (PParabolic.Capacity.Internal.Necessity.sourceIndex N (k + 1)) hj hprevBound
  have hbasePzero :
      (fun x : PParabolic.Space n => P tStart x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    rw [htrace]
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hbaseBallMeasure :
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1))) ≤
        PParabolic.FunctionSpaces.spatialMeasure D := by
    change volume.restrict (PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1))) ≤
      volume.restrict D
    exact Measure.restrict_mono (hballs ((N : ℤ) - 1) (by omega)) le_rfl
  have hbasePzeroBall := hbasePzero.filter_mono (ae_mono hbaseBallMeasure)
  have hcBase : c ⟨(N : ℤ) - 2, by omega⟩ = 0 := hc0
  have hbaseIntegrand :
      (fun x => max (P tStart x - c ⟨(N : ℤ) - 2, by omega⟩) 0) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1)))] fun _ => 0 := by
    filter_upwards [hbasePzeroBall] with x hx
    rw [hx, hcBase]
    simp
  have hbaseExcess :
      (∫ x in PParabolic.euclideanBall (n := n) (r ((N : ℤ) - 1)),
        max (P tStart x - c ⟨(N : ℤ) - 2, by omega⟩) 0) = 0 := by
    rw [integral_congr_ae hbaseIntegrand]
    simp
  have hbaseMass : Mass ((N : ℤ) - 1) ≤ Mbar ((N : ℤ) - 1) := by
    rw [hMbar ((N : ℤ) - 1) (by omega)]
    exact hMassBudget ((N : ℤ) - 1) (by omega)
  have hbaseRadius : r (N : ℤ) ≤ theta * r ((N : ℤ) - 1) := by
    have h := hradStep ((N : ℤ) - 1) (by omega)
    have heq : (N : ℤ) - 1 + 1 = (N : ℤ) := by omega
    rw [heq] at h
    exact h
  refine ⟨Ctheta, rfl, ?_⟩
  dsimp only [r, Mbar, c, Mass]
  refine ⟨⟨hMbar0, hcBase, hbaseExcess, hbaseMass, hbaseRadius⟩, ?_⟩
  intro j hj
  let tj : PParabolic.FunctionSpaces.Evolution.ClosedTime a 0 := ⟨PParabolic.Boundary.Necessity.iterationTime j, ⟨
    le_trans haN (htimeMono ((N : ℤ) - 2) j (by omega)),
    (hsourceUpper j).le⟩⟩
  refine ⟨tj, rfl, ?_⟩
  have hresult := hmain ((j - ((N : ℤ) - 1)).toNat)
  have hk : PParabolic.Capacity.Internal.Necessity.sourceIndex N ((j - ((N : ℤ) - 1)).toNat) = j := by
    unfold PParabolic.Capacity.Internal.Necessity.sourceIndex
    have hnat : (((j - ((N : ℤ) - 1)).toNat : ℕ) : ℤ) =
        j - ((N : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
    omega
  simpa only [hk, Mass] using hresult

end Wiener.Necessity
end
