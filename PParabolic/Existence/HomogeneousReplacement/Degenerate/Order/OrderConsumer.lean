/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.LowerComparison
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperConsumer
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Order consequences for the replacement candidates. The full candidates,
V-star derivatives, supplied U, and closed initial endpoint are retained.
These results prove comparison and make no existence or uniqueness claim. -/

public section
noncomputable section
open MeasureTheory Set Wiener.Evolution
namespace Wiener.Replacement

private theorem full_energy_homogeneous_order_original
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hi : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (hUn : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ v.interior t x ∧ v.interior t x ≤ U (x, t) := by
  have hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x := by
    filter_upwards [hU] with t ht
    filter_upwards [ht, ae_restrict_mem ho.measurableSet] with x hx hxD
    exact (hUn (x, t) hxD).trans_eq hx
  have hupper := PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_original hp hbt hv hu heV heU hf hl hi hU
  have hlower := PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_nonneg hp hbt hv hu heV hun hl hi
  filter_upwards [hupper] with t ht
  filter_upwards [ht, hlower (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy
  exact ⟨hy, hx⟩

/-- Assuming `hU` and `hUn` give the original solution's representative and
nonnegativity, `hf` gives nonnegative forcing, `hu` gives the forced energy
solution, and `hv` gives the zero-data energy solution with matching initial
and lateral data, the candidate lies between zero and the original solution. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.homogeneous_candidate_order_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (hUn : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hu : ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hv : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ v.interior t x ∧ v.interior t x ≤ U (x, t) := by
  obtain ⟨zu, du, huClass, huPDE⟩ := hu
  obtain ⟨hvInitial, hvLateral, zv, dv, hvClass, hvPDE⟩ := hv
  exact Wiener.Replacement.full_energy_homogeneous_order_original hp hbt hvClass huClass hvPDE huPDE hf
    hvLateral hvInitial hU hUn

/-- Specialization to bounded continuous `U` and the original `L∞` forcing
membership, yielding the order conclusion without changing representatives. -/
private theorem homogeneous_candidate_order_original_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R : ℝ) (b T : ℝ) (hbt : b < T) :
    let D := PParabolic.euclideanBall (n := n) (4 * R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4 * R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4 * R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
          ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
            PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) →
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ v.interior t x ∧ v.interior t x ≤ U (x, t) := by
  dsimp only
  intro u v U f _ _ hU hUn _ hf hu hv
  exact PParabolic.Existence.Internal.Replacement.homogeneous_candidate_order_original hn p _ _ _ hbt u v U f hU hUn hf hu hv

/-- The same bound of the original U is inherited by the full candidate. -/
private theorem homogeneous_candidate_bound_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (M : ℝ)
    (hM : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (hUn : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hu : ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hv : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |v.interior t x| ≤ M := by
  have horder := PParabolic.Existence.Internal.Replacement.homogeneous_candidate_order_original hn p ho hb hp hbt u v U f hU hUn hf hu hv
  filter_upwards [horder] with t ht
  filter_upwards [ht, ae_restrict_mem ho.measurableSet] with x hx hxD
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans ((le_abs_self _).trans (hM (x, t) hxD))

end Wiener.Replacement
