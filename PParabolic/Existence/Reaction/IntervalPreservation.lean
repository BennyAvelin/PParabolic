/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Reaction.IntervalInvariance
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution


/-! Interval preservation for the original evolution solution class.
Both positive-part tests are constructed from the original PDE witness.
The temporal identity is applied to the original path with its H threshold
and to its negation with threshold zero. Only the positive parts need V values.

-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

/-- Initial interval data and inward reaction signs preserve the interval
at every closed time. The ceiling is any real, the initial datum is any
original H class, and no energy or representative assumptions are added.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 g u)
    {a : ℝ} (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a)
    (hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y.1 y.2 0)
    (hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, g y.1 y.2 a ≤ 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a := by
  rcases h.exists_interval_tests hp hbt hg hi hg0 hga with hzero |
    ⟨d, threshold, upper, lower, hweak, hd, hc, hu, hl, _, _, htests⟩
  · exact u.interval_of_measure_eq_zero a hzero
  have huShared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (upper t)) hp) = Lp.posPart (u.interior t - threshold) :=
    htests.mono fun _ ht => ht.1
  have hlShared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (lower t)) hp) = Lp.posPart ((-u).interior t - 0) := by
    filter_upwards [htests] with t ht
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.neg_apply, sub_zero] using ht.2.1
  have huSign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, d t (upper t) ≤ 0 :=
    htests.mono fun _ ht => ht.2.2.1
  have hlSign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (-d t) (lower t) ≤ 0 :=
    htests.mono fun _ ht => ht.2.2.2
  obtain ⟨_, huEnergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt u threshold
    hd hu hweak huShared
  obtain ⟨_, hlEnergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (-u) 0
    hd.neg hl (hweak.neg hp) hlShared
  have huInitial : PParabolic.Analysis.Internal.Analysis.positivePartEnergy u0 threshold = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi, hc] with x hx hcx
    exact hx.2.trans_eq hcx.symm
  have hlInitial : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-u0) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi, Lp.coeFn_neg u0, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
      with x hx hn hz
    change (-u0) x = -u0 x at hn
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
    rw [hn, hz]
    exact neg_nonpos.mpr hx.1
  intro t
  have huEq := huEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  have hlEq := hlEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  have hinit : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u0 := h.1
  have hninit : (-u) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = -u0 := congrArg Neg.neg hinit
  rw [hinit, huInitial, sub_zero] at huEq
  rw [hninit, hlInitial, sub_zero] at hlEq
  have huI : (∫ τ, d τ (upper τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (huSign.filter_mono (ae_mono Measure.restrict_le_self))
  have hlI : (∫ τ, (-d τ) (lower τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hlSign.filter_mono (ae_mono Measure.restrict_le_self))
  have huZero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (u t) threshold = 0 :=
    le_antisymm (huEq.trans_le huI) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have hlZero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((-u) t) 0 = 0 :=
    le_antisymm (hlEq.trans_le hlI) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have hupper := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp huZero
  have hlower := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hlZero
  filter_upwards [hupper, hlower, hc, Lp.coeFn_neg (u t),
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hy hcx hn hz
  change (-(u t)) x = -(u t x) at hn
  change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
  change (-(u t)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hy
  rw [hn, hz] at hy
  exact ⟨neg_nonpos.mp hy, hx.trans_eq hcx⟩

/-- The same given joint representatives inherit the completed-product AE
interval bound. No new representatives are selected.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant_joint
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 g u)
    {a : ℝ} (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a)
    (hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y.1 y.2 0)
    (hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, g y.1 y.2 a ≤ 0)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ U y ∧ U y ≤ a := by
  have horder := h.interval_invariant hp hbt hg hi hg0 hga
  exact PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb u a hrep.1
    (hrep.2.2.mono fun _ ht => ht.1)
    (Eventually.of_forall fun t => horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

end Wiener.Evolution
