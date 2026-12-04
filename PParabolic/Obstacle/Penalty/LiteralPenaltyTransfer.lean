/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Existence
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x) ∧
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u := by
  obtain ⟨huInit, z, d, hw⟩ := hu
  let uZero : PParabolic.FunctionSpaces.Evolution.HPath D b T := 0
  let z0 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun _ => 0
  let d0 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun _ => 0
  have hd0 : MemLp d0 (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact MemLp.of_bound aestronglyMeasurable_const 0
      (Eventually.of_forall fun _ => by simp [d0])
  have hd0eval (t : PParabolic.FunctionSpaces.Evolution.Time b T) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : d0 t v = 0 := by
    simp [d0]
  have hz0grad_ae (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ((z0 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
    simpa [z0] using
      (Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D))
  have hw0 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp uZero z0 d0 := by
    refine ⟨MemLp.zero', hd0, ?_, ?_⟩
    · exact Eventually.of_forall fun t => by
        simp [z0, uZero, PParabolic.FunctionSpaces.Evolution.HPath.interior]
    · intro v φ hφ hc hs
      simp only [uZero, PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.zero_apply,
        inner_zero_left, zero_mul, integral_zero, d0, zero_apply, neg_zero]
  have he0 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
      (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => 0) z0 d0 := by
    filter_upwards [Eventually.of_forall (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => True.intro)] with t _
    intro v
    have hflux : (fun x => inner ℝ (PParabolic.Equation.pFlux p ((z0 t).val.snd x))
        (v.gradientLp x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      filter_upwards [hz0grad_ae t] with x hx
      rw [hx]
      change inner ℝ (PParabolic.Equation.pFlux p (0 : PParabolic.HilbertVec n)) (v.gradientLp x) = 0
      simp only [PParabolic.Equation.Internal.pFlux_zero, inner_zero_left]
    rw [integral_congr_ae hflux]
    simp [d0]
  have huFull := hw.toFullEnergyWitness hp
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    (N : ℝ) * max (ψ (y.1, y.2.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior u y.2 y.1) 0
  have heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d := by
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    simpa only [f, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  have hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y := by
    apply Eventually.of_forall
    intro y
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hlat : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp uZero u := by
    refine ⟨fun t => -(z t), hw.1.neg, ?_⟩
    filter_upwards [hw.2.2.1] with t ht
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear hp) (-(z t)) =
      PParabolic.FunctionSpaces.Evolution.HPath.interior uZero t - PParabolic.FunctionSpaces.Evolution.HPath.interior u t
    rw [map_neg]
    change -(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =
      PParabolic.FunctionSpaces.Evolution.HPath.interior uZero t - PParabolic.FunctionSpaces.Evolution.HPath.interior u t
    rw [ht]
    simp [uZero, PParabolic.FunctionSpaces.Evolution.HPath.interior]
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uZero (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hzero
    have hpathzero : uZero (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = (0 : PParabolic.FunctionSpaces.ValueLp D) := by
      simp [uZero]
    change (uZero (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.FunctionSpaces.ValueLp D) x ≤
      (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hpathzero, huInit, hzero]
  have horder := PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    (b := b) (T := T) hp hbt hw0 huFull he0 heU hf hlat hi
  have hnonneg : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x := by
    intro t
    filter_upwards [horder t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hzero
    have hpathzero : uZero t = (0 : PParabolic.FunctionSpaces.ValueLp D) := by simp [uZero]
    change (uZero t : PParabolic.FunctionSpaces.ValueLp D) x ≤ (u t : PParabolic.FunctionSpaces.ValueLp D) x at hx
    rw [hpathzero] at hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ (u t : PParabolic.FunctionSpaces.ValueLp D) x at hx
    rw [hzero] at hx
    exact hx
  have hlast : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hw.2.2.2.2, Eventually.of_forall fun t =>
      (hnonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.FunctionSpaces.ValueLp D) x)] with t ht hsign
    intro v
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hsign] with x hx
    change 0 ≤ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.FunctionSpaces.ValueLp D) x at hx
    change (N : ℝ) * max (ψ (x,t.val) - (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.FunctionSpaces.ValueLp D) x) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x =
      (N : ℝ) * max (ψ (x,t.val) - max ((PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.FunctionSpaces.ValueLp D) x) 0) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x
    rw [max_eq_left hx]
  refine ⟨hnonneg, ⟨huInit, z, d, ?_⟩⟩
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hlast⟩

end Wiener.Evolution.Penalty
end
