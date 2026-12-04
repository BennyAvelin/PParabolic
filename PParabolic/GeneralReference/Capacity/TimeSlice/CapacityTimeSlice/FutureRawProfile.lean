/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
import PParabolic.Existence.Reaction.IntervalPreservation
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
import PParabolic.Equation.Weak.Basic.MeasureAdapters

/-! Future raw profile for the capacity time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter

namespace PParabolic.Internal.TierC.CapacityTimeSlice

/-- Turn the supplied
zero-reaction path and witness into one signed raw weak solution, preserving
the path and gradient sections and its a.e. interval bounds. -/
theorem pure_zero_future_raw {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (s c : ℝ) (hsc : s < c) (hpE : PParabolic.IsEnergyExponent n p)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier) (P : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c)
    (M : ℝ)
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 hpE hsc g (fun _ _ _ => 0) P)
    (Z : PParabolic.FunctionSpaces.Evolution.Time s c →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (d : PParabolic.FunctionSpaces.Evolution.Time s c →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (hwit : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
      D.geometry.1 D.geometry.2.2.1 hpE (fun _ _ _ => 0) P Z d) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier s c V G ∧
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D.carrier s c V G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
          (fun x => V (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (P.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (Z t).gradientLp) ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c,
          0 ≤ V y ∧ V y ≤ M := by
  let z : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.Sobolev p D.geometry.1 :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (Z t)
  have hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p D.geometry.1 D.geometry.2.2.1 hpE P z d :=
    hwit.toFullEnergyWitness hpE
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
      hn p D.geometry.1 D.geometry.2.2.1 hpE (fun _ => 0) z d := by
    filter_upwards [hwit.2.2.2.2] with t ht
    intro v
    simpa only [z,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  obtain ⟨V, G, hraw, hweak, hsections⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_raw_homogeneous_with_full_energy
      hn p D.geometry.1 D.geometry.2.2.1 hpE hsc P z d hE heq
  have hmeasV : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s c => V (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c) := by
    have hm := hraw.value_memLp.aestronglyMeasurable
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D.carrier s c] at hm
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime s c).aestronglyMeasurable_map_iff.mp hm
  have hmeasG : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s c => G (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c) := by
    have hm := hraw.gradient_memLp.aestronglyMeasurable
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D.carrier s c] at hm
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime s c).aestronglyMeasurable_map_iff.mp hm
  have hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
      D.geometry.1 D.geometry.2.2.1 P Z
      (fun y => V (y.1, y.2.val)) (fun y => G (y.1, y.2.val)) := by
    refine ⟨hmeasV, hmeasG, ?_⟩
    filter_upwards [hsections] with t ht
    exact ⟨ht.1, by simpa only [z,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht.2⟩
  let zeroReaction : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time s c → ℝ → ℝ :=
    fun _ _ _ => 0
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      D.carrier s c 0 zeroReaction := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Filter.Eventually.of_forall fun _ => continuous_const⟩,
      Filter.Eventually.of_forall fun _ => ?_⟩
    exact ⟨fun _ => by simp [zeroReaction], antitone_const⟩
  have hzeroLo : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c,
      0 ≤ zeroReaction y.1 y.2 0 := Filter.Eventually.of_forall fun _ => le_rfl
  have hzeroHi : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier s c,
      zeroReaction y.1 y.2 0 ≤ 0 := Filter.Eventually.of_forall fun _ => le_rfl
  have horder := hsol.interval_invariant_joint hpE hsc hzero hbound hzeroLo hzeroHi hrep
  have horderRaw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c,
      0 ≤ V y ∧ V y ≤ M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := s) (T := c) (P := fun y => 0 ≤ V y ∧ V y ≤ M)).mp horder
  exact ⟨V, G, hraw, hweak, hsections, horderRaw⟩


end PParabolic.Internal.TierC.CapacityTimeSlice
