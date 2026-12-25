/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Source
public import PParabolic.Regularity.Singular.Mass.Energy
public import PParabolic.Regularity.Singular.Mass.Initial
import PParabolic.Existence.Reaction.IntervalPreservation
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The actual zero-initial-energy annular estimate from original solution data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution Caccioppoli

/-- The annular initial term is proved zero from the original support.
Bounded joint values and the physical gradient are constructed internally.
The upper annular height and all gradient estimates remain conclusions. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_original_annular_caccioppoli_constant (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (_hR : 0 < R)
      (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (T : ℝ) (hT : 0 < T)
      (M : ℝ) (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u →
      ∀ (η : PParabolic.Space n → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2} →
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∃ (z : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
        (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T)),
        (∃ d, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp (fun _ _ _ => 0) u z d) ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) u z U G ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T, 0 ≤ U y ∧ U y ≤ M) ∧
        Integrable (fun y => ‖G y‖ ^ p.val * η y.1 ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T) ∧
        Integrable (fun y => |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
          (∫ y, ‖G y‖ ^ p.val * η y.1 ^ p.val
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (6*R)) (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) ≤
          Cp * ∫ y, |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖ ^ p.val
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (6*R)) (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
  obtain ⟨Cp,hCp,hestimate⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_spatial_caccioppoli_constant p
  refine ⟨Cp,hCp,?_⟩
  intro n hn R hR hp T hT M u0 u hbound hsupport hsol η hη hcη hsη hη01
  let D := PParabolic.euclideanBall (n := n) (6*R)
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6*R)
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6*R)
  obtain ⟨z,d,hw⟩ := hsol.2
  obtain ⟨U,G,hrep,_hU2,_hGp⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z hw.1
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D 0 T 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hrange := hsol.interval_invariant_joint hp hT hzero hbound
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl) hrep
  have habs : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T, |U y| ≤ M :=
    hrange.mono (fun _ hy => (abs_of_nonneg hy.1).trans_le hy.2)
  have hsD : tsupport η ⊆ D := by
    intro x hx
    have hann := hsη hx
    change PParabolic.spatialLength x < 6*R
    linarith only [hann.2,hR]
  obtain ⟨hfull,hpde⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_full_witness hp hw
  obtain ⟨a,ha,hiG,hiS,he⟩ := hestimate n hn D ho hb hp 0 T hT η hη hcη hsD
    (fun x => (hη01 x).1) (fun x => (hη01 x).2) u
    (fun τ => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z τ)) d U M
    hfull hpde hrep.1 (hrep.2.2.mono (fun _ h => h.1)) habs
  have hrepA : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U a := by
    refine ⟨hrep.1,(Lp.memLp a).aestronglyMeasurable,?_⟩
    filter_upwards [hrep.2.2,ha] with τ hτ hat
    exact ⟨hτ.1,hat⟩
  have hinit : (∫ x, (u (PParabolic.FunctionSpaces.Evolution.initialTime hT) x)^2*η x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    rw [hsol.1]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_initial_energy_zero p hR u0 hsupport hsη
  refine ⟨z,U,a,⟨d,hw⟩,hrepA,hrange,hiG,hiS,?_⟩
  intro t
  have he' := he (PParabolic.FunctionSpaces.Evolution.initialTime hT) t t.property.1
  rw [hinit,zero_add] at he'
  have hnonneg : 0 ≤ ∫ x, (u t x)^2*η x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hη01 x).1 _)
  exact (le_add_of_nonneg_left hnonneg).trans he'

end Wiener.LocalEnergy.Singular
