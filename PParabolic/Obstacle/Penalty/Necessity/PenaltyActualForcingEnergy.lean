/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
public import PParabolic.Obstacle.Penalty.PenalizationContinuityForWienerCriteria
public import PParabolic.Obstacle.Penalty.NecessityUniformSourceEnergy
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltySupremum
public import PParabolic.Obstacle.Penalty.Sufficiency.JointRepresentative
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltyIdentification
public import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
public import PParabolic.Equation.Scaling.Height
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Existence.LocalEnergy.Weak.Trace.Range
public import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
public import PParabolic.Obstacle.Penalty.WeakMajorant
public import PParabolic.Obstacle.Penalty.ZeroObstacle
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
public import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak Wiener.Capacity
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (R b T a : ℝ) (hbt : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (j : ℕ) (u : PParabolic.Space n × ℝ → ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t) :
    ∃ (f : PParabolic.Space n × ℝ → ℝ)
      (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)),
      Measurable f ∧
      (∀ᵐ y ∂(volume.prod volume), y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T →
        0 ≤ f y ∧ f y ≤ ((j+1:ℕ):ℝ)*a) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) ∧
      (∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T,
        f y = ((j+1:ℕ):ℝ) * max (ψ y-u y) 0) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioi
  let F : Q → ℝ := fun y => ((j+1:ℕ):ℝ) * max (ψ y.val-u y.val) 0
  have hF : Measurable F := by
    apply Continuous.measurable
    exact continuous_const.mul (((hψ.comp continuous_subtype_val).sub hu.domRestrict).max continuous_const)
  let f : PParabolic.Space n × ℝ → ℝ := Function.extend Subtype.val F (fun _ => 0)
  have hfm : Measurable f := (MeasurableEmbedding.subtype_coe hQ).measurable_extend hF measurable_const
  have hfQ (y : PParabolic.Space n × ℝ) (hy : y ∈ Q) : f y = ((j+1:ℕ):ℝ) * max (ψ y-u y) 0 := by
    exact (MeasurableEmbedding.subtype_coe hQ).injective.extend_apply F (fun _ => 0) ⟨y,hy⟩
  have hqin : ∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T, y ∈ Q := by
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hfb (y : PParabolic.Space n × ℝ) (hy : y ∈ Q) : 0 ≤ f y ∧ f y ≤ ((j+1:ℕ):ℝ)*a := by
    rw [hfQ y hy]
    have h := hψbound y
    have hu' := hubound y hy
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨_, Z, d, hW⟩ := hsol
  refine ⟨f, (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (Z t)), d, hfm, ?_, hW.toFullEnergyWitness hp, ?_, ?_, ?_⟩
  · exact Eventually.of_forall (fun y hy => hfb y (hqin y hy))
  · filter_upwards [hW.2.2.2.2,hrep] with t ht hrepT
    intro v
    rw [show d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (Z t)).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (P.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) by simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v]
    apply integral_congr_ae
    filter_upwards [hrepT, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet] with x hx hxD
    have hxQ : (x,t.val) ∈ Q := ⟨hxD,t.property.1⟩
    rw [hfQ _ hxQ]
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, ← hx, max_eq_left (hubound _ hxQ).1]
  · filter_upwards [hrep] with t ht
    filter_upwards [ht, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet] with x hx hxD
    rw [← hx]
    exact hubound _ ⟨hxD,t.property.1⟩
  · intro y hy
    exact hfQ y (hqin y hy)
end Wiener.Necessity
end
