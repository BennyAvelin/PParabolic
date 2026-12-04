/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.SourceMassDisplay
public import PParabolic.Obstacle.Penalty.ObstacleContact
public import PParabolic.Obstacle.Penalty.ObstacleContactQuantitative
public import PParabolic.Obstacle.Penalty.SmoothObstacle
public import PParabolic.Obstacle.Penalty.LocallyUniformPenaltyLimit
public import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Regularity.Evolution.PenaltyEquation
public import PParabolic.Existence.Reaction.SupplementRepresentatives.Compatibility
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Equation.Weak.Renormalized.MixedResidual
public import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
public import PParabolic.Regularity.Degenerate.ForcedOscillationAlgebra
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
import Mathlib.Tactic
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section

open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak
open scoped Topology ENNReal NNReal

namespace Wiener.Evolution.Penalty

private theorem smoothObstacle_raw_energy_from_original_witness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R b T : ℝ) (_hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z U G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall R ×ˢ Ioo b T)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  let zraw : ℝ → PParabolic.Sobolev p ho := fun t =>
    if ht : t ∈ Ioo b T then
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z ⟨t, ht⟩) else 0
  have hzprofile : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hz
  have hzfun : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zraw t.val) =
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) := by
    funext t
    dsimp [zraw]
    rw [dif_pos t.property]
  have hzsub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zraw t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [hzfun]
    exact hzprofile
  have hzraw : MemLp zraw p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff (b := b) (T := T) (f := zraw)).mp hzsub
  have hUmeas : AEStronglyMeasurable (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mpr
    have heq : PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime = U := by
      funext y
      rcases y with ⟨x, t⟩
      simp [PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime]
    simpa only [heq] using hrep.1
  have hGmeas : AEStronglyMeasurable (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mpr
    have heq : PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime = G := by
      funext y
      rcases y with ⟨x, t⟩
      simp [PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime]
    simpa only [heq] using hrep.2.1
  have hshareTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zraw t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U (x,t.val)) ∧
      ((zraw t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G (x,t.val)) := by
    filter_upwards [hzvalue, hrep.2.2] with t htShare htRep
    have hzAt : zraw t.val = PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t) := by
      dsimp [zraw]
      rw [dif_pos t.property]
    have hvalue : ((zraw t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
      rw [hzAt, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)).symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => (v : PParabolic.Space n → ℝ)) htShare))
    have hgrad : ((zraw t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      rw [hzAt, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
    have hUeq : (fun x : PParabolic.Space n => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
      simpa only [PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, dif_pos t.property] using htRep.1
    have hGeq : (fun x : PParabolic.Space n => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      simpa only [PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, dif_pos t.property] using htRep.2
    exact ⟨hvalue.trans hUeq.symm, hgrad.trans hGeq.symm⟩
  have hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zraw t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U (x,t)) ∧
      ((zraw t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G (x,t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hshareTime
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile ho hb zraw hzraw hUmeas hGmeas hshare
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen (hE := hE))

private theorem smoothObstacle_raw_supersolution_from_source_measure
    {n : ℕ} (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ))
    (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω U G) (μ : Measure Ω)
    (hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂volume) =
        ∫ y : Ω, φ.val y.val ∂μ) :
    PParabolic.IsWeakSupersolutionWith p Ω U G := by
  refine ⟨hE, ?_⟩
  intro φ hφ
  rw [hrepresentation φ]
  apply integral_nonneg
  intro y
  exact hφ y.val

private theorem smoothObstacle_original_contact_raw_supersolution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R b T : ℝ) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N:ℝ) * max (ψ (x,t.val)-s) 0) u)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R))
    (hzvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
    (Ucontact : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => Ucontact (y.1,y.2.val)) G)
    (μ : Measure (PParabolic.euclideanBall R ×ˢ Ioo b T))
    (hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ucontact
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
        ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ) :
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo b T)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => Ucontact (y.1,y.2.val)))
      (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) := by
  rcases hsol with ⟨_, z₀, d₀, hw₀⟩
  have hzeq : z =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] z₀ := by
    filter_upwards [hzvalue, hw₀.2.2.1] with t hzt hzero
    exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective hp (hzt.trans hzero.symm)
  have hzmem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae hzeq).mpr hw₀.1
  let Utime : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => Ucontact (y.1,y.2.val)
  have hE := smoothObstacle_raw_energy_from_original_witness hn p R b T hbt hp
    u z hzmem hzvalue Utime G hrep
  have hrepresentation' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => Ucontact (y.1,y.2.val)))
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
        ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ := by
    intro φ
    calc
      _ = ∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ucontact
            (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (show MeasurableSet
            (PParabolic.euclideanBall R ×ˢ Ioo b T) from
              (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioo)]
            with y hy
          rcases hy with ⟨_, ht⟩
          simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, ht]
      _ = _ := hrepresentation φ
  exact smoothObstacle_raw_supersolution_from_source_measure p
    (PParabolic.euclideanBall R ×ˢ Ioo b T)
    (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension Utime) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G)
    hE μ hrepresentation'

private theorem smoothObstacle_original_penalty_equation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (i : {N : ℕ // 1 ≤ N})
    (u : PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (huniq : ∀ v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
    (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) G)
    (hzvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
            (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)))
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
      ∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
        (i.val:ℝ) * max (ψ y-U y) 0 * φ.val y ∂volume := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  have hψsupportR : tsupport ψ ⊆ D ×ˢ Ioo b T := by
    intro y hy
    rcases hsψ hy with ⟨hx,ht⟩
    exact ⟨by change PParabolic.spatialLength y.1 < R; exact hx.trans hrR,ht⟩
  obtain ⟨ue,ze,de,Ue,Ge,hinit,hwe,hrepE,_henergy,_hpathbounds,hsource⟩ :=
    PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution n hn p hp R hR b T hbt a ha
      i.val i.property ψ hψ hcψ hψsupportR hψbounds
  have hsolE : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) ue :=
    ⟨hinit,ze,de,hwe⟩
  have hpath : ue = u := huniq ue hsolE
  subst ue
  have hzeq : z =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] ze := by
    filter_upwards [hzvalue,hwe.2.2.1] with t hzt hze
    exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective hp (hzt.trans hze.symm)
  have hrepE' : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z Ue Ge := by
    refine ⟨hrepE.1,hrepE.2.1,?_⟩
    filter_upwards [hrepE.2.2,hzeq] with t ht htz
    have hgrad : (ze t).gradientLp = (z t).gradientLp :=
      congrArg PParabolic.FunctionSpaces.DirichletSpace.gradientLp htz.symm
    have hgradAE : ((ze t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      rw [hgrad]
    exact ⟨ht.1,ht.2.trans hgradAE⟩
  let Utime : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U (y.1,y.2.val)
  have htransfer := PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_transfer
    u z Ue Utime Ge G hrepE' hrep
  intro φ
  let dt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    fderiv ℝ φ.val (y.1,y.2.val) (0,1)
  let dx : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec (fun k =>
      fderiv ℝ φ.val (y.1,y.2.val) (Pi.single k 1,0))
  have hsrc := hsource φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have hsrcEqE :
      (∫ y, -Ue y * dt y + inner ℝ (PParabolic.Equation.pFlux p (Ge y)) (dx y)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-Ue y) 0 * φ.val (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    simpa only [dt,dx] using hsrc.2.2
  have hsrcEqActual :
      (∫ y, -Utime y * dt y + inner ℝ (PParabolic.Equation.pFlux p (G y)) (dx y)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-Utime y) 0 * φ.val (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    calc
      _ = ∫ y, -Ue y * dt y + inner ℝ (PParabolic.Equation.pFlux p (Ge y)) (dx y)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards [htransfer.1,htransfer.2.1] with y hyU hyG
            simp [dt,dx,hyU,hyG]
      _ = ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-Ue y) 0 * φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hsrcEqE
      _ = ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-Utime y) 0 * φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards [htransfer.1] with y hyU
            simp [hyU]
  let Uext : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension Utime
  let Gext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
    dsimp [Ω,D]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hrawEq :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Uext Gext φ.val y ∂volume) =
      ∫ y in Ω, (i.val:ℝ) * max (ψ y-Uext y) 0 * φ.val y ∂volume := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Uext Gext φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
            rw [← hmeasure]
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Uext Gext φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            symm
            exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Uext Gext φ.val)
      _ = ∫ y, -Utime y * dt y + inner ℝ (PParabolic.Equation.pFlux p (G y)) (dx y)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards with y
            simp [Uext,Gext,dt,dx,Utime,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,PParabolic.FunctionSpaces.Internal.basisVec]
      _ = ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-Utime y) 0 * φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hsrcEqActual
      _ = ∫ y, (i.val:ℝ) * max (ψ y-Uext y) 0 * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
            simpa [Uext,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension] using
              (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
                (fun y => (i.val:ℝ) * max (ψ y-Uext y) 0 * φ.val y))
      _ = ∫ y in Ω, (i.val:ℝ) * max (ψ y-Uext y) 0 * φ.val y ∂volume := by
            rw [hmeasure]
  calc
    _ = ∫ y in Ω, (i.val:ℝ) * max (ψ y-Uext y) 0 * φ.val y ∂volume := by
      simpa [Uext,Gext] using hrawEq
    _ = ∫ y in Ω, (i.val:ℝ) * max (ψ y-U y) 0 * φ.val y ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioo)]
        with y hy
      rcases hy with ⟨_,ht⟩
      simp [Uext,Utime,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,ht]

private theorem smoothObstacle_energy_chain_from_source_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (i : {N : ℕ // 1 ≤ N})
    (u : PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
    (U : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (huniq : ∀ v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) v → v = u)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) G)
    (hzvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
    (hUbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ U (x,t.val) ∧ U (x,t.val) ≤ a)
    (C_S : ℝ)
    (hMass : (∫ y, (i.val:ℝ) * max (ψ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C_S) :
    MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 * U (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
        ∫ y, (i.val:ℝ) * max (ψ y-U y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 * U (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
        ∫ t, ∫ x, (i.val:ℝ) * max (ψ (x,t.val)-U (x,t.val)) 0 * U (x,t.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C_S ∧
      (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 * U (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 * U (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ a*C_S := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  have hψsupportR : tsupport ψ ⊆ D ×ˢ Ioo b T := by
    intro y hy
    rcases hsψ hy with ⟨hx,ht⟩
    change PParabolic.spatialLength y.1 < r at hx
    exact ⟨(lt_trans hx hrR),ht⟩
  obtain ⟨ue,ze,de,Ue,Ge,hinit,hwe,hrepE,henergy,_hpathbounds,_hsource⟩ :=
    PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution n hn p hp R hR b T hbt a ha
      i.val i.property ψ hψ hcψ hψsupportR hψbounds
  have hsolE : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) ue :=
    ⟨hinit,ze,de,hwe⟩
  have heq : ue = u := huniq ue hsolE
  subst ue
  have hzeq : z =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] ze := by
    filter_upwards [hzvalue,hwe.2.2.1] with t hzt hze
    exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective hp (hzt.trans hze.symm)
  have hrepE' : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) u z Ue Ge := by
    refine ⟨hrepE.1,hrepE.2.1,?_⟩
    filter_upwards [hrepE.2.2,hzeq] with t ht htz
    have hgrad : (ze t).gradientLp = (z t).gradientLp :=
      congrArg PParabolic.FunctionSpaces.DirichletSpace.gradientLp htz.symm
    have hgradAE : ((ze t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      rw [hgrad]
    exact ⟨ht.1,ht.2.trans hgradAE⟩
  let Utime : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U (y.1,y.2.val)
  have htransfer := PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_transfer
    u z Ue Utime Ge G hrepE' hrep
  let reaction : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0
  let fsub : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0
  let worksub : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => fsub y * U (y.1,y.2.val)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
      (D := D) (PParabolic.Analysis.isBounded_euclideanBall R) b T
  have hψcont : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1,y.2.val)) :=
    hψ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hfmeas : AEStronglyMeasurable fsub (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hψcont.aestronglyMeasurable.sub hrep.1)).const_mul (i.val:ℝ)
  have hfbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖fsub y‖ ≤ (i.val:ℝ)*a := by
    filter_upwards [] with y
    have hu := hUbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2) y.1
    have hψy := hψbounds (y.1,y.2.val)
    have hmax : max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 ≤ a :=
      max_le (sub_le_iff_le_add.mpr (hψy.2.trans (le_add_of_nonneg_right hu.1))) ha
    have hnonneg : 0 ≤ (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 :=
      mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)
  have hfmem : MemLp fsub 1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound hfmeas ((i.val:ℝ)*a) hfbound
  have hfint : Integrable fsub (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hfmem.integrable le_rfl
  have hworkmeas : AEStronglyMeasurable worksub (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hfmeas.mul (hrep.1)
  have hworkbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖worksub y‖ ≤ (i.val:ℝ)*a*a := by
    filter_upwards [hfbound] with y hfb
    have hu := hUbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2) y.1
    have hu' : 0 ≤ U (y.1,y.2.val) ∧ U (y.1,y.2.val) ≤ a := by
      simpa using hu
    have hfb' : |fsub y| ≤ (i.val:ℝ)*a := by
      simpa only [Real.norm_eq_abs] using hfb
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hu'.1]
    calc
      |fsub y| * U (y.1,y.2.val) ≤ ((i.val:ℝ)*a) * U (y.1,y.2.val) :=
        mul_le_mul_of_nonneg_right hfb' hu'.1
      _ ≤ ((i.val:ℝ)*a) * a :=
        mul_le_mul_of_nonneg_left hu'.2 (mul_nonneg (Nat.cast_nonneg _) ha)
      _ = (i.val:ℝ)*a*a := by ring
  have hworkmem : MemLp worksub 1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound hworkmeas ((i.val:ℝ)*a*a) hworkbound
  have hworkint : Integrable worksub (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hworkmem.integrable le_rfl
  have hrightint : Integrable (fun y => a*fsub y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [mul_comm] using hfint.const_mul a
  have hworkle : (∫ y, worksub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (∫ y, a*fsub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply integral_mono_ae hworkint hrightint
    filter_upwards [] with y
    have hu := hUbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2) y.1
    have hfnonneg : 0 ≤ fsub y := by
      dsimp [fsub]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    calc
      worksub y = fsub y * U (y.1,y.2.val) := rfl
      _ ≤ fsub y * a := mul_le_mul_of_nonneg_left hu.2 hfnonneg
      _ = a*fsub y := mul_comm _ _
  have hsourceEq : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, fsub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, (i.val:ℝ) * max (ψ y-U y) 0
        ∂volume.restrict Ω := by
    let raw : PParabolic.Space n × ℝ → ℝ := fun y =>
      (i.val:ℝ) * max (ψ y-U y) 0
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, raw (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards [] with y
        rfl
      _ = ∫ y, raw y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T raw
      _ = _ := by rw [hmeasure]
  have hsourcele : (∫ y, fsub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ C_S := by
    rw [hsourceEq]
    exact hMass
  have hworkbudget : (∫ y, worksub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ a*C_S := by
    calc
      _ ≤ ∫ y, a*fsub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hworkle
      _ = a * ∫ y, fsub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := integral_const_mul a fsub
      _ ≤ a*C_S := mul_le_mul_of_nonneg_left hsourcele ha
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Set.univ := by
      ext t
      change (b < t.val ∧ t.val ≤ T) ↔ True
      exact ⟨fun _ => trivial,fun _ => ⟨t.property.1,t.property.2.le⟩⟩
    simp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,hs]
  have hpair := htransfer.2.2.2.1 reaction (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
  have henergy' := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
  rw [hpair.1,hpair.2,hinit] at henergy'
  simp only [norm_zero] at henergy'
  rw [hfull] at henergy'
  have hworkprod : (∫ y, worksub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ t, ∫ x, reaction x t (U (x,t.val)) * U (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,worksub,fsub,reaction] using!
      (integral_prod_symm _ hworkint)
  rw [← hworkprod] at henergy'
  have hgradnonneg : 0 ≤ ∫ t, ∫ x, ‖G (x,t)‖^p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_nonneg
    intro t
    apply integral_nonneg
    intro x
    positivity
  have hterm : 0 ≤ ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖^2/2 := by positivity
  have henergybound : (∫ t, ∫ x, ‖G (x,t)‖^p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*C_S := by
    linarith [henergy',hworkbudget]
  have hzmem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae hzeq).mpr hwe.1
  have hsourceFull :
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ C_S := hsourcele
  have henergyWork :
      (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, worksub y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    have hterminalNonneg : 0 ≤ ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 := by positivity
    linarith only [henergy', hterminalNonneg]
  exact ⟨hzmem,hfint,hworkint,hsourceEq,hworkprod,hsourceFull,henergyWork,hworkbudget⟩

/-- The original smooth-obstacle sequence is a bounded weak supersolution, so
the local compactness theorem applies to its uniform limit and source-measure representatives. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_weak_limit_complete_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
      (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ) (C_S : ℝ)
      (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
      (G : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
      (μ : {N : ℕ // 1 ≤ N} → Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U ∧
      0 ≤ C_S ∧
      (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) (G i) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z i t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        IsLocallyFiniteMeasure (μ i) ∧ Measure.Regular (μ i) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y ∂volume) =
              ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂(μ i)) ∧
        ENNReal.ofReal (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
            (μ i) (Subtype.val ⁻¹' tsupport ψ)) ∧
      (∀ i, (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C_S) ∧
      (∀ i, MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
          ∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) ∧
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
          ∫ t, ∫ x, (i.val:ℝ) * max (ψ (x,t.val)-U i (x,t.val)) 0 * U i (x,t.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C_S ∧
        (∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
            (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ a*C_S) ∧
      ∃ (V : {y : PParabolic.Space n × ℝ // y ∈
          ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        Continuous V ∧
        TendstoUniformly (fun k y => U ⟨k+1,by omega⟩ y.1) V atTop ∧
        (∀ i, PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo b T)
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
            (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)))
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i))) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo b T)
          (fun y => if hy : y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)
            then V ⟨y,hy⟩ else 0) H ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
          K ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T →
          TendstoInMeasure (volume.restrict K)
            (fun j => PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G ⟨j+1,by omega⟩)) atTop H ∧
          ∀ W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp W p.q (volume.restrict K) →
            (∀ j, Integrable (fun y => inner ℝ
              (PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G ⟨j+1,by omega⟩) y)) (W y))
                (volume.restrict K)) ∧
            Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (H y)) (W y))
              (volume.restrict K) ∧
            Tendsto (fun j => ∫ y in K, inner ℝ
              (PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G ⟨j+1,by omega⟩) y)) (W y))
              atTop (𝓝 (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (H y)) (W y)))) ∧
        (∀ x t, t ∈ Icc b T → R ≤ PParabolic.spatialLength x →
          (if hy : (x,t) ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)
            then V ⟨(x,t),hy⟩ else 0) = 0) ∧
        (∀ x (hx : PParabolic.spatialLength x ≤ R),
          V ⟨(x,b), ⟨hx, ⟨le_rfl, hbt.le⟩⟩⟩ = 0) ∧
        ∃ Ulimit : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Ulimit (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
            MemLp w p.q (volume.restrict (Ioo b T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
                fun x => Ulimit (x,t)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {y | ψ y < Ulimit y}) Ulimit ∧
          PParabolic.IsWeakSolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ψ) Ulimit ∧
          (∀ y, y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
            (if hy : y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)
              then V ⟨y,hy⟩ else 0) = Ulimit y) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {y | ψ y < Ulimit y} →
            ∃ η : ℝ, 0 < η ∧ (∀ y ∈ K, 2*η ≤ Ulimit y-ψ y) ∧
              ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ y ∈ K,
                η ≤ U ⟨j+1,by omega⟩ y-ψ y ∧
                ((j+1:ℝ) * max (ψ y-U ⟨j+1,by omega⟩ y) 0 = 0)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {y | ψ y < Ulimit y}),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val)
              (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩
                {y | ψ y < Ulimit y})) ∧
            (∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩
                {y | ψ y < Ulimit y},
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val y ∂volume) = 0) := by
  obtain ⟨u,U,C_S,z,G,μ,hOriginal,hCS,hData,_hRealMass,hrealBound,_hSupEq,_hSupBound⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_source_mass_display_original hn p R a r b T hR ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds
  rcases PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hp ψ u U hOriginal with
    ⟨hsol,huniq,_hbounds,_hcap,hprops,_horder,_hcontact,V,hVcont,_hsub,hwhole,
      _hVbounds,_hVlip,_hsourceBound,_hresidual⟩
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  let Kc : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U ⟨j+1,by omega⟩ (y.1,y.2.val))
  let g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j =>
    PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G ⟨j+1,by omega⟩)
  let Vraw : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ Kc then V ⟨y,hy⟩ else 0
  have hΩ : IsOpen Ω := by
    dsimp [Ω]
    exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
  have hweak : ∀ i, PParabolic.IsWeakSupersolutionWith p Ω
      (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)))
      (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) := by
    intro i
    exact Wiener.Evolution.Penalty.smoothObstacle_original_contact_raw_supersolution hn p R b T hbt hp
      i.val ψ (u i) (hsol i) (z i) (hData i).2.1 (U i) (G i)
      (hData i).1 (μ i) (hData i).2.2.2.2.1
  have hbound : ∀ j, ∀ᵐ y ∂volume.restrict Ω, 0 ≤ v j y ∧ v j y ≤ a := by
    intro j
    filter_upwards [ae_restrict_mem hΩmeas] with y hy
    rcases hy with ⟨hx,ht⟩
    have hx' : PParabolic.spatialLength y.1 ≤ R := le_of_lt (by change PParabolic.spatialLength y.1 < R; exact hx)
    have ht' : y.2 ∈ Icc b T := ⟨ht.1.le,ht.2.le⟩
    have hbnd := (hprops ⟨j+1,by omega⟩).2.2.2.2.1 y.2 ht' y.1
    simpa [v, PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, hx, ht] using hbnd
  have hlim : ∀ᵐ y ∂volume.restrict Ω,
      Tendsto (fun j => v j y) atTop (𝓝 (Vraw y)) := by
    filter_upwards [ae_restrict_mem hΩmeas] with y hy
    rcases hy with ⟨hx,ht⟩
    have hx' : PParabolic.spatialLength y.1 ≤ R := le_of_lt (by change PParabolic.spatialLength y.1 < R; exact hx)
    have ht' : y.2 ∈ Icc b T := ⟨ht.1.le,ht.2.le⟩
    let zc : {y : PParabolic.Space n × ℝ // y ∈ Kc} := ⟨y,⟨hx',ht'⟩⟩
    have hpoint := hwhole.tendsto_at zc
    have hseq : (fun j => v j y) = fun k => U ⟨k+1,by omega⟩ zc.1 := by
      funext j
      simp [v, PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, zc, ht]
    have hyK : y ∈ Kc := ⟨hx',ht'⟩
    have hvalue : Vraw y = V zc := by
      dsimp [Vraw]
      rw [dif_pos hyK]
    rw [hvalue, hseq]
    exact hpoint
  have hweakNat : ∀ j, PParabolic.IsWeakSupersolutionWith p Ω (v j) (g j) := by
    intro j
    exact hweak ⟨j+1,by omega⟩
  have hVweak := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ a v g Vraw hweakNat hbound hlim
  rcases hVweak with ⟨H,hHweak,hlocal,_hMeasures⟩
  have hlocalClaims : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
      TendstoInMeasure (volume.restrict K) g atTop H ∧
      ∀ W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, MemLp W p.q (volume.restrict K) →
        (∀ j, Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (g j y)) (W y))
          (volume.restrict K)) ∧
        Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (H y)) (W y)) (volume.restrict K) ∧
        Tendsto (fun j => ∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (g j y)) (W y)) atTop
          (𝓝 (∫ y in K, inner ℝ (PParabolic.Equation.pFlux p (H y)) (W y))) := by
    intro K hK hKΩ
    obtain ⟨_hHmem,_hGbound,_hvalue,_hgradL1,_hGradAE,_hquant,hGmeasure,
      _hFluxMeasure,_hFluxL1,_hFluxBound,_hFluxMem,_hFluxMemAll,hpair⟩ :=
      hlocal K hK hKΩ
    refine ⟨hGmeasure,?_⟩
    intro W hW
    exact hpair W hW
  have hVside : ∀ x t, t ∈ Icc b T → R ≤ PParabolic.spatialLength x →
      Vraw (x,t) = 0 := by
    intro x t ht hx
    by_cases hxc : PParabolic.spatialLength x ≤ R
    · let zc : {y : PParabolic.Space n × ℝ // y ∈ Kc} := ⟨(x,t),⟨hxc,ht⟩⟩
      have hpoint := hwhole.tendsto_at zc
      have hzero : (fun k => U ⟨k+1,by omega⟩ (x,t)) = fun _ => 0 := by
        funext k
        exact (hprops ⟨k+1,by omega⟩).2.2.1 t ht x hx
      have hlimzero : Tendsto (fun k => U ⟨k+1,by omega⟩ (x,t)) atTop (𝓝 0) := by
        rw [hzero]
        exact tendsto_const_nhds
      have hval : Vraw (x,t) = V zc := by
        have hyK : (x,t) ∈ Kc := ⟨hxc,ht⟩
        dsimp [Vraw]
        rw [dif_pos hyK]
      have hseq : (fun k => U ⟨k+1,by omega⟩ (x,t)) =
          fun k => U ⟨k+1,by omega⟩ zc.1 := by rfl
      rw [hval]
      have hpoint' : Tendsto (fun k => U ⟨k+1,by omega⟩ (x,t)) atTop (𝓝 (V zc)) := by
        simpa [zc] using hpoint
      have heq := tendsto_nhds_unique hpoint' hlimzero
      exact heq
    · have hyK : (x,t) ∉ Kc := by
        simp only [Kc, Set.mem_prod, Set.mem_ofPred_eq]
        exact fun hy => hxc hy.1
      simp [Vraw, hyK]
  have hVinitial : ∀ (x : PParabolic.Space n) (hx : PParabolic.spatialLength x ≤ R),
      V ⟨(x,b), ⟨hx, ⟨le_rfl,hbt.le⟩⟩⟩ = 0 := by
    intro x hx
    let zc : {y : PParabolic.Space n × ℝ // y ∈ Kc} := ⟨(x,b), by
      change PParabolic.spatialLength x ≤ R ∧ b ∈ Icc b T
      exact ⟨hx,⟨le_rfl,hbt.le⟩⟩⟩
    have hpoint := hwhole.tendsto_at zc
    have hzero : (fun k => U ⟨k+1,by omega⟩ (x,b)) = fun _ => 0 := by
      funext k
      exact (hprops ⟨k+1,by omega⟩).2.2.2.1 x
    have hlimzero : Tendsto (fun k => U ⟨k+1,by omega⟩ (x,b)) atTop (𝓝 0) := by
      rw [hzero]
      exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hpoint hlimzero
    simpa [zc] using heq
  have henergyBound : ∀ i, MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
        ∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
        ∫ t, ∫ x, (i.val:ℝ) * max (ψ (x,t.val)-U i (x,t.val)) 0 * U i (x,t.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C_S ∧
      (∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 * U i (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ a*C_S := by
    intro i
    have hUbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x,
        0 ≤ U i (x,t.val) ∧ U i (x,t.val) ≤ a := by
      intro t x
      exact (hprops i).2.2.2.2.1 t.val t.property x
    exact Wiener.Evolution.Penalty.smoothObstacle_energy_chain_from_source_mass hn p R a r b T hR ha hrR hbt
      hp ψ hψ hcψ hsψ hψbounds i (u i) (z i) (U i) (G i) (huniq i)
      (hData i).1 (hData i).2.1 hUbound C_S (hrealBound i)
  let Kc : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  let Vraw : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ Kc then V ⟨y,hy⟩ else 0
  have hsψR : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro y hy
    rcases hsψ hy with ⟨hx,ht⟩
    exact ⟨by change PParabolic.spatialLength y.1 < R; exact hx.trans hrR,ht⟩
  obtain ⟨uR,vR,Ulimit,hsolR,hrepR,hboundsR,huniformR,hcontR,hweakR,hUboundsR,
      hinitR,hlateralR,hprofileR,hnoncontactR,hoffsupportR,hleastR⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_energy_obstacle_source hn p hp R b T a hR hbt ha ψ hψ hcψ hsψR hψbounds
  obtain ⟨hsol,huniq,_hbounded,_hcap,hprops,_horder,_hcontact,_Vcontact⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hp ψ u U hOriginal
  have hEqSpatial (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n)
      (hx : x ∈ PParabolic.euclideanBall R) :
      U ⟨j+1,by omega⟩ (x,t.val) = vR j (x,t.val) := by
    let i : {N : ℕ // 1 ≤ N} := ⟨j+1,by omega⟩
    have hpathNonneg (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ uR j t x := by
      filter_upwards [(hrepR j).2 t,
        ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet] with x hrep hx
      have hC : (x,t.val) ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
        ⟨subset_closure hx,t.property⟩
      have hbound := (hboundsR (x,t.val) hC).1 j
      rw [← hrep]
      exact hbound.1
    have huLiteral : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (uR j) := by
      obtain ⟨hinit,z,d,hw⟩ := hsolR j
      have htimeNonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior (uR j) t x :=
        Eventually.of_forall fun t => hpathNonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      have hEqReaction : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
          d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
            (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
          ∫ x, (i.val:ℝ) * max
            (ψ (x,t.val)-PParabolic.FunctionSpaces.Evolution.HPath.interior (uR j) t x) 0 *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
        filter_upwards [hw.2.2.2.2,htimeNonneg] with t heq hnonneg
        intro v
        rw [heq v]
        apply integral_congr_ae
        filter_upwards [hnonneg] with x hx
        simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
        rw [max_eq_left hx]
      have hwLiteral : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp
          (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (uR j) z d := by
        exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hEqReaction⟩
      exact ⟨hinit,z,d,hwLiteral⟩
    have hpath : uR j = u i := huniq i (uR j) huLiteral
    have hmap (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R) :
        (x,t.val) ∈ Kc := by
      constructor
      · change PParabolic.spatialLength x ≤ R
        change PParabolic.spatialLength x < R at hx
        exact le_of_lt hx
      · exact t.property
    let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y,t.val)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    have hcontOld : ContinuousOn (fun y => U i (y,t.val)) (PParabolic.euclideanBall R) := by
      change ContinuousOn (U i ∘ f) (PParabolic.euclideanBall R)
      exact (hprops i).1.comp hf.continuousOn (fun y hy => hmap y hy)
    have hmapR (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R) :
        f x ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
      ⟨subset_closure hx,t.property⟩
    have hcontNew : ContinuousOn (fun y => vR j (y,t.val)) (PParabolic.euclideanBall R) := by
      change ContinuousOn (vR j ∘ f) (PParabolic.euclideanBall R)
      exact (hrepR j).1.comp hf.continuousOn (fun y hy => hmapR y hy)
    have hae : (fun y => U i (y,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun y => vR j (y,t.val)) := by
      filter_upwards [(hprops i).2.1 t,(hrepR j).2 t] with y hyOld hyNew
      exact hyOld.trans ((congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T => q t y) hpath).symm.trans hyNew.symm)
    have hzero : (fun y => U i (y,t.val)-vR j (y,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 := by
      filter_upwards [hae] with y hy
      rw [hy]
      simp
    have hpoint := Measure.eqOn_open_of_ae_eq hzero (PParabolic.Analysis.isOpen_euclideanBall R)
      (hcontOld.sub hcontNew) continuousOn_const
    exact sub_eq_zero.mp (hpoint hx)
  have hEqLimit : ∀ y, y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T →
      Vraw y = Ulimit y := by
    intro y hy
    change y.1 ∈ PParabolic.euclideanBall R ∧ y.2 ∈ Ioo b T at hy
    rcases hy with ⟨hyx,hyt⟩
    let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨y.2,⟨hyt.1.le,hyt.2.le⟩⟩
    have hyK : y ∈ Kc := by
      have hys : PParabolic.spatialLength y.1 < R := by
        change PParabolic.spatialLength y.1 < R at hyx
        exact hyx
      exact ⟨le_of_lt hys,⟨hyt.1.le,hyt.2.le⟩⟩
    let zc : {y : PParabolic.Space n × ℝ // y ∈ Kc} := ⟨y,hyK⟩
    have hOldLim := hwhole.tendsto_at zc
    have hseq : (fun k => U ⟨k+1,by omega⟩ zc.1) = fun j => vR j y := by
      funext j
      exact hEqSpatial j t y.1 hyx
    have hNewLim := huniformR.tendsto_at (show y ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T from
      ⟨subset_closure hyx,⟨hyt.1.le,hyt.2.le⟩⟩)
    have hOldLim' : Tendsto (fun j => vR j y) atTop (𝓝 (V zc)) := by
      simpa only [hseq] using hOldLim
    have hvalue : Vraw y = V zc := by
      dsimp [Vraw]
      rw [dif_pos hyK]
    rw [hvalue]
    exact tendsto_nhds_unique hOldLim' hNewLim
  have hcompactGap : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {y | ψ y < Ulimit y} →
      ∃ η : ℝ, 0 < η ∧ (∀ y ∈ K, 2*η ≤ Ulimit y-ψ y) ∧
        ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ y ∈ K,
          η ≤ U ⟨j+1,by omega⟩ y-ψ y ∧
          ((j+1:ℝ) * max (ψ y-U ⟨j+1,by omega⟩ y) 0 = 0) := by
    intro K hK hKgap
    by_cases hne : K.Nonempty
    · have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T :=
        fun y hy => (hKgap hy).1
      have hKlim : K ⊆ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := by
        intro y hy
        rcases hKQ hy with ⟨hx,ht⟩
        exact ⟨le_of_lt (by change PParabolic.spatialLength y.1 < R at hx; exact hx),
          ⟨ht.1.le,ht.2.le⟩⟩
      have hKlimC : K ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
        intro y hy
        rcases hKQ hy with ⟨hx,ht⟩
        exact ⟨subset_closure hx,⟨ht.1.le,ht.2.le⟩⟩
      have hgapCont : ContinuousOn (fun y : PParabolic.Space n × ℝ => Ulimit y-ψ y) K := by
        exact ((hcontR.sub hψ.continuous.continuousOn).mono hKlimC)
      obtain ⟨y₀,hy₀,hmin⟩ := hK.exists_isMinOn hne hgapCont
      have hgapPos : 0 < Ulimit y₀-ψ y₀ := by
        exact sub_pos.mpr ((hKgap hy₀).2)
      let η : ℝ := (Ulimit y₀-ψ y₀)/2
      have hη : 0 < η := by dsimp [η]; linarith
      have hwholeUniform := (Metric.tendstoUniformly_iff.mp hwhole) η hη
      obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hwholeUniform
      refine ⟨η,hη,?_,?_⟩
      · intro y hy
        have hminy := hmin hy
        change Ulimit y₀-ψ y₀ ≤ Ulimit y-ψ y at hminy
        dsimp [η]
        linarith
      · refine ⟨j₀,?_⟩
        intro j hjN y hy
        have hyQ := hKQ hy
        have hyK : y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := hKlim hy
        let yc : {y : PParabolic.Space n × ℝ // y ∈
          ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} := ⟨y,hyK⟩
        have hclose := hj₀ j hjN yc
        rw [Real.dist_eq] at hclose
        have hEqValue : V yc = Ulimit y := by
          have hEq := hEqLimit y hyQ
          change (if hy : y ∈ Kc then V ⟨y,hy⟩ else 0) = Ulimit y at hEq
          rw [dif_pos hyK] at hEq
          simpa [yc] using hEq
        rw [hEqValue] at hclose
        have hlow := hmin hy
        change Ulimit y₀-ψ y₀ ≤ Ulimit y-ψ y at hlow
        have hgap : 2*η ≤ Ulimit y-ψ y := by
          dsimp [η]
          linarith
        have hcloseLower := (abs_lt.mp hclose).2
        have hres : η ≤ U ⟨j+1,by omega⟩ y-ψ y := by
          change Ulimit y-U ⟨j+1,by omega⟩ y < η at hcloseLower
          linarith
        refine ⟨hres,?_⟩
        rw [max_eq_right (by linarith : ψ y-U ⟨j+1,Nat.succ_le_succ (Nat.zero_le j)⟩ y ≤ 0)]
        simp
    · refine ⟨1,by norm_num,?_ ,?_⟩
      · intro y hy
        exact (hne ⟨y,hy⟩).elim
      · exact ⟨0,by intro j hj y hy; exact (hne ⟨y,hy⟩).elim⟩
  have hsameFamilyEquation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {y | ψ y < Ulimit y}),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val)
          (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩
            {y | ψ y < Ulimit y})) ∧
      (∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩
        {y | ψ y < Ulimit y},
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val y ∂volume) = 0 := by
    intro φ
    let W : Set (PParabolic.Space n × ℝ) :=
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {y | ψ y < Ulimit y}
    have hWΩ : W ⊆ Ω := by
      intro y hy
      have hy' : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩
          {y | ψ y < Ulimit y} := by simpa [W] using hy
      have hyc : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := hy'.1
      simpa [Ω, PParabolic.spaceTimeCylinder] using hyc
    let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hWΩ⟩
    let K : Set (PParabolic.Space n × ℝ) := tsupport φ.val
    have hK : IsCompact K := φ.property.2.1
    have hKW : K ⊆ W := φ.property.2.2
    have hKΩ : K ⊆ Ω := hKW.trans hWΩ
    have hKgap : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩
        {y | ψ y < Ulimit y} := by
      intro y hy
      exact hKW hy
    obtain ⟨η,hη,hgap,hsourceZero⟩ := hcompactGap K hK hKgap
    have htestLimit (φ' : PParabolic.Analysis.smoothTestSubmodule Ω) :
        Tendsto (fun j => ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (g j) φ'.val y ∂volume)
          atTop
          (𝓝 (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ'.val y ∂volume)) := by
      let K' : Set (PParabolic.Space n × ℝ) := tsupport φ'.val
      let μ := volume.restrict K'
      have hK' : IsCompact K' := φ'.property.2.1
      have hK'Ω : K' ⊆ Ω := φ'.property.2.2
      let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK'.measure_lt_top.ne
      obtain ⟨hHmem,_,hvalue,_,_,_,_,_,hfluxLimit,_,_,_,_⟩ := hlocal K' hK' hK'Ω
      have hVeqU : Vraw =ᵐ[μ] Ulimit := by
        filter_upwards [ae_restrict_mem hK'.isClosed.measurableSet] with y hy
        exact hEqLimit y (hK'Ω hy)
      have hvalue' : Tendsto
          (fun j => eLpNorm (fun y => v j y-Ulimit y) p.q μ) atTop (𝓝 0) := by
        have hnormEq (j : ℕ) :
            eLpNorm (fun y => v j y-Ulimit y) p.q μ =
              eLpNorm (fun y => v j y-Vraw y) p.q μ := by
          apply eLpNorm_congr_ae
          filter_upwards [hVeqU] with y hy
          simp [hy]
        exact hvalue.congr' (Eventually.of_forall fun j => (hnormEq j).symm)
      have hvi (j : ℕ) : MemLp (v j) p.q μ :=
        ((hweakNat j).1.memLp_compact hΩ hK' hK'Ω).1
      have hVmem : MemLp Vraw p.q μ := (hHweak.1.memLp_compact hΩ hK' hK'Ω).1
      have hui : MemLp Ulimit p.q μ := (memLp_congr_ae hVeqU).mp hVmem
      have hdt : MemLp (fun y => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ'.val y) p.dual.q μ := by
        exact ((((φ'.property.1.of_le (by simp) : ContDiff ℝ 1 φ'.val).continuous_fderiv
          (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
            (φ'.property.2.1.fderiv_apply ℝ (0,1))).neg.restrict K'
      let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
      have htimePair := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdt hui hvi hvalue'
      have hgradTest : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ'.val) ∞ μ :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
          (φ'.property.1.of_le (by simp)) φ'.property.2.1 ∞ volume).restrict K'
      have hgradj (j : ℕ) : MemLp (g j) p.q μ :=
        ((hweakNat j).1.memLp_compact hΩ hK' hK'Ω).2
      have hfluxj (j : ℕ) : MemLp (fun y => PParabolic.Equation.pFlux p (g j y)) p.dual.q μ :=
        PParabolic.Equation.Internal.memLp_pFlux p (hgradj j)
      have hfluxH : MemLp (fun y => PParabolic.Equation.pFlux p (H y)) p.dual.q μ :=
        PParabolic.Equation.Internal.memLp_pFlux p hHmem
      obtain ⟨hfluxIntegrable,hfluxHint,hfluxPair⟩ :=
        PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub μ
          (fun j y => PParabolic.Equation.pFlux p (g j y)) (fun y => PParabolic.Equation.pFlux p (H y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ'.val)
          (fun j => (hfluxj j).integrable p.dual.q_one_lt.le)
          (hfluxH.integrable p.dual.q_one_lt.le) hgradTest hfluxLimit
      have hsum := htimePair.add hfluxPair
      have heq (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ'.val y ∂volume) =
            ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ'.val y ∂μ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hyΩ => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p w J φ'.val
            (fun hyK => hyΩ (hK'Ω hyK))),
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hyK => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p w J φ'.val hyK)]
      have hsumeq (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (hT : Integrable (fun y => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ'.val y*w y) μ)
          (hX : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (J y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ'.val y)) μ) :
          (∫ y, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ'.val y*w y ∂μ) +
            (∫ y, inner ℝ (PParabolic.Equation.pFlux p (J y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ'.val y) ∂μ) =
              ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ'.val y ∂μ := by
        rw [← integral_add hT hX]
        apply integral_congr_ae
        filter_upwards with y
        dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
        ring
      have hiT (j : ℕ) : Integrable
          (fun y => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ'.val y*v j y) μ := hdt.integrable_mul (hvi j)
      have hiTu : Integrable
          (fun y => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ'.val y*Ulimit y) μ := hdt.integrable_mul hui
      have hsum' : Tendsto
          (fun j => ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (g j) φ'.val y ∂volume)
          atTop
          (𝓝 (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ'.val y ∂volume)) := by
        simpa only [hsumeq (v _) (g _) (hiT _) (hfluxIntegrable _),
          hsumeq Ulimit H hiTu hfluxHint, heq] using hsum
      exact hsum'
    have hseqEventually :
        (fun j => ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (g j) φΩ.val y ∂volume) =ᶠ[atTop]
          fun _ => (0:ℝ) := by
      obtain ⟨j₀,hj₀⟩ := hsourceZero
      filter_upwards [eventually_atTop.2 ⟨j₀,fun j hj => hj⟩] with j hj
      have hpenalty := Wiener.Evolution.Penalty.smoothObstacle_original_penalty_equation hn p R a r b T
        hR ha hrR hbt hp ψ hψ hcψ hsψ hψbounds
        ⟨j+1,by omega⟩ (u ⟨j+1,by omega⟩) (huniq ⟨j+1,by omega⟩)
        (z ⟨j+1,by omega⟩) (U ⟨j+1,by omega⟩) (G ⟨j+1,by omega⟩)
        (hData ⟨j+1,by omega⟩).1 (hData ⟨j+1,by omega⟩).2.1 φΩ
      have hsource :
          (∫ y in Ω, ((j+1:ℝ) * max (ψ y-U ⟨j+1,by omega⟩ y) 0) * φΩ.val y
            ∂volume) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [] with y
        by_cases hy : y ∈ K
        · have hzero := (hj₀ j hj y hy).2
          have hzero' : (j+1:ℝ) * max
              (ψ y-U ⟨j+1,by omega⟩ y) 0 = 0 := hzero
          simp [hzero']
        · have hφzero : φΩ.val y = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hmem => hy hmem)
          simp [hφzero]
      have hpenalty' :
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (g j) φΩ.val y ∂volume) =
            ∫ y in Ω, ((j+1:ℝ) * max (ψ y-U ⟨j+1,by omega⟩ y) 0) * φΩ.val y
              ∂volume := by
        simpa [v,g] using hpenalty
      rw [hpenalty',hsource]
    have hlimitZero :
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φΩ.val y ∂volume) = 0 := by
      have hconst := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
      have hseqZero := hconst.congr' hseqEventually.symm
      exact tendsto_nhds_unique (htestLimit φΩ) hseqZero
    have hIntEq :
        (∫ y in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val y ∂volume) =
          ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φΩ.val y ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hyW => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p Ulimit H φ.val
          (fun hyK => hyW (hKW hyK))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hyΩ => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p Ulimit H φΩ.val
            (fun hyK => hyΩ (hKΩ hyK)))]
    have hVeqUΩ : Vraw =ᵐ[volume.restrict Ω] Ulimit := by
      filter_upwards [ae_restrict_mem hΩmeas] with y hy
      have hyc : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
        simpa [Ω, PParabolic.spaceTimeCylinder] using hy
      exact hEqLimit y hyc
    have hEqIntegrand : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vraw H φ.val =ᵐ[volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val := by
      filter_upwards [hVeqUΩ] with y hy
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hIntegrableΩ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φΩ.val)
        (volume.restrict Ω) :=
      (hHweak.1.integrable_weakIntegrand hΩ φΩ).congr hEqIntegrand
    have hIntegrableW : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Ulimit H φ.val)
        (volume.restrict W) :=
      hIntegrableΩ.mono_measure (Measure.restrict_mono hWΩ le_rfl)
    exact ⟨hIntegrableW,hIntEq.trans hlimitZero⟩
  exact ⟨u,U,C_S,z,G,μ,hOriginal,hCS,hData,hrealBound,henergyBound,V,H,hVcont,hwhole,hweak,
    hHweak,hlocalClaims,hVside,hVinitial,Ulimit,hcontR,hprofileR,hnoncontactR,hoffsupportR,
    ⟨hEqLimit,hcompactGap,hsameFamilyEquation⟩⟩

end Wiener.Evolution.Penalty
