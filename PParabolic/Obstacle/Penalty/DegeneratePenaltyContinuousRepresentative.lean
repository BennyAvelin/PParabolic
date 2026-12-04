/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.LocalEnergy.Degenerate.DegenerateContinuity
public import PParabolic.Obstacle.Penalty.SourceStep
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Evolution.Penalty

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_degenerate_penalty_continuous_representative
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b c T a : ℝ) (hR : 0 < R) (hbc : b < c) (hbt : b < T)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) (hN : 1 ≤ N) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbt 0 (fun x t s => (N:ℝ) * max (ψ (x,t.val)-s) 0) P ∧
      (∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) Q → Q = P) ∧
      ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ V : (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) → ℝ,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T U G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (P.interior t : PParabolic.Space n → ℝ)) ∧
        Continuous V ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
          ∀ hy : y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T,
            V ⟨y, ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩⟩ = U y) := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have hbase : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
      (div_lt_iff₀ hden).2 (by nlinarith)
    exact hbase.trans hp2
  obtain ⟨hpE, hg, ⟨P, hsol, huniq⟩⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_on_horizon n hn p hpc R hR b c hbc a ha ψ hψ hcψ
      hsψ hψbounds N hN T hbt
  have hzero : P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := hsol.1
  obtain ⟨z, d, hw⟩ := hsol.2
  have hψtime : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
      0 ≤ ψ (y.1,y.2.val) ∧ ψ (y.1,y.2.val) ≤ a :=
    Eventually.of_forall (fun y => hψbounds (y.1,y.2.val))
  have hcliplaw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T, ∀ s : ℝ,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s = (N:ℝ) * max (ψ (y.1,y.2.val)-max s 0) 0 :=
    Eventually.of_forall (fun _ _ => rfl)
  obtain ⟨Useed, Gseed, hrepSeed, _, _, _⟩ :=
    hw.exists_joint_energy_representatives hpE hbt hg
  obtain ⟨_hboundJoint, hclosed⟩ := hsol.clipped_bounds hpE hbt hg rfl hrepSeed
    (a := a) (N := (N:ℝ)) (ψ := fun x t => ψ (x,t.val)) hψtime hcliplaw
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  have horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (P.interior t : PParabolic.Space n → ℝ) x ∧ (P.interior t : PParabolic.Space n → ℝ) x ≤ a := by
    filter_upwards with t
    have ht := hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [ht] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  obtain ⟨U, G, hEnergy, hshare, hreaction, _hpositiveEquation⟩ :=
    hw.exists_forced_raw_joint_equation hpE hbt hg
  have hshareU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) :=
    hshare.mono (fun _ ht => ht.1)
  have hshareG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) :=
    hshare.mono (fun _ ht => ht.2)
  have hUboundSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ U (y.1,y.2.val) ∧
      U (y.1,y.2.val) ≤ a :=
    PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb P a
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D) (b := b) (T := T) (f := U)).mpr hEnergy.value_memLp).aestronglyMeasurable
      hshareU horder
  let fclip : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U (y.1,y.2.val))
  let fraw : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N:ℝ) * max (ψ y - U y) 0
  have hclipEq : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      fclip y = fraw (y.1,y.2.val) := by
    filter_upwards [hUboundSub] with y hy
    simp [fclip, fraw, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left hy.1]
  have hfraw : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fraw (y.1,y.2.val)) ⊤
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hfc : MemLp fclip ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hreaction ⊤
    exact (memLp_congr_ae hclipEq).mp hfc
  have hfboundSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |fraw (y.1,y.2.val)| ≤ (N:ℝ)*a := by
    filter_upwards [hUboundSub] with y hy
    have hmax : max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 ≤ a :=
      max_le (by linarith [hψbounds (y.1,y.2.val)]) ha
    dsimp [fraw]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg N)
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hFull := hw.toFullEnergyWitness hpE
  have heqClip : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hpE fclip Z d := by
    filter_upwards [hw.2.2.2.2, hshareU] with t ht hs
    intro v
    change d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    dsimp [fclip, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    rw [hx]
  have hWeakEquation (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, fraw (y.1,y.2.val) * φ.val (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    have hsigned := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation hn p ho hb hpE hbt
      P Z d hFull fclip (hreaction ⊤) heqClip U G hEnergy hshare φ
    calc
      _ = ∫ y, fclip y * φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hsigned
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hclipEq] with y hy
        rw [hy]
  have hEvolution : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb
      (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2)
      (fun x t _ => fraw (x,t.val)) P z d := by
    refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
    filter_upwards [hw.2.2.2.2, hshareU, horder] with t ht hs ho'
    intro v
    change d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, fraw (x,t.val) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2) v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D
    calc
      _ = ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (P.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := ht v
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hs, ho'] with x hx hxord
        simp [fraw, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, hx, max_eq_left hxord.1]
  have hsolOriginal : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpE hbt 0
      (fun x t s => (N:ℝ) * max (ψ (x,t.val)-s) 0) P := by
    refine ⟨hzero, z, d, ?_⟩
    refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
    filter_upwards [hw.2.2.2.2, horder] with t ht ho'
    intro v
    calc
      d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (P.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := ht v
      _ = ∫ x, (N:ℝ) * max (ψ (x,t.val) - (P.interior t : PParabolic.Space n → ℝ) x) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [ho'] with x hx
        simp [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left hx.1]
  have hRep := hshareU
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
    dsimp only [Ω]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfrawCylinder : MemLp fraw ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (f := fraw)).mp hfraw
    exact h
  have hfmeas : AEStronglyMeasurable fraw (volume.restrict Ω) := by
    rw [← hmeasure]
    exact hfrawCylinder.aestronglyMeasurable
  have hfboundCylinder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |fraw y| ≤ (N:ℝ)*a := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => |fraw y| ≤ (N:ℝ)*a)).mp hfboundSub
    simpa [fraw] using h
  have hfBound : ∀ᵐ y ∂volume.restrict Ω, |fraw y| ≤ (N:ℝ)*a := by
    rw [← hmeasure]
    exact hfboundCylinder
  have hUabsSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |U (y.1,y.2.val)| ≤ a := by
    filter_upwards [hUboundSub] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1, ha], hy.2⟩
  have huBoundCylinder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |U y| ≤ a := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => |U y| ≤ a)).mp hUabsSub
    simpa using h
  have huBound : ∀ᵐ y ∂volume.restrict Ω, |U y| ≤ a := by
    rw [← hmeasure]
    exact huBoundCylinder
  have hEvolutionForce : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hpE
      (fun x t _ => fraw (x,t.val)) P z d := by
    refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
    filter_upwards [hw.2.2.2.2, hshareU, horder] with t ht hs ho'
    intro v
    calc
      d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (P.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := ht v
      _ = ∫ x, fraw (x,t.val) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [hs, ho'] with x hx hxord
        simp [fraw, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, hx, max_eq_left hxord.1]
  have hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val)
          (volume.restrict Ω) ∧
      Integrable (fun y => fraw y * φ.val y) (volume.restrict Ω) ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂volume.restrict Ω) =
        ∫ y, fraw y * φ.val y ∂volume.restrict Ω := by
    intro φ
    let φc : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) := φ
    have hweakIntCyl : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEnergy) hb φ.property.1 φ.property.2.1)
    obtain ⟨Bφ,hBφ⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
    have hφmeas : AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => φ.val (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      (φ.property.1.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
    have hsourceIntST : Integrable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fraw (y.1,y.2.val) * φ.val (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
        isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
      let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
        inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
      have hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
          ‖φ.val (y.1,y.2.val)‖ ≤ Bφ :=
        Eventually.of_forall (fun y => hBφ (y.1,y.2.val))
      have hInt : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fraw (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hfraw.integrable le_top
      simpa only [mul_comm] using hInt.bdd_mul hφmeas hfb
    have hsourceIntCyl : Integrable (fun y : PParabolic.Space n × ℝ => fraw y * φ.val y)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      apply memLp_one_iff_integrable.mp
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D) (b := b) (T := T) (f := fun y : PParabolic.Space n × ℝ => fraw y * φ.val y)).mp
      exact memLp_one_iff_integrable.mpr hsourceIntST
    have hEqST := hWeakEquation φc
    have hEqCyl : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, fraw y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      calc
        _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
          (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val)).symm
        _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
              fraw (y.1,y.2.val) * φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hEqST
        _ = _ := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
          (fun y : PParabolic.Space n × ℝ => fraw y * φ.val y)
    rw [hmeasure] at hweakIntCyl hsourceIntCyl hEqCyl
    exact ⟨hweakIntCyl, hsourceIntCyl, hEqCyl⟩
  obtain ⟨V, hVcont, _hVbound, _hVzero, _hVmodulus, hVae⟩ :=
    PParabolic.IsWeakForcedSolution.continuous_closure
      hn p hp2 R b T ((N:ℝ)*a) hR hbt U fraw G hEnergy hfmeas hfBound hweak a huBound
      P z d hEvolutionForce hzero hRep
  refine ⟨hpE, P, hsol, hsolOriginal, huniq, U, G, V, hEnergy, hshareU, hVcont, hVae⟩

end Penalty
