/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.DegeneratePenaltyContinuousRepresentative
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Elliptic.LocalEnergy.Degenerate.FullBoundaryContinuity
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.ExteriorDensity
public import PParabolic.Regularity.Singular.Lower.BallBoundary
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

@[expose] public section
noncomputable section
namespace Wiener.Evolution.Penalty
open Set MeasureTheory Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem exists_degenerate_penalty_continuous_representative_with_source_clauses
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
            V ⟨y, ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩⟩ = U y) ∧
        (∀ q, q.1.1 ∉ PParabolic.euclideanBall R ∨ q.1.2 = b → V q = 0) ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
          |(N:ℝ) * max (ψ y - U y) 0| ≤ (N:ℝ) * a) ∧
        (∃ δ : ℝ, 0 < δ ∧ b + δ < T ∧
          (∀ x, ∀ t ∈ Icc b (b+δ), ψ (x,t) = 0) ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+δ → P t = 0) ∧
        (∀ x0, x0 ∈ frontier (PParabolic.euclideanBall (n := n) R) →
          ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
            ∀ s : ℝ, 0 < s → s ≤ r0 →
                ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
                volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ PParabolic.euclideanBall R)) := by
  obtain ⟨hpE, P, hsolClip, hsolOriginal, huniq, _⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_degenerate_penalty_continuous_representative
      n hn p hp2 R b c T a hR hbc hbt ha ψ hψ hcψ hsψ hψbounds N hN
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let Ωc : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  obtain ⟨z, d, hw⟩ := hsolClip.2
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ hψbounds
  obtain ⟨U, G, hEnergy, hshare, hreaction, _⟩ :=
    hw.exists_forced_raw_joint_equation hpE hbt hg
  have hshareU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) :=
    hshare.mono fun _ ht => ht.1
  have hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb P z
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val))
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val)) := by
    exact ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D) (b := b) (T := T) (f := U)).mpr hEnergy.value_memLp |>.aestronglyMeasurable,
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D) (b := b) (T := T) (f := G)).mpr hEnergy.gradient_memLp |>.aestronglyMeasurable,
      hshare⟩
  have hψtime : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ψ (y.1,y.2.val) ∧ ψ (y.1,y.2.val) ≤ a :=
    Eventually.of_forall fun y => hψbounds (y.1,y.2.val)
  have hcliplaw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s =
        (N:ℝ) * max (ψ (y.1,y.2.val)-max s 0) 0 :=
    Eventually.of_forall fun _ _ => rfl
  obtain ⟨hUclosed, hPclosed⟩ := hsolClip.clipped_bounds hpE hbt hg rfl hrep
    (a := a) (N := (N:ℝ)) (ψ := fun x t => ψ (x,t.val)) hψtime hcliplaw
  have horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (P.interior t : PParabolic.Space n → ℝ) x ∧ (P.interior t : PParabolic.Space n → ℝ) x ≤ a := by
    filter_upwards with t
    have ht := hPclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [ht] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  have hUboundSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ U (y.1,y.2.val) ∧ U (y.1,y.2.val) ≤ a :=
    hUclosed.mono fun _ hy => ⟨hy.1,hy.2.1⟩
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
    exact (memLp_congr_ae hclipEq).mp (hreaction ⊤)
  have hfboundSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      |fraw (y.1,y.2.val)| ≤ (N:ℝ)*a := by
    filter_upwards [hUboundSub] with y hy
    have hmax : max (ψ (y.1,y.2.val)-U (y.1,y.2.val)) 0 ≤ a :=
      max_le (by linarith [hy.1,(hψbounds (y.1,y.2.val)).2]) ha
    dsimp [fraw]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg N)
  have hUabsSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      |U (y.1,y.2.val)| ≤ a := by
    filter_upwards [hUboundSub] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1,ha],hy.2⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
    dsimp only [Ω, Ωc]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfrawCylinder : MemLp fraw ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (f := fraw)).mp hfraw
  have hfmeas : AEStronglyMeasurable fraw (volume.restrict Ω) := by
    rw [← hmeasure]
    exact hfrawCylinder.aestronglyMeasurable
  have hfboundCylinder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      |fraw y| ≤ (N:ℝ)*a := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T)
      (P := fun y => |fraw y| ≤ (N:ℝ)*a)).mp hfboundSub
    simpa [fraw] using h
  have hfBound : ∀ᵐ y ∂volume.restrict Ω,
      |fraw y| ≤ (N:ℝ)*a := by
    rw [← hmeasure]
    exact hfboundCylinder
  have huBoundSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      |U (y.1,y.2.val)| ≤ a := hUabsSub
  have huBoundCylinder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |U y| ≤ a := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => |U y| ≤ a)).mp huBoundSub
  have huBound : ∀ᵐ y ∂volume.restrict Ω, |U y| ≤ a := by
    rw [← hmeasure]
    exact huBoundCylinder
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hFull := hw.toFullEnergyWitness hpE
  have heqClip : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hpE fclip Z d := by
    filter_upwards [hw.2.2.2.2, hshare] with t ht hs
    intro v
    change d t v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hs.1] with x hx
    dsimp [fclip, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty]
    rw [hx]
  have hWeakEquation (φ : PParabolic.Analysis.smoothTestSubmodule Ωc) :
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        fraw (y.1,y.2.val) * φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    have hsigned := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation hn p ho hb hpE hbt
      P Z d hFull fclip (hreaction ⊤) heqClip U G hEnergy hshare φ
    calc
      _ = ∫ y, fclip y * φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hsigned
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hclipEq] with y hy
        rw [hy]
  have hEvolutionForce : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb
      (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2)
      (fun x t _ => fraw (x,t.val)) P z d := by
    refine ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
    filter_upwards [hw.2.2.2.2, hshare, horder] with t ht hs ho'
    intro v
    change d t v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, fraw (x,t.val) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp2) v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D
    calc
      _ = ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (P.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := ht v
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hs.1, ho'] with x hx hxord
        simp [fraw, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, hx, max_eq_left hxord.1]
  have hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val) (volume.restrict Ω) ∧
      Integrable (fun y => fraw y * φ.val y) (volume.restrict Ω) ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂volume.restrict Ω) =
        ∫ y, fraw y * φ.val y ∂volume.restrict Ω := by
    intro φ
    let φc : PParabolic.Analysis.smoothTestSubmodule Ωc := φ
    have hweakIntCyl : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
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
        Eventually.of_forall fun y => hBφ (y.1,y.2.val)
      have hInt : Integrable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fraw (y.1,y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hfraw.integrable le_top
      simpa only [mul_comm] using hInt.bdd_mul hφmeas hfb
    have hsourceIntCyl : Integrable (fun y : PParabolic.Space n × ℝ => fraw y * φ.val y)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      apply memLp_one_iff_integrable.mp
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D) (b := b) (T := T)
        (f := fun y : PParabolic.Space n × ℝ => fraw y * φ.val y)).mp
      exact memLp_one_iff_integrable.mpr hsourceIntST
    have hEqST := hWeakEquation φc
    have hEqCyl :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, fraw y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      calc
        _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
          (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val)).symm
        _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
              fraw (y.1,y.2.val) * φ.val (y.1,y.2.val)
                ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hEqST
        _ = _ := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
          (fun y : PParabolic.Space n × ℝ => fraw y * φ.val y)
    rw [hmeasure] at hweakIntCyl hsourceIntCyl hEqCyl
    exact ⟨hweakIntCyl,hsourceIntCyl,hEqCyl⟩
  obtain ⟨V,hVcont,_hVbound,hVzero,_hVmodulus,hVae⟩ :=
    PParabolic.IsWeakForcedSolution.continuous_closure
      hn p hp2 R b T ((N:ℝ)*a) hR hbt U fraw G hEnergy hfmeas hfBound hweak a huBound
      P z d hEvolutionForce hsolClip.1 hshareU
  have hLip : PParabolic.Analysis.HasLipschitzBoundary D :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR
  have hExterior : ∀ x0, x0 ∈ frontier D →
      ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
        ∀ s : ℝ, 0 < s → s ≤ r0 →
          ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
            volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) := by
    intro x0 hx0
    exact PParabolic.Dirichlet.Internal.Comparison.lipschitz_boundary_exterior_density hn D ho hLip x0 hx0
  obtain ⟨δc,hδc,hδcT,hψzeroC⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.compact_obstacle_initial_zero_strip D b c hbc ψ hcψ
      (by simpa [D, PParabolic.spaceTimeCylinder] using hsψ)
  let γ : ℝ := min δc ((T-b)/4)
  have hγ : 0 < γ := lt_min hδc (by linarith)
  have hγT : b+2*γ < T := by
    have hle : γ ≤ (T-b)/4 := min_le_right _ _
    linarith
  have hψzero : ∀ x, ∀ t ∈ Icc b (b+2*γ), ψ (x,t) = 0 := by
    intro x t ht
    apply hψzeroC x t
    refine ⟨ht.1, ?_⟩
    have hle : γ ≤ δc := min_le_left _ _
    linarith [ht.2]
  let T₀ : ℝ := b+2*γ
  have hbt₀ : b < T₀ := by dsimp [T₀]; linarith
  have hT₀ : T₀ < T := by simpa [T₀] using hγT
  let hrxn := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a ha ψ hψ hψbounds
  have hsol₀ := hsolClip.restrictHorizon hbt₀ hT₀.le
  have hrxn₀ := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon (hg := hrxn) hb hT₀.le)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl,le_rfl⟩
  have hsource₀ (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T₀) :
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion hT₀.le t) 0 = 0 := by
    change (N:ℝ) * max (ψ (x,t.val) - max 0 0) 0 = 0
    rw [hψzero x t.val ⟨t.property.1.le,t.property.2.le⟩]
    simp only [max_self,sub_self,mul_zero]
  have hbounds₀ := hsol₀.interval_invariant hpE hbt₀ hrxn₀ hi
    (Eventually.of_forall fun y => (hsource₀ y.1 y.2).ge)
    (Eventually.of_forall fun y => (hsource₀ y.1 y.2).le)
  have hPzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*γ → P t = 0 := by
    intro t ht
    let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₀ := ⟨t.val,t.property.1,by simpa [T₀] using ht⟩
    have hs : (P.restrictHorizon hT₀.le) s = P t := by
      apply congrArg P
      apply Subtype.ext
      rfl
    apply Lp.ext
    filter_upwards [hbounds₀ s, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hs] at hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
    exact (le_antisymm hx.2 hx.1).trans hz.symm
  have hInitial : ∃ δ : ℝ, 0 < δ ∧ b+δ < T ∧
      (∀ x, ∀ t ∈ Icc b (b+δ), ψ (x,t) = 0) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+δ → P t = 0 := by
    refine ⟨2*γ,by positivity,by simpa using hγT,?_,?_⟩
    · simpa using hψzero
    · simpa using hPzero
  refine ⟨hpE,P,hsolClip,hsolOriginal,huniq,U,G,V,hEnergy,hshareU,
    hVcont,hVae,hVzero,hfBound,hInitial,hExterior⟩

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.nproof_continuous_penalization_step2_source_complete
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
            V ⟨y, ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩⟩ = U y) ∧
        (∀ q, q.1.1 ∉ PParabolic.euclideanBall R ∨ q.1.2 = b → V q = 0) ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
          |(N:ℝ) * max (ψ y - U y) 0| ≤ (N:ℝ) * a) ∧
        (∃ δ : ℝ, 0 < δ ∧ b + δ < T ∧
          (∀ x, ∀ t ∈ Icc b (b+δ), ψ (x,t) = 0) ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+δ → P t = 0) ∧
        (∀ x0, x0 ∈ frontier (PParabolic.euclideanBall (n := n) R) →
          ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
            ∀ s : ℝ, 0 < s → s ≤ r0 →
              ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
                volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ PParabolic.euclideanBall R)) := by
  exact Wiener.Evolution.Penalty.exists_degenerate_penalty_continuous_representative_with_source_clauses
    n hn p hp2 R b c T a hR hbc hbt ha ψ hψ hcψ hsψ hψbounds N hN

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.suff_penalization_step2_source_complete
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
            V ⟨y, ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩⟩ = U y) ∧
        (∀ q, q.1.1 ∉ PParabolic.euclideanBall R ∨ q.1.2 = b → V q = 0) ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T),
          |(N:ℝ) * max (ψ y - U y) 0| ≤ (N:ℝ) * a) ∧
        (∃ δ : ℝ, 0 < δ ∧ b + δ < T ∧
          (∀ x, ∀ t ∈ Icc b (b+δ), ψ (x,t) = 0) ∧
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+δ → P t = 0) ∧
        (∀ x0, x0 ∈ frontier (PParabolic.euclideanBall (n := n) R) →
          ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
            ∀ s : ℝ, 0 < s → s ≤ r0 →
              ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
                volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ PParabolic.euclideanBall R)) := by
  exact Wiener.Evolution.Penalty.exists_degenerate_penalty_continuous_representative_with_source_clauses
    n hn p hp2 R b c T a hR hbc hbt ha ψ hψ hcψ hsψ hψbounds N hN

end Wiener.Evolution.Penalty
