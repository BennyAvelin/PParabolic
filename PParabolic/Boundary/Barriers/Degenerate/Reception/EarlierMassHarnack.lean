/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Evolution.PenaltyEquation
public import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
public import PParabolic.Existence.CauchyDirichlet.Uniqueness
public import PParabolic.Obstacle.Penalty.SpatialTranslationRepresentatives
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
public import PParabolic.Regularity.Hot.BoundedEnergyHarnack
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Supersolutions.Majorants



public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal

/-- Extend an actual-time representative by zero outside its source interval. -/
@[expose] public def _root_.PParabolic.Boundary.Internal.sourceRawExtension {n : ℕ} {b T : ℝ} {E : Type*} [NormedAddCommGroup E] (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.Space n × ℝ → E := fun y =>
  if ht : y.2 ∈ Ioo b T then F (y.1, ⟨y.2, ht⟩) else 0

private theorem sourceRawExtension_aestronglyMeasurable {n : ℕ} {b T : ℝ}
    (D : Set (PParabolic.Space n)) {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    AEStronglyMeasurable (PParabolic.Boundary.Internal.sourceRawExtension F) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).aestronglyMeasurable_map_iff.mpr
  rw [show PParabolic.Boundary.Internal.sourceRawExtension F ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime = F by
    funext y
    rcases y with ⟨x,t⟩
    simp [PParabolic.Boundary.Internal.sourceRawExtension, PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime]]
  exact hF

/-- For `p > 2`, the penalized approximation with source `N (ψ - s)⁺` has a continuous representative `V`,
with `0 ≤ V ≤ a`, that is a weak supersolution with local source energy on all of `B_{8L} × (-5, 1)`;
Step 3 of the proof of `lem:reception`. -/
private theorem penalized_continuous_representative_horizon_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (hN : 1 ≤ N)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8))
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1,
      ∃ V : PParabolic.Space n × ℝ → ℝ,
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
          (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (by norm_num : (-5:ℝ) < 1) 0
          (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) P ∧
        ContinuousOn V
          ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), V (x,t.val) = P t x) ∧
        (∀ t ∈ Icc (-5:ℝ) 1, ∀ x, 0 ≤ V (x,t) ∧ V (x,t) ≤ a) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (8*L) ×ˢ Ioo (-5:ℝ) 1) V G ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (PParabolic.euclideanBall (8*L)) (-5) 1 V G := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8*L)
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (8*L)
  have hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  have hR : 0 < 8*L := by linarith
  have hR2 : 2 < 8*L := by linarith
  have hψwindow : tsupport ψ ⊆ D ×ˢ Ioo (-5) 1 := by
    intro y hy
    obtain ⟨hyx,hyt⟩ := hψsupport hy
    refine ⟨?_,?_
    ⟩
    · change PParabolic.spatialLength y.1 < 8*L
      change PParabolic.spatialLength y.1 < 9/8 at hyx
      have hsmall : (9/8:ℝ) < 8*L := by nlinarith
      exact lt_trans hyx hsmall
    · exact ⟨by linarith [hyt.1], by linarith [hyt.2]⟩
  have hψsmall : tsupport ψ ⊆ PParabolic.euclideanBall (2:ℝ) ×ˢ Ioo (-5) 1 := by
    intro y hy
    obtain ⟨hyx,hyt⟩ := hψsupport hy
    change PParabolic.spatialLength y.1 < 9/8 at hyx
    refine ⟨lt_trans hyx (by norm_num), ⟨by linarith [hyt.1], by linarith [hyt.2]⟩⟩
  obtain ⟨P,z,d,U0,G0,hinit,hwit,hrep,_henergyId,_hpathbounds,hsource⟩ :=
    PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution n hn p hp (8*L) hR (-5) 1 (by norm_num)
      a ha N hN ψ hψ hcψ hψwindow hψbound
  have hEvolSource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (by norm_num : (-5:ℝ) < 1)
      0 (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) P := ⟨hinit,z,d,hwit⟩
  have hEvol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (by norm_num : (-5:ℝ) < 1)
      0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P :=
    (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D ho hb hp
      (-5) 1 (by norm_num) N ψ P hEvolSource).2
  obtain ⟨V,hVcont,hVshare,_hzero,_hinitial,hVbounds,_hshift,_htime,_hjoint⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative hn p a 2 (8*L)
      (-5) 1 ha (by norm_num) hR2 (by norm_num) hp ψ hψ hcψ hψsmall hψbound N hN P hEvol
  let G := PParabolic.Boundary.Internal.sourceRawExtension G0
  let U0raw := PParabolic.Boundary.Internal.sourceRawExtension U0
  have hfull := hwit.toFullEnergyWitness hp
  let zRaw : ℝ → PParabolic.Sobolev p ho := fun t =>
    if ht : t ∈ Ioo (-5) 1 then
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z ⟨t,ht⟩)
    else 0
  have hzRaw : MemLp zRaw p.q (volume.restrict (Ioo (-5) 1)) := by
    have hzFun : (fun t : PParabolic.FunctionSpaces.Evolution.Time (-5:ℝ) 1 => zRaw t.val) =
        (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) := by
      funext t
      dsimp [zRaw]
      rw [dif_pos t.property]
    have hzSub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (-5:ℝ) 1 => zRaw t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1) := by
      rw [hzFun]
      exact hfull.1
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff (b := (-5:ℝ)) (T := 1) (f := zRaw)).mp hzSub
  have hU0meas : AEStronglyMeasurable U0raw (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) :=
    sourceRawExtension_aestronglyMeasurable D U0 hrep.1
  have hGmeas : AEStronglyMeasurable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) :=
    sourceRawExtension_aestronglyMeasurable D G0 hrep.2.1
  have hshare : ∀ᵐ t ∂volume.restrict (Ioo (-5:ℝ) 1),
      ((zRaw t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => U0raw (x,t)) ∧
      ((zRaw t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => G (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hfull.2.2.1,hrep.2.2] with t hval hrepT
    have hzAt : zRaw t.val = PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t) := by
      dsimp [zRaw]
      rw [dif_pos t.property]
    refine ⟨?_,?_⟩
    · have hval' : ((zRaw t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
        rw [hzAt]
        simpa [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] using hval
      have hsrc : (fun x => U0raw (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
        simpa [U0raw,PParabolic.Boundary.Internal.sourceRawExtension] using hrepT.1
      exact hval'.trans hsrc.symm
    · have hsrc : (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
        simpa [G,PParabolic.Boundary.Internal.sourceRawExtension] using hrepT.2
      rw [hzAt]
      simpa [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using hsrc.symm
  have hEnergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (-5) 1 U0raw G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile ho hb zRaw hzRaw hU0meas hGmeas hshare
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1 =
      volume.restrict (D ×ˢ Ioo (-5) 1) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hVmeas : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [hμ]
    apply (hVcont.mono ?_).aestronglyMeasurable ((ho.prod isOpen_Ioo).measurableSet)
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change PParabolic.spatialLength x < 8*L at hx
    exact ⟨hx.le,⟨ht.1.le,ht.2.le⟩⟩
  have hVmeasMap : AEStronglyMeasurable V
      (Measure.map PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1)) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D (-5) 1]
    exact hVmeas
  have hVtimeMeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5:ℝ) 1 => V (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1) := by
    change AEStronglyMeasurable (V ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1)
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).aestronglyMeasurable_map_iff.mp hVmeasMap
  have hUcontAE : U0raw =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1] V := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
    have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1,
        (fun x => U0 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t.val)) := by
      filter_upwards [hrep.2.2] with t hrepT
      filter_upwards [hrepT.1,hVshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hv
      have hv' : V (x,t.val) = (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) x := by
        simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hv
      exact hx.trans hv'.symm
    have hprod := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hrep.1 hVtimeMeas htime
    have hprodRaw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1,
        U0raw (y.1,y.2.val) = V (y.1,y.2.val) := by
      filter_upwards [hprod] with y hy
      simpa [U0raw,PParabolic.Boundary.Internal.sourceRawExtension] using hy
    exact hprodRaw
  have hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (-5) 1 V G := by
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEnergy0) hUcontAE EventuallyEq.rfl)
  have hUmeasRaw : AEStronglyMeasurable V (volume.restrict (D ×ˢ Ioo (-5) 1)) := by
    rw [← hμ]
    exact hVmeas
  have hGmeasRaw : AEStronglyMeasurable G (volume.restrict (D ×ˢ Ioo (-5) 1)) := by
    rw [← hμ]
    exact hGmeas
  have hEnergyOpen : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (D ×ˢ Ioo (-5) 1) V G := by
    refine ⟨hUmeasRaw,hGmeasRaw,?_⟩
    intro E hEopen hEcompact a' b' ha'b' hsub
    by_cases hne : E.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hED : closure E ⊆ D := by
        intro y hy
        exact (hsub (show (y,a') ∈ closure E ×ˢ Icc a' b' from
          ⟨hy,⟨le_rfl,ha'b'.le⟩⟩)).1
      have htime : Ioo a' b' ⊆ Ioo (-5) 1 := by
        intro t ht
        exact (hsub (show (x,t) ∈ closure E ×ˢ Icc a' b' from
          ⟨subset_closure hx,⟨ht.1.le,ht.2.le⟩⟩)).2
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) (subset_closure.trans hED) htime)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty p a' b' V G
  have hUeqSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1,
      V (y.1,y.2.val) = U0 y := by
    have hprod := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).mpr hUcontAE.symm
    filter_upwards [hprod] with y hy
    simpa [U0raw,PParabolic.Boundary.Internal.sourceRawExtension] using hy
  have hRaw : PParabolic.IsWeakSupersolutionWith p
      (D ×ˢ Ioo (-5) 1) V G := by
    refine ⟨hEnergyOpen,?_⟩
    intro φ hφnonneg
    have hφsmooth := φ.property.1
    have hφcompact := φ.property.2.1
    have hφsupport := φ.property.2.2
    have hIdentity := hsource φ hφsmooth hφcompact hφsupport
    have hleft :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (φ : PParabolic.Space n × ℝ → ℝ) y
          ∂volume.restrict (D ×ˢ Ioo (-5) 1)) =
        ∫ y, -U0 y * (fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) (0,1)) +
          inner ℝ (PParabolic.Equation.pFlux p (G0 y))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ)
              (y.1,y.2.val) (Pi.single i 1,0))) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1 := by
      rw [← hμ]
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D (-5) 1
        (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (φ : PParabolic.Space n × ℝ → ℝ) y)]
      apply integral_congr_ae
      filter_upwards [hUeqSub] with y hy
      rcases y with ⟨x,t⟩
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient]
      have hGpoint : G (x,t.val) = G0 (x,t) := by
        simp [G,PParabolic.Boundary.Internal.sourceRawExtension]
      rw [hy,hGpoint]
      rfl
    have hRHSnonneg :
        0 ≤ ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val)-U0 y) 0 *
          (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1 := by
      apply integral_nonneg
      intro y
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
        (hφnonneg (y.1,y.2.val))
    calc
      0 ≤ ∫ y, (N:ℝ) * max (ψ (y.1,y.2.val)-U0 y) 0 *
          (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1 := hRHSnonneg
      _ = ∫ y, -U0 y * (fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) (0,1)) +
          inner ℝ (PParabolic.Equation.pFlux p (G0 y))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ)
              (y.1,y.2.val) (Pi.single i 1,0))) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (-5) 1 := hIdentity.2.2.symm
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (φ : PParabolic.Space n × ℝ → ℝ) y
          ∂volume.restrict (D ×ˢ Ioo (-5) 1) := hleft.symm
  have hpathsShare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5:ℝ) 1,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hrep.2.2] with t ht
    refine ⟨?_,?_⟩
    · filter_upwards [hVshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
      simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
    · simpa [G,PParabolic.Boundary.Internal.sourceRawExtension,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht.2
  have hpaths := PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness
    hfull subset_rfl le_rfl le_rfl V G hpathsShare
  exact ⟨P,V,G,hEvolSource,hVcont,hVshare,hVbounds,hRaw,hpaths⟩

/-- The actual penalty output supplies raw energy for its continuous value
representative and the source gradient representative. -/
private theorem penalized_continuous_representative_has_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (L : ℝ) (hL : 4 < L) (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (hN : 1 ≤ N)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8))
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1,
      ∃ V : PParabolic.Space n × ℝ → ℝ,
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
          (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (by norm_num : (-5:ℝ) < 1) 0
          (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) P ∧
        ContinuousOn V
          ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), V (x,t.val) = P t x) ∧
        PParabolic.IsWeakSupersolutionWith p
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ)) V G ∧
        (∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ)), 0 ≤ V y) ∧
        MemLp V ∞ (volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-1:ℝ))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L)) (-5) (-1) V G ∧
        ∀ r : ℝ, 0 < r → r < 8*L → ∀ t ∈ Ioo (-5:ℝ) (-1:ℝ),
          MemLp (fun x => V (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)) ∧
          Tendsto (fun s => eLpNorm (fun x => V (x,s)-V (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)))
            (𝓝[Ioo (-5:ℝ) (-1:ℝ)] t) (𝓝 0) := by
  obtain ⟨P,V,G,hEvolSource,hVcont,hVshare,hVbounds,hRaw,hpathsFull⟩ :=
    penalized_continuous_representative_horizon_data
      hn p hp2 L hL a ha N hN ψ hψ hcψ hψsupport hψbound
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  have hball : PParabolic.Regularity.LocalEnergy.Hot.spatialBall
      (0 : PParabolic.Space n) (8*L) = D :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (8*L)
  have hend : (-1:ℝ) ≤ 1 := by norm_num
  have hwindow : Ioo (-5:ℝ) (-1) ⊆ Ioo (-5:ℝ) 1 := Ioo_subset_Ioo le_rfl hend
  have hopen : IsOpen (D ×ˢ Ioo (-5:ℝ) (-1)) :=
    (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo
  have hRawH := hRaw.restrict_open (Set.prod_mono subset_rfl hwindow) hopen
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) D (-5) (-1) V G := by
    intro E hEopen hEb hEc hED s c hs hsc hc
    exact hpathsFull E hEopen hEb hEc hED s c hs hsc (hc.trans_le hend)
  have hVmeas : AEStronglyMeasurable V (volume.restrict (D ×ˢ Ioo (-5:ℝ) (-1))) := by
    refine (hVcont.mono ?_).aestronglyMeasurable hopen.measurableSet
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change PParabolic.spatialLength x < 8*L at hx
    exact ⟨hx.le,⟨ht.1.le,ht.2.le.trans hend⟩⟩
  have hboundsAE : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo (-5:ℝ) (-1)), 0 ≤ V y ∧ V y ≤ a := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
    exact hVbounds y.2 ⟨hy.2.1.le,hy.2.2.le.trans hend⟩ y.1
  have hVmem : MemLp V ∞ (volume.restrict (D ×ˢ Ioo (-5:ℝ) (-1))) := by
    refine memLp_top_of_bound hVmeas a ?_
    filter_upwards [hboundsAE] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
  have hL2data := PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath P V
    (A := D) subset_rfl le_rfl hend (fun t => (hVshare t).mono fun _ hx => hx.symm)
  have hspatialLengthContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  refine ⟨P,V,G,hEvolSource,hVcont,hVshare,?_,?_,?_,?_,?_⟩
  · simpa only [hball] using hRawH
  · rw [hball]
    exact hboundsAE.mono fun _ hy => hy.1
  · simpa only [hball] using hVmem
  · simpa only [hball] using hpaths
  intro r hr hr8 t ht
  have htco : t ∈ Ico (-5:ℝ) (-1:ℝ) := ⟨ht.1.le,ht.2⟩
  have hclosedSubset : closure (PParabolic.euclideanBall (n := n) r) ⊆ PParabolic.euclideanBall (n := n) (8*L) := by
    have hballClosed : closure (PParabolic.euclideanBall (n := n) r) ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x ≤ r} :=
      closure_minimal (by intro x hx; exact (show PParabolic.spatialLength x < r from hx).le)
        (isClosed_le hspatialLengthContinuous continuous_const)
    intro x hx
    change PParabolic.spatialLength x < 8*L
    exact lt_of_le_of_lt (hballClosed hx) hr8
  obtain ⟨hm,hl⟩ := hL2data (PParabolic.euclideanBall (n := n) r) (PParabolic.Analysis.isOpen_euclideanBall r)
    (PParabolic.Analysis.isBounded_euclideanBall r).isCompact_closure hclosedSubset t htco
  have hm' : MemLp (fun x => V (x,t)) 2
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact hm
  have hIcoN : Ico (-5:ℝ) (-1:ℝ) ∈ 𝓝 t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun s hs => ⟨hs.1.le,hs.2⟩)
  have hFilterCo : 𝓝[Ico (-5:ℝ) (-1:ℝ)] t = 𝓝 t := nhdsWithin_eq_nhds.mpr hIcoN
  have hFilterOo : 𝓝[Ioo (-5:ℝ) (-1:ℝ)] t = 𝓝 t :=
    nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)
  have hl' : Tendsto (fun s => eLpNorm (fun x => V (x,s)-V (x,t)) 2
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)))
      (𝓝[Ioo (-5:ℝ) (-1:ℝ)] t) (𝓝 0) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    rw [hFilterCo] at hl
    rw [hFilterOo]
    exact hl
  exact ⟨hm',hl'⟩

/-- Apply the interior weak Harnack estimate to the continuous
representative of the prescribed literal-penalty solution. Structural constants
are fixed before any obstacle, penalty index, or geometric data are introduced. -/
theorem _root_.PParabolic.Boundary.Internal.original_penalty_weak_harnack_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ L : ℝ, 4 < L → ∀ a : ℝ, 0 ≤ a → ∀ N : ℕ, 1 ≤ N →
      ∀ ψ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ →
        tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
        ∀ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
          (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (by norm_num : (-5:ℝ) < 1) 0
          (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) P →
        ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          ContinuousOn V
            ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), V (x,t.val) = P t x) ∧
          (PParabolic.IsWeakSupersolutionWith p
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ
                Ioo (-5:ℝ) (-1:ℝ)) V G ∧
           (∀ᵐ y ∂volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ
                Ioo (-5:ℝ) (-1:ℝ)), 0 ≤ V y) ∧
           MemLp V ∞ (volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ
                Ioo (-5:ℝ) (-1:ℝ))) ∧
           PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
              (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L)) (-5) (-1) V G ∧
           ∀ r : ℝ, 0 < r → r < 8*L → ∀ t ∈ Ioo (-5:ℝ) (-1:ℝ),
             MemLp (fun x => V (x,t)) 2
               (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)) ∧
             Tendsto (fun s => eLpNorm (fun x => V (x,s)-V (x,t)) 2
               (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)))
               (𝓝[Ioo (-5:ℝ) (-1:ℝ)] t) (𝓝 0)) ∧
          ∀ t ∈ Icc (-9/2:ℝ) (-3/2:ℝ),
            let f := fun x => V (x,t)
            let S := -1-t
            let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
              ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, f x
            M = 0 ∨
              (0 < M ∧
                let Θ := min S (C1*L^p.val*M^(2-p.val))
                (M : EReal) ≤
                  (((C1*L^p.val/S)^(1/(p.val-2)) : ℝ) : EReal) +
                    (C2 : EReal) * essInf (fun z => (V z : EReal))
                      (volume.restrict
                        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*L) ×ˢ
                          Ioo (t+Θ/2) (t+Θ)))) := by
  obtain ⟨Mc,H,ϑ,C1,C2,_hMc,_hH,_hϑ,_hC1,_hC2,hC1pos,hC2pos,hInterior⟩ :=
    PParabolic.weakHarnack_degenerate n hn p hp2
  refine ⟨C1,C2,hC1pos,hC2pos,?_⟩
  intro L hL a ha N hN ψ hψ hcψ hψsupport hψbound P hP
  obtain ⟨P0,V,G,hP0,hVcont,hVshare0,hHdata⟩ :=
    penalized_continuous_representative_has_energy
      hn p hp2 L hL a ha N hN ψ hψ hcψ hψsupport hψbound
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8*L)
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (8*L)
  have hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val :=
    PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D (-5) 1 ((N:ℝ)*a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ.continuous hψbound
  have hP0clip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped
    hn p D ho hb hp (-5) 1 (by norm_num) N ψ P0 hP0
  have hPclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped
    hn p D ho hb hp (-5) 1 (by norm_num) N ψ P hP
  have hP0eq : P0 = P :=
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp (by norm_num) hreaction hP0clip.2 hPclip.2
  have hVshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), V (x,t.val) = P t x := by
    intro t
    filter_upwards [hVshare0 t] with x hx
    have hpEq : P0 t x = P t x := by rw [hP0eq]
    exact hx.trans hpEq
  have hdata' :
      (PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-5+4)) V G ∧
       (∀ᵐ y ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-5+4)), 0 ≤ V y) ∧
       MemLp V ∞ (volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L) ×ˢ Ioo (-5:ℝ) (-5+4))) ∧
       PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*L)) (-5) (-5+4) V G ∧
       ∀ r : ℝ, 0 < r → r < 8*L → ∀ t ∈ Ioo (-5:ℝ) (-5+4),
        MemLp (fun x => V (x,t)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)) ∧
        Tendsto (fun s => eLpNorm (fun x => V (x,s)-V (x,t)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)))
          (𝓝[Ioo (-5:ℝ) (-5+4)] t) (𝓝 0)) := by
    simpa only [show (-5:ℝ)+4=(-1) by norm_num] using hHdata
  have hL0 : 0 < L := by linarith
  have hUse := hInterior (0 : PParabolic.Space n) L (-5) 4 hL0 (by norm_num) V G hdata'
  refine ⟨V,G,hVcont,hVshare,hHdata,?_⟩
  intro t ht
  have htOpen : t ∈ Ioo (-5:ℝ) (-5+4) := by
    simpa only [show (-5:ℝ)+4=(-1) by norm_num] using
      (show t ∈ Ioo (-5:ℝ) (-1:ℝ) from
        ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  let f := fun x => V (x,t)
  let S := -1-t
  let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L)).toReal⁻¹ *
    ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) L, f x
  have hApplied := hUse t htOpen
  rcases hApplied with ⟨_haverageNonneg,hcase⟩
  rcases hcase with hzero | ⟨hpositive,hpositiveData⟩
  · exact Or.inl hzero
  · right
    refine ⟨hpositive,?_⟩
    rcases hpositiveData with ⟨_,_,_,_,_,_,_,_,hbound⟩
    simpa only [show (-5:ℝ)+4=(-1) by norm_num] using hbound

/-- For `p > 2`, every penalized evolution solution with source `N (ψ - s)⁺` on `B_{8L} × (-5, 1)` has a
continuous representative `V`, with `0 ≤ V ≤ a`, that is a weak supersolution with local source energy
through the whole time horizon. This is the supersolution input of Step 3 of the proof of `lem:reception`. -/
theorem _root_.PParabolic.Boundary.Internal.original_penalty_supersolution_through_horizon
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∀ L : ℝ, 4 < L → ∀ a : ℝ, 0 ≤ a → ∀ N : ℕ, 1 ≤ N →
    ∀ ψ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ →
      tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Icc (-33/8) (-15/8) →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) 1,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
        (by norm_num : (-5:ℝ) < 1) 0
        (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) P →
      ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        ContinuousOn V ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ 8*L} ×ˢ Icc (-5:ℝ) 1) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), V (x,t.val) = P t x) ∧
        (∀ t ∈ Icc (-5:ℝ) 1, ∀ x, 0 ≤ V (x,t) ∧ V (x,t) ≤ a) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (8*L) ×ˢ Ioo (-5:ℝ) 1) V G ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2)
          (PParabolic.euclideanBall (8*L)) (-5) 1 V G := by
  intro L hL a ha N hN ψ hψ hcψ hψsupport hψbound P hP
  obtain ⟨P0,V,G,hP0,hVcont,hVshare0,hVbounds,hRaw,hpaths⟩ :=
    penalized_continuous_representative_horizon_data
      hn p hp2 L hL a ha N hN ψ hψ hcψ hψsupport hψbound
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (8*L)
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8*L)
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (8*L)
  have hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val :=
    PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D (-5) 1 ((N:ℝ)*a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ.continuous hψbound
  have hP0clip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped
    hn p D ho hb hp (-5) 1 (by norm_num) N ψ P0 hP0
  have hPclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped
    hn p D ho hb hp (-5) 1 (by norm_num) N ψ P hP
  have hP0eq : P0 = P :=
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp (by norm_num) hreaction hP0clip.2 hPclip.2
  have hVshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L)), V (x,t.val) = P t x := by
    intro t
    filter_upwards [hVshare0 t] with x hx
    have hpEq : P0 t x = P t x := by rw [hP0eq]
    exact hx.trans hpEq
  exact ⟨V,G,hVcont,hVshare,hVbounds,hRaw,hpaths⟩
