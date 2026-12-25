/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.SmoothObstacleWeakLimit
import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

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
    refine ⟨hrepE.1,hrepE.2.1,?step1⟩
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

/-- The original clipped penalty approximants have representing source
measures supported on the actual obstacle support. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.smooth_penalty_original_source_support_equation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
      (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
      (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
      (G : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
      (μ : {N : ℕ // 1 ≤ N} → Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U ∧
      (∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z i t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
      (∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
        (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
          (i.val : ℝ) * max (ψ y - U i y) 0 * φ.val y) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ i) ∧
      (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) (G i) ∧
        IsLocallyFiniteMeasure (μ i) ∧ Measure.Regular (μ i) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y) =
              ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ i) ∧
        (μ i).support ⊆ {y : PParabolic.euclideanBall R ×ˢ Ioo b T | y.val ∈ tsupport ψ} ∧
        ENNReal.ofReal (∫ y, (i.val : ℝ) * max (ψ y - U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
            (μ i) (Subtype.val ⁻¹' tsupport ψ)) ∧
      (∀ i, (∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        a * (((μ i) (Subtype.val ⁻¹' tsupport ψ)).toReal)) ∧
      (∀ i, MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo b T)
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)))
          (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)))
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ i) ∧
      (∀ i, (∫⁻ y, ENNReal.ofReal (‖PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i) y‖ ^ p.val)
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤
        ENNReal.ofReal a * (μ i) univ) := by
  classical
  obtain ⟨u,U,_C,z,G,μ,hOriginal,_hC,hData,_hBound,hEnergy,hLimit⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_weak_limit_complete_original hn p R a r b T hR ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds
  obtain ⟨_hsol,huniq,_hbounds,_hcap,hprops,_horder,_hcontact,_hrest⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hp ψ u U hOriginal
  obtain ⟨_V,_H,_hV,_huniform,hraw,_hrest⟩ := hLimit
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hsupport (i : {N : ℕ // 1 ≤ N}) :
      (μ i).support ⊆ {y : PParabolic.euclideanBall R ×ˢ Ioo b T | y.val ∈ tsupport ψ} := by
    let Uext : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val))
    let Gext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)
    have hUeq (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) : Uext y = U i y := by
      simp [Uext,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2]
    have hrepr (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Uext Gext φ.val y) = ∫ y : Ω, φ.val y.val ∂μ i := by
      calc
        _ = ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Gext φ.val y := by
          apply setIntegral_congr_fun hΩ.measurableSet
          intro y hy
          simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hUeq y hy]
        _ = _ := (hData i).2.2.2.2.1 φ
    have heq := Wiener.Necessity.smoothObstacle_original_penalty_equation hn p R a r b T hR ha hrR hbt
      hp ψ hψ hcψ hsψ hψbounds i (u i) (huniq i) (z i) (U i) (G i)
      (hData i).1 (hData i).2.1
    have hoff (φ : PParabolic.Analysis.smoothTestSubmodule Ω) (hφ : tsupport φ.val ⊆ Ω \ tsupport ψ) :
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Uext Gext φ.val y) = 0 := by
      rw [heq φ]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      by_cases hyS : y ∈ tsupport ψ
      · have hφzero : φ.val y = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hyφ
          exact (hφ hyφ).2 hyS
        simp [hφzero]
      · have hψzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyS
        have hu0 : 0 ≤ U i y := (hprops i).2.2.2.2.1 y.2 ⟨hy.2.1.le,hy.2.2.le⟩ y.1 |>.1
        rw [hψzero, max_eq_right (sub_nonpos.mpr hu0)]
        simp
    have hs := @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation n p hn Ω hΩ
      Uext Gext (μ i) (hData i).2.2.1 (hData i).2.2.2.1
      hrepr (tsupport ψ) (isClosed_tsupport ψ) hoff
    exact hs

  have henergyreal (i : {N : ℕ // 1 ≤ N}) :
      (∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * (((μ i) (Subtype.val ⁻¹' tsupport ψ)).toReal) := by
    rcases hEnergy i with ⟨_hz,hFint,hFWint,hsourceEq,_hworkEq,_hsourceBound,
      hgradWork,_hworkBudget⟩
    let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
      (i.val : ℝ) * max (ψ (y.1,y.2.val) - U i (y.1,y.2.val)) 0
    let W : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U i (y.1,y.2.val)
    have hFnonneg (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : 0 ≤ F y := by
      dsimp [F]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    have hWbound (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : W y ≤ a := by
      have ht : y.2.val ∈ Icc b T := ⟨y.2.property.1.le, y.2.property.2.le⟩
      have h := (hprops ⟨i.val, i.property⟩).2.2.2.2.1 y.2.val ht y.1
      exact h.2
    have hrightInt : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => a * F y)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
      simpa [F, mul_comm] using hFint.const_mul a
    have hworkle :
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, F y * W y
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤
        ∫ y, a * F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T :=
      integral_mono_ae hFWint hrightInt (Filter.Eventually.of_forall fun y => by
        dsimp [F,W]
        calc
          F y * W y ≤ F y * a := mul_le_mul_of_nonneg_left (hWbound y) (hFnonneg y)
          _ = a * F y := by ring)
    have hsourceNonneg :
        0 ≤ ∫ y, (i.val : ℝ) * max (ψ y - U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) := by
      apply integral_nonneg
      intro y
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    have hsourceReal :
        (∫ y, (i.val : ℝ) * max (ψ y - U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
        ((μ i) (Subtype.val ⁻¹' tsupport ψ)).toReal := by
      calc
        _ = (ENNReal.ofReal
            (∫ y, (i.val : ℝ) * max (ψ y - U i y) 0
              ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T))).toReal :=
          (ENNReal.toReal_ofReal hsourceNonneg).symm
        _ = _ := congrArg ENNReal.toReal (hData i).2.2.2.2.2
    calc
      _ ≤ ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, F y * W y
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := hgradWork
      _ ≤ ∫ y, a * F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := hworkle
      _ = a * (∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) :=
        integral_const_mul a F
      _ = a * (∫ y, (i.val : ℝ) * max (ψ y - U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) := by
        rw [hsourceEq]
      _ = a * ((μ i) (Subtype.val ⁻¹' tsupport ψ)).toReal := by rw [hsourceReal]
  have hsource (i : {N : ℕ // 1 ≤ N})
      (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T)) :
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
        (i.val : ℝ) * max (ψ y - U i y) 0 * φ.val y) =
          ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ i := by
    have heq := Wiener.Necessity.smoothObstacle_original_penalty_equation hn p R a r b T hR ha hrR hbt hp
      ψ hψ hcψ hsψ hψbounds i (u i) (huniq i) (z i) (U i) (G i)
      (hData i).1 (hData i).2.1 φ
    have hrawU : (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)))
        (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y) =
        ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro y hy
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2]
    exact heq.symm.trans (hrawU.trans ((hData i).2.2.2.2.1 φ))
  refine ⟨u,U,z,G,μ,hOriginal,(fun i => (hData i).2.1),hsource,?step2,henergyreal,?step3,?step4⟩
  · intro i
    exact ⟨(hData i).1,(hData i).2.2.1,(hData i).2.2.2.1,
      (hData i).2.2.2.2.1,hsupport i,(hData i).2.2.2.2.2⟩
  · intro i
    refine ⟨(hEnergy i).1,hraw i,?step5⟩
    intro φ
    calc
      _ = ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y := by
        apply setIntegral_congr_fun hΩ.measurableSet
        intro y hy
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2]
      _ = _ := (hData i).2.2.2.2.1 φ
  · intro i
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
    obtain ⟨Uc,Gc,_hUcM,_hGcM,hUc,hGc,hsecs,_hE,_hfin⟩ :=
      PParabolic.FunctionSpaces.Internal.SobolevFoundations.exists_joint_dirichlet_representatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        hp b T hbt (z i) (hEnergy i).1
    have hrep0 : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i) Uc Gc := by
      refine ⟨hUc.aestronglyMeasurable, hGc.aestronglyMeasurable, ?step6⟩
      filter_upwards [hsecs,(hData i).2.1] with t ht hzt
      refine ⟨ht.1.symm.trans ?step7,ht.2.1.symm⟩
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z i t)).symm.trans (by rw [hzt])
    have htransfer := PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_transfer (u i) (z i)
      Uc (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) Gc (G i)
      hrep0 (hData i).1
    have hGtime : MemLp (G i) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hGc.ae_eq htransfer.2.1
    let Gext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)
    have hGsub : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => Gext (y.1,y.2.val))
        p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa [Gext,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension] using hGtime
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    have hGext : MemLp Gext p.q (volume.restrict Ω) := by
      rw [← hmeasure]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hGsub
    have hI : Integrable (fun y => ‖Gext y‖ ^ p.val) (volume.restrict Ω) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        hGext.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hIt : Integrable (fun y => ‖G i y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        hGtime.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hEq : (∫ y in Ω, ‖Gext y‖ ^ p.val) =
        ∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      calc
        _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, ‖G i y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
          rw [← hmeasure, ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T]
          apply integral_congr_ae
          filter_upwards with y
          simp [Gext,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension]
        _ = _ := by simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using integral_prod_symm _ hIt
    let : IsLocallyFiniteMeasure (μ i) := (hData i).2.2.1
    let : Measure.Regular (μ i) := (hData i).2.2.2.1
    have hmass : (μ i) (Subtype.val ⁻¹' tsupport ψ) = (μ i) univ := by
      have hae : ∀ᵐ y ∂μ i, y ∈ (μ i).support := (μ i).support_mem_ae_of_regular
      apply measure_congr
      filter_upwards [hae] with y hy
      exact iff_of_true (hsupport i hy) (mem_univ y)
    have hfinite : (μ i) univ ≠ ⊤ := by
      rw [← hmass, ← (hData i).2.2.2.2.2]
      exact ENNReal.ofReal_ne_top
    have hreal : (∫ y in Ω, ‖Gext y‖ ^ p.val) ≤ a * ((μ i) univ).toReal := by
      rw [hEq,← hmass]
      exact henergyreal i
    have hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ ‖Gext y‖ ^ p.val :=
      Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ofReal_integral_eq_lintegral_ofReal hI hnonneg,
      ENNReal.ofReal_mul ha,ENNReal.ofReal_toReal hfinite] at hh
    exact hh


end Wiener.Necessity
end
