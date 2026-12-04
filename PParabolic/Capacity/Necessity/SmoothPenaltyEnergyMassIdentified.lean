/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.SmoothPenaltyEnergyMassPassage
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltyIdentification
import PParabolic.Obstacle.Penalty.Existence
import PParabolic.Analysis.Euclidean
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

/-- The original penalty limit carrying the energy estimate equals the
canonical continuation reduction on the finite source cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_penalty_energy_mass_identified_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r)
    (hrR : r < R) (hbt : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    let Ω := PParabolic.euclideanBall R ×ˢ Ioo b T
    let C := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
      (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
      (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
      (G : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
      (ν : {N : ℕ // 1 ≤ N} → Measure Ω)
      (V : {y : PParabolic.Space n × ℝ // y ∈ C} → ℝ)
      (P : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hpE ψ u U ∧
      Continuous V ∧ TendstoUniformly (fun j y => U ⟨j+1,by omega⟩ y.val) V atTop ∧
      ContinuousOn P (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) P ∧
      (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        (P y : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y) ∧
      let W : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ C then V ⟨y,hy⟩ else 0
      EqOn W P Ω ∧
      PParabolic.IsWeakSupersolutionWith p Ω W H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ.support ⊆ {y : Ω | y.val ∈ tsupport ψ} ∧ μ univ < ⊤ ∧
      Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖H y‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' tsupport ψ)).toReal ∧
      (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i)
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) (G i)) ∧
      (∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE (z i t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
      (∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        (∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0 * φ.val y) = ∫ y : Ω, φ.val y.val ∂ν i) ∧
      (∀ i, IsLocallyFiniteMeasure (ν i) ∧ Measure.Regular (ν i) ∧
        (ν i).support ⊆ {y : Ω | y.val ∈ tsupport ψ} ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y) =
            ∫ y : Ω, φ.val y.val ∂ν i) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ y : Ω, φ.val y.val ∂ν ⟨j+1,by omega⟩) atTop
          (𝓝 (∫ y : Ω, φ.val y.val ∂μ))) ∧
      Tendsto (fun j => (ν ⟨j+1,by omega⟩) univ) atTop (𝓝 (μ univ)) ∧
      (∀ i, (∫ t, ∫ x, ‖G i (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        a * (∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0)) ∧
      (∀ i, ENNReal.ofReal (∫ y in Ω, (i.val : ℝ) * max (ψ y - U i y) 0) =
        (ν i) univ) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with hp | hp
    · exact hp.1
    · have ht : 2*(n:ℝ)/((n:ℝ)+1) < 2 :=
        (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 (by nlinarith)
      exact ht.trans hp
  have hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    exact (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)).trans hpc
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  let C : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hsψR : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro y hy
    obtain ⟨hx,ht⟩ := hsψ hy
    exact ⟨hx.trans hrR,ht⟩
  obtain ⟨u,U,z,G,ν,V,H,μ,hOriginal,hjoint,hvalues,hsource,hν,hWeakConv,hMass,hVcont,hwhole,hWraw,hμloc,hμreg,
    hμrep,_hμuniq,hμsupp,hμfinite,hHint,hE,hpenenergy,hpenmass⟩ :=
      PParabolic.Capacity.Internal.Necessity.smooth_penalty_energy_and_mass_passage hn p R a r b T hR ha hr hrR hbt hpE
        ψ hψ hcψ hsψ hψbounds
  obtain ⟨_hpE,uR,vR,P,hsolR,hrepR,huniformR,hPcont,hPweak,_hPbounds,hPred,_hPfinite⟩ :=
    PParabolic.Obstacle.Internal.Comparison.smooth_continuation_obstacle_penalized_limit_source hn p hp R b T a
      hR hbt ha ψ hψ hcψ hsψR hψbounds
  obtain ⟨hsol,_huniq,hbounds,_hcap,hprops,_horder,_hcontact,_hrest⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hpE ψ u U hOriginal
  have hpath (j : ℕ) : u ⟨j+1,by omega⟩ = uR j := by
    let i : {N : ℕ // 1 ≤ N} := ⟨j+1,by omega⟩
    obtain ⟨hpen,_hg,w,_hw,huniq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc
      R hR b T hbt a ha ψ hψ.continuous hcψ hsψR hψbounds (j+1) (by omega) T hbt
    have hneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t x :=
      Eventually.of_forall fun t => (hbounds i (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).mono fun _ h => h.1
    obtain ⟨hinit,z,d,hw⟩ := hsol i
    have hEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ q : PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
        d t q + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (q.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE q) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
      filter_upwards [hw.2.2.2.2,hneg] with t ht hnonneg
      intro q
      rw [ht q]
      apply integral_congr_ae
      filter_upwards [hnonneg] with x hx
      simp [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,max_eq_left hx,i]
    have hclip : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u i) := by
      exact ⟨hinit,z,d,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hEq⟩
    have hsolR' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpen hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (uR j) := by
      exact hsolR j
    exact (huniq (u i) hclip).trans (huniq (uR j) hsolR').symm
  have hspatial (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n)
      (hx : x ∈ PParabolic.euclideanBall R) : U ⟨j+1,by omega⟩ (x,t.val) = vR j (x,t.val) := by
    let i : {N : ℕ // 1 ≤ N} := ⟨j+1,by omega⟩
    let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y,t.val)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    have hold : ContinuousOn (fun y => U i (y,t.val)) (PParabolic.euclideanBall R) := by
      change ContinuousOn (U i ∘ f) (PParabolic.euclideanBall R)
      apply (hprops i).1.comp hf.continuousOn
      intro y hy
      have hy' : PParabolic.spatialLength y < R := by exact hy
      exact ⟨hy'.le,t.property⟩
    have hnew : ContinuousOn (fun y => vR j (y,t.val)) (PParabolic.euclideanBall R) := by
      change ContinuousOn (vR j ∘ f) (PParabolic.euclideanBall R)
      exact (hrepR j).1.comp hf.continuousOn (fun y hy => ⟨subset_closure hy,t.property⟩)
    have hae : (fun y => U i (y,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun y => vR j (y,t.val)) := by
      filter_upwards [(hprops i).2.1 t,(hrepR j).2 t] with y hyOld hyNew
      exact hyOld.trans ((congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T => q t y) (hpath j)).trans hyNew.symm)
    have hz : (fun y => U i (y,t.val)-vR j (y,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 := by
      filter_upwards [hae] with y hy
      simp [hy]
    exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hz (PParabolic.Analysis.isOpen_euclideanBall R)
      (hold.sub hnew) continuousOn_const hx)
  have hPW (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) : ∀ hyC : y ∈ C, P y = V ⟨y,hyC⟩ := by
    intro hyC
    let yc : {y : PParabolic.Space n × ℝ // y ∈ C} := ⟨y,hyC⟩
    let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨y.2,⟨hy.2.1.le,hy.2.2.le⟩⟩
    have hold := hwhole.tendsto_at yc
    have hnew := huniformR.tendsto_at (show y ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T from
      ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩)
    have heq : (fun j => U ⟨j+1,by omega⟩ yc.val) = fun j => vR j y := by
      funext j
      exact hspatial j t y.1 hy.1
    rw [heq] at hold
    exact (tendsto_nhds_unique hold hnew).symm
  refine ⟨hpE,u,U,z,G,ν,V,P,H,μ,hOriginal,hVcont,hwhole,hPcont,hPweak,hPred,?step1,hWraw,hμloc,hμreg,hμrep,
    hμsupp,hμfinite,hHint,hE,hjoint,hvalues,hsource,hν,hWeakConv,hMass,hpenenergy,hpenmass⟩
  intro y hy
  have hx := hy.1
  change PParabolic.spatialLength y.1 < R at hx
  have hyC : y ∈ C := ⟨hx.le,hy.2.1.le,hy.2.2.le⟩
  change (if h : y ∈ C then V ⟨y,h⟩ else 0) = P y
  rw [dif_pos hyC]
  exact (hPW y hy hyC).symm

end Wiener.Necessity
end
