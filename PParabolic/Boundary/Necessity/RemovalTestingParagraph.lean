/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalBallPenaltyBoundsIdentified
public import PParabolic.Boundary.Necessity.BallPenaltyLimits
public import PParabolic.Boundary.Necessity.RemovalBallEveryTraceMass
public import PParabolic.Boundary.Necessity.RemovalBallAddedSourceMass
public import PParabolic.Boundary.Necessity.RemovalWholeAddedSourceMass
import PParabolic.Boundary.Necessity.RemovalWholePenaltyConstruction
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
public import PParabolic.Regularity.Entropy.Estimate.ContinuousRepresentative
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem removal_ball_penalty_smoothing_pointwise {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Family := fun (ξ W : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
        (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ξ) (paths k S hS)) ∧
        (∀ k S (hS : b < S), ContinuousOn (u k) (closure D ×ˢ Icc b S) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k S hS) t : PParabolic.Space n → ℝ))) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun k z => u k z) U atTop K) ∧
        (∀ z ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) z =
          (U z : EReal)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => u j (x,t.val)) ∧ W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u j
    ∃ U V : PParabolic.Space n × ℝ → ℝ,
      Family ψ U ∧ Family (fun y => max (ψ y) (φ y)) V ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
        V (x,t)-U (x,t) ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∃ f g : PParabolic.Space n × ℝ → ℝ,
        U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f ∧ V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] g ∧
        ContinuousOn f (D ×ˢ Ioo (max b tstar) T) ∧
        ContinuousOn g (D ×ˢ Ioo (max b tstar) T) ∧
        ∀ y ∈ D ×ˢ Ioo (max b tstar) T,
          g y-f y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨C,hC,hresult⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_penalty_bounds_identified hn p hp
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  obtain ⟨U,V,hFU,hFV,hmass,hsmooth⟩ := hresult R b T a tstar hR hbT ha htT
    ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  refine ⟨U,V,hFU,hFV,hmass,hsmooth,?_⟩
  obtain ⟨hpU,pathsU,u,PU,hsolU,hrepU,hconvU,hpinU,hsecU,hfullU⟩ := hFU
  obtain ⟨hpV,pathsV,v,PV,hsolV,hrepV,hconvV,hpinV,hsecV,hfullV⟩ := hFV
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let O : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (max b tstar) T
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hOQ : O ⊆ Q := by
    intro y hy
    exact ⟨hy.1,(le_max_left b tstar).trans_lt hy.2.1,hy.2.2⟩
  have hOc : O ⊆ closure D ×ˢ Icc b T := by
    intro y hy
    exact ⟨subset_closure hy.1,((le_max_left b tstar).trans_lt hy.2.1).le,hy.2.2.le⟩
  have hf : ContinuousOn (u j) O := ((hrepU j T hbT).1).mono hOc
  have hg : ContinuousOn (v j) O := ((hrepV j T hbT).1).mono hOc
  refine ⟨u j,v j,hfullU,hfullV,hf,hg,?_⟩
  let bound : PParabolic.Space n × ℝ → ℝ := fun y =>
    C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩).toReal^
      (p.val/((n:ℝ)*(p.val-2)+p.val))*
      (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))
  have hbound : ContinuousOn bound O := by
    intro y hy
    have htime : ContinuousAt (fun z : PParabolic.Space n × ℝ => z.2-tstar) y :=
      continuous_snd.continuousAt.sub continuousAt_const
    have hpos : 0 < y.2-tstar := sub_pos.mpr ((le_max_right b tstar).trans_lt hy.2.1)
    have hpow := Real.continuousAt_rpow_const (y.2-tstar)
      (-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) (Or.inl (ne_of_gt hpos))
    have hpowComp : ContinuousAt
        (fun z : PParabolic.Space n × ℝ => (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) y :=
      ContinuousAt.comp (f := fun z : PParabolic.Space n × ℝ => z.2-tstar)
        (g := fun r : ℝ => r^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) (x := y) hpow htime
    exact (continuousAt_const.mul hpowComp).continuousWithinAt
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo (max b tstar) T)
  have hmeasure : μ.prod ν = volume.restrict O := by
    dsimp [μ,ν,O]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hQmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
    dsimp [Q,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hfullUQ : U =ᵐ[volume.restrict Q] u j := by
    change U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u j at hfullU
    rw [hQmeasure] at hfullU
    exact hfullU
  have hfullVQ : V =ᵐ[volume.restrict Q] v j := by
    change V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] v j at hfullV
    rw [hQmeasure] at hfullV
    exact hfullV
  have hfullUO : U =ᵐ[volume.restrict O] u j :=
    ae_mono (Measure.restrict_mono hOQ le_rfl) hfullUQ
  have hfullVO : V =ᵐ[volume.restrict O] v j :=
    ae_mono (Measure.restrict_mono hOQ le_rfl) hfullVQ
  have hUm : AEStronglyMeasurable U (μ.prod ν) := by
    rw [hmeasure]
    exact (hf.aestronglyMeasurable hO.measurableSet).congr hfullUO.symm
  have hVm : AEStronglyMeasurable V (μ.prod ν) := by
    rw [hmeasure]
    exact (hg.aestronglyMeasurable hO.measurableSet).congr hfullVO.symm
  have hBm : AEStronglyMeasurable bound (μ.prod ν) := by
    rw [hmeasure]
    exact hbound.aestronglyMeasurable hO.measurableSet
  have hprod : ∀ᵐ y ∂(μ.prod ν), V y-U y ≤ bound y := by
    apply PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections μ ν (fun y => V y-U y) bound (hVm.sub hUm) hBm
    simpa [μ,ν,bound,D] using hsmooth
  have hAE : ∀ᵐ y ∂volume.restrict O, v j y-u j y-bound y ≤ 0 := by
    have hh : ∀ᵐ y ∂volume.restrict O, V y-U y ≤ bound y := by
      rw [← hmeasure]
      exact hprod
    filter_upwards [hh,hfullUO,hfullVO] with y hy hu hv
    linarith
  have hall := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae hO ((hg.sub hf).sub hbound) hAE
  intro y hy
  have hh := hall y hy
  dsimp [bound,D,O] at hh ⊢
  linarith
end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- On any sufficiently large ball, the physical penalty representatives
obey the whole-space capacity smoothing bound at every interior point. -/
private theorem removal_large_ball_whole_capacity_smoothing_pointwise {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R a b t₁ t₂ : ℝ) (_hR : 0 < R) (ha : 0 < a)
      (_hbt₁ : b < t₁) (_ht₁t₂ : t₁ ≤ t₂)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (_hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (tstar : ℝ) (_hend : ∀ y, tstar < y.2 → φ y = 0),
    ∃ L₀ : ℝ, ∀ (L T : ℝ), L₀ ≤ L → t₂ < T → tstar < T →
      ∃ _hL : 0 < L, ∃ hbT : b < T,
      ∀ j : ℕ, ∃ hpU hpV : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ (pathsU pathsV : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b)
        (u v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpU hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) (pathsU k S hS)) ∧
        (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpV hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (fun y => max (ψ y) (φ y))) (pathsV k S hS)) ∧
        (∀ k S (hS : b < S), ContinuousOn (u k) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((pathsU k S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ k S (hS : b < S), ContinuousOn (v k) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((pathsV k S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ y ∈ PParabolic.euclideanBall L ×ˢ Ioo (max b tstar) T,
          v j y-u j y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val))*
            (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
        (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L →
          ∀ (M : ℝ), PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M →
          ∀ (qU qV : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T) (fU fV : PParabolic.Space n × ℝ → ℝ),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
            hpU hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU →
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
            hpV hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV →
          ContinuousOn fU (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b T) →
          ContinuousOn fV (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b T) →
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => fU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
            (qU.interior t : PParabolic.Space n → ℝ)) →
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => fV (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
            (qV.interior t : PParabolic.Space n → ℝ)) →
          ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo (max b tstar) T,
            (PParabolic.euclideanBall M).indicator (fun x => fV (x,y.2)) y.1 -
              (PParabolic.euclideanBall M).indicator (fun x => fU (x,y.2)) y.1 ≤
            C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
              (p.val/((n:ℝ)*(p.val-2)+p.val))*
              (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨C,hC,hsmooth⟩ := removal_ball_penalty_smoothing_pointwise hn p hp2
  refine ⟨C,hC,?_⟩
  intro R a b t₁ t₂ hR ha hbt₁ ht₁t₂ ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa tstar hend
  obtain ⟨L₀,_hL₀,hlarge⟩ := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn ⟨p,hp2⟩
    R a b t₁ t₂ hR ha hbt₁ ht₁t₂ (tsupport φ) hcφ hsφ
  refine ⟨max L₀ (R+1),?_⟩
  intro L T hL₀L htT hstarT
  have hRL : R < L := by linarith [le_max_right L₀ (R+1)]
  have hL : 0 < L := hR.trans hRL
  have hbT : b < T := (hbt₁.trans_le ht₁t₂).trans htT
  have hψQ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hsψ hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
  have hφQ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hsφ hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
  have hcap := hlarge ⟨L,b,T,a,tsupport φ,hL,hbT,ha,hcφ,hφQ⟩ rfl rfl rfl
    (le_trans (le_max_left L₀ (R+1)) hL₀L) htT
  refine ⟨hL,hbT,?_⟩
  intro j
  obtain ⟨U,V,hFU,hFV,_hmass,_hsmooth,f,g,hfU,hgV,hf,hg,hpoint⟩ :=
    hsmooth L b T a tstar hL hbT ha hstarT ψ φ hψ hφ hcψ hcφ hψQ hφQ hψa hφa hend j
  obtain ⟨hpU,pathsU,u,_PU,hsolU,hrepU,_hconvU,_hpinU,_hsecU,hfullU⟩ := hFU
  obtain ⟨hpV,pathsV,v,_PV,hsolV,hrepV,_hconvV,_hpinV,_hsecV,hfullV⟩ := hFV
  have hsource : ∀ y ∈ PParabolic.euclideanBall L ×ˢ Ioo (max b tstar) T,
      v j y-u j y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    let O : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall L ×ˢ Ioo (max b tstar) T
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T
    have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hOQ : O ⊆ Q := by
      intro y hy
      exact ⟨hy.1,(le_max_left b tstar).trans_lt hy.2.1,hy.2.2⟩
    have hOcl : O ⊆ closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
      intro y hy
      exact ⟨subset_closure hy.1,((le_max_left b tstar).trans_lt hy.2.1).le,hy.2.2.le⟩
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T = volume.restrict Q := by
      simp only [Q,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
    have hUeq : f =ᵐ[volume.restrict O] u j := by
      apply ae_mono (Measure.restrict_mono hOQ le_rfl)
      rw [← hμ]
      exact hfU.symm.trans hfullU
    have hVeq : g =ᵐ[volume.restrict O] v j := by
      apply ae_mono (Measure.restrict_mono hOQ le_rfl)
      rw [← hμ]
      exact hgV.symm.trans hfullV
    have hUpt := Measure.eqOn_open_of_ae_eq hUeq hO hf ((hrepU j T hbT).1.mono hOcl)
    have hVpt := Measure.eqOn_open_of_ae_eq hVeq hO hg ((hrepV j T hbT).1.mono hOcl)
    intro y hy
    have hh := hpoint y hy
    rw [hUpt hy,hVpt hy] at hh
    rw [hcap.2]
    exact hh
  refine ⟨hpU,hpV,pathsU,pathsV,u,v,hsolU,hsolV,hrepU,hrepV,hsource,?_⟩
  intro hLstable M hMstable qU qV fU fV hqU hqV hfU' hfV' hqUsec hqVsec y hy
  have hχs : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψ hsφ)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hχa : ∀ y, 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    fun y => ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have hUcont : ContinuousOn (u j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
    apply ((hrepU j T hbT).1).mono
    intro w hw
    exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
  have hVcont : ContinuousOn (v j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
    apply ((hrepV j T hbT).1).mono
    intro w hw
    exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
  have hmatchU := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R L M a b t₁ t₂ T
    hR hbt₁ ht₁t₂ htT hLstable hMstable ψ hψ hψa hsψ j hpU
    (pathsU j T hbT) qU (hsolU j T hbT) hqU (u j) fU hUcont hfU'
    (hrepU j T hbT).2 hqUsec
  have hmatchV := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R L M a b t₁ t₂ T
    hR hbt₁ ht₁t₂ htT hLstable hMstable (fun y => max (ψ y) (φ y)) (hψ.max hφ) hχa hχs j hpV
    (pathsV j T hbT) qV (hsolV j T hbT) hqV (v j) fV hVcont hfV'
    (hrepV j T hbT).2 hqVsec
  have htime : y.2 ∈ Ioo b T := ⟨(le_max_left b tstar).trans_lt hy.2.1,hy.2.2⟩
  rw [← hmatchU y ⟨mem_univ _,htime⟩, ← hmatchV y ⟨mem_univ _,htime⟩]
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · rw [indicator_of_mem hyL,indicator_of_mem hyL]
    exact hsource y ⟨hyL,hy.2⟩
  · rw [indicator_of_notMem hyL,indicator_of_notMem hyL,sub_self]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Real.rpow_nonneg (sub_nonneg.mpr ((le_max_right b tstar).trans_lt hy.2.1).le) _)

end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

/-- On a sufficiently large ball, the actual penalty paths have their
zero-extended trace mass bounded by the whole-space capacity at every time. -/
private theorem removal_large_ball_every_trace_whole_capacity {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (tstar : ℝ) (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ L₀ : ℝ, ∀ (L T : ℝ), L₀ ≤ L → t₂ < T →
      ∃ _hL : 0 < L, ∃ hbT : b < T,
      ∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
        (Z : PParabolic.Space n × ℝ → ℝ) (GZ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T Z GZ ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
          (z.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T, 0 ≤ Z y ∧ Z y ≤ a) ∧
        Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          (∫ x, (((v-u).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (subset_univ (PParabolic.euclideanBall L))) t : PParabolic.Space n → ℝ) x
              ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ∧
        ((∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ≤
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal) ∧
        (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L →
          ∀ (K : ℝ) (hLK : L ≤ K),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
            (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK)) ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
            (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK)) ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
            (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK))) ∧
        (∀ (u' v' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u' →
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v' →
          u' = u ∧ v' = v) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
          0 ≤ ((v t-u t : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall L)) : PParabolic.Space n → ℝ) x ∧
          ((v t-u t : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall L)) : PParabolic.Space n → ℝ) x ≤ a) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          (∫ x, (((v-u).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (subset_univ (PParabolic.euclideanBall L))) t : PParabolic.Space n → ℝ) x
              ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal) := by
  obtain ⟨L₀,_hL₀,hlarge⟩ := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn ⟨p,hp2⟩
    R a b t₁ t₂ hR ha hbt₁ ht₁t₂ (tsupport φ) hcφ hsφ
  refine ⟨max L₀ (R+1), ?_⟩
  intro L T hLL htT
  have hRL : R < L := by linarith [le_max_right L₀ (R+1)]
  have hL : 0 < L := hR.trans hRL
  have hbT : b < T := (hbt₁.trans_le ht₁t₂).trans htT
  have hψQ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hsψ hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
  have hφQ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hsφ hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
  have hcap := hlarge ⟨L,b,T,a,tsupport φ,hL,hbT,ha,hcφ,hφQ⟩ rfl rfl rfl
    (le_trans (le_max_left L₀ (R+1)) hLL) htT
  refine ⟨hL,hbT,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,_hEU,_hEZ,_hEV,_hshare,_hlate,_hpositive,
    _hunforced,_hL2,_htrace,_hprim,_hmass,_hmasscap,_hzbound,horder,_hfi,_hreal,
    _hfclip,_hrealclip,_hlin,hcapacity,_hglobal⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_ball_capacity_mass_every_trace_time hn p hp2 L b T a tstar hL hbT ha
      ψ φ hψ hφ hcψ hcφ hψQ hφQ hψa hφa hend j
  have hsourceCap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 L b T a hL hbT ha
    φ hφ hcφ hφQ hφa j hpE z hz Z GZ _hEZ (_hshare.mono fun _ ht => ht.2.1)
  obtain ⟨_μ,_hl,_hr,_hrep,_hsupp,_hmem,_hupper,_hsup,_heq,_hid,_hidreal,_hcapμ,_hSup,_hreal2,_hrealSet,hfin,_hfinreal⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p (Or.inr hp2)
      ⟨L,b,T,a,tsupport φ,hL,hbT,ha,hcφ,hφQ⟩
  have hEq : (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T]
      (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) := by
    filter_upwards [_hzbound] with y hy
    rw [max_eq_left hy.1]
  have hsourceEq : (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-Z y) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) =
      ∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T := lintegral_congr_ae (hEq.mono fun _ h => congrArg ENNReal.ofReal h)
  rw [← hsourceEq] at hsourceCap
  have hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T,
      0 ≤ ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 :=
    ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  have hmassCap : (∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ≤
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal := by
    rw [hcap.2]
    have hh := ENNReal.toReal_mono hfin.ne hsourceCap
    rw [← ofReal_integral_eq_lintegral_ofReal _hfi hnonneg] at hh
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)] at hh
    exact hh
  refine ⟨hpE,u,z,v,Z,GZ,hu,hz,hv,_hEZ,?_ ,_hzbound,_hfi,_hglobal,hmassCap,?_,?_,horder,?_⟩
  · exact _hshare.mono (fun _ ht => ht.2.1)
  · intro hstable K hLK
    have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
      apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
        (union_subset hsψ hsφ)
      exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    have hsψ' : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
      intro y hy
      have h := hsψ hy
      exact ⟨h.1,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
    have hsφ' : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
      intro y hy
      have h := hsφ hy
      exact ⟨h.1,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
    have hsmax' : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
      intro y hy
      have h := hsmax hy
      exact ⟨h.1,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
    have hχ : Continuous (fun y => max (ψ y) (φ y)) := hψ.max hφ
    have hχa : ∀ y, 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
      fun y => ⟨(hψa y).1.trans (le_max_left _ _), max_le (hψa y).2 (hφa y).2⟩
    exact ⟨(PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn ⟨p,hp2⟩ R L K a b T hR hbT
      hstable hLK ((j+1:ℕ):ℝ) (Nat.cast_nonneg _) ψ hψ hψa hsψ' u hu).2,
      (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn ⟨p,hp2⟩ R L K a b T hR hbT
      hstable hLK ((j+1:ℕ):ℝ) (Nat.cast_nonneg _) φ hφ hφa hsφ' z hz).2,
      (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn ⟨p,hp2⟩ R L K a b T hR hbT
      hstable hLK ((j+1:ℕ):ℝ) (Nat.cast_nonneg _) (fun y => max (ψ y) (φ y))
      hχ hχa hsmax' v hv).2⟩
  · intro u' v' hu' hv'
    have hrψ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L) (b := b) (T := T)
      (j+1) a ha.le ψ hψ hψa
    have hχ : Continuous (fun y => max (ψ y) (φ y)) := hψ.max hφ
    have hχa : ∀ y, 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
      fun y => ⟨(hψa y).1.trans (le_max_left _ _), max_le (hψa y).2 (hφa y).2⟩
    have hrχ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L) (b := b) (T := T)
      (j+1) a ha.le (fun y => max (ψ y) (φ y)) hχ hχa
    exact ⟨hu'.eq hpE hbT hrψ hu,hv'.eq hpE hbT hrχ hv⟩
  · intro t
    rw [PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral (PParabolic.euclideanBall L) univ
      (PParabolic.Analysis.isOpen_euclideanBall L) (subset_univ _) b T (v-u) t]
    change (∫ x, ((v t-u t : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall L)) : PParabolic.Space n → ℝ) x
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)) ≤ _
    rw [hcap.2]
    exact hcapacity t
end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- The trace integral of a stabilized difference is independent of the
representing ball, including both endpoints of the time interval. -/
private theorem stabilized_difference_trace_integral_eq {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R L M b t₁ t₂ T a : ℝ) (hR : 0 < R) (hL : 0 < L) (hM : 0 < M)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (ha : 0 ≤ a) (hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M)
    (ψ χ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hχ : Continuous χ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hχa : ∀ y, 0 ≤ χ y ∧ χ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hχs : tsupport χ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (j : ℕ) (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (U V : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T)
    (hU : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) U)
    (hV : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) χ) V)
    (hu : ∀ (K : ℝ) (hLK : L ≤ K),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
        (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK)))
    (hv : ∀ (K : ℝ) (hLK : L ≤ K),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) χ)
        (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK))) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∫ x, (((v-u).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (subset_univ (PParabolic.euclideanBall L))) t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) =
      ∫ x, (((V-U).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M)
        (subset_univ (PParabolic.euclideanBall M))) t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n)) := by
  have huEq := PParabolic.Boundary.Internal.Necessity.removal_stabilized_penalty_paths_agree hn p hp2 R L M b t₁ t₂ T a
    hR hL hM hbt₁ ht₁t₂ ht₂T ha hMstable ψ hψ hψa hψs j hpE u U hU hu
  have hvEq := PParabolic.Boundary.Internal.Necessity.removal_stabilized_penalty_paths_agree hn p hp2 R L M b t₁ t₂ T a
    hR hL hM hbt₁ ht₁t₂ ht₂T ha hMstable χ hχ hχa hχs j hpE v V hV hv
  let K := max L M
  have hLK : PParabolic.euclideanBall (n := n) L ⊆ PParabolic.euclideanBall K := by
    intro x hx
    change PParabolic.spatialLength x < K
    exact lt_of_lt_of_le hx (le_max_left L M)
  have hMK : PParabolic.euclideanBall (n := n) M ⊆ PParabolic.euclideanBall K := by
    intro x hx
    change PParabolic.spatialLength x < K
    exact lt_of_lt_of_le hx (le_max_right L M)
  have heq : (v-u).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) hLK =
      (V-U).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) hMK := by
    apply ContinuousMap.ext
    intro t
    change PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) hLK (v t-u t) =
      PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) hMK (V t-U t)
    rw [map_sub, map_sub]
    have h1 := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall K) b T => q t) huEq
    have h2 := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall K) b T => q t) hvEq
    change PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) hLK (u t) =
      PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) hMK (U t) at h1
    change PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) hLK (v t) =
      PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) hMK (V t) at h2
    rw [h1,h2]
  intro t
  rw [PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral (PParabolic.euclideanBall L) univ
      (PParabolic.Analysis.isOpen_euclideanBall L) (subset_univ _) b T (v-u) t,
    PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral (PParabolic.euclideanBall M) univ
      (PParabolic.Analysis.isOpen_euclideanBall M) (subset_univ _) b T (V-U) t]
  rw [← PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral (PParabolic.euclideanBall L) (PParabolic.euclideanBall K)
      (PParabolic.Analysis.isOpen_euclideanBall L) hLK b T (v-u) t,
    ← PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral (PParabolic.euclideanBall M) (PParabolic.euclideanBall K)
      (PParabolic.Analysis.isOpen_euclideanBall M) hMK b T (V-U) t]
  rw [heq]
end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- For every stabilized representative on any sufficiently large ball, the
actual difference trace is bounded by the source reaction and by the
whole-space capacity at every closed time. -/
private theorem removal_stabilized_difference_whole_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (tstar : ℝ) (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ L₀ : ℝ, ∀ (L T : ℝ), L₀ ≤ L → t₂ < T →
      ∃ _hL : 0 < L, ∃ hbT : b < T,
      ∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
        (Z : PParabolic.Space n × ℝ → ℝ) (GZ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T Z GZ ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
          (z.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T, 0 ≤ Z y ∧ Z y ≤ a) ∧
        Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ∧
        ((∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ≤
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal) ∧
        (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L →
          ∃ Zc : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Zc (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
          (Z =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] Zc) ∧
          Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-Zc y) 0)
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ∧
          ((∫ y, ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) =
           ∫ y, ((j+1:ℕ):ℝ)*max (φ y-Zc y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => Zc (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            (z.interior t : PParabolic.Space n → ℝ)) ∧
          (∀ (M : ℝ), PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M →
            ∀ (q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T) (g : PParabolic.Space n × ℝ → ℝ),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
              hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) q →
            ContinuousOn g (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b T) →
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
              (q.interior t : PParabolic.Space n → ℝ)) →
            (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
              (PParabolic.euclideanBall L).indicator (fun x => Zc (x,y.2)) y.1 =
                (PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1) ∧
            ((∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max
              (φ y-max ((PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1) 0) 0) ∂volume) =
              ENNReal.ofReal (∫ y, ((j+1:ℕ):ℝ)*max (φ y-Z y) 0
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T))) ∧
          ∀ (K : ℝ) (hLK : L ≤ K),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
            (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK))) ∧
        (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L →
          ∀ (M : ℝ), 0 < M → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M →
          ∀ (U V : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) U →
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
            hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) V →
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
            (∫ x, (((V-U).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M)
              (subset_univ (PParabolic.euclideanBall M))) t : PParabolic.Space n → ℝ) x
                ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤
            ∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) := by
  obtain ⟨L₀,hlarge⟩ := removal_large_ball_every_trace_whole_capacity hn p hp2 R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa tstar hend
  refine ⟨L₀,?_⟩
  intro L T hLL htT
  obtain ⟨hL,hbT,hpaths⟩ := hlarge L T hLL htT
  refine ⟨hL,hbT,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,Z,GZ,hu,hz,hv,hEZ,hrep,hZ,hfi,hglobal,hmass,hstable,_huniq,_horder,_hcap⟩ := hpaths j
  refine ⟨hpE,z,Z,GZ,hz,hEZ,hrep,hZ,hfi,hmass,?_,?_⟩
  · intro hLstable
    have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R a b T ha.le hbT.le
    have hRL : R < L := by linarith
    have hφQ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
      intro y hy
      have h := hsφ hy
      exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
    obtain ⟨_hp',paths,seq,_P,_hsol,hseq,_hconv,_hpin,hpath,_hsections,hfull⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp2 L b T a hL hbT ha.le
        φ hφ hcφ hφQ hφa j hpE z hz Z GZ hEZ hrep
    have hsourceEq : (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T]
        (fun y => ((j+1:ℕ):ℝ)*max (φ y-seq j y) 0) :=
      hfull.mono (fun y hy => by
        change ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 = ((j+1:ℕ):ℝ)*max (φ y-seq j y) 0
        rw [hy])
    have hsec := (hseq j T hbT).2
    rw [← hpath] at hsec
    refine ⟨seq j,(hseq j T hbT).1,hfull,hfi.congr hsourceEq,integral_congr_ae hsourceEq,hsec,?_,?_⟩
    · intro M hMs q g hq hg hgsec
      have hcont : ContinuousOn (seq j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
        apply ((hseq j T hbT).1).mono
        intro y hy
        exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      have hpoint := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R L M a b t₁ t₂ T
        hR hbt₁ ht₁t₂ htT hLstable hMs φ hφ hφa hsφ j hpE z q hz hq
        (seq j) g hcont hg hsec hgsec
      refine ⟨hpoint,?_⟩
      rw [PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_on_containing_cylinder L b T φ
        (fun y => (PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1) (j+1) hφQ]
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T =
          volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T) := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hinside : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T,
          y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
        rw [hμ]
        exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall L).measurableSet.prod measurableSet_Ioo)
      have heq : (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T]
          (fun y => ((j+1:ℕ):ℝ)*max (φ y-max ((PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1) 0) 0) := by
        filter_upwards [hfull,hZ,hinside] with y hy hz hmem
        have hh := hpoint y ⟨mem_univ _,hmem.2⟩
        rw [indicator_of_mem hmem.1] at hh
        change ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 =
          ((j+1:ℕ):ℝ)*max (φ y-max ((PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1) 0) 0
        rw [← hh,← hy,max_eq_left hz.1]
      have hlin := lintegral_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)
      rw [← hlin, ← ofReal_integral_eq_lintegral_ofReal hfi]
      exact ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    · intro K hLK
      exact (hstable hLstable K hLK).2.1
  · intro hLstable M hM hMstable U V hU hV t
    have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
      apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
        (union_subset hsψ hsφ)
      exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
    have hmaxa : ∀ y, 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
      fun y => ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
    have htransfer := stabilized_difference_trace_integral_eq hn p hp2 R L M b t₁ t₂ T a
      hR hL hM hbt₁ ht₁t₂ htT ha.le hMstable ψ (fun y => max (ψ y) (φ y))
      hψ (hψ.max hφ) hψa hmaxa hsψ hsmax j hpE u v U V hU hV
      (fun K hLK => (hstable hLstable K hLK).1)
      (fun K hLK => (hstable hLstable K hLK).2.2) t
    rw [← htransfer]
    exact hglobal t
end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal CompactlySupported

private theorem removal_whole_coherent_smoothing_pointwise
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    : ∃ C : ℝ, 0 < C ∧
    ∀ (b T a tstar : ℝ) (_hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
    (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (_hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (_hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (_hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (_hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (_hend : ∀ y, tstar < y.2 → φ y = 0),
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ _ht₂S : t₂ < S,
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    let Global := fun (ξ P : PParabolic.Space n × ℝ → ℝ) =>
      (∀ y, y.2 ≤ b → P y = 0) ∧
    (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max H t₂ + 1) + 3
        ∀ y, y.2 ≤ H → P y = if y.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.Analysis.Comparison.continuationCylinder L b) ξ (x,y.2)).toReal) y.1) ∧
      ∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ (paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              P atTop K
    let Coherent := fun (ξ P : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) =>
      (
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ (ht₂T : t₂ < T) (L₀ : ℝ) (_hL₀ : 0 < L₀) (j : ℕ)
            (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L₀) b T),
            (∀ (K : ℝ) (hLK : L₀ ≤ K),
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
                hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
                (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀) (fun _ hx => lt_of_lt_of_le hx hLK))) →
            P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀)
              (fun _ hx => lt_of_lt_of_le hx (le_max_left L₀ L)) =
            (paths j T (hbt₁.trans (ht₁t₂.trans_lt ht₂T))).spatialZeroExtension
              (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_right L₀ L))) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u P atTop K)
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
    ∃ uψ uφ umax : ℕ → PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
      Coherent ψ Pψ uψ ∧ Coherent φ Pφ uφ ∧ Coherent (fun y => max (ψ y) (φ y)) Pmax umax ∧
    (∀ j : ℕ, ∀ y, 0 ≤ uφ j y ∧ uφ j y ≤ a) ∧
    (∀ j : ℕ, ∀ y, 0 ≤ ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ∧
      ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ≤ ((j+1:ℕ):ℝ) * a) ∧
    (∀ j : ℕ, ∀ y ∉ tsupport φ,
      ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 = 0) ∧
    (∀ j : ℕ,
      Integrable (fun y => ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) volume ∧
      (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) ∂volume) ≤
        PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha ∧
      (∫ y, ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ∂volume) ≤
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal) ∧
    (∀ j : ℕ, ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi (max b tstar),
      umax j y-uψ j y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
    (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi (max b tstar),
      Pmax y-Pψ y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
    (∀ (H : ℝ) (hbH : b < H),
     let S₁ := max H t₂+1
     let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S₁ t₂+1)+3
     ∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
     ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b H) (fU fZ fV : PParabolic.Space n × ℝ → ℝ),
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
         hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
         hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
         hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
         (fun x => fU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (qU.interior t : PParabolic.Space n → ℝ) ∧
         (fun x => fZ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (qZ.interior t : PParabolic.Space n → ℝ) ∧
         (fun x => fV (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (qV.interior t : PParabolic.Space n → ℝ)) ∧
       (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b H,
         uψ j y = (PParabolic.euclideanBall M).indicator (fun x => fU (x,y.2)) y.1 ∧
         uφ j y = (PParabolic.euclideanBall M).indicator (fun x => fZ (x,y.2)) y.1 ∧
         umax j y = (PParabolic.euclideanBall M).indicator (fun x => fV (x,y.2)) y.1) ∧
       (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H,
         (∫ x, (((qV-qU).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M)
           (subset_univ (PParabolic.euclideanBall M))) t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤
         ∫ y, ((j+1:ℕ):ℝ)*max (φ y-uφ j y) 0 ∂volume)) ∧
    (∀ j : ℕ, ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b,
      0 ≤ umax j y-uψ j y ∧ umax j y-uψ j y ≤ a) ∧
    (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b,
      0 ≤ Pmax y-Pψ y ∧ Pmax y-Pψ y ≤ a) := by
  obtain ⟨C,hC,hsmooth⟩ := removal_large_ball_whole_capacity_smoothing_pointwise hn p hp2
  refine ⟨C,hC,?_⟩
  intro b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,hφbounds,hreaction,hsupport,hmass⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_whole_space_added_source_mass hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,
    hφbounds,hreaction,hsupport,hmass,?_⟩
  have hsmoothGlobal : ∀ j : ℕ, ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi (max b tstar),
      umax j y-uψ j y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    intro j y hy
    let S₁ := max y.2 t₂+1
    have ht₂S₁ : t₂ < S₁ := by dsimp [S₁]; linarith [le_max_right y.2 t₂]
    have hyS₁ : y.2 < S₁ := by dsimp [S₁]; linarith [le_max_left y.2 t₂]
    have hbS : b < S₁ := hbt₁.trans (ht₁t₂.trans_lt ht₂S₁)
    have htstarS : tstar < S₁ := ((le_max_right b tstar).trans_lt hy.2).trans hyS₁
    obtain ⟨L₀,hlarge⟩ := hsmooth R a b t₁ t₂ hR ha hbt₁ ht₁t₂
      ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa tstar hend
    let L := max L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁ + 3)
    have hL₀ : L₀ ≤ L := le_max_left _ _
    have hLstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁ + 2 < L := by
      dsimp [L]; linarith [le_max_right L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁ + 3)]
    obtain ⟨_hL,_hbS,hall⟩ := hlarge L S₁ hL₀ ht₂S₁ htstarS
    obtain ⟨hpU,hpV,pathsU,pathsV,u,v,_hsolU,_hsolV,_hrepU,_hrepV,_hpoint,htransfer⟩ := hall j
    obtain ⟨hpψ,pathsψ,vψ,hsolψ,_hcompatψ,hrepψ,hpointψ,_huniqψ⟩ := hCψ.2.1 S₁
    obtain ⟨hpmax,pathsmax,vmax,hsolmax,_hcompatmax,hrepmax,hpointmax,_huniqmax⟩ := hCmax.2.1 S₁
    let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S₁ t₂ + 1) + 3
    have hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁ + 2 < M := by
      dsimp [M]
      have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha.le
        (show S₁ ≤ max S₁ t₂ + 1 by linarith [le_max_left S₁ t₂])
      linarith
    have hcontψ : ContinuousOn (vψ j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁) := by
      apply ((hrepψ j S₁ hbS).1).mono
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hcontmax : ContinuousOn (vmax j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁) := by
      apply ((hrepmax j S₁ hbS).1).mono
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hbound := htransfer hLstable M hMstable
      (pathsψ j S₁ hbS) (pathsmax j S₁ hbS) (vψ j) (vmax j)
      (hsolψ j S₁ hbS) (hsolmax j S₁ hbS) hcontψ hcontmax
      (hrepψ j S₁ hbS).2 (hrepmax j S₁ hbS).2 y ⟨hy.1,hy.2,hyS₁⟩
    have htime : y.2 ∈ Ioo b S₁ := ⟨(le_max_left b tstar).trans_lt hy.2,hyS₁⟩
    rw [hpointψ j y htime,hpointmax j y htime]
    exact hbound
  refine ⟨hsmoothGlobal, ?_, ?_, ?_⟩
  · intro y hy
    have hyb : b < y.2 := (le_max_left b tstar).trans_lt hy.2
    have hsub : ({y} : Set (PParabolic.Space n × ℝ)) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
      intro z hz
      have hz' : z = y := by simpa only [mem_singleton_iff] using hz
      subst z
      exact ⟨mem_univ _,hyb⟩
    have hψlim := (hCψ.2.2 {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hmaxlim := (hCmax.2.2 {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    apply le_of_tendsto (hmaxlim.sub hψlim)
    exact Filter.Eventually.of_forall (fun j => hsmoothGlobal j y hy)
  · intro H hbH
    let S₁ := max H t₂+1
    let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S₁ t₂+1)+3
    have hHS : H ≤ S₁ := by dsimp [S₁]; linarith [le_max_left H t₂]
    have ht₂S₁ : t₂ < S₁ := by dsimp [S₁]; linarith [le_max_right H t₂]
    have hbS₁ : b < S₁ := hbt₁.trans (ht₁t₂.trans_lt ht₂S₁)
    have hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁ + 2 < M := by
      dsimp [M]
      have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha.le
        (show S₁ ≤ max S₁ t₂+1 by linarith [le_max_left S₁ t₂])
      linarith
    obtain ⟨hpψ,pathsψ,vψ,hsolψ,hcompatψ,hrepψ,hpointψ,_huniqψ⟩ := hCψ.2.1 S₁
    obtain ⟨hpφ,pathsφ,vφ,hsolφ,_hcompatφ,hrepφ,hpointφ,_huniqφ⟩ := hCφ.2.1 S₁
    obtain ⟨hpmax,pathsmax,vmax,hsolmax,hcompatmax,hrepmax,hpointmax,_huniqmax⟩ := hCmax.2.1 S₁
    dsimp only
    intro j
    obtain ⟨L₀,hlarge⟩ := removal_stabilized_difference_whole_mass hn p hp2 R a b t₁ t₂
      hR ha hbt₁ ht₁t₂ ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa tstar hend
    let L := max L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁+3)
    have hL₀ : L₀ ≤ L := le_max_left _ _
    have hLstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁+2 < L := by
      dsimp [L]; linarith [le_max_right L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁+3)]
    obtain ⟨_hL,_hbS,hpaths⟩ := hlarge L S₁ hL₀ ht₂S₁
    obtain ⟨hpE,z,Z,GZ,hz,hEZ,hrepZ,hZ,hfi,hmassZ,hphys,htransfer⟩ := hpaths j
    obtain ⟨Zc,hZc,hZeq,hZci,hZmass,hZsec,hZmatch,_hzstable⟩ := hphys hLstable
    have hcontφ : ContinuousOn (vφ j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁) := by
      apply ((hrepφ j S₁ hbS₁).1).mono
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    obtain ⟨_hpointZ,hglobalZ⟩ := hZmatch M hMstable (pathsφ j S₁ hbS₁) (vφ j)
      (hsolφ j S₁ hbS₁) hcontφ (hrepφ j S₁ hbS₁).2
    let g : PParabolic.Space n × ℝ → ℝ := fun y => (PParabolic.euclideanBall M).indicator (fun x => vφ j (x,y.2)) y.1
    have hgOn : EqOn (uφ j) g (tsupport φ) := by
      intro y hy
      have hs := hsφS hy
      have htime : y.2 ∈ Ioo b S₁ := ⟨hbt₁.trans_le hs.2.1,hs.2.2.trans_lt ht₂S₁⟩
      exact hpointφ j y htime
    have htransport := PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_transport_on_support φ (uφ j) g (j+1) hgOn
    have hclip (y : PParabolic.Space n × ℝ) : max (uφ j y) 0 = uφ j y := max_eq_left (hφbounds j y).1
    simp_rw [hclip] at htransport
    have hglobalEq : (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-uφ j y) 0) ∂volume) =
        ENNReal.ofReal (∫ y, ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S₁) :=
      htransport.trans hglobalZ
    have hnonneg : ∀ᵐ y ∂volume, 0 ≤ ((j+1:ℕ):ℝ)*max (φ y-uφ j y) 0 :=
      ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hZnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S₁,
        0 ≤ ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 :=
      ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hreal : (∫ y, ((j+1:ℕ):ℝ)*max (φ y-uφ j y) 0 ∂volume) =
        ∫ y, ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S₁ := by
      have hh := (ofReal_integral_eq_lintegral_ofReal (hmass j).1 hnonneg).trans hglobalEq
      have hh' := congrArg ENNReal.toReal hh
      simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg),
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hZnonneg)] using hh'
    refine ⟨hpE,pathsψ j H hbH,pathsφ j H hbH,pathsmax j H hbH,
      vψ j,vφ j,vmax j,hsolψ j H hbH,hsolφ j H hbH,hsolmax j H hbH,?_,?_,?_⟩
    · filter_upwards [(hrepψ j H hbH).2,(hrepφ j H hbH).2,(hrepmax j H hbH).2] with t hu hz hv
      exact ⟨hu,hz,hv⟩
    · intro y hy
      have hyS : y.2 ∈ Ioo b S₁ := ⟨hy.2.1,hy.2.2.trans_le hHS⟩
      exact ⟨hpointψ j y hyS,hpointφ j y hyS,hpointmax j y hyS⟩
    · intro t
      let tS : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁ := ⟨t.val,t.property.1,t.property.2.trans hHS⟩
      have hM : 0 < M := by
        have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R a b S₁ ha.le hbS₁.le
        linarith
      have hh := htransfer hLstable M hM hMstable (pathsψ j S₁ hbS₁) (pathsmax j S₁ hbS₁)
        (hsolψ j S₁ hbS₁) (hsolmax j S₁ hbS₁) tS
      have heU := hcompatψ j H S₁ hbH hbS₁ hHS t
      have heV := hcompatmax j H S₁ hbH hbS₁ hHS t
      rw [hreal]
      change (∫ x, (((pathsmax j H hbH t-pathsψ j H hbH t : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall M))
        |> PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (subset_univ _)) : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤ _
      change (∫ x, (((pathsmax j S₁ hbS₁ tS-pathsψ j S₁ hbS₁ tS : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall M))
        |> PParabolic.Obstacle.Internal.Evolution.valueZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (subset_univ _)) : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤ _ at hh
      rw [← heU,← heV] at hh
      exact hh
  · have hord : ∀ j : ℕ, ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b,
        0 ≤ umax j y-uψ j y ∧ umax j y-uψ j y ≤ a := by
      intro j y hy
      let S₁ := max y.2 t₂+1
      have ht₂S₁ : t₂ < S₁ := by dsimp [S₁]; linarith [le_max_right y.2 t₂]
      have hyS₁ : y.2 < S₁ := by dsimp [S₁]; linarith [le_max_left y.2 t₂]
      let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S₁ t₂+1)+3
      have hbS : b < S₁ := hbt₁.trans (ht₁t₂.trans_lt ht₂S₁)
      have hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S₁+2 < M := by
        dsimp [M]
        have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha.le
          (show S₁ ≤ max S₁ t₂+1 by linarith [le_max_left S₁ t₂])
        linarith
      have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R a b S₁ ha.le hbS.le
      have hRM : R < M := by linarith
      have hM : 0 < M := hR.trans hRM
      have hsψM : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁ := by
        intro z hz
        have h := hsψS hz
        exact ⟨h.1.trans hRM,hbt₁.trans_le h.2.1,h.2.2.trans_lt ht₂S₁⟩
      have hsφM : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁ := by
        intro z hz
        have h := hsφS hz
        exact ⟨h.1.trans hRM,hbt₁.trans_le h.2.1,h.2.2.trans_lt ht₂S₁⟩
      obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt⟩ :=
        PParabolic.Boundary.Internal.Necessity.removal_ball_continuous_pointwise_sources hn p hp2 M b S₁ a tstar hM hbS ha
          ψ φ hψ hφ hcψ hcφ hsψM hsφM hψa hφa hend j
      obtain ⟨hpψ,pathsψ,vψ,hsolψ,_hcompatψ,hrepψ,hpointψ,_huniqψ⟩ := hCψ.2.1 S₁
      obtain ⟨hpmax,pathsmax,vmax,hsolmax,_hcompatmax,hrepmax,hpointmax,_huniqmax⟩ := hCmax.2.1 S₁
      have hcontψ : ContinuousOn (vψ j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁) := by
        apply ((hrepψ j S₁ hbS).1).mono
        intro w hw
        exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
      have hcontmax : ContinuousOn (vmax j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁) := by
        apply ((hrepmax j S₁ hbS).1).mono
        intro w hw
        exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
      have hχa : ∀ w, 0 ≤ max (ψ w) (φ w) ∧ max (ψ w) (φ w) ≤ a :=
        fun w => ⟨(hψa w).1.trans (le_max_left _ _),max_le (hψa w).2 (hφa w).2⟩
      have heqU := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE (PParabolic.euclideanBall M)
        (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M) b S₁ a hbS ha.le ψ hψ hψa (j+1)
        u (pathsψ j S₁ hbS) U (vψ j) hu (hsolψ j S₁ hbS) hUc hcontψ (hsec.mono fun _ ht => ht.1) (hrepψ j S₁ hbS).2
      have heqV := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE (PParabolic.euclideanBall M)
        (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M) b S₁ a hbS ha.le
        (fun w => max (ψ w) (φ w)) (hψ.max hφ) hχa (j+1)
        v (pathsmax j S₁ hbS) V (vmax j) hv (hsolmax j S₁ hbS) hVc hcontmax (hsec.mono fun _ ht => ht.2.2) (hrepmax j S₁ hbS).2
      rw [hpointψ j y ⟨hy.2,hyS₁⟩,hpointmax j y ⟨hy.2,hyS₁⟩]
      by_cases hyM : y.1 ∈ PParabolic.euclideanBall M
      · rw [indicator_of_mem hyM,indicator_of_mem hyM]
        have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S₁ := ⟨hyM,hy.2,hyS₁⟩
        rw [← heqU hyQ,← heqV hyQ]
        have hh := hpt y hyQ
        constructor <;> linarith [hh.1.1,hh.2.2.1.2,hh.2.2.2.1]
      · rw [indicator_of_notMem hyM,indicator_of_notMem hyM,sub_self]
        exact ⟨le_rfl,ha.le⟩
    refine ⟨hord, ?_⟩
    intro y hy
    have hsub : ({y} : Set (PParabolic.Space n × ℝ)) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
      intro z hz
      have hz' : z = y := by simpa only [mem_singleton_iff] using hz
      subst z
      exact ⟨mem_univ _,hy.2⟩
    have hψlim := (hCψ.2.2 {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hmaxlim := (hCmax.2.2 {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hdiff := hmaxlim.sub hψlim
    exact ⟨ge_of_tendsto hdiff (Filter.Eventually.of_forall (fun j => (hord j y hy).1)),
      le_of_tendsto hdiff (Filter.Eventually.of_forall (fun j => (hord j y hy).2))⟩
end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- The ball penalty smoothing estimate and convergence hold for continuous
obstacle potentials obtained from one common penalty family. -/
private theorem removal_ball_coherent_smoothing_and_limit {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Family := fun (ξ : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (u j) (closure D ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω → TendstoUniformlyOn u P atTop K) ∧
        (∀ y ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) y = (P y : EReal))
    ∃ (u z v : ℕ → PParabolic.Space n × ℝ → ℝ) (P PZ Q : PParabolic.Space n × ℝ → ℝ),
      Family ψ u P ∧ Family φ z PZ ∧ Family (fun y => max (ψ y) (φ y)) v Q ∧
      (∀ j y, y ∈ D ×ˢ Ioo (max b tstar) T →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ D ×ˢ Ioo (max b tstar) T,
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
       ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b T),
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
         (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
           (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
         Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
         ((∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ cap.toReal) ∧
         (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
           (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
             ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ j : ℕ, ∀ y ∈ PParabolic.spaceTimeCylinder D b T,
        (0 ≤ z j y ∧ z j y ≤ a) ∧ (0 ≤ v j y-u j y ∧ v j y-u j y ≤ a)) ∧
      (∀ y ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ j : ℕ,
        (∀ y ∈ Ω, (0 ≤ z j y ∧ z j y ≤ a) ∧
          (0 ≤ ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∧
           ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
           (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 = 0))) ∧
        ∃ μ : Measure Ω,
        (let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
         μ ∈ {ν : Measure (PParabolic.Capacity.continuation d) |
          IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ν.support ⊆ {w : PParabolic.Capacity.continuation d | w.val ∈ d.compactSet} ∧
          ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ ξ : PParabolic.Capacity.continuation d, 0 ≤ w ξ.val ∧ w ξ.val ≤ d.height) ∧
            PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) w ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) w G ∧
            (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              Integrable (fun ξ : PParabolic.Capacity.continuation d => η.val ξ.val) ν ∧
              (∫ ξ in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val ξ) =
                ∫ ξ : PParabolic.Capacity.continuation d, η.val ξ.val ∂ν) ∧
            Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
            (∀ S : ℝ, d.bottom < S → ∃ q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp q p.q (volume.restrict (Ioo d.bottom S)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom S),
                ((q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)] fun x => w (x,t))}) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 * η.val y) =
            ∫ y : Ω, η.val y.val ∂μ)) := by
  obtain ⟨C,hC,hsmooth⟩ := removal_ball_penalty_smoothing_pointwise hn p hp2
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  obtain ⟨hψF,hφF,hχF⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_three_potential_limits hn p hp2 R hR b T a hbT ha.le
    ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa
  obtain ⟨hpψ,pathsψ,u,P,hsolψ,hrepψ,hconvψ,hpinψ⟩ := hψF
  obtain ⟨hpφ,pathsφ,z,PZ,hsolφ,hrepφ,hconvφ,hpinφ⟩ := hφF
  obtain ⟨hpχ,pathsχ,v,Q,hsolχ,hrepχ,hconvχ,hpinχ⟩ := hχF
  refine ⟨u,z,v,P,PZ,Q,⟨hpψ,pathsψ,hsolψ,hrepψ,hconvψ,hpinψ⟩,
    ⟨hpφ,pathsφ,hsolφ,hrepφ,hconvφ,hpinφ⟩,
    ⟨hpχ,pathsχ,hsolχ,hrepχ,hconvχ,hpinχ⟩,?_⟩
  have hpoint : ∀ j y, y ∈ PParabolic.euclideanBall R ×ˢ Ioo (max b tstar) T →
      v j y-u j y ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    intro j y hy
    obtain ⟨U,V,hFU,hFV,_hmass,_hsmooth,f,g,hfU,hgV,hf,hg,hbound⟩ :=
      hsmooth R b T a tstar hR hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
    obtain ⟨hpU,pathsU,u',_PU,hsolU,hrepU,_hconvU,_hpinU,_hsecU,hfullU⟩ := hFU
    obtain ⟨hpV,pathsV,v',_PV,hsolV,hrepV,_hconvV,_hpinV,_hsecV,hfullV⟩ := hFV
    let O : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo (max b tstar) T
    let B : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hOB : O ⊆ B := by
      intro z hz
      exact ⟨hz.1,(le_max_left b tstar).trans_lt hz.2.1,hz.2.2⟩
    have hOcl : O ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      intro z hz
      exact ⟨subset_closure hz.1,((le_max_left b tstar).trans_lt hz.2.1).le,hz.2.2.le⟩
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T = volume.restrict B := by
      simp only [B,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
    have hfu : f =ᵐ[volume.restrict O] u' j := by
      apply ae_mono (Measure.restrict_mono hOB le_rfl)
      rw [← hμ]
      exact hfU.symm.trans hfullU
    have hgv : g =ᵐ[volume.restrict O] v' j := by
      apply ae_mono (Measure.restrict_mono hOB le_rfl)
      rw [← hμ]
      exact hgV.symm.trans hfullV
    have hfupt := Measure.eqOn_open_of_ae_eq hfu hO hf ((hrepU j T hbT).1.mono hOcl)
    have hgvpt := Measure.eqOn_open_of_ae_eq hgv hO hg ((hrepV j T hbT).1.mono hOcl)
    have hχa : ∀ z, 0 ≤ max (ψ z) (φ z) ∧ max (ψ z) (φ z) ≤ a :=
      fun z => ⟨(hψa z).1.trans (le_max_left _ _),max_le (hψa z).2 (hφa z).2⟩
    have hcl : B ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hψeq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpψ (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le ψ hψ hψa (j+1)
      (pathsψ j T hbT) (pathsU j T hbT) (u j) (u' j)
      (hsolψ j T hbT) (hsolU j T hbT)
      ((hrepψ j T hbT).1.mono hcl) ((hrepU j T hbT).1.mono hcl)
      (hrepψ j T hbT).2 (hrepU j T hbT).2
    have hχeq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpχ (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le
      (fun z => max (ψ z) (φ z)) (hψ.max hφ) hχa (j+1)
      (pathsχ j T hbT) (pathsV j T hbT) (v j) (v' j)
      (hsolχ j T hbT) (hsolV j T hbT)
      ((hrepχ j T hbT).1.mono hcl) ((hrepV j T hbT).1.mono hcl)
      (hrepχ j T hbT).2 (hrepV j T hbT).2
    have hyO : y ∈ O := hy
    have hyB : y ∈ B := hOB hyO
    have hh := hbound y hy
    rw [hfupt hyO,hgvpt hyO,← hψeq hyB,← hχeq hyB] at hh
    exact hh
  refine ⟨hpoint,?_,?_,?_⟩
  · intro y hy
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
    have hyΩ : y ∈ Ω := ⟨hy.1,(le_max_left b tstar).trans_lt hy.2.1⟩
    have hsub : ({y} : Set (PParabolic.Space n × ℝ)) ⊆ Ω := by
      intro z hz
      have hz' : z = y := by simpa only [mem_singleton_iff] using hz
      subst z
      exact hyΩ
    have hψlim := (hconvψ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hχlim := (hconvχ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    apply le_of_tendsto (hχlim.sub hψlim)
    exact Filter.Eventually.of_forall (fun j => hpoint j y hy)
  · intro j
    obtain ⟨hpE,u',z',v',U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hsec,
      _hlate,_hpositive,_hunforced,_hL2,_htrace,_hprim,_hmass,_hmasscap,hZbounds,
      _horder,hfi,htraceSource,_hfclip,_htraceClip,_hlin,_hcap,_hglobal⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_ball_capacity_mass_every_trace_time hn p hp2 R b T a tstar hR hbT ha
        ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
    have hχa : ∀ w, 0 ≤ max (ψ w) (φ w) ∧ max (ψ w) (φ w) ≤ a :=
      fun w => ⟨(hψa w).1.trans (le_max_left _ _),max_le (hψa w).2 (hφa w).2⟩
    have hrψ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := T)
      (j+1) a ha.le ψ hψ hψa
    have hrφ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := T)
      (j+1) a ha.le φ hφ hφa
    have hrχ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := T)
      (j+1) a ha.le (fun w => max (ψ w) (φ w)) (hψ.max hφ) hχa
    have hUeq : u' = pathsψ j T hbT := hu.eq hpE hbT hrψ (hsolψ j T hbT)
    have hZeq : z' = pathsφ j T hbT := hz.eq hpE hbT hrφ (hsolφ j T hbT)
    have hVeq : v' = pathsχ j T hbT := hv.eq hpE hbT hrχ (hsolχ j T hbT)
    obtain ⟨_hpZ,pathsZ,zseq,_Pz,hsolZ,hrepZ,_hconvZ,_hpinZ,_hpathZ,_hsectionsZ,hfullZ⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_raw_identifies_continuous_penalty hn p hp2 R b T a hR hbT ha.le φ hφ hcφ hsφ hφa j
        hpE z' hz Z GZ hEZ (hsec.mono fun _ ht => ht.2.1)
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hzeq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpφ (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le φ hφ hφa (j+1)
      (pathsφ j T hbT) (pathsZ j T hbT) (z j) (zseq j)
      (hsolφ j T hbT) (hsolZ j T hbT)
      ((hrepφ j T hbT).1.mono hsub) ((hrepZ j T hbT).1.mono hsub)
      (hrepφ j T hbT).2 (hrepZ j T hbT).2
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T =
        volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
    have hraw : Z =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T] z j := by
      have hin : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T,
          y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
        rw [hμ]
        exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo)
      filter_upwards [hfullZ,hin] with y hy hi
      exact hy.trans (hzeq hi).symm
    have hreactionEq : (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T]
        (fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) := by
      filter_upwards [hraw] with y hy
      rw [hy]
    have hsourceCap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 R b T a hR hbT ha
      φ hφ hcφ hsφ hφa j hpE z' hz Z GZ hEZ (hsec.mono fun _ ht => ht.2.1)
    obtain ⟨_μ,_hl,_hr,_hrep,_hsupp,_hmem,_hupper,_hsup,_heq,_hid,_hidreal,_hcapμ,_hSup,_hreal,
      _hrealSet,hfin,_hfinreal⟩ := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p (Or.inr hp2)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    have hclipEq : (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T]
        (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) := by
      filter_upwards [hZbounds] with y hy
      rw [max_eq_left hy.1]
    have hlin := lintegral_congr_ae (hclipEq.mono fun _ h => congrArg ENNReal.ofReal h)
    rw [← hlin] at hsourceCap
    have hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T,
        0 ≤ ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 :=
      ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hsourceReal := ENNReal.toReal_mono hfin.ne hsourceCap
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hnonneg,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)] at hsourceReal
    have hIntegral := integral_congr_ae hreactionEq
    refine ⟨hpE,pathsψ j T hbT,pathsφ j T hbT,pathsχ j T hbT,
      hsolψ j T hbT,hsolφ j T hbT,hsolχ j T hbT,?_,hfi.congr hreactionEq,?_,?_⟩
    · filter_upwards [(hrepψ j T hbT).2,(hrepφ j T hbT).2,(hrepχ j T hbT).2] with t ht hz' hv'
      exact ⟨ht,hz',hv'⟩
    · rw [← hIntegral]
      exact hsourceReal
    · intro t
      rw [← hIntegral,← hUeq,← hVeq]
      exact htraceSource t

  · have hord : ∀ j : ℕ, ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
        (0 ≤ z j y ∧ z j y ≤ a) ∧ (0 ≤ v j y-u j y ∧ v j y-u j y ≤ a) := by
      intro j y hy
      obtain ⟨hpE,u',z',v',U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt⟩ :=
        PParabolic.Boundary.Internal.Necessity.removal_ball_continuous_pointwise_sources hn p hp2 R b T a tstar hR hbT ha
          ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
        intro w hw
        exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
      have hχa : ∀ w, 0 ≤ max (ψ w) (φ w) ∧ max (ψ w) (φ w) ≤ a :=
        fun w => ⟨(hψa w).1.trans (le_max_left _ _),max_le (hψa w).2 (hφa w).2⟩
      have heqU := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le ψ hψ hψa (j+1)
        u' (pathsψ j T hbT) U (u j) hu (hsolψ j T hbT) hUc ((hrepψ j T hbT).1.mono hsub)
        (hsec.mono fun _ ht => ht.1) (hrepψ j T hbT).2
      have heqZ := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le φ hφ hφa (j+1)
        z' (pathsφ j T hbT) Z (z j) hz (hsolφ j T hbT) hZc ((hrepφ j T hbT).1.mono hsub)
        (hsec.mono fun _ ht => ht.2.1) (hrepφ j T hbT).2
      have heqV := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le
        (fun w => max (ψ w) (φ w)) (hψ.max hφ) hχa (j+1)
        v' (pathsχ j T hbT) V (v j) hv (hsolχ j T hbT) hVc ((hrepχ j T hbT).1.mono hsub)
        (hsec.mono fun _ ht => ht.2.2) (hrepχ j T hbT).2
      rw [← heqU hy,← heqZ hy,← heqV hy]
      have hh := hpt y hy
      refine ⟨hh.2.1,?_⟩
      constructor <;> linarith [hh.1.1,hh.2.2.1.2,hh.2.2.2.1]
    refine ⟨hord,?_,?_⟩
    · intro y hy
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
      have hyΩ : y ∈ Ω := ⟨hy.1,hy.2.1⟩
      have hsub : ({y} : Set (PParabolic.Space n × ℝ)) ⊆ Ω := by
        intro w hw
        have hw' : w = y := by simpa only [mem_singleton_iff] using hw
        subst w
        exact hyΩ
      have hψlim := (hconvψ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
      have hχlim := (hconvχ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
      have hdiff := hχlim.sub hψlim
      exact ⟨ge_of_tendsto hdiff (Filter.Eventually.of_forall (fun j => (hord j y hy).2.1)),
        le_of_tendsto hdiff (Filter.Eventually.of_forall (fun j => (hord j y hy).2.2))⟩
    · intro j
      obtain ⟨w,hwcont,hwbound,_hwweak,⟨hpW,pathW,hsolW,hrepW⟩,μ,
        _hμloc,_hμreg,_hgradient,_hsupp,_hcap,hsource,_hmass,_hF,hsrc,_hfi,_hreal,hadmiss⟩ :=
        PParabolic.Boundary.Internal.Necessity.removal_ball_added_source_mass_admissible hn p hp2 R b T a hR hbT ha
          φ hφ hcφ hsφ hφa j
      have heq : EqOn w (z j) (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
        intro y hy
        let H := max T y.2+1
        have hbH : b < H := by
          dsimp [H]; linarith [le_max_left T y.2]
        have hyH : y.2 < H := by
          dsimp [H]; linarith [le_max_right T y.2]
        have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b H := ⟨hy.1,hy.2,hyH⟩
        have hwQ : ContinuousOn w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b H) := by
          apply hwcont.mono
          intro x hx
          exact ⟨hx.1,hx.2.1⟩
        have hzQ : ContinuousOn (z j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b H) := by
          apply ((hrepφ j H hbH).1).mono
          intro x hx
          exact ⟨subset_closure hx.1,hx.2.1.le,hx.2.2.le⟩
        have hh := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpW (PParabolic.euclideanBall R)
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b H a hbH ha.le φ hφ hφa (j+1)
          (pathW H hbH) (pathsφ j H hbH) w (z j) (hsolW H hbH) (hsolφ j H hbH)
          hwQ hzQ (hrepW H hbH).2 (hrepφ j H hbH).2
        exact hh hyQ
      refine ⟨?_,μ,hadmiss,?_⟩
      · intro y hy
        have hb := hwbound y hy
        have hs := hsrc y hy
        rw [heq hy] at hb hs
        exact ⟨hb,hs⟩
      · intro η
        calc
          (∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 * η.val y) =
              ∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b, ((j+1:ℕ):ℝ)*max (φ y-w y) 0 * η.val y := by
                apply integral_congr_ae
                filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet] with y hy
                rw [heq hy]
          _ = ∫ y : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val y.val ∂μ := hsource η
end Wiener.Necessity

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem removal_compact_capacity_top_independent {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c S a : ℝ) (K : Set (PParabolic.Space n × ℝ))
    (hR : 0 < R) (hbc : b < c) (hbS : b < S) (ha : 0 < a)
    (hK : IsCompact K) (hKc : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hKS : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S) :
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R,b,c,a,K,hR,hbc,ha,hK,hKc⟩ =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R,b,S,a,K,hR,hbS,ha,hK,hKS⟩ := by
  classical
  let d₁ : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKc⟩
  let d₂ : PParabolic.CapacityDatum n := ⟨R,b,S,a,K,hR,hbS,ha,hK,hKS⟩
  have h₁ := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₁
  have h₂ := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₂
  dsimp only at h₁ h₂
  rcases h₁ with ⟨_hsource₁,huniq₁,_hQ₁,_hmap₁,_hf₁,hmass₁,_huniqQ₁⟩
  rcases h₂ with ⟨hsource₂,_huniq₂,_hQ₂,_hmap₂,_hf₂,hmass₂,_huniqQ₂⟩
  have heq : Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₂) =
      Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁) :=
    (huniq₁ _).mp hsource₂
  change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
      (Subtype.val ⁻¹' K) =
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₂)
      (Subtype.val ⁻¹' K)
  rw [hmass₁,hmass₂,heq]
  rfl


private theorem removal_ball_coherent_smoothing_all_later_times {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htstarT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Family := fun (ξ : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (u j) (closure D ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω → TendstoUniformlyOn u P atTop K) ∧
        (∀ y ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) y = (P y : EReal))
    ∃ (u z v : ℕ → PParabolic.Space n × ℝ → ℝ) (P PZ Q : PParabolic.Space n × ℝ → ℝ),
      Family ψ u P ∧ Family φ z PZ ∧ Family (fun y => max (ψ y) (φ y)) v Q ∧
      (∀ j y, y ∈ D ×ˢ Ioo (max b tstar) T →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ D ×ˢ Ioo (max b tstar) T,
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
       ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b T),
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
         (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
           (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
         Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
         ((∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ cap.toReal) ∧
         (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
           (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
             ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ j : ℕ, ∀ y ∈ PParabolic.spaceTimeCylinder D b T,
        (0 ≤ z j y ∧ z j y ≤ a) ∧ (0 ≤ v j y-u j y ∧ v j y-u j y ≤ a)) ∧
      (∀ y ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ j : ℕ,
        (∀ y ∈ Ω, (0 ≤ z j y ∧ z j y ≤ a) ∧
          (0 ≤ ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∧
           ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
           (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 = 0))) ∧
        ∃ μ : Measure Ω,
        (let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
         μ ∈ {ν : Measure (PParabolic.Capacity.continuation d) |
          IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ν.support ⊆ {w : PParabolic.Capacity.continuation d | w.val ∈ d.compactSet} ∧
          ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ ξ : PParabolic.Capacity.continuation d, 0 ≤ w ξ.val ∧ w ξ.val ≤ d.height) ∧
            PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) w ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) w G ∧
            (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              Integrable (fun ξ : PParabolic.Capacity.continuation d => η.val ξ.val) ν ∧
              (∫ ξ in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val ξ) =
                ∫ ξ : PParabolic.Capacity.continuation d, η.val ξ.val ∂ν) ∧
            Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
            (∀ S : ℝ, d.bottom < S → ∃ q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp q p.q (volume.restrict (Ioo d.bottom S)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom S),
                ((q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)] fun x => w (x,t))}) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 * η.val y) =
            ∫ y : Ω, η.val y.val ∂μ)) ∧
      (∀ j y, y ∈ Ω → tstar < y.2 →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ Ω, tstar < y.2 →
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j y, y ∈ Ω → 0 ≤ v j y-u j y ∧ v j y-u j y ≤ a) ∧
      (∀ y ∈ Ω, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ (H : ℝ) (hbH : b < H) (j : ℕ),
        ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b H),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H,
            (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
            ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) := by
  obtain ⟨C,hC,hball⟩ := removal_ball_coherent_smoothing_and_limit hn p hp2
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  obtain ⟨u,z,v,P,PZ,Q,hFU,hFZ,hFV,hpoint,hlimit,hmass,horder,horderlimit,hadmiss⟩ :=
    hball R b T a tstar hR hbT ha htstarT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  obtain ⟨hpψ,pathsψ,hsolψ,hrepψ,hconvψ,hpinψ⟩ := hFU
  obtain ⟨hpφ,pathsφ,hsolφ,hrepφ,hconvφ,hpinφ⟩ := hFZ
  obtain ⟨hpχ,pathsχ,hsolχ,hrepχ,hconvχ,hpinχ⟩ := hFV
  refine ⟨u,z,v,P,PZ,Q,⟨hpψ,pathsψ,hsolψ,hrepψ,hconvψ,hpinψ⟩,
    ⟨hpφ,pathsφ,hsolφ,hrepφ,hconvφ,hpinφ⟩,
    ⟨hpχ,pathsχ,hsolχ,hrepχ,hconvχ,hpinχ⟩,
    hpoint,hlimit,hmass,horder,horderlimit,hadmiss,?_⟩
  have hχa : ∀ w, 0 ≤ max (ψ w) (φ w) ∧ max (ψ w) (φ w) ≤ a :=
    fun w => ⟨(hψa w).1.trans (le_max_left _ _),max_le (hψa w).2 (hφa w).2⟩
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hall : ∀ j y, y ∈ Ω →
      (tstar < y.2 → v j y-u j y ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (0 ≤ v j y-u j y ∧ v j y-u j y ≤ a) := by
    intro j y hy
    let S := max T y.2+1
    have hTS : T < S := by dsimp [S]; linarith [le_max_left T y.2]
    have hyS : y.2 < S := by dsimp [S]; linarith [le_max_right T y.2]
    have hbS : b < S := hbT.trans hTS
    have hstarS : tstar < S := htstarT.trans hTS
    have hsψS : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := by
      intro w hw
      have hh := hsψ hw
      exact ⟨hh.1,hh.2.1,hh.2.2.trans hTS⟩
    have hsφS : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := by
      intro w hw
      have hh := hsφ hw
      exact ⟨hh.1,hh.2.1,hh.2.2.trans hTS⟩
    have hcap := removal_compact_capacity_top_independent hn p (Or.inr hp2) R b T S a
      (tsupport φ) hR hbT hbS ha hcφ hsφ hsφS
    obtain ⟨u',z',v',P',PZ',Q',hFU',hFZ',hFV',hpoint',_hlimit',_hmass',_horder',_horderlimit',_hadmiss'⟩ :=
      hball R b S a tstar hR hbS ha hstarS ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa hend
    obtain ⟨hpU,pathsU,hsolU,hrepU,_hconvU,_hpinU⟩ := hFU'
    obtain ⟨hpV,pathsV,hsolV,hrepV,_hconvV,_hpinV⟩ := hFV'
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b S ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b S := by
      intro w hw
      exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
    have heqU := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpψ (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b S a hbS ha.le ψ hψ hψa (j+1)
      (pathsψ j S hbS) (pathsU j S hbS) (u j) (u' j)
      (hsolψ j S hbS) (hsolU j S hbS)
      ((hrepψ j S hbS).1.mono hsub) ((hrepU j S hbS).1.mono hsub)
      (hrepψ j S hbS).2 (hrepU j S hbS).2
    have heqV := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpχ (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b S a hbS ha.le
      (fun w => max (ψ w) (φ w)) (hψ.max hφ) hχa (j+1)
      (pathsχ j S hbS) (pathsV j S hbS) (v j) (v' j)
      (hsolχ j S hbS) (hsolV j S hbS)
      ((hrepχ j S hbS).1.mono hsub) ((hrepV j S hbS).1.mono hsub)
      (hrepχ j S hbS).2 (hrepV j S hbS).2
    have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := ⟨hy.1,hy.2,hyS⟩
    have ho := _horder' j y hyQ
    rw [← heqU hyQ,← heqV hyQ] at ho
    refine ⟨?_,ho.2⟩
    intro hstar
    have hyO : y ∈ PParabolic.euclideanBall R ×ˢ Ioo (max b tstar) S :=
      ⟨hy.1,max_lt hy.2 hstar,hyS⟩
    have hh := hpoint' j y hyO
    rw [← heqU hyQ,← heqV hyQ,← hcap] at hh
    exact hh
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j y hy hstar
    exact (hall j y hy).1 hstar
  · intro y hy hstar
    have hsub : ({y} : Set (PParabolic.Space n × ℝ)) ⊆ Ω := by
      intro w hw
      have hw' : w = y := by simpa only [mem_singleton_iff] using hw
      subst w
      exact hy
    have hψlim := (hconvψ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hχlim := (hconvχ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    apply le_of_tendsto (hχlim.sub hψlim)
    exact Filter.Eventually.of_forall (fun j => (hall j y hy).1 hstar)
  · intro j y hy
    exact (hall j y hy).2
  · intro y hy
    have hsub : ({y} : Set (PParabolic.Space n × ℝ)) ⊆ Ω := by
      intro w hw
      have hw' : w = y := by simpa only [mem_singleton_iff] using hw
      subst w
      exact hy
    have hψlim := (hconvψ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hχlim := (hconvχ {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
    have hdiff := hχlim.sub hψlim
    exact ⟨ge_of_tendsto hdiff (Filter.Eventually.of_forall (fun j => (hall j y hy).2.1)),
      le_of_tendsto hdiff (Filter.Eventually.of_forall (fun j => (hall j y hy).2.2))⟩
  · intro H hbH j
    let S := max T H+1
    have hTS : T < S := by dsimp [S]; linarith [le_max_left T H]
    have hHS : H ≤ S := by dsimp [S]; linarith [le_max_right T H]
    have hbS : b < S := hbT.trans hTS
    have hstarS : tstar < S := htstarT.trans hTS
    have hsψS : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := by
      intro w hw
      have hh := hsψ hw
      exact ⟨hh.1,hh.2.1,hh.2.2.trans hTS⟩
    have hsφS : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S := by
      intro w hw
      have hh := hsφ hw
      exact ⟨hh.1,hh.2.1,hh.2.2.trans hTS⟩
    obtain ⟨u',z',v',P',PZ',Q',hFU',hFZ',hFV',_hpoint',_hlimit',hmass',_horder',_horderlimit',_hadmiss'⟩ :=
      hball R b S a tstar hR hbS ha hstarS ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa hend
    obtain ⟨hpU,pathsU,hsolU,hrepU,_hconvU,_hpinU⟩ := hFU'
    obtain ⟨hpZ,pathsZ,hsolZ,hrepZ,_hconvZ,_hpinZ⟩ := hFZ'
    obtain ⟨hpV,pathsV,hsolV,hrepV,_hconvV,_hpinV⟩ := hFV'
    obtain ⟨hpE,qU,qZ,qV,hqU,hqZ,hqV,_hsec,hfiS,_hmassS,htraceS⟩ := hmass' j
    have hrψS := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := S)
      (j+1) a ha.le ψ hψ hψa
    have hrχS := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := S)
      (j+1) a ha.le (fun w => max (ψ w) (φ w)) (hψ.max hφ) hχa
    have hqUeq : qU = pathsψ j S hbS := hqU.eq hpE hbS hrψS (hsolψ j S hbS)
    have hqVeq : qV = pathsχ j S hbS := hqV.eq hpE hbS hrχS (hsolχ j S hbS)
    have hrψH := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := H)
      (j+1) a ha.le ψ hψ hψa
    have hrχH := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall R) (b := b) (T := H)
      (j+1) a ha.le (fun w => max (ψ w) (φ w)) (hψ.max hφ) hχa
    have hprefixU : (pathsψ j S hbS).restrictHorizon hHS = pathsψ j H hbH :=
      ((hsolψ j S hbS).restrictHorizon hbH hHS).eq hpψ hbH hrψH (hsolψ j H hbH)
    have hprefixV : (pathsχ j S hbS).restrictHorizon hHS = pathsχ j H hbH :=
      ((hsolχ j S hbS).restrictHorizon hbH hHS).eq hpχ hbH hrχH (hsolχ j H hbH)
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b S ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b S := by
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hzeq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpφ (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b S a hbS ha.le φ hφ hφa (j+1)
      (pathsφ j S hbS) (pathsZ j S hbS) (z j) (z' j)
      (hsolφ j S hbS) (hsolZ j S hbS)
      ((hrepφ j S hbS).1.mono hsub) ((hrepZ j S hbS).1.mono hsub)
      (hrepφ j S hbS).2 (hrepZ j S hbS).2
    have hμS : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b S =
        volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S) := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
    have hμT : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T =
        volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
    have hIntegralMatch : (∫ y, ((j+1:ℕ):ℝ)*max (φ y-z' j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) =
        ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S := by
      apply integral_congr_ae
      rw [hμS]
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet] with y hy
      rw [hzeq hy]
    let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0
    let QS := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b S
    let QT := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
    have hQT : QT ⊆ QS := by
      intro y hy
      exact ⟨hy.1,hy.2.1,hy.2.2.trans hTS⟩
    have hQTm : MeasurableSet QT := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
    have hQSm : MeasurableSet QS := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
    have hzero : ∀ y ∈ QS, y ∉ QT → f y = 0 := by
      intro y hy hyT
      have hnot : y ∉ tsupport φ := fun h => hyT (hsφ h)
      have hφzero : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hyΩ : y ∈ Ω := ⟨hy.1,hy.2.1⟩
      have hz0 := ((hadmiss j).1 y hyΩ).1.1
      dsimp [f]
      rw [hφzero,max_eq_right (by linarith : (0:ℝ)-z j y ≤ 0),mul_zero]
    have hind : QS.indicator f = QT.indicator f := by
      funext y
      by_cases hyT : y ∈ QT
      · have hyS := hQT hyT
        simp [hyS,hyT]
      · by_cases hyS : y ∈ QS
        · simp [hyS,hyT,hzero y hyS hyT]
        · simp [hyS,hyT]
    have hIntegral : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) =
        ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := by
      rw [hμS,hμT,← integral_indicator hQSm,← integral_indicator hQTm,hind]
    refine ⟨hpψ,pathsψ j H hbH,pathsφ j H hbH,pathsχ j H hbH,
      hsolψ j H hbH,hsolφ j H hbH,hsolχ j H hbH,?_,?_⟩
    · filter_upwards [(hrepψ j H hbH).2,(hrepφ j H hbH).2,(hrepχ j H hbH).2] with t ht hz' hv'
      exact ⟨ht,hz',hv'⟩
    · intro t
      let tS : PParabolic.FunctionSpaces.Evolution.ClosedTime b S := ⟨t.val,t.property.1,t.property.2.trans hHS⟩
      have hvalU := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b H => q t) hprefixU
      have hvalV := congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b H => q t) hprefixV
      have hh := htraceS tS
      rw [hqUeq,hqVeq,hIntegralMatch] at hh
      change (pathsψ j S hbS) tS = (pathsψ j H hbH) t at hvalU
      change (pathsχ j S hbS) tS = (pathsχ j H hbH) t at hvalV
      rw [hvalU,hvalV,hIntegral] at hh
      exact hh

end Wiener.Necessity



noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal CompactlySupported

private theorem removal_compact_obstacles_later_horizon {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T c : ℝ) (hbT : b < T) (_hbc : b < c)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Ioi b) (hsφ : tsupport φ ⊆ D ×ˢ Ioi b) :
    ∃ S : ℝ, T < S ∧ c < S ∧ b < S ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b S ∧ tsupport φ ⊆ PParabolic.spaceTimeCylinder D b S := by
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ ∪ tsupport φ
  have hK : IsCompact K := hcψ.union hcφ
  obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let S : ℝ := max (max (T+1) (c+1)) (B+1)
  have hTS : T < S := by dsimp [S]; linarith [le_max_left (T+1) (c+1),le_max_left (max (T+1) (c+1)) (B+1)]
  have hcS : c < S := by dsimp [S]; linarith [le_max_right (T+1) (c+1),le_max_left (max (T+1) (c+1)) (B+1)]
  have hBS : B < S := by dsimp [S]; linarith [le_max_right (max (T+1) (c+1)) (B+1)]
  refine ⟨S,hTS,hcS,hbT.trans hTS,?_,?_⟩
  · intro y hy
    have hyK : y ∈ K := Or.inl hy
    exact ⟨(hsψ hy).1,(hsψ hy).2,lt_of_le_of_lt (hB ⟨y,hyK,rfl⟩) hBS⟩
  · intro y hy
    have hyK : y ∈ K := Or.inr hy
    exact ⟨(hsφ hy).1,(hsφ hy).2,lt_of_le_of_lt (hB ⟨y,hyK,rfl⟩) hBS⟩


private theorem removal_ball_continuation_source_full {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Family := fun (ξ : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (u j) (closure D ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω → TendstoUniformlyOn u P atTop K) ∧
        (∀ y ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) y = (P y : EReal))
    ∃ (u z v : ℕ → PParabolic.Space n × ℝ → ℝ) (P PZ Q : PParabolic.Space n × ℝ → ℝ),
      Family ψ u P ∧ Family φ z PZ ∧ Family (fun y => max (ψ y) (φ y)) v Q ∧
      (∀ j y, y ∈ D ×ˢ Ioo (max b tstar) T →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ D ×ˢ Ioo (max b tstar) T,
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
       ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b T),
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
         (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
           (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
         Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
         ((∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ cap.toReal) ∧
         (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
           (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
             ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ j : ℕ, ∀ y ∈ PParabolic.spaceTimeCylinder D b T,
        (0 ≤ z j y ∧ z j y ≤ a) ∧ (0 ≤ v j y-u j y ∧ v j y-u j y ≤ a)) ∧
      (∀ y ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ j : ℕ,
        (∀ y ∈ Ω, (0 ≤ z j y ∧ z j y ≤ a) ∧
          (0 ≤ ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∧
           ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
           (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 = 0))) ∧
        ∃ μ : Measure Ω,
        (let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
         μ ∈ {ν : Measure (PParabolic.Capacity.continuation d) |
          IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ν.support ⊆ {w : PParabolic.Capacity.continuation d | w.val ∈ d.compactSet} ∧
          ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ ξ : PParabolic.Capacity.continuation d, 0 ≤ w ξ.val ∧ w ξ.val ≤ d.height) ∧
            PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) w ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) w G ∧
            (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              Integrable (fun ξ : PParabolic.Capacity.continuation d => η.val ξ.val) ν ∧
              (∫ ξ in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val ξ) =
                ∫ ξ : PParabolic.Capacity.continuation d, η.val ξ.val ∂ν) ∧
            Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
            (∀ S : ℝ, d.bottom < S → ∃ q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp q p.q (volume.restrict (Ioo d.bottom S)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom S),
                ((q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)] fun x => w (x,t))}) ∧
        (∃ F : C_c(PParabolic.Space n × ℝ, ℝ),
          (∀ y ∈ Ω, F y = ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) ∧
          μ = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
            (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (tsupport φ) F y)))) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 * η.val y) =
            ∫ y : Ω, η.val y.val ∂μ)) ∧
      (∀ j y, y ∈ Ω → tstar < y.2 →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ Ω, tstar < y.2 →
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j y, y ∈ Ω → 0 ≤ v j y-u j y ∧ v j y-u j y ≤ a) ∧
      (∀ y ∈ Ω, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ (H : ℝ) (hbH : b < H) (j : ℕ),
        ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b H),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H,
            (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
            ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) := by
  obtain ⟨C,hC,hball⟩ := removal_ball_coherent_smoothing_all_later_times hn p hp2
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  have hsφΩ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b := by
    intro y hy
    exact ⟨(hsφ hy).1,(hsφ hy).2.1⟩
  have hbTarget : b < max b tstar+1 := by linarith [le_max_left b tstar]
  obtain ⟨S,hTargetS,hTS,hbS,hsψS,hsφS⟩ :=
    removal_compact_obstacles_later_horizon (PParabolic.euclideanBall R) b (max b tstar+1) T hbTarget hbT
      ψ φ hcψ hcφ hsψ hsφΩ
  have htstarS : tstar < S := by linarith [le_max_right b tstar]
  have hcap := removal_compact_capacity_top_independent hn p (Or.inr hp2) R b T S a
    (tsupport φ) hR hbT hbS ha hcφ hsφ hsφS
  obtain ⟨u,z,v,P,PZ,Q,hFU,hFZ,hFV,_hpointS,_hlimitS,hmassS,_horderS,_horderlimitS,hadmissS,
    hallS,halllimitS,hallorderS,hallorderlimitS,hallmassS⟩ :=
    hball R b S a tstar hR hbS ha htstarS ψ φ hψ hφ hcψ hcφ hsψS hsφS hψa hφa hend
  obtain ⟨hpψ,pathsψ,hsolψ,hrepψ,hconvψ,hpinψ⟩ := hFU
  obtain ⟨hpφ,pathsφ,hsolφ,hrepφ,hconvφ,hpinφ⟩ := hFZ
  obtain ⟨hpχ,pathsχ,hsolχ,hrepχ,hconvχ,hpinχ⟩ := hFV
  let Ω := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  let QS := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b S
  let QT := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  have hQT : QT ⊆ QS := by
    intro y hy
    exact ⟨hy.1,hy.2.1,hy.2.2.trans hTS⟩
  have hQTm : MeasurableSet QT := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
  have hQSm : MeasurableSet QS := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
  have hμS : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b S = volume.restrict QS := by
    simp only [QS,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hμT : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T = volume.restrict QT := by
    simp only [QT,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hIntegral (j : ℕ) : (∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) =
      ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T := by
    let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0
    have hzero : ∀ y ∈ QS, y ∉ QT → f y = 0 := by
      intro y hy hyT
      have hnot : y ∉ tsupport φ := fun h => hyT (hsφ h)
      have hφzero : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hyΩ : y ∈ Ω := ⟨hy.1,hy.2.1⟩
      have hz0 := ((hadmissS j).1 y hyΩ).1.1
      dsimp [f]
      rw [hφzero,max_eq_right (by linarith : (0:ℝ)-z j y ≤ 0),mul_zero]
    have hind : QS.indicator f = QT.indicator f := by
      funext y
      by_cases hyT : y ∈ QT
      · have hyS := hQT hyT
        simp [hyS,hyT]
      · by_cases hyS : y ∈ QS
        · simp [hyS,hyT,hzero y hyS hyT]
        · simp [hyS,hyT]
    change (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b S) = _
    rw [hμS,hμT,← integral_indicator hQSm,← integral_indicator hQTm,hind]
  refine ⟨u,z,v,P,PZ,Q,⟨hpψ,pathsψ,hsolψ,hrepψ,hconvψ,hpinψ⟩,
    ⟨hpφ,pathsφ,hsolφ,hrepφ,hconvφ,hpinφ⟩,
    ⟨hpχ,pathsχ,hsolχ,hrepχ,hconvχ,hpinχ⟩,?_,?_,?_,?_,?_,?_,?_,?_,hallorderS,hallorderlimitS,?_⟩
  · intro j y hy
    have hyΩ : y ∈ Ω := ⟨hy.1,(le_max_left b tstar).trans_lt hy.2.1⟩
    rw [hcap]
    exact hallS j y hyΩ ((le_max_right b tstar).trans_lt hy.2.1)
  · intro y hy
    have hyΩ : y ∈ Ω := ⟨hy.1,(le_max_left b tstar).trans_lt hy.2.1⟩
    rw [hcap]
    exact halllimitS y hyΩ ((le_max_right b tstar).trans_lt hy.2.1)
  · intro j
    obtain ⟨hpE,qU,qZ,qV,hqU,hqZ,hqV,hshare,hfiS,hboundS,_htraceS⟩ := hmassS j
    have hfiT : Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
      rw [hμS] at hfiS
      rw [hμT]
      exact hfiS.mono_measure (Measure.restrict_mono hQT le_rfl)
    obtain ⟨hpE',qU',qZ',qV',hqU',hqZ',hqV',hshare',htrace'⟩ := hallmassS T hbT j
    refine ⟨hpE',qU',qZ',qV',hqU',hqZ',hqV',hshare',hfiT,?_,?_⟩
    · rw [← hIntegral j,hcap]
      exact hboundS
    · intro t
      rw [← hIntegral j]
      exact htrace' t
  · intro j y hy
    have hyΩ : y ∈ Ω := ⟨hy.1,hy.2.1⟩
    exact ⟨((hadmissS j).1 y hyΩ).1,hallorderS j y hyΩ⟩
  · intro y hy
    exact hallorderlimitS y ⟨hy.1,hy.2.1⟩
  · intro j
    obtain ⟨w,hwcont,hwbound,_hwweak,⟨hpW,pathW,hsolW,hrepW⟩,μ,
      _hμloc,_hμreg,_hgradient,_hsupp,_hcap,hsource,_hmass,hF,hsrc,_hfi,_hreal,hadmiss⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_ball_added_source_mass_admissible hn p hp2 R b T a hR hbT ha
        φ hφ hcφ hsφ hφa j
    have heq : EqOn w (z j) (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
      intro y hy
      let H := max T y.2+1
      have hbH : b < H := by
        dsimp [H]; linarith [le_max_left T y.2]
      have hyH : y.2 < H := by
        dsimp [H]; linarith [le_max_right T y.2]
      have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b H := ⟨hy.1,hy.2,hyH⟩
      have hwQ : ContinuousOn w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b H) := by
        apply hwcont.mono
        intro x hx
        exact ⟨hx.1,hx.2.1⟩
      have hzQ : ContinuousOn (z j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b H) := by
        apply ((hrepφ j H hbH).1).mono
        intro x hx
        exact ⟨subset_closure hx.1,hx.2.1.le,hx.2.2.le⟩
      have hh := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpW (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b H a hbH ha.le φ hφ hφa (j+1)
        (pathW H hbH) (pathsφ j H hbH) w (z j) (hsolW H hbH) (hsolφ j H hbH)
        hwQ hzQ (hrepW H hbH).2 (hrepφ j H hbH).2
      exact hh hyQ
    refine ⟨?_,μ,hadmiss,?_,?_⟩
    · intro y hy
      have hb := hwbound y hy
      have hs := hsrc y hy
      rw [heq hy] at hb hs
      exact ⟨hb,hs⟩
    · obtain ⟨F,hFpoint,hFmeasure⟩ := hF
      refine ⟨F,?_,hFmeasure⟩
      intro y hy
      rw [← heq hy]
      exact hFpoint y hy
    · intro η
      calc
        (∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 * η.val y) =
            ∫ y in PParabolic.Analysis.Comparison.continuationCylinder R b, ((j+1:ℕ):ℝ)*max (φ y-w y) 0 * η.val y := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet] with y hy
              rw [heq hy]
        _ = ∫ y : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val y.val ∂μ := hsource η
  · intro j y hy hstar
    rw [hcap]
    exact hallS j y hy hstar
  · intro y hy hstar
    rw [hcap]
    exact halllimitS y hy hstar
  · intro H hbH j
    obtain ⟨hpE,qU,qZ,qV,hqU,hqZ,hqV,hshare,htrace⟩ := hallmassS H hbH j
    refine ⟨hpE,qU,qZ,qV,hqU,hqZ,hqV,hshare,?_⟩
    intro t
    rw [← hIntegral j]
    exact htrace t
end Wiener.Necessity



noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal CompactlySupported

end Wiener.Necessity
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
/-- Fatou transfers a uniform nonnegative L1 bound to the actual limit. -/
private theorem nonnegative_pointwise_limit_integral_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hfi : ∀ j, Integrable (f j) μ)
    (hf0 : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hbound : ∀ j, (∫ x, f j x ∂μ) ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ M := by
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hlim,ae_all_iff.mpr hf0] with x hx hfx
    exact ge_of_tendsto hx (Eventually.of_forall hfx)
  have hgmeas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hfi j).1) hlim
  let F : ℕ → X → ℝ≥0∞ := fun j x => ENNReal.ofReal (f j x)
  let G : X → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  have hfm : ∀ j, AEMeasurable (F j) μ := fun j => (hfi j).1.aemeasurable.ennreal_ofReal
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (G x)) := by
    filter_upwards [hlim] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
  have hmass (j : ℕ) : (∫⁻ x, F j x ∂μ) ≤ ENNReal.ofReal M := by
    dsimp [F]
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi j) (hf0 j)]
    exact ENNReal.ofReal_le_ofReal (hbound j)
  have hfatou : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal M := by
    calc
      _ = ∫⁻ x, liminf (fun j => F j x) atTop ∂μ :=
        lintegral_congr_ae (hconv.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ x, F j x ∂μ) atTop := lintegral_liminf_le' hfm
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal M) atTop := liminf_le_liminf (Eventually.of_forall hmass)
      _ = _ := tendsto_const_nhds.liminf_eq
  have hfinite : HasFiniteIntegral g μ := by
    apply hasFiniteIntegral_iff_enorm.mpr
    calc
      _ = ∫⁻ x, G x ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hg0] with x hx
        simp [G,Real.enorm_eq_ofReal_abs,abs_of_nonneg hx]
      _ ≤ ENNReal.ofReal M := hfatou
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint : Integrable g μ := ⟨hgmeas,hfinite⟩
  refine ⟨hint,?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  dsimp [G] at hreal
  rw [← ofReal_integral_eq_lintegral_ofReal hint hg0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0), ENNReal.toReal_ofReal hM] at hreal
  exact hreal
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Assuming the pointwise differences converge to `Q - P` (`hlimit`), the
all-time path mass bounds pass to the limit on almost every
time slice of a bounded spatial reference. -/
private theorem bounded_path_slice_limit_mass {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b H M : ℝ) (_hbH : b < H) (hM : 0 ≤ M)
    (u v : ℕ → PParabolic.Space n × ℝ → ℝ) (P Q : PParabolic.Space n × ℝ → ℝ)
    (hpaths : ∀ j : ℕ, ∃ qU qV : PParabolic.FunctionSpaces.Evolution.HPath D b H,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H, (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ M))
    (horder : ∀ j y, y ∈ D ×ˢ Ioo b H → 0 ≤ v j y-u j y)
    (hlimit : ∀ y ∈ D ×ˢ Ioo b H,
      Tendsto (fun j => v j y-u j y) atTop (𝓝 (Q y-P y))) :
    ∀ᵐ t ∂volume.restrict (Ioo b H),
      Integrable (fun x => Q (x,t)-P (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∫ x, Q (x,t)-P (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ M := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  choose qU qV hrep hmass using hpaths
  have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, ∀ j : ℕ,
      (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU j |>.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV j |>.interior t : PParabolic.Space n → ℝ) :=
    ae_all_iff.mpr hrep
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hall] with t ht
  let f : ℕ → PParabolic.Space n → ℝ := fun j x => v j (x,t.val)-u j (x,t.val)
  let g : PParabolic.Space n → ℝ := fun x => Q (x,t.val)-P (x,t.val)
  have hfEq (j : ℕ) : f j =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((qV j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)-qU j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) := by
    have he := (ht j).2.sub (ht j).1
    exact he.trans (Lp.coeFn_sub (qV j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (qU j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).symm
  have hfi (j : ℕ) : Integrable (f j) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((Lp.memLp (qV j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)-qU j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))).integrable (by norm_num)).congr (hfEq j).symm
  have hf0 (j : ℕ) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f j x := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact horder j (x,t.val) ⟨hx,t.property⟩
  have hbound (j : ℕ) : (∫ x, f j x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ M := by
    rw [integral_congr_ae (hfEq j)]
    exact hmass j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hlim : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Tendsto (fun j => f j x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact hlimit (x,t.val) ⟨hx,t.property⟩
  exact nonnegative_pointwise_limit_integral_bound (PParabolic.FunctionSpaces.spatialMeasure D) f g M hM hfi hf0 hbound hlim
end Wiener.Necessity

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal CompactlySupported
/-- Positive-sign testing, source mass, smoothing, and the continuous-potential
passage for both references with one constant depending only on n and p. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_testing_both_reference_cases {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Family := fun (ξ : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (u j) (closure D ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω → TendstoUniformlyOn u P atTop K) ∧
        (∀ y ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) y = (P y : EReal))
    ∃ (u z v : ℕ → PParabolic.Space n × ℝ → ℝ) (P PZ Q : PParabolic.Space n × ℝ → ℝ),
      Family ψ u P ∧ Family φ z PZ ∧ Family (fun y => max (ψ y) (φ y)) v Q ∧
      (∀ j y, y ∈ D ×ˢ Ioo (max b tstar) T →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ D ×ˢ Ioo (max b tstar) T,
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
       ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b T),
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
           hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
         (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
           (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
           (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
         Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
         ((∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ cap.toReal) ∧
         (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
           (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
             ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ j : ℕ, ∀ y ∈ PParabolic.spaceTimeCylinder D b T,
        (0 ≤ z j y ∧ z j y ≤ a) ∧ (0 ≤ v j y-u j y ∧ v j y-u j y ≤ a)) ∧
      (∀ y ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ j : ℕ,
        (∀ y ∈ Ω, (0 ≤ z j y ∧ z j y ≤ a) ∧
          (0 ≤ ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∧
           ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
           (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 = 0))) ∧
        ∃ μ : Measure Ω,
        (let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
         μ ∈ {ν : Measure (PParabolic.Capacity.continuation d) |
          IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ν.support ⊆ {w : PParabolic.Capacity.continuation d | w.val ∈ d.compactSet} ∧
          ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ ξ : PParabolic.Capacity.continuation d, 0 ≤ w ξ.val ∧ w ξ.val ≤ d.height) ∧
            PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) w ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) w G ∧
            (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              Integrable (fun ξ : PParabolic.Capacity.continuation d => η.val ξ.val) ν ∧
              (∫ ξ in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val ξ) =
                ∫ ξ : PParabolic.Capacity.continuation d, η.val ξ.val ∂ν) ∧
            Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
            (∀ S : ℝ, d.bottom < S → ∃ q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp q p.q (volume.restrict (Ioo d.bottom S)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom S),
                ((q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)] fun x => w (x,t))}) ∧
        (∃ F : C_c(PParabolic.Space n × ℝ, ℝ),
          (∀ y ∈ Ω, F y = ((j+1:ℕ):ℝ)*max (φ y-z j y) 0) ∧
          μ = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
            (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (tsupport φ) F y)))) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ y in Ω, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 * η.val y) =
            ∫ y : Ω, η.val y.val ∂μ)) ∧
      (∀ j y, y ∈ Ω → tstar < y.2 →
        v j y-u j y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ y ∈ Ω, tstar < y.2 →
        Q y-P y ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      (∀ j y, y ∈ Ω → 0 ≤ v j y-u j y ∧ v j y-u j y ≤ a) ∧
      (∀ y ∈ Ω, 0 ≤ Q y-P y ∧ Q y-P y ≤ a) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), Integrable (fun x => Q (x,t)-P (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧ (∫ x, Q (x,t)-P (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ cap.toReal) ∧
      (∀ (H : ℝ) (hbH : b < H) (j : ℕ),
        ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath D b H),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qU.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => z j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qZ.interior t : PParabolic.Space n → ℝ) ∧
            (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (qV.interior t : PParabolic.Space n → ℝ)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H,
            (∫ x, ((qV t-qU t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
            ∫ y, ((j+1:ℕ):ℝ)*max (φ y-z j y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))) ∧
    (∀ (b T a tstar : ℝ) (_hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
    (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (_hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (_hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (_hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (_hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (_hend : ∀ y, tstar < y.2 → φ y = 0),
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ _ht₂S : t₂ < S,
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    let Global := fun (ξ P : PParabolic.Space n × ℝ → ℝ) =>
      (∀ y, y.2 ≤ b → P y = 0) ∧
    (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max H t₂ + 1) + 3
        ∀ y, y.2 ≤ H → P y = if y.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.Analysis.Comparison.continuationCylinder L b) ξ (x,y.2)).toReal) y.1) ∧
      ∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ (paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              P atTop K
    let Coherent := fun (ξ P : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) =>
      (
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ (ht₂T : t₂ < T) (L₀ : ℝ) (_hL₀ : 0 < L₀) (j : ℕ)
            (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L₀) b T),
            (∀ (K : ℝ) (hLK : L₀ ≤ K),
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
                hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
                (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀) (fun _ hx => lt_of_lt_of_le hx hLK))) →
            P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀)
              (fun _ hx => lt_of_lt_of_le hx (le_max_left L₀ L)) =
            (paths j T (hbt₁.trans (ht₁t₂.trans_lt ht₂T))).spatialZeroExtension
              (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_right L₀ L))) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u P atTop K)
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
    ∃ uψ uφ umax : ℕ → PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
      Coherent ψ Pψ uψ ∧ Coherent φ Pφ uφ ∧ Coherent (fun y => max (ψ y) (φ y)) Pmax umax ∧
    (∀ j : ℕ, ∀ y, 0 ≤ uφ j y ∧ uφ j y ≤ a) ∧
    (∀ j : ℕ, ∀ y, 0 ≤ ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ∧
      ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ≤ ((j+1:ℕ):ℝ) * a) ∧
    (∀ j : ℕ, ∀ y ∉ tsupport φ,
      ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 = 0) ∧
    (∀ j : ℕ,
      Integrable (fun y => ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) volume ∧
      (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) ∂volume) ≤
        PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha ∧
      (∫ y, ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ∂volume) ≤
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal) ∧
    (∀ j : ℕ, ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi (max b tstar),
      umax j y-uψ j y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
    (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi (max b tstar),
      Pmax y-Pψ y ≤ C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal^
        (p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
    (∀ (H : ℝ) (hbH : b < H),
     let S₁ := max H t₂+1
     let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S₁ t₂+1)+3
     ∀ j : ℕ, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
     ∃ (qU qZ qV : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b H) (fU fZ fV : PParabolic.Space n × ℝ → ℝ),
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
         hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) qU ∧
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
         hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) qZ ∧
       PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
         hpE hbH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) qV ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
         (fun x => fU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (qU.interior t : PParabolic.Space n → ℝ) ∧
         (fun x => fZ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (qZ.interior t : PParabolic.Space n → ℝ) ∧
         (fun x => fV (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (qV.interior t : PParabolic.Space n → ℝ)) ∧
       (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b H,
         uψ j y = (PParabolic.euclideanBall M).indicator (fun x => fU (x,y.2)) y.1 ∧
         uφ j y = (PParabolic.euclideanBall M).indicator (fun x => fZ (x,y.2)) y.1 ∧
         umax j y = (PParabolic.euclideanBall M).indicator (fun x => fV (x,y.2)) y.1) ∧
       (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H,
         (∫ x, (((qV-qU).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M)
           (subset_univ (PParabolic.euclideanBall M))) t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤
         ∫ y, ((j+1:ℕ):ℝ)*max (φ y-uφ j y) 0 ∂volume)) ∧
    (∀ j : ℕ, ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b,
      0 ≤ umax j y-uψ j y ∧ umax j y-uψ j y ≤ a) ∧
    (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b,
      0 ≤ Pmax y-Pψ y ∧ Pmax y-Pψ y ≤ a) ∧
    (∀ᵐ t ∂volume.restrict (Ioo b T), Integrable (fun x => Pmax (x,t)-Pψ (x,t)) volume ∧
      (∫ x, Pmax (x,t)-Pψ (x,t)) ≤
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal)) := by
  obtain ⟨CB,hCB,hball⟩ := Wiener.Necessity.removal_ball_continuation_source_full hn p hp2
  obtain ⟨CW,hCW,hwhole⟩ := Wiener.Necessity.removal_whole_coherent_smoothing_pointwise hn p hp2
  refine ⟨max CB CW,lt_of_lt_of_le hCB (le_max_left _ _),?_,?_⟩
  · intro R b T a tstar hR hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    obtain ⟨u,z,v,P,PZ,Q,hFU,hFZ,hFV,hpoint,hlimit,hmass,horder,horderlimit,hadmiss,
      hall,halllimit,hallorder,hallorderlimit,hallmass⟩ :=
      hball R b T a tstar hR hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    have hconvU := hFU.choose_spec.choose_spec.2.2.1
    have hconvV := hFV.choose_spec.choose_spec.2.2.1
    have hl1 := Wiener.Necessity.bounded_path_slice_limit_mass (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) b T _ hbT ENNReal.toReal_nonneg u v P Q (by
        intro j
        obtain ⟨hpE,qU,qZ,qV,hU,hZ,hV,hshare,hfi,hcap,htrace⟩ := hmass j
        refine ⟨qU,qV,?_,?_⟩
        · filter_upwards [hshare] with t ht
          exact ⟨ht.1,ht.2.2⟩
        · intro t
          exact (htrace t).trans hcap) (by
        intro j y hy
        exact (horder j y hy).2.1) (by
        intro y hy
        have hsub : {y} ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
          simp only [singleton_subset_iff]
          exact ⟨hy.1,hy.2.1⟩
        have hu := (hconvU {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
        have hv := (hconvV {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)
        exact hv.sub hu)
    refine ⟨u,z,v,P,PZ,Q,hFU,hFZ,hFV,?_,?_,hmass,horder,horderlimit,hadmiss,?_,?_,
      hallorder,hallorderlimit,hl1,hallmass⟩
    · intro j y hy
      refine (hpoint j y hy).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CB CW) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr ((le_max_right b tstar).trans_lt hy.2.1).le) _)
    · intro y hy
      refine (hlimit y hy).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CB CW) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr ((le_max_right b tstar).trans_lt hy.2.1).le) _)
    · intro j y hy hstar
      refine (hall j y hy hstar).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CB CW) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr hstar.le) _)
    · intro y hy hstar
      refine (halllimit y hy hstar).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CB CW) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr hstar.le) _)
  · intro b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
      Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,
      hφbounds,hreaction,hsupport,hmass,hsmooth,hpot,htrace,horder,horderlimit⟩ :=
      hwhole b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    let S₁ := max T t₂+1
    let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S₁ t₂+1)+3
    let D := PParabolic.euclideanBall (n := n) M
    let cap := (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal
    have hlocal := Wiener.Necessity.bounded_path_slice_limit_mass D (PParabolic.Analysis.isOpen_euclideanBall M)
      (PParabolic.Analysis.isBounded_euclideanBall M) b T cap hbT ENNReal.toReal_nonneg uψ umax Pψ Pmax (by
        intro j
        obtain ⟨hpE,qU,qZ,qV,fU,fZ,fV,hU,hZ,hV,hshare,hpoint,htime⟩ := htrace T hbT j
        refine ⟨qU,qV,?_,?_⟩
        · filter_upwards [hshare] with t ht
          constructor
          · filter_upwards [ht.1,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall M).measurableSet] with x hxU hxD
            have hy := hpoint (x,t.val) ⟨mem_univ _,t.property⟩
            have hye : uψ j (x,t.val) = (PParabolic.euclideanBall M).indicator (fun x => fU (x,t.val)) x := hy.1
            have he : uψ j (x,t.val) = fU (x,t.val) := by
              change x ∈ PParabolic.euclideanBall M at hxD
              rw [Set.indicator_of_mem hxD] at hye
              exact hye
            exact he.trans hxU
          · filter_upwards [ht.2.2,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall M).measurableSet] with x hxV hxD
            have hy := hpoint (x,t.val) ⟨mem_univ _,t.property⟩
            have hye : umax j (x,t.val) = (PParabolic.euclideanBall M).indicator (fun x => fV (x,t.val)) x := hy.2.2
            have he : umax j (x,t.val) = fV (x,t.val) := by
              change x ∈ PParabolic.euclideanBall M at hxD
              rw [Set.indicator_of_mem hxD] at hye
              exact hye
            exact he.trans hxV
        · intro t
          have h := htime t
          rw [PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral D univ
            (PParabolic.Analysis.isOpen_euclideanBall M) (subset_univ D) b T (qV-qU) t] at h
          exact h.trans (hmass j).2.2) (by
        intro j y hy
        exact (horder j y ⟨mem_univ _,hy.2.1⟩).1) (by
        intro y hy
        have hsub : {y} ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
          simpa only [singleton_subset_iff] using (show y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b from ⟨mem_univ _,hy.2.1⟩)
        exact ((hCmax.2.2 {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)).sub
          ((hCψ.2.2 {y} isCompact_singleton hsub).tendsto_at (mem_singleton y)))
    have hzero (t : ℝ) (ht : t ∈ Ioo b T) (x : PParabolic.Space n) (hx : x ∉ D) : Pmax (x,t)-Pψ (x,t) = 0 := by
      have hseq (j : ℕ) : umax j (x,t)-uψ j (x,t) = 0 := by
        obtain ⟨hpE,qU,qZ,qV,fU,fZ,fV,hU,hZ,hV,hshare,hpoint,htime⟩ := htrace T hbT j
        have hy := hpoint (x,t) ⟨mem_univ _,ht⟩
        change uψ j (x,t) = D.indicator (fun x => fU (x,t)) x ∧
          uφ j (x,t) = D.indicator (fun x => fZ (x,t)) x ∧
          umax j (x,t) = D.indicator (fun x => fV (x,t)) x at hy
        simp only [Set.indicator_of_notMem hx] at hy
        rw [hy.2.2,hy.1]
        norm_num
      have hsub : {(x,t)} ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
        simpa only [singleton_subset_iff] using (show (x,t) ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b from ⟨mem_univ _,ht.1⟩)
      have hlim := ((hCmax.2.2 {(x,t)} isCompact_singleton hsub).tendsto_at (mem_singleton (x,t))).sub
        ((hCψ.2.2 {(x,t)} isCompact_singleton hsub).tendsto_at (mem_singleton (x,t)))
      have hz : Tendsto (fun j : ℕ => umax j (x,t)-uψ j (x,t)) atTop (𝓝 0) := by simp only [hseq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hz
    have hl1 : ∀ᵐ t ∂volume.restrict (Ioo b T), Integrable (fun x => Pmax (x,t)-Pψ (x,t)) volume ∧
      (∫ x, Pmax (x,t)-Pψ (x,t)) ≤ cap := by
      filter_upwards [hlocal,ae_restrict_mem measurableSet_Ioo] with t ht htime
      have heq : (fun x => Pmax (x,t)-Pψ (x,t)) = D.indicator (fun x => Pmax (x,t)-Pψ (x,t)) := by
        funext x
        by_cases hx : x ∈ D
        · simp [hx]
        · simp [hx,hzero t htime x hx]
      constructor
      · rw [heq]
        exact (integrable_indicator_iff (PParabolic.Analysis.isOpen_euclideanBall M).measurableSet).2 ht.1
      · rw [heq,integral_indicator (PParabolic.Analysis.isOpen_euclideanBall M).measurableSet]
        exact ht.2
    refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
      Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,
      hφbounds,hreaction,hsupport,hmass,?_,?_,htrace,horder,horderlimit,hl1⟩
    · intro j y hy
      refine (hsmooth j y hy).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right CB CW) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr ((le_max_right b tstar).trans_lt hy.2).le) _)
    · intro y hy
      refine (hpot y hy).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right CB CW) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr ((le_max_right b tstar).trans_lt hy.2).le) _)
end Wiener.Necessity
