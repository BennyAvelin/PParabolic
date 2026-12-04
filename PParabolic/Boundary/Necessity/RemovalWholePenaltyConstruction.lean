/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalUniformStabilization
import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCoherentProofStep
import PParabolic.Boundary.Necessity.ContinuousObstacleRadiusIndependence
import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCompactHorizon
import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped ENNReal CompactlySupported
open Wiener.LocalEnergy.Degenerate
open scoped Topology

/-- A common source-derived radius for pointwise comparison, fixed before all penalty indices. -/
private theorem removal_whole_common_ball_pointwise_partial
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b t₁ t₂ T a tstar : ℝ) (hR : 0 < R) (hbt₁ : b < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b T
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨L,hL,hprop,_⟩ := PParabolic.Boundary.Internal.Necessity.removal_three_obstacles_common_stabilizing_ball
    hn p hp2 R a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T ψ φ hψ hφ hψbounds hφbounds hsψ hsφ
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R a b T ha.le hbT.le
  have hRL : R < L := by linarith
  have hsψL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hsψ hy
    exact ⟨lt_trans h.1 hRL, lt_of_lt_of_le hbt₁ h.2.1, lt_of_le_of_lt h.2.2 ht₂T⟩
  have hsφL : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hsφ hy
    exact ⟨lt_trans h.1 hRL, lt_of_lt_of_le hbt₁ h.2.1, lt_of_le_of_lt h.2.2 ht₂T⟩
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_ball_continuous_pointwise_sources hn p hp2 L b T a tstar hL hbT ha
      ψ φ hψ hφ hcψ hcφ hsψL hsφL hψbounds hφbounds hend j
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψ hsφ)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  have hunique (ξ : PParabolic.Space n × ℝ → ℝ) (hξ : Continuous ξ)
      (hbξ : ∀ y, 0 ≤ ξ y ∧ ξ y ≤ a)
      (hsξ : tsupport ξ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (P Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
      (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) P)
      (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) Q) : P = Q := by
    obtain ⟨families,_,_⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp2⟩
      R L L a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hprop le_rfl ξ hξ hbξ hsξ
    obtain ⟨_F,_Q,_hF,_hQ,huniq,_⟩ := families ((j+1:ℕ):ℝ) (Nat.cast_nonneg _)
    exact (huniq T hbT P hP).trans (huniq T hbT Q hQ).symm
  obtain ⟨hpE₀,u₀,z₀,v₀,U₀,Z₀,V₀,GU,GZ,GV,hu₀,hz₀,hv₀,hEU,hEZ,hEV,hsections,
    _eqU,_eqZ,_eqV,_horder,_hpositive,_hZlp,_hZnonneg,_hflp,_hfle,_hweak,hunforced,
    hforced,_hoff,_hallbounds,_hreact,_hreactoff,_hcap⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_ball_raw_reactions_and_source_capacity hn p hp2 L b T a tstar hL hbT ha
      ψ φ hψ hφ hcψ hcφ hsψL hsφL hψbounds hφbounds hend j
  have hequ : u₀ = u := hunique ψ hψ hψbounds hsψ u₀ u hu₀ hu
  have heqz : z₀ = z := hunique φ hφ hφbounds hsφ z₀ z hz₀ hz
  have heqv : v₀ = v := hunique (fun y => max (ψ y) (φ y)) (hψ.max hφ)
    hbmax hsmax v₀ v hv₀ hv
  subst u₀
  subst z₀
  subst v₀
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,
    ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hsections,hforced,hunforced⟩,?_⟩
  intro L' hLL'
  have hfix (ξ : PParabolic.Space n × ℝ → ℝ) (hξ : Continuous ξ)
      (hbξ : ∀ y, 0 ≤ ξ y ∧ ξ y ≤ a)
      (hsξ : tsupport ξ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
      (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) P) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
        (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) := by
    obtain ⟨families,stab,_⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p,hp2⟩
      R L L' a b t₁ t₂ T hR hbt₁ ht₁t₂ ht₂T hprop hLL' ξ hξ hbξ hsξ
    obtain ⟨F,_Q,_hF,_hQ,huniq,_⟩ := families ((j+1:ℕ):ℝ) (Nat.cast_nonneg _)
    obtain ⟨P',hP',hext,_⟩ := stab ((j+1:ℕ):ℝ) (Nat.cast_nonneg _)
    have heq : P' = P := (huniq T hbT P' hP').trans (huniq T hbT P hP).symm
    subst P'
    exact hext
  exact ⟨hfix ψ hψ hψbounds hsψ u hu, hfix φ hφ hφbounds hsφ z hz,
    hfix (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax v hv⟩

/-- Source compact obstacles admit one stabilizing ball and ordered penalties on a later horizon. -/
private theorem removal_whole_source_common_ball_pointwise_partial
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0)) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,_⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_original_obstacles_uniform_stabilization hn p hp2 a b T hbT ψ φ hψ hφ
      hcψ hcφ hψbounds hφbounds hsψ hsφ
  exact ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    removal_whole_common_ball_pointwise_partial hn p hp2 R b t₁ t₂ S a tstar
      hR hbt₁ ht₁t₂ ht₂S ha ψ φ hψ hφ hcψ hcφ hsψS hsφS hψbounds hφbounds hend⟩
private theorem removal_whole_source_global_potentials_and_penalty_paths
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    let Global := fun (ξ P : PParabolic.Space n × ℝ → ℝ) =>
      (∀ y, y.2 ≤ b → P y = 0) ∧
      ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max H t₂ + 1) + 3
        ∀ y, y.2 ≤ H → P y = if y.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.Analysis.Comparison.continuationCylinder L b) ξ (x,y.2)).toReal) y.1
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
        let u := (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1
        let z := (PParabolic.euclideanBall L).indicator (fun x => Z (x,y.2)) y.1
        let v := (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1
        (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ z ∧ z ≤ a) ∧ (0 ≤ v ∧ v ≤ a) ∧
        u ≤ v ∧ z ≤ v ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-v) 0) (max (φ y-v) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0 + ((j+1:ℕ):ℝ)*max (φ y-z) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0) ∧
        (tstar < y.2 → ((j+1:ℕ):ℝ)*max (φ y-z) 0 = 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0)) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,hpaths⟩ :=
    removal_whole_source_common_ball_pointwise_partial hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψS hsφS)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨Pψ,hψzero,hψglobal⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Pφ,hφzero,hφglobal⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Pmax,hmaxzero,hmaxglobal⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,⟨hψzero,fun H => (hψglobal H).2⟩,
    ⟨hφzero,fun H => (hφglobal H).2⟩,⟨hmaxzero,fun H => (hmaxglobal H).2⟩,?_⟩
  obtain ⟨L,hL,hRL,hprop,hj⟩ := hpaths
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,hweak,hext⟩ := hj j
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,?_,hweak,hext⟩
  intro y hy
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S := ⟨hyL,hy.2⟩
    have hp := hpt y hyQ
    simp only [Set.indicator_of_mem hyL]
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2,?_⟩
    intro ht
    rw [hend y ht]
    have hz : 0 ≤ Z y := hp.2.1.1
    simp [hz]
  · have hψnot : y ∉ tsupport ψ := by
      intro hm
      exact hyL (lt_trans (hsψS hm).1 hRL)
    have hφnot : y ∉ tsupport φ := by
      intro hm
      exact hyL (lt_trans (hsφS hm).1 hRL)
    have hψzero' : ψ y = 0 := image_eq_zero_of_notMem_tsupport hψnot
    have hφzero' : φ y = 0 := image_eq_zero_of_notMem_tsupport hφnot
    simp [hyL,hψzero',hφzero',ha.le]

private theorem removal_ae_sections_cylinder {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hg : AEStronglyMeasurable g (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hfg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val)) :
    f =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] g := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hf
  have hgm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hg
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => f (y.1,y.2.val)) (fun y => g (y.1,y.2.val)) hfm hgm
    (hfg.mono fun _ h => h.mono fun _ hx => hx.le)
  have hprod' := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => g (y.1,y.2.val)) (fun y => f (y.1,y.2.val)) hgm hfm
    (hfg.mono fun _ h => h.mono fun _ hx => hx.ge)
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
    filter_upwards [hprod,hprod'] with y hy hy'
    exact le_antisymm hy hy')

private theorem removal_zero_extension_raw_gradient_agree {n : ℕ} (p : PParabolic.Exponent)
    (L L' b T : ℝ) (hLL' : L ≤ L') (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (U U' : PParabolic.Space n × ℝ → ℝ) (G G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U G)
    (hEU' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' G')
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ))
    (hU' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
        ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
          (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) :
    U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
      G' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] G := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  let D' : Set (PParabolic.Space n) := PParabolic.euclideanBall L'
  have hsub : D ⊆ D' := fun _ hx => lt_of_lt_of_le hx hLL'
  have hsp : PParabolic.FunctionSpaces.spatialMeasure D ≤ PParabolic.FunctionSpaces.spatialMeasure D' := Measure.restrict_mono hsub le_rfl
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) := by
    filter_upwards [hU,hU'] with t hu hu'
    have hout := hu'.filter_mono (ae_mono hsp)
    have hext : ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] D.indicator (u.interior t : PParabolic.Space n → ℝ) := by
      exact PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL') (u.interior t)
    have hext' := hext.filter_mono (ae_mono hsp)
    filter_upwards [hout,hext',hu,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet]
      with x hxout hxext hxin hxD
    have hval : D.indicator (u.interior t : PParabolic.Space n → ℝ) x = (u.interior t : PParabolic.Space n → ℝ) x := by
      simp [hxD]
    exact hxout.trans (hxext.trans (hval.trans hxin.symm))
  have hEU'inner := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEU') hsub Subset.rfl)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hU'm : AEStronglyMeasurable U' (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    rw [← hμ]
    exact hEU'inner.value_memLp.1
  have hUm : AEStronglyMeasurable U (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    rw [← hμ]
    exact hEU.value_memLp.1
  have hUeq : U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] U := by
    rw [hμ]
    exact removal_ae_sections_cylinder D b T U' U hU'm hUm hsec
  have hEeq := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEU'inner) hUeq EventuallyEq.rfl)
  have hG := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p
    (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) U G' G hEeq hEU).1
  exact ⟨hUeq,by simpa only [inter_self,max_self,min_self] using hG⟩

private theorem removal_zero_extension_raw_outside {n : ℕ} (p : PParabolic.Exponent)
    (L L' b T : ℝ) (hLL' : L ≤ L') (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (U' : PParabolic.Space n × ℝ → ℝ) (G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' G')
    (hU' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
        ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
          (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
      y.1 ∉ PParabolic.euclideanBall L → U' y = 0 ∧ G' y = 0 := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  let D' : Set (PParabolic.Space n) := PParabolic.euclideanBall L'
  let O : Set (PParabolic.Space n × ℝ) := {y | y.1 ∉ D}
  let W : PParabolic.Space n × ℝ → ℝ := O.indicator U'
  have hO : MeasurableSet O := (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet.compl.preimage measurable_fst
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' b T = volume.restrict (PParabolic.spaceTimeCylinder D' b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hWm : AEStronglyMeasurable W (volume.restrict (PParabolic.spaceTimeCylinder D' b T)) := by
    rw [← hμ]
    exact hEU'.value_memLp.1.indicator hO
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] (fun _ => 0) := by
    filter_upwards [hU'] with t ht
    have hext : ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] D.indicator (u.interior t : PParabolic.Space n → ℝ) := by
      exact PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL') (u.interior t)
    filter_upwards [ht,hext] with x hx he
    by_cases hxD : x ∈ D
    · simp [W,O,hxD]
    · have hu0 : U' (x,t.val) = 0 := by
        rw [hx,he]
        simp [hxD]
      simp [W,O,hxD,hu0]
  have hWzero := removal_ae_sections_cylinder D' b T W (fun _ => 0)
    hWm aestronglyMeasurable_const hsec
  rw [← hμ] at hWzero
  have hGzero := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hEU') (PParabolic.Analysis.isOpen_euclideanBall L')
    (PParabolic.Analysis.isBounded_euclideanBall L') 0)
  filter_upwards [hWzero,hGzero] with y hw hg
  intro hy
  have hu0 : U' y = 0 := by
    have hh : y.1 ∉ D → U' y = 0 := by simpa [W,O] using hw
    exact hh hy
  exact ⟨hu0,hg hu0⟩

private theorem removal_stabilized_global_unforced_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (L b T a tstar : ℝ)
    (hL : 0 < L) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
    (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U GU)
    (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T V GV)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (z.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (v.interior t : PParabolic.Space n → ℝ))
    (hstable : ∀ (L' : ℝ) (hLL' : L ≤ L'),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) :
    ∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
      (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
      (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
        -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
  let D := PParabolic.euclideanBall (n := n) L
  let χ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨le_max_of_le_left (hψa y).1, max_le (hψa y).2 (hφa y).2⟩
  have hglobalTest (η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T))
      (hη : ∀ y, 0 ≤ η.val y) (htime : ∀ y ∈ tsupport η.val, tstar < y.2) :
      ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
    have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
      have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
          (PParabolic.HilbertVec.ofVecL n).continuous.norm
      exact hc.comp continuous_fst
    obtain ⟨B,hB⟩ := η.property.2.1.bddAbove_image hlen.continuousOn
    let L' : ℝ := max L (B+1)
    have hLL' : L ≤ L' := le_max_left _ _
    have hL' : 0 < L' := hL.trans_le hLL'
    have hηsup : tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
      intro y hy
      have hyB : PParabolic.spatialLength y.1 ≤ B := hB ⟨y,hy,rfl⟩
      have hyT := η.property.2.2 hy
      exact ⟨lt_of_le_of_lt hyB (lt_of_lt_of_le (by linarith) (le_max_right L (B+1))),hyT.2⟩
    let η₀ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) :=
      ⟨η.val,η.property.1,η.property.2.1,hηsup⟩
    obtain ⟨hpE',u',_z',v',U',_Z',V',GU',_GZ',GV',hu',_hz',hv',hEU',_hEZ',hEV',hshare',
      _heqU,_heqZ,_heqV,_horder,_hpositive,_hf,_hf0,_hg,_hgf,_heq,hunforced'⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 L' b T a tstar hL' hbT ha.le
        ψ φ hψ hφ hψa hφa hend (j+1)
    obtain ⟨huExt,_hzExt,hvExt⟩ := hstable L' hLL'
    have hgψ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
      (j+1) a ha.le ψ hψ hψa
    have hgχ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
      (j+1) a ha.le χ hχ hχa
    have huEq : u' = u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL') := hu'.eq hpE' hbT hgψ huExt
    have hvEq : v' = v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL') := hv'.eq hpE' hbT hgχ hvExt
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) := by
      filter_upwards [hshare'] with t ht
      constructor
      · rw [← huEq]
        exact ht.1
      · rw [← hvEq]
        exact ht.2.2
    have hUsec := hshare.mono fun _ h => h.1
    have hVsec := hshare.mono fun _ h => h.2.2
    have hU'sec := hsections.mono fun _ h => h.1
    have hV'sec := hsections.mono fun _ h => h.2
    obtain ⟨hUeq,hGUeq⟩ := removal_zero_extension_raw_gradient_agree p L L' b T hLL' u
      U U' GU GU' hEU hEU' hUsec hU'sec
    obtain ⟨hVeq,hGVeq⟩ := removal_zero_extension_raw_gradient_agree p L L' b T hLL' v
      V V' GV GV' hEV hEV' hVsec hV'sec
    have hUout := removal_zero_extension_raw_outside p L L' b T hLL' u U' GU' hEU' hU'sec
    have hVout := removal_zero_extension_raw_outside p L L' b T hLL' v V' GV' hEV' hV'sec
    have hQopen : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hQ'open : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hμinner : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hμouter : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hident : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
        U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
        V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
        GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
        GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1 := by
      rw [hμinner] at hUeq hVeq hGUeq hGVeq
      rw [hμouter] at hUout hVout ⊢
      have hUi := (ae_restrict_iff' hQopen.measurableSet).mp hUeq
      have hVi := (ae_restrict_iff' hQopen.measurableSet).mp hVeq
      have hGUi := (ae_restrict_iff' hQopen.measurableSet).mp hGUeq
      have hGVi := (ae_restrict_iff' hQopen.measurableSet).mp hGVeq
      filter_upwards [ae_restrict_of_ae hUi,ae_restrict_of_ae hVi,
        ae_restrict_of_ae hGUi,ae_restrict_of_ae hGVi,hUout,hVout,
        ae_restrict_mem hQ'open.measurableSet] with y hu hv hgu hgv huout hvout hy
      by_cases hyD : y.1 ∈ PParabolic.euclideanBall L
      · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := ⟨hyD,hy.2⟩
        simpa only [indicator_of_mem hyD] using
          And.intro (hu hyQ) (And.intro (hv hyQ) (And.intro (hgu hyQ) (hgv hyQ)))
      · obtain ⟨hu0,hgu0⟩ := huout hyD
        obtain ⟨hv0,hgv0⟩ := hvout hyD
        simp [hyD,hu0,hv0,hgu0,hgv0]
    let H : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    have hH (y : PParabolic.Space n × ℝ) : H y =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V' GV' η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U' GU' η.val y := by
      simp only [H,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring
    have hoff (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) : H y = 0 := by
      rw [hH,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V' GV' η.val hy,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U' GU' η.val hy]
      simp
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have heq : (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H y) =
        ∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T := by
      rw [hμ]
      calc
        _ = ∫ y, H y ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hoff y (fun hy' => hy (η.property.2.2 hy')))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hoff y (fun hy' => hy (hηsup hy')))).symm
    have hbase : (∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T) ≤ 0 :=
      hunforced' η₀ hη htime
    exact ⟨L',hLL',hηsup,U',V',GU',GV',hEU',hEV',hsections,hUeq,hVeq,hGUeq,hGVeq,hident,heq.le.trans hbase⟩
  have hglobalFixed : ∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
      (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
      (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
        -(D.indicator (fun x => V (x,y.2)) y.1 - D.indicator (fun x => U (x,y.2)) y.1)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (D.indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p (D.indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
    intro η hη htime
    obtain ⟨L',_hLL',hηsup,U',V',GU',GV',_hEU',_hEV',_hsections,_hUeq,_hVeq,
      _hGUeq,_hGVeq,hident,hineq⟩ := hglobalTest η hη htime
    let U₀ : PParabolic.Space n × ℝ → ℝ := fun y => D.indicator (fun x => U (x,y.2)) y.1
    let V₀ : PParabolic.Space n × ℝ → ℝ := fun y => D.indicator (fun x => V (x,y.2)) y.1
    let GU₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => D.indicator (fun x => GU (x,y.2)) y.1
    let GV₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => D.indicator (fun x => GV (x,y.2)) y.1
    let H₀ : PParabolic.Space n × ℝ → ℝ := fun y => -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV₀ y)-PParabolic.Equation.pFlux p (GU₀ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    let H' : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    have hoff (f g : PParabolic.Space n × ℝ → ℝ) (F G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) :
        -(g y-f y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (F y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) = 0 := by
      have he : -(g y-f y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (F y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) =
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g G η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f F η.val y := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
        ring
      rw [he,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p g G η.val hy,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p f F η.val hy]
      simp
    have hQ'open : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hμ' : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [hμ'] at hident
    have hidentImp := (ae_restrict_iff' hQ'open.measurableSet).mp hident
    have hHae : H₀ =ᵐ[volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)] H' := by
      filter_upwards [ae_restrict_of_ae hidentImp] with y hy
      by_cases hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
      · obtain ⟨hu,hv,hgu,hgv⟩ := hy hyQ
        dsimp only [H₀,H',U₀,V₀,GU₀,GV₀,D]
        rw [hu,hv,hgu,hgv]
      · have hyη : y ∉ tsupport η.val := fun hm => hyQ (hηsup hm)
        exact (hoff U₀ V₀ GU₀ GV₀ y hyη).trans (hoff U' V' GU' GV' y hyη).symm
    have hbound : (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H₀ y) ≤ 0 :=
      (integral_congr_ae hHae).le.trans hineq
    exact hbound
  exact hglobalFixed

private theorem removal_whole_source_potentials_convergent_penalties
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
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
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
        let u := (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1
        let z := (PParabolic.euclideanBall L).indicator (fun x => Z (x,y.2)) y.1
        let v := (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1
        (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ z ∧ z ≤ a) ∧ (0 ≤ v ∧ v ≤ a) ∧
        u ≤ v ∧ z ≤ v ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-v) 0) (max (φ y-v) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0 + ((j+1:ℕ):ℝ)*max (φ y-z) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0) ∧
        (tstar < y.2 → ((j+1:ℕ):ℝ)*max (φ y-z) 0 = 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
          (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0)) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,hpaths⟩ :=
    removal_whole_source_common_ball_pointwise_partial hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψS hsφS)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨Pψ,hψzero,hψglobal,hψconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Pφ,hφzero,hφglobal,hφconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Pmax,hmaxzero,hmaxglobal,hmaxconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,⟨hψzero,(fun H => (hψglobal H).2),hψconv⟩,
    ⟨hφzero,(fun H => (hφglobal H).2),hφconv⟩,⟨hmaxzero,(fun H => (hmaxglobal H).2),hmaxconv⟩,?_⟩
  obtain ⟨L,hL,hRL,hprop,hj⟩ := hpaths
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,hweak,hext⟩ := hj j
  obtain ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced⟩ := hweak
  have hglobal := removal_stabilized_global_unforced_test hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v U₀ Z₀ V₀ GU GV hEU hEV hshare hext
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,?_,
    ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced,hglobal⟩,hext⟩
  intro y hy
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S := ⟨hyL,hy.2⟩
    have hp := hpt y hyQ
    simp only [Set.indicator_of_mem hyL]
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2,?_⟩
    intro ht
    rw [hend y ht]
    have hz : 0 ≤ Z y := hp.2.1.1
    simp [hz]
  · have hψnot : y ∉ tsupport ψ := by
      intro hm
      exact hyL (lt_trans (hsψS hm).1 hRL)
    have hφnot : y ∉ tsupport φ := by
      intro hm
      exact hyL (lt_trans (hsφS hm).1 hRL)
    have hψzero' : ψ y = 0 := image_eq_zero_of_notMem_tsupport hψnot
    have hφzero' : φ y = 0 := image_eq_zero_of_notMem_tsupport hφnot
    simp [hyL,hψzero',hφzero',ha.le]
private theorem removal_stabilized_global_unforced_test_integrable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (L b T a tstar : ℝ)
    (hL : 0 < L) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
    (GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T U GU)
    (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b T V GV)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (z.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (v.interior t : PParabolic.Space n → ℝ))
    (hstable : ∀ (L' : ℝ) (hLL' : L ≤ L'),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) :
    ∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
      (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
      Integrable (fun y : PParabolic.Space n × ℝ =>
        -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y))
          (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)) ∧
      (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
        -((PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 -
          (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
  let D := PParabolic.euclideanBall (n := n) L
  let χ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨le_max_of_le_left (hψa y).1, max_le (hψa y).2 (hφa y).2⟩
  have hglobalTest (η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T))
      (hη : ∀ y, 0 ≤ η.val y) (htime : ∀ y ∈ tsupport η.val, tstar < y.2) :
      ∃ (L' : ℝ) (hLL' : L ≤ L'),
        tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
        ∃ (U' V' : PParabolic.Space n × ℝ → ℝ) (GU' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
            (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
                (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) ∧
          U' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] U ∧
          V' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] V ∧
          GU' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GU ∧
          GV' =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T] GV ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
            U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
            V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
            GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
            GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
            -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
    have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
      have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
          (PParabolic.HilbertVec.ofVecL n).continuous.norm
      exact hc.comp continuous_fst
    obtain ⟨B,hB⟩ := η.property.2.1.bddAbove_image hlen.continuousOn
    let L' : ℝ := max L (B+1)
    have hLL' : L ≤ L' := le_max_left _ _
    have hL' : 0 < L' := hL.trans_le hLL'
    have hηsup : tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
      intro y hy
      have hyB : PParabolic.spatialLength y.1 ≤ B := hB ⟨y,hy,rfl⟩
      have hyT := η.property.2.2 hy
      exact ⟨lt_of_le_of_lt hyB (lt_of_lt_of_le (by linarith) (le_max_right L (B+1))),hyT.2⟩
    let η₀ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) :=
      ⟨η.val,η.property.1,η.property.2.1,hηsup⟩
    obtain ⟨hpE',u',_z',v',U',_Z',V',GU',_GZ',GV',hu',_hz',hv',hEU',_hEZ',hEV',hshare',
      _heqU,_heqZ,_heqV,_horder,_hpositive,_hf,_hf0,_hg,_hgf,_heq,hunforced'⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 L' b T a tstar hL' hbT ha.le
        ψ φ hψ hφ hψa hφa hend (j+1)
    obtain ⟨huExt,_hzExt,hvExt⟩ := hstable L' hLL'
    have hgψ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
      (j+1) a ha.le ψ hψ hψa
    have hgχ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
      (j+1) a ha.le χ hχ hχa
    have huEq : u' = u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL') := hu'.eq hpE' hbT hgψ huExt
    have hvEq : v' = v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
        (fun _ hx => lt_of_lt_of_le hx hLL') := hv'.eq hpE' hbT hgχ hvExt
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
            (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) := by
      filter_upwards [hshare'] with t ht
      constructor
      · rw [← huEq]
        exact ht.1
      · rw [← hvEq]
        exact ht.2.2
    have hUsec := hshare.mono fun _ h => h.1
    have hVsec := hshare.mono fun _ h => h.2.2
    have hU'sec := hsections.mono fun _ h => h.1
    have hV'sec := hsections.mono fun _ h => h.2
    obtain ⟨hUeq,hGUeq⟩ := removal_zero_extension_raw_gradient_agree p L L' b T hLL' u
      U U' GU GU' hEU hEU' hUsec hU'sec
    obtain ⟨hVeq,hGVeq⟩ := removal_zero_extension_raw_gradient_agree p L L' b T hLL' v
      V V' GV GV' hEV hEV' hVsec hV'sec
    have hUout := removal_zero_extension_raw_outside p L L' b T hLL' u U' GU' hEU' hU'sec
    have hVout := removal_zero_extension_raw_outside p L L' b T hLL' v V' GV' hEV' hV'sec
    have hQopen : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
    have hQ'open : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hμinner : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hμouter : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hident : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T,
        U' y = (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1 ∧
        V' y = (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1 ∧
        GU' y = (PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1 ∧
        GV' y = (PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1 := by
      rw [hμinner] at hUeq hVeq hGUeq hGVeq
      rw [hμouter] at hUout hVout ⊢
      have hUi := (ae_restrict_iff' hQopen.measurableSet).mp hUeq
      have hVi := (ae_restrict_iff' hQopen.measurableSet).mp hVeq
      have hGUi := (ae_restrict_iff' hQopen.measurableSet).mp hGUeq
      have hGVi := (ae_restrict_iff' hQopen.measurableSet).mp hGVeq
      filter_upwards [ae_restrict_of_ae hUi,ae_restrict_of_ae hVi,
        ae_restrict_of_ae hGUi,ae_restrict_of_ae hGVi,hUout,hVout,
        ae_restrict_mem hQ'open.measurableSet] with y hu hv hgu hgv huout hvout hy
      by_cases hyD : y.1 ∈ PParabolic.euclideanBall L
      · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := ⟨hyD,hy.2⟩
        simpa only [indicator_of_mem hyD] using
          And.intro (hu hyQ) (And.intro (hv hyQ) (And.intro (hgu hyQ) (hgv hyQ)))
      · obtain ⟨hu0,hgu0⟩ := huout hyD
        obtain ⟨hv0,hgv0⟩ := hvout hyD
        simp [hyD,hu0,hv0,hgu0,hgv0]
    let H : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    have hH (y : PParabolic.Space n × ℝ) : H y =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V' GV' η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U' GU' η.val y := by
      simp only [H,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring
    have hoff (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) : H y = 0 := by
      rw [hH,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V' GV' η.val hy,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U' GU' η.val hy]
      simp
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have heq : (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H y) =
        ∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T := by
      rw [hμ]
      calc
        _ = ∫ y, H y ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hoff y (fun hy' => hy (η.property.2.2 hy')))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hoff y (fun hy' => hy (hηsup hy')))).symm
    have hbase : (∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T) ≤ 0 :=
      hunforced' η₀ hη htime
    exact ⟨L',hLL',hηsup,U',V',GU',GV',hEU',hEV',hsections,hUeq,hVeq,hGUeq,hGVeq,hident,heq.le.trans hbase⟩
  have hglobalFixed : ∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
      (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
      Integrable (fun y : PParabolic.Space n × ℝ =>
        -(D.indicator (fun x => V (x,y.2)) y.1 - D.indicator (fun x => U (x,y.2)) y.1)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (D.indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p (D.indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y))
          (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)) ∧
      (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
        -(D.indicator (fun x => V (x,y.2)) y.1 - D.indicator (fun x => U (x,y.2)) y.1)*
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
        inner ℝ (PParabolic.Equation.pFlux p (D.indicator (fun x => GV (x,y.2)) y.1) -
          PParabolic.Equation.pFlux p (D.indicator (fun x => GU (x,y.2)) y.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0 := by
    intro η hη htime
    obtain ⟨L',_hLL',hηsup,U',V',GU',GV',hEU',hEV',_hsections,_hUeq,_hVeq,
      _hGUeq,_hGVeq,hident,hineq⟩ := hglobalTest η hη htime
    let U₀ : PParabolic.Space n × ℝ → ℝ := fun y => D.indicator (fun x => U (x,y.2)) y.1
    let V₀ : PParabolic.Space n × ℝ → ℝ := fun y => D.indicator (fun x => V (x,y.2)) y.1
    let GU₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => D.indicator (fun x => GU (x,y.2)) y.1
    let GV₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => D.indicator (fun x => GV (x,y.2)) y.1
    let H₀ : PParabolic.Space n × ℝ → ℝ := fun y => -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV₀ y)-PParabolic.Equation.pFlux p (GU₀ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    let H' : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
      inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
    have hoff (f g : PParabolic.Space n × ℝ → ℝ) (F G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) :
        -(g y-f y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (F y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) = 0 := by
      have he : -(g y-f y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (F y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y) =
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g G η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f F η.val y := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
        ring
      rw [he,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p g G η.val hy,
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p f F η.val hy]
      simp
    have hQ'open : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T) :=
      (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioo
    have hμ' : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [hμ'] at hident
    have hidentImp := (ae_restrict_iff' hQ'open.measurableSet).mp hident
    have hHae : H₀ =ᵐ[volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)] H' := by
      filter_upwards [ae_restrict_of_ae hidentImp] with y hy
      by_cases hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T
      · obtain ⟨hu,hv,hgu,hgv⟩ := hy hyQ
        dsimp only [H₀,H',U₀,V₀,GU₀,GV₀,D]
        rw [hu,hv,hgu,hgv]
      · have hyη : y ∉ tsupport η.val := fun hm => hyQ (hηsup hm)
        exact (hoff U₀ V₀ GU₀ GV₀ y hyη).trans (hoff U' V' GU' GV' y hyη).symm
    have hlocal : Integrable H' (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T) := by
      have hiV := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEV') (PParabolic.Analysis.isBounded_euclideanBall L') η.property.1 η.property.2.1)
      have hiU := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEU') (PParabolic.Analysis.isBounded_euclideanBall L') η.property.1 η.property.2.1)
      have hi := hiV.sub hiU
      convert hi using 1
      funext y
      simp only [Pi.sub_apply,H',PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring
    have hsupport : Function.support H' ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
      intro y hy
      by_contra hnot
      exact hy (hoff U' V' GU' GV' y (fun hm => hnot (hηsup hm)))
    have hglobal : Integrable H' (volume : Measure (PParabolic.Space n × ℝ)) := by
      apply (integrableOn_iff_integrable_of_support_subset
        (μ := (volume : Measure (PParabolic.Space n × ℝ))) hsupport).mp
      simpa only [IntegrableOn,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hlocal
    have hglobal' : Integrable H' (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)) :=
      hglobal.mono_measure Measure.restrict_le_self
    have hi : Integrable H₀ (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)) :=
      hglobal'.congr hHae.symm
    have hbound : (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H₀ y) ≤ 0 :=
      (integral_congr_ae hHae).le.trans hineq
    exact ⟨hi,hbound⟩
  exact hglobalFixed


private theorem removal_whole_source_potentials_integrable_unforced_penalties
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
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
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
        let u := (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1
        let z := (PParabolic.euclideanBall L).indicator (fun x => Z (x,y.2)) y.1
        let v := (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1
        (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ z ∧ z ≤ a) ∧ (0 ≤ v ∧ v ≤ a) ∧
        u ≤ v ∧ z ≤ v ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-v) 0) (max (φ y-v) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0 + ((j+1:ℕ):ℝ)*max (φ y-z) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0) ∧
        (tstar < y.2 → ((j+1:ℕ):ℝ)*max (φ y-z) 0 = 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
          (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
          Integrable (fun y : PParabolic.Space n × ℝ =>
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0)) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,hpaths⟩ :=
    removal_whole_source_common_ball_pointwise_partial hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψS hsφS)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨Pψ,hψzero,hψglobal,hψconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Pφ,hφzero,hφglobal,hφconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Pmax,hmaxzero,hmaxglobal,hmaxconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,⟨hψzero,(fun H => (hψglobal H).2),hψconv⟩,
    ⟨hφzero,(fun H => (hφglobal H).2),hφconv⟩,⟨hmaxzero,(fun H => (hmaxglobal H).2),hmaxconv⟩,?_⟩
  obtain ⟨L,hL,hRL,hprop,hj⟩ := hpaths
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,hweak,hext⟩ := hj j
  obtain ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced⟩ := hweak
  have hglobal := removal_stabilized_global_unforced_test_integrable hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v U₀ Z₀ V₀ GU GV hEU hEV hshare hext
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,?_,
    ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced,hglobal⟩,hext⟩
  intro y hy
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S := ⟨hyL,hy.2⟩
    have hp := hpt y hyQ
    simp only [Set.indicator_of_mem hyL]
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2,?_⟩
    intro ht
    rw [hend y ht]
    have hz : 0 ≤ Z y := hp.2.1.1
    simp [hz]
  · have hψnot : y ∉ tsupport ψ := by
      intro hm
      exact hyL (lt_trans (hsψS hm).1 hRL)
    have hφnot : y ∉ tsupport φ := by
      intro hm
      exact hyL (lt_trans (hsφS hm).1 hRL)
    have hψzero' : ψ y = 0 := image_eq_zero_of_notMem_tsupport hψnot
    have hφzero' : φ y = 0 := image_eq_zero_of_notMem_tsupport hφnot
    simp [hyL,hψzero',hφzero',ha.le]


private theorem removal_stabilized_global_forced_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (L b T a tstar : ℝ)
    (hL : 0 < L) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (u z v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
    (hstable : ∀ (L' : ℝ) (hLL' : L ≤ L'),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L') hpE hbT 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) : ∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T),
      (∀ y, 0 ≤ η.val y) →
      ∃ (L' : ℝ) (hLL' : L ≤ L'), tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T ∧
      ∃ (U' Z' V' : PParabolic.Space n × ℝ → ℝ) (GU' GZ' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T U' GU' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T Z' GZ' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b T V' GV' ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) ∧
        (let H := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
         let F := fun y => (((j+1:ℕ):ℝ)*max (φ y-max (Z' y) 0) 0)*η.val y
         Integrable H (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)) ∧
         Integrable F (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)) ∧
         (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, H y) ≤
           ∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, F y) := by
  intro η hη
  have hlen : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hc.comp continuous_fst
  obtain ⟨B,hB⟩ := η.property.2.1.bddAbove_image hlen.continuousOn
  let L' : ℝ := max L (B+1)
  have hLL' : L ≤ L' := le_max_left _ _
  have hL' : 0 < L' := hL.trans_le hLL'
  have hηsup : tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
    intro y hy
    have hyB : PParabolic.spatialLength y.1 ≤ B := hB ⟨y,hy,rfl⟩
    have hyT := η.property.2.2 hy
    exact ⟨lt_of_le_of_lt hyB (lt_of_lt_of_le (by linarith) (le_max_right L (B+1))),hyT.2⟩
  let η₀ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) :=
    ⟨η.val,η.property.1,η.property.2.1,hηsup⟩
  let χ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨le_max_of_le_left (hψa y).1, max_le (hψa y).2 (hφa y).2⟩
  obtain ⟨hpE',u',z',v',U',Z',V',GU',GZ',GV',hu',hz',hv',hEU',hEZ',hEV',hshare',
    _heqU,_heqZ,_heqV,_horder,_hpositive,hZlp,_hf0,hflp,hfle,hweak,_hunforced⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_penalty_raw_unforced_source hn p hp2 L' b T a tstar hL' hbT ha.le
      ψ φ hψ hφ hψa hφa hend (j+1)
  obtain ⟨huExt,hzExt,hvExt⟩ := hstable L' hLL'
  have hgψ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T) (j+1) a ha.le ψ hψ hψa
  have hgφ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T) (j+1) a ha.le φ hφ hφa
  have hgχ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T) (j+1) a ha.le χ hχ hχa
  have huEq : u' = u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL') := hu'.eq hpE' hbT hgψ huExt
  have hzEq : z' = z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL') := hz'.eq hpE' hbT hgφ hzExt
  have hvEq : v' = v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL') := hv'.eq hpE' hbT hgχ hvExt
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
      (fun x => Z' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] ((z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
      (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')] ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hshare'] with t ht
    refine ⟨?_,?_,?_⟩
    · rw [← huEq]; exact ht.1
    · rw [← hzEq]; exact ht.2.1
    · rw [← hvEq]; exact ht.2.2
  let H : PParabolic.Space n × ℝ → ℝ := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
    inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
  let F : PParabolic.Space n × ℝ → ℝ := fun y => (((j+1:ℕ):ℝ)*max (φ y-max (Z' y) 0) 0)*η.val y
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L') b T
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) L')) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) L').measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict (PParabolic.euclideanBall (n := n) L')).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hηp : MemLp η.val p.q μ := η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  have hη1 : MemLp η.val 1 μ := η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hi := hflp.integrable_mul hηp
  have hFlocal : Integrable F μ := hZlp.integrable_mul hη1
  have hforced : (∫ y, H y ∂μ) ≤ ∫ y, F y ∂μ := by
    rw [hweak η₀]
    apply integral_mono_ae hi hFlocal
    filter_upwards [hfle] with y hy
    exact mul_le_mul_of_nonneg_right hy (hη y)
  have hHlocal : Integrable H μ := by
    have hv := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEV') (PParabolic.Analysis.isBounded_euclideanBall L') η.property.1 η.property.2.1)
    have hu := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hEU') (PParabolic.Analysis.isBounded_euclideanBall L') η.property.1 η.property.2.1)
    convert hv.sub hu using 1
    funext y
    simp only [Pi.sub_apply,H,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
    ring
  have hoffH (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) : H y = 0 := by
    have he : H y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V' GV' η.val y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U' GU' η.val y := by
      simp only [H,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring
    rw [he,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V' GV' η.val hy,
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U' GU' η.val hy]
    simp
  have hoffF (y : PParabolic.Space n × ℝ) (hy : y ∉ tsupport η.val) : F y = 0 := by
    have he := image_eq_zero_of_notMem_tsupport hy
    simp [F,he]
  have hsupportH : Function.support H ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
    intro y hy
    by_contra hnot
    exact hy (hoffH y (fun hm => hnot (hηsup hm)))
  have hsupportF : Function.support F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T := by
    intro y hy
    by_contra hnot
    exact hy (hoffF y (fun hm => hnot (hηsup hm)))
  have hHglobal : Integrable H (volume : Measure (PParabolic.Space n × ℝ)) := by
    apply (integrableOn_iff_integrable_of_support_subset (μ := (volume : Measure (PParabolic.Space n × ℝ))) hsupportH).mp
    simpa only [IntegrableOn,μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hHlocal
  have hFglobal : Integrable F (volume : Measure (PParabolic.Space n × ℝ)) := by
    apply (integrableOn_iff_integrable_of_support_subset (μ := (volume : Measure (PParabolic.Space n × ℝ))) hsupportF).mp
    simpa only [IntegrableOn,μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hFlocal
  have heq (G : PParabolic.Space n × ℝ → ℝ) (hG : Function.support G ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) :
      (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, G y) = ∫ y, G y ∂μ := by
    have hglobal : Function.support G ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T :=
      hG.trans (fun _ hy => ⟨trivial,hy.2⟩)
    change (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T, G y) = ∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L') b T
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    calc
      _ = ∫ y, G y := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by_contra fun hz => hy (hglobal hz))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by_contra fun hz => hy (hG hz))).symm
  refine ⟨L',hLL',hηsup,U',Z',V',GU',GZ',GV',hEU',hEZ',hEV',hsections,?_⟩
  exact ⟨hHglobal.mono_measure Measure.restrict_le_self,hFglobal.mono_measure Measure.restrict_le_self,
    (heq H hsupportH).le.trans (hforced.trans_eq (heq F hsupportF).symm)⟩

private theorem removal_whole_source_forced_integrable_penalties
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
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
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
        let u := (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1
        let z := (PParabolic.euclideanBall L).indicator (fun x => Z (x,y.2)) y.1
        let v := (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1
        (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ z ∧ z ≤ a) ∧ (0 ≤ v ∧ v ≤ a) ∧
        u ≤ v ∧ z ≤ v ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-v) 0) (max (φ y-v) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0 + ((j+1:ℕ):ℝ)*max (φ y-z) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0) ∧
        (tstar < y.2 → ((j+1:ℕ):ℝ)*max (φ y-z) 0 = 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
          (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
          Integrable (fun y : PParabolic.Space n × ℝ =>
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
      (∀ y, 0 ≤ η.val y) →
      ∃ (L' : ℝ) (hLL' : L ≤ L'), tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b S ∧
      ∃ (U' Z' V' : PParabolic.Space n × ℝ → ℝ) (GU' GZ' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S U' GU' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S Z' GZ' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S V' GV' ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) ∧
        (let H := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
         let F := fun y => (((j+1:ℕ):ℝ)*max (φ y-max (Z' y) 0) 0)*η.val y
         Integrable H (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
         Integrable F (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
         (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S, H y) ≤
           ∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S, F y))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,hpaths⟩ :=
    removal_whole_source_common_ball_pointwise_partial hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψS hsφS)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨Pψ,hψzero,hψglobal,hψconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Pφ,hφzero,hφglobal,hφconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Pmax,hmaxzero,hmaxglobal,hmaxconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,⟨hψzero,(fun H => (hψglobal H).2),hψconv⟩,
    ⟨hφzero,(fun H => (hφglobal H).2),hφconv⟩,⟨hmaxzero,(fun H => (hmaxglobal H).2),hmaxconv⟩,?_⟩
  obtain ⟨L,hL,hRL,hprop,hj⟩ := hpaths
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,hweak,hext⟩ := hj j
  obtain ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced⟩ := hweak
  have hglobal := removal_stabilized_global_unforced_test_integrable hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v U₀ Z₀ V₀ GU GV hEU hEV hshare hext
  have hforcedGlobal := removal_stabilized_global_forced_test hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v hext
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,?_,
    ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced,hglobal,hforcedGlobal⟩,hext⟩
  intro y hy
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S := ⟨hyL,hy.2⟩
    have hp := hpt y hyQ
    simp only [Set.indicator_of_mem hyL]
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2,?_⟩
    intro ht
    rw [hend y ht]
    have hz : 0 ≤ Z y := hp.2.1.1
    simp [hz]
  · have hψnot : y ∉ tsupport ψ := by
      intro hm
      exact hyL (lt_trans (hsψS hm).1 hRL)
    have hφnot : y ∉ tsupport φ := by
      intro hm
      exact hyL (lt_trans (hsφS hm).1 hRL)
    have hψzero' : ψ y = 0 := image_eq_zero_of_notMem_tsupport hψnot
    have hφzero' : φ y = 0 := image_eq_zero_of_notMem_tsupport hφnot
    simp [hyL,hψzero',hφzero',ha.le]




/-- A selected penalty path and a coherent-family path agree on a common ball. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_stabilized_penalty_paths_agree {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R L M b t₁ t₂ T a : ℝ) (hR : 0 < R) (_hL : 0 < L) (_hM : 0 < M)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (ha : 0 ≤ a) (hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (j : ℕ) (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) Q)
    (hstable : ∀ (K : ℝ) (hLK : L ≤ K),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
        hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
        (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLK))) :
    P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L)
      (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
    Q.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M)
      (fun _ hx => lt_of_lt_of_le hx (le_max_right L M)) := by
  let K := max L M
  have hLK : L ≤ K := le_max_left L M
  have hMK : M ≤ K := le_max_right L M
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have hψst : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
    intro y hy
    have h := hψs hy
    exact ⟨h.1,hbt₁.trans_le h.2.1,h.2.2.trans_lt ht₂T⟩
  have hQext := (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_zero_collar_extension hn ⟨p,hp2⟩ R M K a b T hR hbT
    hMstable hMK ((j+1:ℕ):ℝ) (Nat.cast_nonneg _) ψ hψ hψa hψst Q hQ).2
  have hPext := hstable K hLK
  have hreaction := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall K) (b := b) (T := T)
    (j+1) a ha ψ hψ hψa
  exact hPext.eq hpE hbT hreaction hQext


/-- A coherent whole-space penalty sequence identifies every stabilized source path. -/
private theorem removal_coherent_sequence_identifies_stabilized_paths {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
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
                hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
                (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀) (fun _ hx => lt_of_lt_of_le hx hLK))) →
            P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀)
              (fun _ hx => lt_of_lt_of_le hx (le_max_left L₀ L)) =
            (paths j T (hbt₁.trans (ht₁t₂.trans_lt ht₂T))).spatialZeroExtension
              (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_right L₀ L))) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) := by
  obtain ⟨U,_hzero,hpin,_hE9,_hpen,_hlocal,_henergy,_hconvH,u,huzero,hpaths,hconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_coherent_proof_step hn ⟨p,hp2⟩ R a b t₁ t₂
      hR hbt₁ ht₁t₂ ψ hψ hψa hψs
  refine ⟨U,(fun T => (hpin T).2),u,huzero,?_,hconv⟩
  intro T
  obtain ⟨hpE,paths,v,hsol,hcompat,hrep,hind⟩ := hpaths T
  refine ⟨hpE,paths,v,hsol,hcompat,hrep,hind,?_⟩
  intro ht₂T L₀ hL₀ j P hstable
  let H := max T t₂ + 1
  let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
  have hTH : T ≤ H := by dsimp [H]; linarith [le_max_left T t₂]
  have ha : 0 ≤ a := (hψa (0,0)).1.trans (hψa (0,0)).2
  have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha hTH
  have hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M := by dsimp [M]; linarith
  have hMpos : 0 < M := by
    have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R a b T ha
      (hbt₁.trans (ht₁t₂.trans_lt ht₂T)).le
    linarith
  exact PParabolic.Boundary.Internal.Necessity.removal_stabilized_penalty_paths_agree hn p hp2 R L₀ M b t₁ t₂ T a hR hL₀ hMpos
    hbt₁ ht₁t₂ ht₂T ha hMstable ψ hψ hψa hψs j hpE P
    (paths j T (hbt₁.trans (ht₁t₂.trans_lt ht₂T)))
    (hsol j T (hbt₁.trans (ht₁t₂.trans_lt ht₂T))) hstable

private theorem removal_whole_source_coherent_penalty_construction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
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
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S t₂ + 1) + 3
       ∃ (pathsψ pathsφ pathsmax : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n M b)
         (vψ vφ vmax : ℕ → PParabolic.Space n × ℝ → ℝ),
       (∀ k H (hH : b < H), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M)
         (PParabolic.Analysis.isBounded_euclideanBall M) hpE hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) (pathsψ k H hH)) ∧
       (∀ k H (hH : b < H), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M)
         (PParabolic.Analysis.isBounded_euclideanBall M) hpE hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) φ) (pathsφ k H hH)) ∧
       (∀ k H (hH : b < H), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M)
         (PParabolic.Analysis.isBounded_euclideanBall M) hpE hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (fun y => max (ψ y) (φ y))) (pathsmax k H hH)) ∧
       (∀ k H (hH : b < H), ContinuousOn (vψ k) (closure (PParabolic.euclideanBall M) ×ˢ Icc b H) ∧
         ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => vψ k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
           ((pathsψ k H hH).interior t : PParabolic.Space n → ℝ)) ∧
       (∀ k H (hH : b < H), ContinuousOn (vφ k) (closure (PParabolic.euclideanBall M) ×ˢ Icc b H) ∧
         ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => vφ k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
           ((pathsφ k H hH).interior t : PParabolic.Space n → ℝ)) ∧
       (∀ k H (hH : b < H), ContinuousOn (vmax k) (closure (PParabolic.euclideanBall M) ×ˢ Icc b H) ∧
         ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => vmax k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
           ((pathsmax k H hH).interior t : PParabolic.Space n → ℝ)) ∧
       (∀ k y, y.2 ∈ Ioo b S → uψ k y = (PParabolic.euclideanBall M).indicator (fun x => vψ k (x,y.2)) y.1) ∧
       (∀ k y, y.2 ∈ Ioo b S → uφ k y = (PParabolic.euclideanBall M).indicator (fun x => vφ k (x,y.2)) y.1) ∧
       (∀ k y, y.2 ∈ Ioo b S → umax k y = (PParabolic.euclideanBall M).indicator (fun x => vmax k (x,y.2)) y.1) ∧
       (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
         (pathsψ j S hbt).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (fun _ hx => lt_of_lt_of_le hx (le_max_right L M))) ∧
       (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
         (pathsφ j S hbt).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (fun _ hx => lt_of_lt_of_le hx (le_max_right L M))) ∧
       (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
         (pathsmax j S hbt).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (fun _ hx => lt_of_lt_of_le hx (le_max_right L M)))) ∧
      (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
        let u := (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1
        let z := (PParabolic.euclideanBall L).indicator (fun x => Z (x,y.2)) y.1
        let v := (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1
        (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ z ∧ z ≤ a) ∧ (0 ≤ v ∧ v ≤ a) ∧
        u ≤ v ∧ z ≤ v ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-v) 0) (max (φ y-v) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0 + ((j+1:ℕ):ℝ)*max (φ y-z) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0) ∧
        (tstar < y.2 → ((j+1:ℕ):ℝ)*max (φ y-z) 0 = 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
          (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
          Integrable (fun y : PParabolic.Space n × ℝ =>
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
      (∀ y, 0 ≤ η.val y) →
      ∃ (L' : ℝ) (hLL' : L ≤ L'), tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b S ∧
      ∃ (U' Z' V' : PParabolic.Space n × ℝ → ℝ) (GU' GZ' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S U' GU' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S Z' GZ' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S V' GV' ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) ∧
        (let H := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
         let F := fun y => (((j+1:ℕ):ℝ)*max (φ y-max (Z' y) 0) 0)*η.val y
         Integrable H (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
         Integrable F (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
         (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S, H y) ≤
           ∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S, F y))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,hpaths⟩ :=
    removal_whole_source_common_ball_pointwise_partial hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψS hsφS)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨Pψ,hψzero,hψglobal,hψconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Pφ,hφzero,hφglobal,hφconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Pmax,hmaxzero,hmaxglobal,hmaxconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  obtain ⟨Cψ,hpinψ,hcohψ⟩ := removal_coherent_sequence_identifies_stabilized_paths
    hn p hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Cφ,hpinφ,hcohφ⟩ := removal_coherent_sequence_identifies_stabilized_paths
    hn p hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Cmax,hpinmax,hcohmax⟩ := removal_coherent_sequence_identifies_stabilized_paths
    hn p hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  have heqψ : Cψ = Pψ := by
    funext y
    exact (hpinψ y.2 y le_rfl).trans (((hψglobal y.2).2 y le_rfl).symm)
  have heqφ : Cφ = Pφ := by
    funext y
    exact (hpinφ y.2 y le_rfl).trans (((hφglobal y.2).2 y le_rfl).symm)
  have heqmax : Cmax = Pmax := by
    funext y
    exact (hpinmax y.2 y le_rfl).trans (((hmaxglobal y.2).2 y le_rfl).symm)
  subst Cψ
  subst Cφ
  subst Cmax
  obtain ⟨uψ,huzeroψ,hpathsψ,hconvψ⟩ := hcohψ
  obtain ⟨uφ,huzeroφ,hpathsφ,hconvφ⟩ := hcohφ
  obtain ⟨umax,huzeromax,hpathsmax,hconvmax⟩ := hcohmax
  obtain ⟨_hpEψ,pathsψ,vψ,hsolψ,_hcompatψ,hrepψ,hindψ,hmatchψ⟩ := hpathsψ S
  obtain ⟨_hpEφ,pathsφ,vφ,hsolφ,_hcompatφ,hrepφ,hindφ,hmatchφ⟩ := hpathsφ S
  obtain ⟨_hpEmax,pathsmax,vmax,hsolmax,_hcompatmax,hrepmax,hindmax,hmatchmax⟩ := hpathsmax S
  have hcψ := And.intro huzeroψ (And.intro hpathsψ hconvψ)
  have hcφ := And.intro huzeroφ (And.intro hpathsφ hconvφ)
  have hcmax := And.intro huzeromax (And.intro hpathsmax hconvmax)
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,⟨hψzero,(fun H => (hψglobal H).2),hψconv⟩,
    ⟨hφzero,(fun H => (hφglobal H).2),hφconv⟩,⟨hmaxzero,(fun H => (hmaxglobal H).2),hmaxconv⟩,
    hcψ,hcφ,hcmax,?_⟩
  obtain ⟨L,hL,hRL,hprop,hj⟩ := hpaths
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,hweak,hext⟩ := hj j
  obtain ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced⟩ := hweak
  have hglobal := removal_stabilized_global_unforced_test_integrable hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v U₀ Z₀ V₀ GU GV hEU hEV hshare hext
  have hforcedGlobal := removal_stabilized_global_forced_test hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v hext
  have hmatchU := hmatchψ ht₂S L hL j u (fun K hLK => (hext K hLK).1)
  have hmatchZ := hmatchφ ht₂S L hL j z (fun K hLK => (hext K hLK).2.1)
  have hmatchV := hmatchmax ht₂S L hL j v (fun K hLK => (hext K hLK).2.2)
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,
    ⟨pathsψ,pathsφ,pathsmax,vψ,vφ,vmax,hsolψ,hsolφ,hsolmax,hrepψ,hrepφ,hrepmax,
      hindψ,hindφ,hindmax,hmatchU,hmatchZ,hmatchV⟩,?_,
    ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced,hglobal,hforcedGlobal⟩,hext⟩
  intro y hy
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S := ⟨hyL,hy.2⟩
    have hp := hpt y hyQ
    simp only [Set.indicator_of_mem hyL]
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2,?_⟩
    intro ht
    rw [hend y ht]
    have hz : 0 ≤ Z y := hp.2.1.1
    simp [hz]
  · have hψnot : y ∉ tsupport ψ := by
      intro hm
      exact hyL (lt_trans (hsψS hm).1 hRL)
    have hφnot : y ∉ tsupport φ := by
      intro hm
      exact hyL (lt_trans (hsφS hm).1 hRL)
    have hψzero' : ψ y = 0 := image_eq_zero_of_notMem_tsupport hψnot
    have hφzero' : φ y = 0 := image_eq_zero_of_notMem_tsupport hφnot
    simp [hyL,hψzero',hφzero',ha.le]





/-- Continuous representatives with matching slices and a common zero collar agree pointwise. -/
private theorem removal_continuous_zero_extensions_match {n : ℕ}
    (L M c b T : ℝ) (hcL : c < L) (hLM : L ≤ M)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hg : ContinuousOn g (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b T))
    (hcoll : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L), c ≤ PParabolic.spatialLength x → f (x,t) = 0)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (PParabolic.euclideanBall L).indicator (fun x => f (x,t)) =ᵐ[volume]
        (PParabolic.euclideanBall M).indicator (fun x => g (x,t))) :
    ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
      (PParabolic.euclideanBall L).indicator (fun x => f (x,y.2)) y.1 =
        (PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1 := by
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (PParabolic.euclideanBall L).indicator (fun x => f (x,t)) =
        (PParabolic.euclideanBall M).indicator (fun x => g (x,t)) := by
    filter_upwards [hcoll,heq,ae_restrict_mem isOpen_Ioo.measurableSet] with t hct het ht
    have hfc : ContinuousOn (fun x => f (x,t)) (PParabolic.euclideanBall L) := by
      apply hf.comp (continuous_id.prodMk continuous_const).continuousOn
      intro x hx
      exact ⟨hx,ht⟩
    have hgc : ContinuousOn (fun x => g (x,t)) (PParabolic.euclideanBall M) := by
      apply hg.comp (continuous_id.prodMk continuous_const).continuousOn
      intro x hx
      exact ⟨hx,ht⟩
    exact PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.continuous_zero_extensions_eq_of_ae L M c hcL hLM _ _ hfc hgc hct het
  intro y hy
  let F : ℝ → ℝ := fun t => (PParabolic.euclideanBall L).indicator (fun x => f (x,t)) y.1
  let G : ℝ → ℝ := fun t => (PParabolic.euclideanBall M).indicator (fun x => g (x,t)) y.1
  have hFc : ContinuousOn F (Ioo b T) := by
    by_cases hx : y.1 ∈ PParabolic.euclideanBall L
    · have hcomp : ContinuousOn (fun t => f (y.1,t)) (Ioo b T) := by
        apply hf.comp (continuous_const.prodMk continuous_id).continuousOn
        intro t ht
        exact ⟨hx,ht⟩
      simpa only [F,indicator_of_mem hx] using hcomp
    · simpa only [F,indicator_of_notMem hx] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioo b T))
  have hGc : ContinuousOn G (Ioo b T) := by
    by_cases hx : y.1 ∈ PParabolic.euclideanBall M
    · have hcomp : ContinuousOn (fun t => g (y.1,t)) (Ioo b T) := by
        apply hg.comp (continuous_const.prodMk continuous_id).continuousOn
        intro t ht
        exact ⟨hx,ht⟩
      simpa only [G,indicator_of_mem hx] using hcomp
    · simpa only [G,indicator_of_notMem hx] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioo b T))
  have hae : F =ᵐ[volume.restrict (Ioo b T)] G := by
    filter_upwards [hslice] with t ht
    exact congrFun ht y.1
  exact (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hFc hGc) hy.2


/-- Equal stabilized energy paths have equal continuous physical representatives. -/
private theorem removal_stabilized_continuous_representatives_match {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R L M a b t₁ t₂ T : ℝ) (hR : 0 < R) (hbt₁ : b < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L) (hLM : L ≤ M)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (j : ℕ) (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) Q)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hg : ContinuousOn g (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b T))
    (hfsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (P.interior t : PParabolic.Space n → ℝ))
    (hgsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (Q.interior t : PParabolic.Space n → ℝ)) :
    ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
      (PParabolic.euclideanBall L).indicator (fun x => f (x,y.2)) y.1 =
        (PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1 := by
  have he := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.finite_horizon_penalty_stabilization hn ⟨p,hp2⟩ R L M a b t₁ t₂ T hR
    hbt₁ ht₁t₂ ht₂T hL hLM ((j+1:ℕ):ℝ) (Nat.cast_nonneg _) ψ hψ hψb hψs P Q hP hQ
  have hcoll : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 1 ≤ PParabolic.spatialLength x → f (x,t) = 0 := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hfsec] with t ht
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨t.val,t.property.1.le,t.property.2.le⟩
    filter_upwards [ht,he.2.2.1 tc] with x hx hz hnorm
    exact hx.trans (hz hnorm)
  have hEq : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (PParabolic.euclideanBall L).indicator (fun x => f (x,t)) =ᵐ[volume]
        (PParabolic.euclideanBall M).indicator (fun x => g (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hfsec,hgsec] with t hft hgt
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨t.val,t.property.1.le,t.property.2.le⟩
    exact ((ae_eq_restrict_iff_indicator_ae_eq (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet).mp hft).trans
      ((he.2.2.2.2.2.2 tc).trans
        ((ae_eq_restrict_iff_indicator_ae_eq (PParabolic.Analysis.isOpen_euclideanBall M).measurableSet).mp hgt).symm)
  exact removal_continuous_zero_extensions_match L M
    (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 1) b T (by linarith) hLM f g hf hg hcoll hEq

theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R L M a b t₁ t₂ T : ℝ) (hR : 0 < R) (hbt₁ : b < t₁)
    (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < L)
    (hM : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b T + 2 < M)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (j : ℕ) (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall M) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M) (PParabolic.Analysis.isBounded_euclideanBall M)
      hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) Q)
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hg : ContinuousOn g (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b T))
    (hfsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (P.interior t : PParabolic.Space n → ℝ))
    (hgsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)] (Q.interior t : PParabolic.Space n → ℝ)) :
    ∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T,
      (PParabolic.euclideanBall L).indicator (fun x => f (x,y.2)) y.1 =
        (PParabolic.euclideanBall M).indicator (fun x => g (x,y.2)) y.1 := by
  rcases le_total L M with hLM | hML
  · exact Wiener.Necessity.removal_stabilized_continuous_representatives_match hn p hp2 R L M a b t₁ t₂ T
      hR hbt₁ ht₁t₂ ht₂T hL hLM ψ hψ hψb hψs j hpE P Q hP hQ f g hf hg hfsec hgsec
  · intro y hy
    exact (Wiener.Necessity.removal_stabilized_continuous_representatives_match hn p hp2 R M L a b t₁ t₂ T
      hR hbt₁ ht₁t₂ ht₂T hM hML ψ hψ hψb hψs j hpE Q P hQ hP g f hg hf hgsec hfsec y hy).symm

theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_whole_source_coherent_pointwise_penalty_construction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ ht₂S : t₂ < S,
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
    ∃ L : ℝ, 0 < L ∧ R < L ∧
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L ∧ ∀ j : ℕ,
    let hbt := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
    let D := PParabolic.euclideanBall (n := n) L
    let Q := PParabolic.spaceTimeCylinder D b S
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b S) (U Z V : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      ContinuousOn U Q ∧ ContinuousOn Z Q ∧ ContinuousOn V Q ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ y ∈ Q, (0 ≤ U y ∧ U y ≤ a) ∧ (0 ≤ Z y ∧ Z y ≤ a) ∧
        (0 ≤ V y ∧ V y ≤ a) ∧ U y ≤ V y ∧ Z y ≤ V y ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-V y) 0) (max (φ y-V y) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0 + ((j+1:ℕ):ℝ)*max (φ y-Z y) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-V y) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-U y) 0)) ∧
      (let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S t₂ + 1) + 3
       ∃ (pathsψ pathsφ pathsmax : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n M b)
         (vψ vφ vmax : ℕ → PParabolic.Space n × ℝ → ℝ),
       (∀ k H (hH : b < H), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M)
         (PParabolic.Analysis.isBounded_euclideanBall M) hpE hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) (pathsψ k H hH)) ∧
       (∀ k H (hH : b < H), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M)
         (PParabolic.Analysis.isBounded_euclideanBall M) hpE hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) φ) (pathsφ k H hH)) ∧
       (∀ k H (hH : b < H), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall M)
         (PParabolic.Analysis.isBounded_euclideanBall M) hpE hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (fun y => max (ψ y) (φ y))) (pathsmax k H hH)) ∧
       (∀ k H (hH : b < H), ContinuousOn (vψ k) (closure (PParabolic.euclideanBall M) ×ˢ Icc b H) ∧
         ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => vψ k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
           ((pathsψ k H hH).interior t : PParabolic.Space n → ℝ)) ∧
       (∀ k H (hH : b < H), ContinuousOn (vφ k) (closure (PParabolic.euclideanBall M) ×ˢ Icc b H) ∧
         ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => vφ k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
           ((pathsφ k H hH).interior t : PParabolic.Space n → ℝ)) ∧
       (∀ k H (hH : b < H), ContinuousOn (vmax k) (closure (PParabolic.euclideanBall M) ×ˢ Icc b H) ∧
         ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => vmax k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall M)]
           ((pathsmax k H hH).interior t : PParabolic.Space n → ℝ)) ∧
       (∀ k y, y.2 ∈ Ioo b S → uψ k y = (PParabolic.euclideanBall M).indicator (fun x => vψ k (x,y.2)) y.1) ∧
       (∀ k y, y.2 ∈ Ioo b S → uφ k y = (PParabolic.euclideanBall M).indicator (fun x => vφ k (x,y.2)) y.1) ∧
       (∀ k y, y.2 ∈ Ioo b S → umax k y = (PParabolic.euclideanBall M).indicator (fun x => vmax k (x,y.2)) y.1) ∧
       (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
         (pathsψ j S hbt).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (fun _ hx => lt_of_lt_of_le hx (le_max_right L M))) ∧
       (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
         (pathsφ j S hbt).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (fun _ hx => lt_of_lt_of_le hx (le_max_right L M))) ∧
       (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_left L M)) =
         (pathsmax j S hbt).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall M) (fun _ hx => lt_of_lt_of_le hx (le_max_right L M)))) ∧
      (∀ y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
        let u := (PParabolic.euclideanBall L).indicator (fun x => U (x,y.2)) y.1
        let z := (PParabolic.euclideanBall L).indicator (fun x => Z (x,y.2)) y.1
        let v := (PParabolic.euclideanBall L).indicator (fun x => V (x,y.2)) y.1
        uψ j y = u ∧ uφ j y = z ∧ umax j y = v ∧
        (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ z ∧ z ≤ a) ∧ (0 ≤ v ∧ v ≤ a) ∧
        u ≤ v ∧ z ≤ v ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 =
          ((j+1:ℕ):ℝ)*max (max (ψ y-v) 0) (max (φ y-v) 0) ∧
        ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0 + ((j+1:ℕ):ℝ)*max (φ y-z) 0 ∧
        (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (max (ψ y) (φ y)-v) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ y-u) 0) ∧
        (tstar < y.2 → ((j+1:ℕ):ℝ)*max (φ y-z) 0 = 0)) ∧
      (∃ (U₀ Z₀ V₀ : PParabolic.Space n × ℝ → ℝ) (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S U₀ GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S Z₀ GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S V₀ GV ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z₀ y) 0) 0)*η.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
          (∀ y ∈ tsupport η.val, tstar < y.2) →
          (∫ y, -(V₀ y-U₀ y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b S) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
          (∀ y, 0 ≤ η.val y) → (∀ y ∈ tsupport η.val, tstar < y.2) →
          Integrable (fun y : PParabolic.Space n × ℝ =>
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
          (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S,
            -((PParabolic.euclideanBall L).indicator (fun x => V₀ (x,y.2)) y.1 -
              (PParabolic.euclideanBall L).indicator (fun x => U₀ (x,y.2)) y.1)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
            inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GV (x,y.2)) y.1) -
              PParabolic.Equation.pFlux p ((PParabolic.euclideanBall L).indicator (fun x => GU (x,y.2)) y.1))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)) ≤ 0) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S),
      (∀ y, 0 ≤ η.val y) →
      ∃ (L' : ℝ) (hLL' : L ≤ L'), tsupport η.val ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b S ∧
      ∃ (U' Z' V' : PParabolic.Space n × ℝ → ℝ) (GU' GZ' GV' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S U' GU' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S Z' GZ' ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L') b S V' GV' ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => U' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Z' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ) ∧
          (fun x => V' (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
            ((v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')).interior t : PParabolic.Space n → ℝ)) ∧
        (let H := fun y => -(V' y-U' y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV' y)-PParabolic.Equation.pFlux p (GU' y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
         let F := fun y => (((j+1:ℕ):ℝ)*max (φ y-max (Z' y) 0) 0)*η.val y
         Integrable H (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
         Integrable F (volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioo b S)) ∧
         (∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S, H y) ≤
           ∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo b S, F y))) ∧
      (∀ (L' : ℝ) (hLL' : L ≤ L'),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (u.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
          (z.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL')) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L') (PParabolic.Analysis.isBounded_euclideanBall L')
          hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y)))
          (v.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx hLL'))) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,hpaths⟩ :=
    Wiener.Necessity.removal_whole_source_common_ball_pointwise_partial hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  have hsmax : tsupport (fun y => max (ψ y) (φ y)) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply (closure_minimal ?_ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))).trans
      (union_subset hsψS hsφS)
    exact (Function.support_max ψ φ).trans (union_subset_union subset_closure subset_closure)
  have hbmax (y : PParabolic.Space n × ℝ) : 0 ≤ max (ψ y) (φ y) ∧ max (ψ y) (φ y) ≤ a :=
    ⟨le_max_of_le_left (hψbounds y).1, max_le (hψbounds y).2 (hφbounds y).2⟩
  obtain ⟨Pψ,hψzero,hψglobal,hψconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Pφ,hφzero,hφglobal,hφconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Pmax,hmaxzero,hmaxglobal,hmaxconv⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn ⟨p,hp2⟩
    R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  obtain ⟨Cψ,hpinψ,hcohψ⟩ := Wiener.Necessity.removal_coherent_sequence_identifies_stabilized_paths
    hn p hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψ hψbounds hsψS
  obtain ⟨Cφ,hpinφ,hcohφ⟩ := Wiener.Necessity.removal_coherent_sequence_identifies_stabilized_paths
    hn p hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ φ hφ hφbounds hsφS
  obtain ⟨Cmax,hpinmax,hcohmax⟩ := Wiener.Necessity.removal_coherent_sequence_identifies_stabilized_paths
    hn p hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
  have heqψ : Cψ = Pψ := by
    funext y
    exact (hpinψ y.2 y le_rfl).trans (((hψglobal y.2).2 y le_rfl).symm)
  have heqφ : Cφ = Pφ := by
    funext y
    exact (hpinφ y.2 y le_rfl).trans (((hφglobal y.2).2 y le_rfl).symm)
  have heqmax : Cmax = Pmax := by
    funext y
    exact (hpinmax y.2 y le_rfl).trans (((hmaxglobal y.2).2 y le_rfl).symm)
  subst Cψ
  subst Cφ
  subst Cmax
  obtain ⟨uψ,huzeroψ,hpathsψ,hconvψ⟩ := hcohψ
  obtain ⟨uφ,huzeroφ,hpathsφ,hconvφ⟩ := hcohφ
  obtain ⟨umax,huzeromax,hpathsmax,hconvmax⟩ := hcohmax
  obtain ⟨_hpEψ,pathsψ,vψ,hsolψ,_hcompatψ,hrepψ,hindψ,hmatchψ⟩ := hpathsψ S
  obtain ⟨_hpEφ,pathsφ,vφ,hsolφ,_hcompatφ,hrepφ,hindφ,hmatchφ⟩ := hpathsφ S
  obtain ⟨_hpEmax,pathsmax,vmax,hsolmax,_hcompatmax,hrepmax,hindmax,hmatchmax⟩ := hpathsmax S
  have hcψ := And.intro huzeroψ (And.intro hpathsψ hconvψ)
  have hcφ := And.intro huzeroφ (And.intro hpathsφ hconvφ)
  have hcmax := And.intro huzeromax (And.intro hpathsmax hconvmax)
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,⟨hψzero,(fun H => (hψglobal H).2),hψconv⟩,
    ⟨hφzero,(fun H => (hφglobal H).2),hφconv⟩,⟨hmaxzero,(fun H => (hmaxglobal H).2),hmaxconv⟩,
    hcψ,hcφ,hcmax,?_⟩
  obtain ⟨L,hL,hRL,hprop,hj⟩ := hpaths
  refine ⟨L,hL,hRL,hprop,?_⟩
  intro j
  obtain ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,hweak,hext⟩ := hj j
  obtain ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced⟩ := hweak
  have hglobal := Wiener.Necessity.removal_stabilized_global_unforced_test_integrable hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v U₀ Z₀ V₀ GU GV hEU hEV hshare hext
  have hforcedGlobal := Wiener.Necessity.removal_stabilized_global_forced_test hn p hp2 L b S a tstar
    hL (hbt₁.trans (ht₁t₂.trans_lt ht₂S)) ha ψ φ hψ hφ hψbounds hφbounds hend j
    hpE u z v hext
  have hmatchU := hmatchψ ht₂S L hL j u (fun K hLK => (hext K hLK).1)
  have hmatchZ := hmatchφ ht₂S L hL j z (fun K hLK => (hext K hLK).2.1)
  have hmatchV := hmatchmax ht₂S L hL j v (fun K hLK => (hext K hLK).2.2)
  refine ⟨hpE,u,z,v,U,Z,V,hu,hz,hv,hUc,hZc,hVc,hsec,hpt,
    ⟨pathsψ,pathsφ,pathsmax,vψ,vφ,vmax,hsolψ,hsolφ,hsolmax,hrepψ,hrepφ,hrepmax,
      hindψ,hindφ,hindmax,hmatchU,hmatchZ,hmatchV⟩,?_,
    ⟨U₀,Z₀,V₀,GU,GZ,GV,hEU,hEZ,hEV,hshare,hforced,hunforced,hglobal,hforcedGlobal⟩,hext⟩
  have hbS : b < S := hbt₁.trans (ht₁t₂.trans_lt ht₂S)
  let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S t₂ + 1) + 3
  have hSM : S ≤ max S t₂ + 1 := by linarith [le_max_left S t₂]
  have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha.le hSM
  have hMstable : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < M := by dsimp [M]; linarith
  have hsubM : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) M) b S ⊆ closure (PParabolic.euclideanBall M) ×ˢ Icc b S := by
    intro y hy
    exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
  have hEqU := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R L M a b t₁ t₂ S
    hR hbt₁ ht₁t₂ ht₂S hprop hMstable ψ hψ hψbounds hsψS j hpE u (pathsψ j S hbS)
    hu (hsolψ j S hbS) U (vψ j) hUc ((hrepψ j S hbS).1.mono hsubM)
    (hsec.mono fun _ h => h.1) (hrepψ j S hbS).2
  have hEqZ := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R L M a b t₁ t₂ S
    hR hbt₁ ht₁t₂ ht₂S hprop hMstable φ hφ hφbounds hsφS j hpE z (pathsφ j S hbS)
    hz (hsolφ j S hbS) Z (vφ j) hZc ((hrepφ j S hbS).1.mono hsubM)
    (hsec.mono fun _ h => h.2.1) (hrepφ j S hbS).2
  have hEqV := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R L M a b t₁ t₂ S
    hR hbt₁ ht₁t₂ ht₂S hprop hMstable (fun y => max (ψ y) (φ y)) (hψ.max hφ) hbmax hsmax
    j hpE v (pathsmax j S hbS) hv (hsolmax j S hbS) V (vmax j) hVc
    ((hrepmax j S hbS).1.mono hsubM) (hsec.mono fun _ h => h.2.2) (hrepmax j S hbS).2
  intro y hy
  have hIdU := (hindψ j y hy.2).trans (hEqU y hy).symm
  have hIdZ := (hindφ j y hy.2).trans (hEqZ y hy).symm
  have hIdV := (hindmax j y hy.2).trans (hEqV y hy).symm
  refine ⟨hIdU,hIdZ,hIdV,?_⟩
  by_cases hyL : y.1 ∈ PParabolic.euclideanBall L
  · have hyQ : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S := ⟨hyL,hy.2⟩
    have hp := hpt y hyQ
    simp only [Set.indicator_of_mem hyL]
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2,?_⟩
    intro ht
    rw [hend y ht]
    have hz : 0 ≤ Z y := hp.2.1.1
    simp [hz]
  · have hψnot : y ∉ tsupport ψ := by
      intro hm
      exact hyL (lt_trans (hsψS hm).1 hRL)
    have hφnot : y ∉ tsupport φ := by
      intro hm
      exact hyL (lt_trans (hsφS hm).1 hRL)
    have hψzero' : ψ y = 0 := image_eq_zero_of_notMem_tsupport hψnot
    have hφzero' : φ y = 0 := image_eq_zero_of_notMem_tsupport hφnot
    simp [hyL,hψzero',hφzero',ha.le]





end Wiener.Necessity
