/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.BallPenaltyLimits
public import PParabolic.Boundary.Necessity.RemovalWholePenaltyLimit
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal CompactlySupported
/-- The continuous-potential passage in both source reference cases. -/
private theorem removal_penalty_limits_both_reference_cases :
  (∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (R : ℝ) (_hR : 0 < R) (b c a : ℝ) (_hbc : b < c) (_ha : 0 ≤ a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
    (_hcψ : HasCompactSupport ψ) (_hcφ : HasCompactSupport φ)
    (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (_hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (_hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (_hφbounds : ∀ z, 0 ≤ φ z ∧ φ z ≤ a),
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let Good := fun ξ : PParabolic.Space n × ℝ → ℝ =>
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        (∀ j T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
            (paths j T hT)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun j z => u j z) U atTop K) ∧
        (∀ z ∈ Ω,
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) z =
            (U z : EReal)) ∧
        (∀ j T (hT : b < T) (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
          (w : PParabolic.Space n × ℝ → ℝ),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) v →
          ContinuousOn w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) →
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (v.interior t : PParabolic.Space n → ℝ)) →
          EqOn (u j) w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    Good ψ ∧ Good φ ∧ Good (fun z => max (ψ z) (φ z))) ∧
  (∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp2 : 2 < p.val)
    (b T a tstar : ℝ) (_hbT : b < T) (_ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
    (_hcψ : HasCompactSupport ψ) (_hcφ : HasCompactSupport φ)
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
    (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
      TendstoUniformlyOn uψ Pψ atTop K ∧
      TendstoUniformlyOn uφ Pφ atTop K ∧
      TendstoUniformlyOn umax Pmax atTop K)) := by
  constructor
  · intro n hn p hp R hR b c a hbc ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds
    obtain ⟨⟨hpE₁,paths₁,u₁,U₁,hevo₁,hrep₁,hlim₁,hpin₁⟩,
      ⟨hpE₂,paths₂,u₂,U₂,hevo₂,hrep₂,hlim₂,hpin₂⟩,
      ⟨hpE₃,paths₃,u₃,U₃,hevo₃,hrep₃,hlim₃,hpin₃⟩⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_ball_three_potential_limits hn p hp R hR b c a hbc ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds
    have hmax : Continuous (fun z => max (ψ z) (φ z)) := hψ.max hφ
    have hmaxbounds : ∀ z, 0 ≤ max (ψ z) (φ z) ∧ max (ψ z) (φ z) ≤ a := by
      intro z; exact ⟨le_trans (hψbounds z).1 (le_max_left _ _),max_le (hψbounds z).2 (hφbounds z).2⟩
    refine ⟨⟨hpE₁,paths₁,u₁,U₁,hevo₁,hrep₁,hlim₁,hpin₁,?_⟩,
      ⟨hpE₂,paths₂,u₂,U₂,hevo₂,hrep₂,hlim₂,hpin₂,?_⟩,
      ⟨hpE₃,paths₃,u₃,U₃,hevo₃,hrep₃,hlim₃,hpin₃,?_⟩⟩
    · intro j T hT v w hv hw hwrep
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
        intro z hz
        exact ⟨subset_closure hz.1,le_of_lt hz.2.1,le_of_lt hz.2.2⟩
      exact PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE₁ (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hT ha ψ hψ hψbounds
        (j+1) (paths₁ j T hT) v (u₁ j) w (hevo₁ j T hT) hv
        ((hrep₁ j T hT).1.mono hsub) hw (hrep₁ j T hT).2 hwrep
    · intro j T hT v w hv hw hwrep
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
        intro z hz
        exact ⟨subset_closure hz.1,le_of_lt hz.2.1,le_of_lt hz.2.2⟩
      exact PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE₂ (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hT ha φ hφ hφbounds
        (j+1) (paths₂ j T hT) v (u₂ j) w (hevo₂ j T hT) hv
        ((hrep₂ j T hT).1.mono hsub) hw (hrep₂ j T hT).2 hwrep
    · intro j T hT v w hv hw hwrep
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
        intro z hz
        exact ⟨subset_closure hz.1,le_of_lt hz.2.1,le_of_lt hz.2.2⟩
      exact PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE₃ (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hT ha (fun z => max (ψ z) (φ z)) hmax hmaxbounds
        (j+1) (paths₃ j T hT) v (u₃ j) w (hevo₃ j T hT) hv
        ((hrep₃ j T hT).1.mono hsub) hw (hrep₃ j T hT).2 hwrep
  · intro n hn p hp b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
    exact PParabolic.Boundary.Internal.Necessity.removal_whole_space_penalty_limit_source hn p hp b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
end Wiener.Necessity
