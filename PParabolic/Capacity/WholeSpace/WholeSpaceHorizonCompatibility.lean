/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Wiener.Evolution Wiener.Comparison
open scoped ENNReal Topology

namespace Wiener.Necessity

/-- The finite-horizon penalized paths on the chosen ball determine the same
continuous-obstacle potential through every larger horizon; the limit equals
the reduction on the continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_obstacle_horizon_compatibility_source {n : ℕ}
    (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L a b t₁ t₂ S₁ S₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hbt : b < S₁) (hS₁S₂ : S₁ ≤ S₂) (hS₂T : S₂ ≤ T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ (P : ℕ → (S : ℝ) → b < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S)
      (P₀ : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T)
      (U : PParabolic.Space n × ℝ → ℝ),
      (∀ j S hS,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
          hS 0
          (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0))
          (P j S hS)) ∧
      (∀ j, P j T (hbt.trans_le (le_trans hS₁S₂ hS₂T)) = P₀ j) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
        P j S₁ hbt t =
          P j S₂ (hbt.trans_le hS₁S₂)
            ⟨t.val, t.property.1, le_trans t.property.2 hS₁S₂⟩) ∧
      ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (U z : EReal) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  have ha : 0 ≤ a := (hψb (0, 0)).1.trans (hψb (0, 0)).2
  have hbT : b < T := lt_of_lt_of_le hbt (le_trans hS₁S₂ hS₂T)
  have hRbound := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower
    p.val p.property R a b T ha hbT.le
  have hRL : R < L := by linarith
  have hLpos : 0 < L := hR.trans hRL
  have hstab := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn p R L L a b t₁ t₂ T
    hR hbt₁ ht₁t₂ ht₂T hL le_rfl ψ hψc hψb hψs
  have hlimit := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L L a b t₁ t₂ T
    hR hbt₁ ht₁t₂ ht₂T hL le_rfl ψ hψc hψb hψs
  obtain ⟨hpE, P₀, _Q₀, _u, _v, U, _V, hlimitRest⟩ := hlimit
  have hlimitSol := hlimitRest.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hred, _, _, _, _, _⟩ := hlimitRest
  have hstableFamilies (j : ℕ) :
      ∃ Pj : (S : ℝ) → b < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
      ∃ Qj : (S : ℝ) → b < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
          (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)) (Pj S hS)) ∧
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
          (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)) (Qj S hS)) ∧
        (∀ S hS (P' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L)
            (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
            (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)) P' →
          P' = Pj S hS) ∧
        (∀ S hS (Q' : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L)
            (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property) hS 0
            (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)) Q' →
          Q' = Qj S hS) ∧
        (∀ S T' (hS : b < S) (hT' : b < T') (hST : S ≤ T')
          (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S),
          Pj S hS t = Pj T' hT' ⟨t.val,t.property.1,le_trans t.property.2 hST⟩) ∧
        (∀ S T' (hS : b < S) (hT' : b < T') (hST : S ≤ T')
          (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S),
          Qj S hS t = Qj T' hT' ⟨t.val,t.property.1,le_trans t.property.2 hST⟩) := by
    have hN : 0 ≤ (((j+1 : ℕ) : ℝ)) := by positivity
    exact hstab.1 (((j+1 : ℕ) : ℝ)) hN
  choose P _Q hP _hQ hPuniq _hQuniq _hPcompat _hQcompat using hstableFamilies
  refine ⟨P, P₀, U, ?_, ?_, ?_, ?_⟩
  · intro j S hS
    exact hP j S hS
  · intro j
    have hproof : hpE =
        PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property :=
      Subsingleton.elim _ _
    have hreaction :
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ :
          PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) =
          (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)) := by
      funext x t s
      rfl
    have hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L)
        (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
        (hbt.trans_le (le_trans hS₁S₂ hS₂T)) 0
        (fun x t s => (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)) (P₀ j) := by
      have h := hlimitSol j
      rw [hproof, hreaction] at h
      exact h
    exact (hPuniq j T (hbt.trans_le (le_trans hS₁S₂ hS₂T)) (P₀ j) hsource).symm
  · intro j t
    let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b S₂ → ℝ → ℝ := fun x t s =>
      (((j+1 : ℕ) : ℝ) * max (ψ (x,t.val)-max s 0) 0)
    have hgEq : PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ = g := by
      funext x t s
      rfl
    have hbound : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
        (D := D) (b := b) (T := S₂) (((j+1 : ℕ) : ℝ) * a) g := by
      rw [← hgEq]
      exact PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
        (D := D) (b := b) (T := S₂) (j+1) a ha ψ hψc hψb
    have hsrc₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L)
        (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
        hbt 0
        (fun x t s => g x ⟨t.val, t.property.1,
          lt_of_lt_of_le t.property.2 hS₁S₂⟩ s) (P j S₁ hbt) := by
      simpa [g] using hP j S₁ hbt
    have hbS₂ : b < S₂ := hbt.trans_le hS₁S₂
    have hsrc₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L)
        (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
        hbS₂ 0 g (P j S₂ hbS₂) := by
      simpa [g] using hP j S₂ hbS₂
    exact PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
      n hn p.val (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.degenerate_energy_embedding n p.val p.property)
      D (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hLpos)
      b S₁ S₂ hbt hS₁S₂ (((j+1 : ℕ) : ℝ) * a) g hbound 0
      (P j S₁ hbt) (P j S₂ hbS₂) hsrc₁ hsrc₂ t
  · intro z hz
    exact (hred z hz).1

end Wiener.Necessity
