/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalWholePenaltyConstruction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal CompactlySupported
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_whole_space_penalty_limit_source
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
      TendstoUniformlyOn umax Pmax atTop K) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,_⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_whole_source_coherent_pointwise_penalty_construction hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,?_⟩
  intro K hK hKsub
  exact ⟨hCψ.2.2 K hK hKsub,hCφ.2.2 K hK hKsub,hCmax.2.2 K hK hKsub⟩
end Wiener.Necessity
