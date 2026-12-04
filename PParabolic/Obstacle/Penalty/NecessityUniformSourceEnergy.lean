/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Sufficiency.UniformBounds
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.Penalty

/-- The source Step 4 conclusions for the original continuous necessity
obstacle: one compactly supported cutoff pair gives the source-mass identity
and a bound uniform in N; the actual finite-horizon energy packages and the
glued infinite-horizon gradient and value bounds are returned as well. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.necessity_continuous_penalty_step_four_uniform_bounds
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ((∃ (ξ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ PParabolic.euclideanBall R ∧ (∀ x, ξ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport ψ), ξ x = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo b c ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Prod.snd '' tsupport ψ), θ t = 1) ∧ 0 ≤ C ∧
      ∀ N : ℕ, ∀ (T : ℝ) (hcT : c < T),
        ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
        ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hcT) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) u z U G ∧
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
            0 ≤ U y ∧ U y ≤ a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
              (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_trans hbc hcT))‖ ^ 2 / 2 +
            (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
            a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U y * ξ y.1 * deriv θ y.2.val)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
            inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val)
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ∧
          (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) =
            -(∫ y, U y * ξ y.1 * deriv θ y.2.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) +
            ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T ∧
          (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ C) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ CP : ℝ, 0 ≤ CP ∧ ∀ N : ℕ,
      ∃ d : (T : ℝ) → (hT : b < T) →
        PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hp R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds N T hT,
      ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        U = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalValue d ∧ G = PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d ∧
        AEStronglyMeasurable U (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        MemLp U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        AEStronglyMeasurable G (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        MemLp G p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        ∫⁻ y, ‖G y‖ₑ ^ p.val ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
          ENNReal.ofReal (a*C) ∧
        eLpNorm U p.q (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤
          ENNReal.ofReal CP * ENNReal.ofReal ((a*C) ^ p.val⁻¹) ∧
        ∀ (T : ℝ) (hT : b < T),
        ‖(d T hT).u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
          (∫ t, ∫ x, ‖(d T hT).G (x,t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - (d T hT).U y) 0
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T))
    ) ∧
    ∃ hpN : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ u : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        hpN = hp ∧
        (∀ N T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpN hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u N T hT)) ∧
        (∀ N T (hT : b < T) (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpN hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v →
          v = u N T hT) ∧
        (∀ N T, c < T →
          ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
            (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
              0 ≤ U y ∧ U y ≤ a ∧
                PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
                  (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
            ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
              (y.1,y.2.val) ∉ tsupport ψ →
                (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 = 0) := by
  have hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left (by positivity) hden (by linarith)
    exact hfrac.trans hpc
  have hstep := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_step_four_uniform_bounds n hn p hp R hR b c hbc
    a ha ψ hψ hcψ hsψ hψbounds
  obtain ⟨hpN,u,_U,hNCP4sol,hNCP4unique,hNCP4compat,hNCP4global,
    hNCP4bounds,hNCP4prefix,hNCP4off,hNCP4order,hNCP4pen⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation n hn p hpc R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds
  have hsourceSupport : ∀ N T (hT : c < T),
      ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
          0 ≤ U y ∧ U y ≤ a ∧
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (U y) =
              (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) ∧
        ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
          (y.1,y.2.val) ∉ tsupport ψ →
            (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0 = 0 := by
    intro N T hT
    obtain ⟨ξ,θ,C,hξ,hcξ,hsξ,hξ01,hξone,hθ,hcθ,hsθ,hθ01,hθone,hC,hdata⟩ := hstep.1
    obtain ⟨uT,zT,dT,U,G,hsol,hw,hrep,hclip,hfi,henergy,hUtest,hGtest,hmassId,hmass⟩ :=
      hdata N T hT
    refine ⟨U,hclip,?_⟩
    filter_upwards [hclip] with y hy
    intro hnot
    have hψzero : ψ (y.1,y.2.val) = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    rw [hψzero]
    have hmax : max (0 - U y) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hy.1)
    rw [hmax]
    simp
  exact ⟨hp,hstep,hpN,u,Subsingleton.elim hpN hp,hNCP4sol,hNCP4unique,hsourceSupport⟩

end Wiener.Evolution.Penalty
end
