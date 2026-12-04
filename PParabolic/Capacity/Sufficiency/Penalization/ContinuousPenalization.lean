/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenalization
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency
namespace Wiener.Sufficiency.Penalization
end Wiener.Sufficiency.Penalization

public section
noncomputable section
namespace Wiener.Sufficiency.Penalization
open Set MeasureTheory Filter Wiener
open Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal

/-- The sufficiency continuous-obstacle penalization estimate for the same
source data. -/
theorem _root_.PParabolic.Capacity.Internal.Sufficiency.Penalization.suff_penalization_parent_complete
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ f U : PParabolic.Space n × ℝ → ℝ,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ μ : Measure Q, ∃ ν : ℕ → Measure Q,
    ∃ B C : ℝ,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
          (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w →
        w = paths j T hT) ∧
      (∀ j, ContinuousOn (u j) Ω) ∧
      (∀ j T (hT : b < T),
        ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j z, z ∈ Ω → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, Monotone (fun j => u j z)) ∧
      f = (fun z => sSup (range (fun j => u j z))) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j z => u j z) f atTop K) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      (∀ z ∈ Ω,
        f z = U z ∧ 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z ∧
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          (U z : EReal)) ∧
      (∀ z ∈ Q, PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
      (∀ j T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        (∀ x s, s ∈ Icc b t.val → ψ (x,s) = 0) → paths j T hT t = 0) ∧
      (∀ j z, z ∈ Ω → z ∉ tsupport ψ →
        ((j+1:ℕ):ℝ) * max (ψ z - u j z) 0 = 0) ∧
      0 ≤ B ∧
      (∀ j, ((j+1:ℕ):ℝ) *
        (∫ z, max (ψ z - u j z) 0 ∂volume.restrict Q) ≤ B) ∧
      (PParabolic.IsWeakSupersolution p Q f ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
            ∫ z : Q, φ.val z.val ∂μ)) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u j) (G j) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
            ∫ z : Q, φ.val z.val ∂(ν j)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z
            ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂(ν j))) ∧
      (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
      μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Tendsto (fun j => ∫ z : Q, φ.val z.val ∂(ν j)) atTop
          (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ j, ENNReal.ofReal (∫ z,
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q) = (ν j) Set.univ) ∧
      Tendsto (fun j => ENNReal.ofReal (∫ z,
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q)) atTop
        (𝓝 (μ {z : Q | z.val ∈ tsupport ψ})) ∧
      Tendsto (fun j => ∫ z,
        ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 ∂volume.restrict Q) atTop
        (𝓝 ((μ {z : Q | z.val ∈ tsupport ψ}).toReal)) ∧
      0 ≤ C ∧
      (∀ j, ∃ d : (T : ℝ) → (hT : b < T) →
        PParabolic.Obstacle.Internal.Evolution.Penalty.SourcePenaltyFiniteData hn p hpE R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
          (j+1) T hT,
        (∀ T (hT : b < T), (d T hT).u = paths j T hT) ∧
        MemLp (PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d) p.q
          (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
        ∫⁻ y, ‖PParabolic.Obstacle.Internal.Evolution.Penalty.sourcePenaltyGlobalGradient d y‖ₑ ^ p.val
          ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C)) ∧
      (∃ pathsG : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ μΩ : Measure Ω, ∃ νΩ : ℕ → Measure Ω,
          (∀ j T (hT : b < T), pathsG (j+1) T hT = paths j T hT) ∧
          (∀ j, IsLocallyFiniteMeasure (νΩ j) ∧ Measure.Regular (νΩ j)) ∧
          IsLocallyFiniteMeasure μΩ ∧ Measure.Regular μΩ ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z) =
              ∫ z : Ω, φ.val z.val ∂νΩ j) ∧
          (∀ j t (ht : b < t),
            ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b t w J ∧
              PParabolic.IsWeakSupersolutionWith p
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t) w J ∧
              (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
                (fun x => w (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                  ((pathsG (j+1) t ht).interior s : PParabolic.Space n → ℝ)) ∧
              ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t),
                (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ z
                  ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b t)) =
                  ∫ z : Ω, φ.val z.val ∂νΩ j) ∧
          (∀ T (hct : c < T),
            ∃ w : ℕ → PParabolic.Space n × ℝ → ℝ,
            ∃ J : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            ∃ Ht : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            ∃ μt : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            ∃ νt : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
              (∀ j, PParabolic.IsWeakSupersolutionWith p
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (w j) (J j)) ∧
              (∀ j, ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
                (fun x => w j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                  ((pathsG (j+1) T (lt_trans hbc hct)).interior s : PParabolic.Space n → ℝ)) ∧
              PParabolic.IsWeakSupersolutionWith p
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
                (fun z => sSup (range (fun j => w j z))) Ht ∧
              (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
                sSup (range (fun j => w j z)) = U z) ∧
              (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
                (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                  (fun z => sSup (range (fun j => w j z))) Ht φ z
                  ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) =
                  ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, φ.val z.val ∂μt) ∧
              (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
                (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, φ.val z.val ∂μt) =
                  ∫ z : Ω, φ.val z.val ∂μΩ) ∧
              (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
                (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, φ.val z.val ∂νt j) =
                  ∫ z : Ω, φ.val z.val ∂νΩ j)) ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂νΩ j) atTop
              (𝓝 (∫ z : Ω, φ.val z.val ∂μΩ))) ∧
      (∃ pathsB : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ uB : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j T (hT : b < T),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
              (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
              (pathsB j T hT)) ∧
          (∀ j T (hT : b < T),
            ContinuousOn (uB j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
              (fun x => uB j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsB j T hT) t : PParabolic.Space n → ℝ))) ∧
          (∀ j T (_hT : b < T) z,
            z ∈ closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) →
            (z.2 = b ∨ z.1 ∉ PParabolic.euclideanBall R) → uB j z = 0) ∧
          (∀ j T (hT : b < T), pathsB j T hT = paths j T hT) ∧
          (∀ j T (_hT : b < T),
            uB j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)]
              u j) ∧
          (∀ j T (_hT : b < T) z,
            z ∈ closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) →
            (z.2 = b ∨ z.1 ∉ PParabolic.euclideanBall R) → u j z = 0))  := by
  exact PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ

end Wiener.Sufficiency.Penalization
end
