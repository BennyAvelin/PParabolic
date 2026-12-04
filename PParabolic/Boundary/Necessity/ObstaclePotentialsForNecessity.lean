/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenalization
import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
open scoped Topology ENNReal NNReal

/-- The necessity narrative's continuous-obstacle potential and penalty input,
with the singular-range Lipschitz hypothesis derived from its smooth finite maximum. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_obstacle_potentials_narrative_use_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψQ : ContinuousOn ψ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c))
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψboundsQ : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c,
      0 ≤ ψ z ∧ ψ z ≤ a)
    (hfinite : p.val < 2 → ∃ (I : Finset ℕ) (hI : I.Nonempty)
      (ψi : ℕ → PParabolic.Space n × ℝ → ℝ), ψ = I.sup' hI ψi ∧
        ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i)) :
    ∃ hψ : Continuous ψ,
    ∃ hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a,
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
      ((∀ j T (hT : b < T),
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
            (z.2 = b ∨ z.1 ∉ PParabolic.euclideanBall R) → u j z = 0))) ∧
      (∃ P : PParabolic.Space n × ℝ → ℝ,
        (ContinuousOn P (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      PParabolic.IsWeakSupersolution p Ω P ∧
      (∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a ∧ ψ z ≤ P z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), P (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Ici b, P (x,t) = 0) ∧
      (∀ T : ℝ, b < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
              fun x => P (x,t)) ∧
      PParabolic.IsWeakSolution p (Ω ∩ {z | ψ z < P z}) P ∧
      PParabolic.IsWeakSolution p (Ω \ tsupport ψ) P ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (P z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, ∀ z ∈ Ω, (P z : EReal) ≤ v z) ∧
      (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z = (P z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z = (P z : EReal)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Ioo b (b+ε), P (x,t) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ PParabolic.euclideanBall R, R-δ < PParabolic.spatialLength x →
          ∀ t : ℝ, b < t → |P (x,t)| < ε)) ∧
        (∀ z ∈ Ω, U z = P z) ∧
        (∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Q),
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ z) =
          ∫ z, ((j+1:ℕ):ℝ) * max (ψ z - u j z) 0 * φ.val z
            ∂volume.restrict Q)) := by
  have hQopen : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hψ : Continuous ψ := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    · exact (hψQ z hz).continuousAt (hQopen.mem_nhds hz)
    · have hznot : z ∉ tsupport ψ := fun hs => hz (hsψ hs)
      have hev : ψ =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hznot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact continuousAt_const.congr_of_eventuallyEq hev
  have hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a := by
    intro z
    by_cases hz : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    · exact hψboundsQ z hz
    · have hznot : z ∉ tsupport ψ := fun hs => hz (hsψ hs)
      rw [image_eq_zero_of_notMem_tsupport hznot]
      exact ⟨le_rfl, ha⟩
  refine ⟨hψ, hψbounds, ?_⟩
  have hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)) := by
    intro hp2
    obtain ⟨I, hI, ψi, hψeq, hψi⟩ := hfinite hp2
    have hLip : ∃ K : NNReal, LipschitzWith K ψ := by
      rw [hψeq]
      refine Finset.sup'_induction hI ψi
        (p := fun f : PParabolic.Space n × ℝ → ℝ => ∃ K : NNReal, LipschitzWith K f) ?_ ?_
      · intro f ⟨K, hf⟩ g ⟨L, hg⟩
        exact ⟨max K L, hf.max hg⟩
      · intro i hi
        have h1 : ContDiff ℝ 1 (ψi i) := (hψi i hi).1.of_le (by simp)
        exact ContDiff.lipschitzWith_of_hasCompactSupport (n := 1)
          (hψi i hi).2 h1 one_ne_zero
    obtain ⟨K, hK⟩ := hLip
    refine ⟨K, ?_⟩
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
      hK.dist_le_mul (x,t) (y,t)
  have hsΩ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    exact ⟨(hsψ hz).1, (hsψ hz).2.1⟩
  obtain ⟨hpE, paths, u, f, U, G, H, μ, ν, B, C, hAll⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p hpRange R hR b c a
      hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  obtain ⟨P, hP⟩ := PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source
    hn p hpRange R b a hR ha ψ hψ hcψ hsΩ hψbounds
  refine ⟨hpE, paths, u, f, U, G, H, μ, ν, B, C, hAll, P, hP, ?_, ?_⟩
  · intro z hz
    have hUident : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        f z = U z ∧ 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z =
            (U z : EReal) := by
      rcases hAll with ⟨_, _, _, _, _, _, _, _, _, hident, _⟩
      exact hident
    have hPred : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z =
          (P z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z =
            (P z : EReal) := by
      rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, hred, _⟩
      exact hred
    apply EReal.coe_injective
    exact (hUident z hz).2.2.2.2.symm.trans (hPred z hz).2
  · intro j φ
    rcases hAll with ⟨_hsol, _huniq, _hcont, _hrep, _hbounds, _hmono, _hf,
      _huniform, _hUcont, _hUident, _hUbal, _hzero, _hoff, _hB, _hBbound,
      _hfweak, hSeq, _hrest⟩
    exact ((hSeq j).2.1 φ).trans (((hSeq j).2.2 φ).symm)

end Wiener.Necessity
