/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.ContinuousPenaltyEnergyDini
public import PParabolic.Obstacle.Penalty.NecessityUniformSourceEnergy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal NNReal

private theorem pnp1b_ae_cylinder_eq_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w (x,t.val)) :
    v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm
    (hs.mono fun _ hs => hs.mono fun _ hx => hx.le)
  have hprod' := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => w (y.1,y.2.val)) (fun y => v (y.1,y.2.val)) hwm hvm
    (hs.mono fun _ hs => hs.mono fun _ hx => hx.ge)
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
    filter_upwards [hprod,hprod'] with y hy hy'
    exact le_antisymm hy hy')

/-- The continuous-obstacle penalty sequence, its obstacle potential and Riesz
measure limit, and the uniform source and energy estimates. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete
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
            (z.2 = b ∨ z.1 ∉ PParabolic.euclideanBall R) → u j z = 0)) := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hpRange with h | h
    · exact h.1
    · have hn0 : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 0 < n by omega)
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcritical : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        apply (div_lt_iff₀ hden).2
        nlinarith
      exact hcritical.trans h
  obtain ⟨u,f,hcont,hfeq,hbounds,hmono,_hcanonical,_hmajorant,U,hUcont,hUF,hLower,
      hDini,_hTrace,hRest⟩ := PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_obstacle_identification_source
    hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
  rcases hRest with ⟨B,hB,hSourceBound,_hScaleInt,_hIntScale,_hDefectLimit,hMeasures⟩
  rcases hMeasures with ⟨_v,G,H,μ,ν,_hvEq,_hvSup,hweak,hHGrad,hMuRep,_hMuUnique,
      hSeqGrad,hNuRep,hReaction,hNuSupport,hMuSupport,hWeakConv,_hMuOutside,
      hNuMass,_hMuSupportMass,hSourceEq,hSourceENNConv,_hCutoff,_hOutsideTests,
      hSourceRealConv,hSourceSequence⟩
  rcases hSourceSequence with ⟨hpD,pathsD,hsolD,hrepD⟩
  obtain ⟨hpC,pathsC,_curve,hsolC,huniqC,_compat,_curveCont,_pathBounds,hzero,
      _off,_order,_penalty⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
    n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  obtain ⟨hpS,hcutAndGlobal,_sourcePaths⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.necessity_continuous_penalty_step_four_uniform_bounds
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  rcases hcutAndGlobal with ⟨_cut,hglobal⟩
  rcases hglobal with ⟨C,hC,_CP,_hCP,hForN⟩
  have hDiniPath (j : ℕ) (T : ℝ) (hT : b < T) :
      pathsD j T hT = pathsC (j+1) T hT := by
    have hproof : hpD = hpC := Subsingleton.elim _ _
    cases hproof
    exact huniqC (j+1) T hT (pathsD j T hT) (hsolD j T hT)
  let paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b := fun j => pathsC (j+1)
  let T0 : ℝ := c + 1
  have hbT0 : b < T0 := by dsimp [T0]; linarith
  have hcT0 : c < T0 := by dsimp [T0]; linarith
  let Q0 : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T0
  obtain ⟨hpG,pathsG,hsolG,hcompatG,v,Gg,Hg,μQG,νQG,μΩ,νΩ,
      hrawG,hshareG,hboundG,hmonoG,hlimG,hHG,hμQlocG,hμQregG,hνQregG,
      hμQrepG,hνQrepG,hνsuppG,hμsuppG,hμΩlocG,hμΩregG,hνΩregG,
      hμmapG,hνmapG,hpairAllG,hsourceΩG,hlimitsAllG,hglobalLimG⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_global_measure_convergence
      n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  have hPathG (j : ℕ) (T : ℝ) (hT : b < T) :
      pathsG (j+1) T hT = paths j T hT := by
    have hpEq : hpG = hpC := Subsingleton.elim _ _
    cases hpEq
    exact huniqC (j+1) T hT (pathsG (j+1) T hT) (hsolG (j+1) T hT)
  have hVsections (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T0,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        fun x => u j (x,t.val) := by
    filter_upwards [hshareG j,(hrepD j T0 hbT0).2] with t hv hu
    have hfirst :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsG (j+1) T0 hbT0) t : PParabolic.Space n → ℝ) =
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T0 hbT0) t : PParabolic.Space n → ℝ) :=
      congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T0 =>
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ))
        (hPathG j T0 hbT0)
    have hsecond :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T0 hbT0) t : PParabolic.Space n → ℝ) =
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsD j T0 hbT0) t : PParabolic.Space n → ℝ) :=
      congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T0 =>
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ))
        (hDiniPath j T0 hbT0).symm
    filter_upwards [hv,hu] with x hvx hux
    exact hvx.trans ((congrFun hfirst x).trans ((congrFun hsecond x).trans hux.symm))
  have hVeqU (j : ℕ) : v j =ᵐ[volume.restrict Q0] u j := by
    have hQopen : IsOpen Q0 := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hQclosed : Q0 ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T0 := by
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hvMeas : AEStronglyMeasurable (v j) (volume.restrict Q0) :=
      (hrawG j).1.1
    have huMeas : AEStronglyMeasurable (u j) (volume.restrict Q0) :=
      ((hrepD j T0 hbT0).1.mono hQclosed).aestronglyMeasurable hQopen.measurableSet
    exact Wiener.Necessity.pnp1b_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T0 (v j) (u j)
      hvMeas huMeas (hVsections j)
  have hQ0open : IsOpen (Q0 : Set (PParabolic.Space n × ℝ)) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hΩopen : IsOpen
      (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b : Set (PParabolic.Space n × ℝ)) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hSupportQ0 : tsupport ψ ⊆ Q0 := by
    intro z hz
    have hz' := hsψ hz
    exact ⟨hz'.1,hz'.2.1,lt_trans hz'.2.2 hcT0⟩
  have hsourceActual (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z) =
        ∫ z : Ω, φ.val z.val ∂νΩ j := by
    have hEqVol : ∀ᵐ z ∂volume, z ∈ Q0 → v j z = u j z :=
      (ae_restrict_iff' hQ0open.measurableSet).mp (hVeqU j)
    have hSourceAE :
        (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z) =ᵐ[
          volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)]
        (fun z => ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * φ.val z) := by
      apply (ae_restrict_iff' hΩopen.measurableSet).mpr
      filter_upwards [hEqVol] with z hEq hzΩ
      by_cases hzQ : z ∈ Q0
      · have huv := (hbounds j z hzΩ).1
        rw [hEq hzQ, max_eq_left huv]
      · have hnot : z ∉ tsupport ψ := fun hs => hzQ (hSupportQ0 hs)
        have hψ0 := image_eq_zero_of_notMem_tsupport hnot
        have huv := (hbounds j z hzΩ).1
        have hvnonneg : 0 ≤ max (v j z) 0 := le_max_right _ _
        have hleft : max (ψ z-u j z) 0 = 0 := by
          rw [hψ0]
          exact max_eq_right (sub_nonpos.mpr huv)
        have hright : max (ψ z-max (v j z) 0) 0 = 0 := by
          rw [hψ0]
          exact max_eq_right (sub_nonpos.mpr hvnonneg)
        simp [hleft, hright]
    calc
      (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z) =
          ∫ z, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 * φ.val z
            ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b) := rfl
      _ = ∫ z, ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * φ.val z
            ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
        integral_congr_ae hSourceAE
      _ = ∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-max (v j z) 0) 0 * φ.val z := rfl
      _ = ∫ z : Ω, φ.val z.val ∂νΩ j := hsourceΩG j φ
  refine ⟨hpC,paths,u,f,U,G,H,μ,ν,B,C,?_,?_,hcont,?_,hbounds,hmono,hfeq,hDini,
    hUcont,?_,?_,?_,?_,hB,hSourceBound,?_,?_,hNuSupport,hMuSupport,hWeakConv,
    hNuMass,hSourceEq,hSourceENNConv,hSourceRealConv,hC,?_⟩
  · intro j T hT
    exact hsolC (j+1) T hT
  · intro j T hT w hw
    exact huniqC (j+1) T hT w hw
  · intro j T hT
    refine ⟨(hrepD j T hT).1, ?_⟩
    filter_upwards [(hrepD j T hT).2] with t ht
    simpa [paths, hDiniPath j T hT] using ht
  · intro z hz
    rcases hUF z hz with ⟨hfU,h0,haU,hψU⟩
    exact ⟨hfU,h0,haU,hψU,hLower z hz⟩
  · intro z hz
    have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := ⟨hz.1,hz.2.1⟩
    simpa [PParabolic.balayage] using hLower z hzΩ
  · intro j T hT t hψzero
    simpa [paths] using hzero (j+1) T hT t hψzero
  · intro j z hzΩ hnot
    have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hnonneg := (hbounds j z hzΩ).1
    rw [hψ0, max_eq_right (sub_nonpos.mpr hnonneg)]
    simp
  · exact ⟨hweak,hHGrad,hMuRep⟩
  · intro j
    exact ⟨hSeqGrad j,hNuRep j,hReaction j⟩
  · refine ⟨?_,?_,?_⟩
    · intro j
      obtain ⟨d,Uglobal,Gglobal,_hUeq,hGeq,_hUMeas,_hUMem,_hGMeas,hGmem,
        hGbound,_hCPbound,_hFiniteEnergy⟩ := hForN (j+1)
      have hproof : hpS = hpC := Subsingleton.elim _ _
      cases hproof
      refine ⟨d,?_,?_,?_⟩
      · intro T hT
        exact huniqC (j+1) T hT (d T hT).u (d T hT).hsol
      · simpa [hGeq] using hGmem
      · simpa [hGeq] using hGbound
    · refine ⟨pathsG,μΩ,νΩ,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact hPathG
      · exact fun j => hνΩregG j
      · exact hμΩlocG
      · exact hμΩregG
      · exact hsourceActual
      · intro j t ht
        exact hpairAllG j t ht
      · intro T hct
        rcases hlimitsAllG T hct with
        ⟨w,J,Ht,μt,νt,hweakT,hsectionsT,hboundsT,hwlT,hrawLimitT,
          hμtLoc,hμtReg,hνtReg,hμtRep,hμtGlobal,hνtGlobal⟩
        have hsectionsU (j : ℕ) : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => w j (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            fun x => u j (x,s.val) := by
          filter_upwards [hsectionsT j,(hrepD j T (lt_trans hbc hct)).2] with s hw hu
          have hfirst :
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsG (j+1) T (lt_trans hbc hct)) s : PParabolic.Space n → ℝ) =
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T (lt_trans hbc hct)) s : PParabolic.Space n → ℝ) :=
          congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
            (PParabolic.FunctionSpaces.Evolution.HPath.interior P s : PParabolic.Space n → ℝ))
            (hPathG j T (lt_trans hbc hct))
          have hsecond :
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T (lt_trans hbc hct)) s : PParabolic.Space n → ℝ) =
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsD j T (lt_trans hbc hct)) s : PParabolic.Space n → ℝ) :=
          congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
            (PParabolic.FunctionSpaces.Evolution.HPath.interior P s : PParabolic.Space n → ℝ))
            (hDiniPath j T (lt_trans hbc hct)).symm
          filter_upwards [hw,hu] with x hwx hux
          exact hwx.trans ((congrFun hfirst x).trans ((congrFun hsecond x).trans hux.symm))
        have hseqAE (j : ℕ) :
          w j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)] u j := by
          let Qt : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
          have hQtopen : IsOpen Qt := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
          have hQtclosed : Qt ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
            intro z hz
            exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
          have hwMeas : AEStronglyMeasurable (w j) (volume.restrict Qt) := (hweakT j).1.1
          have huMeas : AEStronglyMeasurable (u j) (volume.restrict Qt) :=
            ((hrepD j T (lt_trans hbc hct)).1.mono hQtclosed).aestronglyMeasurable
              hQtopen.measurableSet
          exact Wiener.Necessity.pnp1b_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T (w j) (u j)
            hwMeas huMeas (hsectionsU j)
        have hAll : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          ∀ j, w j z = u j z := ae_all_iff.mpr hseqAE
        have hSupU : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          sSup (range (fun j => w j z)) = U z := by
          filter_upwards [hAll,ae_restrict_mem
            ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet] with z hEq hz
          have hrange : Set.range (fun j => w j z) = Set.range (fun j => u j z) := by
            ext x
            constructor
            · rintro ⟨j,rfl⟩
              exact ⟨j,(hEq j).symm⟩
            · rintro ⟨j,rfl⟩
              exact ⟨j,hEq j⟩
          rw [hrange]
          exact (congrFun hfeq z).symm.trans (hUF z ⟨hz.1,hz.2.1⟩).1
        exact ⟨w,J,Ht,μt,νt,hweakT,hsectionsT,hrawLimitT,hSupU,
          hμtRep,hμtGlobal,hνtGlobal⟩
      · exact hglobalLimG
    ·
      obtain ⟨hpB,pathsB,uB,hsolB,hglobalContB,hboundsB,hrepB,hboundaryB,_hparabolicB⟩ :=
        PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_actual_representatives_zero_boundary_source
          hn p hpRange R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds hKψ
      have hpEq : hpB = hpC := Subsingleton.elim _ _
      cases hpEq
      refine ⟨pathsB,uB,?_,?_,?_,?_,?_,?_⟩
      · intro j T hT
        exact hsolB j T hT
      · intro j T hT
        exact hrepB j T hT
      · exact hboundaryB
      · intro j T hT
        exact huniqC (j+1) T hT (pathsB j T hT) (hsolB j T hT)
      · intro j T hT
        let Qt : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
        have hQtopen : IsOpen Qt := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
        have hQtclosed : Qt ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
          intro z hz
          exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
        have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => uB j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              fun x => u j (x,t.val) := by
          filter_upwards [(hrepB j T hT).2,(hrepD j T hT).2] with t hb hu
          have hpath :
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsB j T hT) t : PParabolic.Space n → ℝ) =
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) :=
            congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
              (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ))
              (huniqC (j+1) T hT (pathsB j T hT) (hsolB j T hT))
          have hpathD :
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) =
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsD j T hT) t : PParabolic.Space n → ℝ) :=
            congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
              (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ))
              (hDiniPath j T hT).symm
          filter_upwards [hb,hu] with x hbx hux
          exact hbx.trans ((congrFun hpath x).trans ((congrFun hpathD x).trans hux.symm))
        have hBMeas : AEStronglyMeasurable (uB j) (volume.restrict Qt) :=
          ((hrepB j T hT).1.mono hQtclosed).aestronglyMeasurable hQtopen.measurableSet
        have hUMeas : AEStronglyMeasurable (u j) (volume.restrict Qt) :=
          ((hrepD j T hT).1.mono hQtclosed).aestronglyMeasurable hQtopen.measurableSet
        exact Wiener.Necessity.pnp1b_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T (uB j) (u j)
          hBMeas hUMeas hsections
      · intro j T hT z hzClosure hboundary
        let Qt : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
        have hQtopen : IsOpen Qt := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
        have hQtclosed : Qt ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
          intro y hy
          exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
        have hAE : uB j =ᵐ[volume.restrict Qt] u j := by
          have hBMeas : AEStronglyMeasurable (uB j) (volume.restrict Qt) :=
            ((hrepB j T hT).1.mono hQtclosed).aestronglyMeasurable hQtopen.measurableSet
          have hUMeas : AEStronglyMeasurable (u j) (volume.restrict Qt) :=
            ((hrepD j T hT).1.mono hQtclosed).aestronglyMeasurable hQtopen.measurableSet
          have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
              (fun x => uB j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                fun x => u j (x,t.val) := by
            filter_upwards [(hrepB j T hT).2,(hrepD j T hT).2] with t hb hu
            have hpath :
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsB j T hT) t : PParabolic.Space n → ℝ) =
                  (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) :=
              congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
                (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ))
                (huniqC (j+1) T hT (pathsB j T hT) (hsolB j T hT))
            have hpathD :
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) =
                  (PParabolic.FunctionSpaces.Evolution.HPath.interior (pathsD j T hT) t : PParabolic.Space n → ℝ) :=
              congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
                (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ))
                (hDiniPath j T hT).symm
            filter_upwards [hb,hu] with x hbx hux
            exact hbx.trans ((congrFun hpath x).trans ((congrFun hpathD x).trans hux.symm))
          exact Wiener.Necessity.pnp1b_ae_cylinder_eq_of_sections (PParabolic.euclideanBall R) b T (uB j) (u j)
            hBMeas hUMeas hsections
        have hEqOpen : EqOn (uB j) (u j) Qt :=
          Measure.eqOn_open_of_ae_eq hAE hQtopen
            ((hrepB j T hT).1.mono hQtclosed) ((hrepD j T hT).1.mono hQtclosed)
        have hclosure : closure Qt = closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
          change closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) = _
          rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hT.ne]
        have hEqClosure := hEqOpen.of_subset_closure (hrepB j T hT).1
          (hrepD j T hT).1 hQtclosed (by rw [hclosure])
        have hzRect : z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
          rw [← hclosure]
          exact hzClosure
        exact (hEqClosure hzRect).symm.trans (hboundaryB j T hT z hzClosure hboundary)

end Wiener.Necessity
end
