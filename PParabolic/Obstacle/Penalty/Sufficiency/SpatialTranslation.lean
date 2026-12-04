/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Apply the continuous-obstacle translation and joint-representative results
to the compactly supported obstacle data in the sufficiency argument. -/
module
public import PParabolic.Obstacle.Penalty.SpatialTranslation
public import PParabolic.Obstacle.Penalty.JointRepresentative
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency
namespace Wiener.Sufficiency.Penalization
end Wiener.Sufficiency.Penalization

public section
noncomputable section
open Set MeasureTheory Filter Wiener.Evolution Wiener.Evolution.Penalty
open scoped ENNReal Topology NNReal
namespace Wiener.Sufficiency.Penalization

/-- Original-data spatial translation for the bounded sufficiency penalty.
The horizon contains the requested finite endpoint and the obstacle support.
The result includes the interval bounds and literal positive-part penalty
identification used in the source comparison, the shifted-source sign, the
full overlap estimate, and both slicewise and joint zero extensions. -/
theorem _root_.PParabolic.Obstacle.Internal.Sufficiency.Penalization.continuous_penalization_spatial_translation_original_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 < a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (max T c + 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (by
          have hcT : c < max T c + 1 := by linarith [le_max_right T c]
          exact lt_trans hbc hcT)
        0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (max T c + 1),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (by
            have hcT : c < max T c + 1 := by linarith [le_max_right T c]
            exact lt_trans hbc hcT)
          0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v → v = u) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          0 ≤ u t x ∧ u t x ≤ a) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (max T c + 1),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t
            (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x) =
            (N : ℝ) * max (ψ (x,t.val) -
              u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x) 0) ∧
      ∃ K_N : NNReal,
        LipschitzOnWith K_N (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
          (closure (PParabolic.euclideanBall R)) ∧
        (∀ q : PParabolic.Space n, ∀ k : ℝ, 0 ≤ k →
          ((Kψ : ℝ) + (K_N : ℝ)) * PParabolic.spatialLength q ≤ k →
          ∀ t : PParabolic.FunctionSpaces.Evolution.Time b (max T c + 1),
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
              ((PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ (x+q) t
                  (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ (x+q)) -
                PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t
                  (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x)) *
                  max (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ (x+q) -
                    u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x - k) 0) ≤ 0) ∧
        (∀ q : PParabolic.Space n, PParabolic.spatialLength q < 2*R →
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1),
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
              (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
              |u t (x+q)-u t x| ≤
                ((Kψ : ℝ)+(K_N : ℝ))*PParabolic.spatialLength q) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1), ∃ f : PParabolic.Space n → ℝ,
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
          (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
          ∀ x y, |f x-f y| ≤
            ((Kψ : ℝ)+(K_N : ℝ))*PParabolic.spatialLength (x-y)) ∧
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1) → ℝ,
          Continuous U ∧
          (∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), U (x,t)=u t x) ∧
          (∀ t x, R ≤ PParabolic.spatialLength x → U (x,t)=0) := by
  classical
  let T' : ℝ := max T c + 1
  have hcT : c < T' := by
    dsimp [T']
    linarith [le_max_right T c]
  have hbt : b < T' := lt_trans hbc hcT
  obtain ⟨hp,u,hu,K_N,hKN,hshift,hslices⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_penalization_original_spatial_application
      n hn p hpc hp2 R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds Kψ hKψ N hN T
  have hbt' : b < max T c + 1 := by
    simpa only [T'] using hbt
  obtain ⟨hpUnique,hreact,uUnique,huUnique,hunique⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon
      n hn p hpc R hR b c hbc a ha.le ψ hψ hcψ hsψ hψbounds N hN T' hbt
  have huniqueSelected : ∀ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T',
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt' 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v → v = u := by
    intro v hv
    have hv' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpUnique hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v := by
      simpa only [hbt', hbt] using hv
    have hu' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpUnique hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u := by
      simpa only [hbt', hbt] using hu
    have hvEq := hunique v hv'
    have huEq := hunique u hu'
    exact hvEq.trans huEq.symm
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact ⟨le_rfl,ha.le⟩
  have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T',
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T',
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 a ≤ 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left ha.le,
      max_eq_right (by linarith only [(hψbounds (y.1,y.2.val)).2])]
    simp only [mul_zero, le_rfl]
  have hinterval := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    (hp := hp) (hbt := hbt')
    (hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
      N a ha.le ψ hψ hψbounds) hu hi hg0 hga
  have hidentified : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T',
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x) =
            (N : ℝ) * max
              (ψ (x,t.val) - u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x) 0 := by
    intro t
    let τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T' :=
      ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩
    filter_upwards [hinterval τ] with x hx
    change (N : ℝ) * max (ψ (x,t.val) - max (u τ x) 0) 0 =
      (N : ℝ) * max (ψ (x,t.val) - u τ x) 0
    rw [max_eq_left hx.1]
  have hKnonneg : 0 ≤ (K_N : ℝ) := K_N.property
  have hsource : ∀ q : PParabolic.Space n, ∀ k : ℝ, 0 ≤ k →
      ((Kψ : ℝ) + (K_N : ℝ)) * PParabolic.spatialLength q ≤ k →
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T',
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
          (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)),
          ((PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ (x+q) t
              (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ (x+q)) -
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t
              (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x)) *
              max (u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ (x+q) -
                u ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩ x - k) 0) ≤ 0 := by
    intro q k hk hscale t
    let τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T' :=
      ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩⟩
    let U : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)
    have hUD : U ⊆ D := fun _ hx => hx.1
    have hbase : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u τ x :=
      ae_mono (Measure.restrict_mono hUD le_rfl)
        ((hinterval τ).mono fun _ hx => hx.1)
    have hlen : 0 ≤ PParabolic.spatialLength q := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hscale' : ((Kψ : ℝ) * PParabolic.spatialLength q) ≤ k := by
      have := mul_nonneg hKnonneg hlen
      nlinarith [hscale]
    filter_upwards [hbase] with x hx
    have hpair := PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_shifted_source_pairing_nonpos
      N ψ Kψ hKψ x q t.val (u τ (x+q)) (u τ x) k hk hx hscale'
    simpa [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty] using hpair
  have hshift' : ∀ q : PParabolic.Space n, PParabolic.spatialLength q < 2*R →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T',
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
          (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)),
          |u t (x+q)-u t x| ≤
            ((Kψ : ℝ)+(K_N : ℝ))*PParabolic.spatialLength q := by
    intro q _hq t
    exact hshift q t
  have hC : 0 ≤ (Kψ : ℝ)+(K_N : ℝ) := by positivity
  obtain ⟨W,hW,hWrep,hWzero⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_hpath_lipschitz_representatives_extend
      hn R hR b T' u ((Kψ : ℝ)+(K_N : ℝ)) hC hslices
  refine ⟨hp,u,hu,huniqueSelected,?_,hidentified,K_N,hKN,hsource,hshift',hslices,
    W,hW,hWrep,hWzero⟩
  exact hinterval

end Wiener.Sufficiency.Penalization
end
