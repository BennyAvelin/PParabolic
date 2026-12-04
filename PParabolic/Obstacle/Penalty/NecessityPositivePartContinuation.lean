/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Sufficiency.PositivePartContinuation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
namespace Wiener.Evolution.Penalty

abbrev _root_.PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily (n : ℕ) (R b : ℝ) :=
  (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T

/-- Compatible finite-horizon H paths define one continuous `L²` path on the
closed half-line, with its value at each finite time agreeing with every
horizon that contains that time. -/
private theorem compatible_penalty_horizon_path_gluing
    {n : ℕ} (D : Set (PParabolic.Space n)) (b : ℝ)
    (u : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hcompat : ∀ T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      u T₁ hT₁ t = u T₂ hT₂ ⟨t.val, t.property.1, le_trans t.property.2 hT⟩) :
    ∃ U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D,
      Continuous U ∧
      ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        U ⟨t.val, t.property.1⟩ = u T hT t := by
  let U : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D := fun s =>
    u (s.val + 1) (lt_of_le_of_lt s.property (by linarith))
      ⟨s.val, s.property, by linarith⟩
  have hvalue (T : ℝ) (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      U ⟨t.val, t.property.1⟩ = u T hT t := by
    by_cases hTS : T ≤ t.val + 1
    · have h := hcompat T (t.val + 1) hT
        (lt_of_le_of_lt t.property.1 (by linarith)) hTS t
      simpa only [U] using h.symm
    · have hST : t.val + 1 ≤ T := le_of_not_ge hTS
      let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (t.val + 1) := ⟨t.val, t.property.1, by linarith⟩
      have h := hcompat (t.val + 1) T
        (lt_of_le_of_lt t.property.1 (by linarith)) hT hST s
      simpa only [U] using h
  have hcontAt (s₀ : Set.Ici b) : ContinuousAt U s₀ := by
    let T₀ := s₀.val + 1
    have hT₀ : b < T₀ := lt_of_le_of_lt s₀.property (by dsimp [T₀]; linarith)
    let V : Set.Ici b → PParabolic.FunctionSpaces.ValueLp D := fun s =>
      u T₀ hT₀ (projIcc b T₀ hT₀.le s.val)
    have hV : Continuous V := by
      exact (u T₀ hT₀).continuous.comp
        ((continuous_projIcc (h := hT₀.le)).comp continuous_subtype_val)
    have hopen : IsOpen {s : Set.Ici b | s.val < T₀} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hmem : s₀ ∈ {s : Set.Ici b | s.val < T₀} := by
      dsimp [T₀]
      linarith
    have hlocal : ∀ᶠ s : Set.Ici b in 𝓝 s₀, U s = V s := by
      filter_upwards [hopen.mem_nhds hmem] with s hs
      let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₀ := ⟨s.val, s.property, le_of_lt hs⟩
      have hproj : projIcc b T₀ hT₀.le s.val = t :=
        projIcc_of_mem hT₀.le ⟨s.property, le_of_lt hs⟩
      have hsEq : (⟨t.val, t.property.1⟩ : Set.Ici b) = s := by
        apply Subtype.ext
        rfl
      change U s = u T₀ hT₀ (projIcc b T₀ hT₀.le s.val)
      rw [hproj]
      rw [← hsEq]
      exact hvalue T₀ hT₀ t
    exact hV.continuousAt.congr_of_eventuallyEq hlocal
  refine ⟨U, continuous_iff_continuousAt.mpr hcontAt, ?_⟩
  intro T hT t
  exact hvalue T hT t

/-- The source continuous-obstacle penalty equations have unique compatible
finite-horizon solutions for every index. Their `L²` paths therefore glue on
the full continuation half-line. This theorem retains the original obstacle
hypotheses: continuity, compact support inside the cylinder, and the bounds
`0 ≤ ψ ≤ a`. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ U : ℕ → Set.Ici b → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
      (∀ N T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u N T hT)) ∧
      (∀ N T (hT : b < T) (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v →
          v = u N T hT) ∧
      (∀ N T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂) (hT : T₁ ≤ T₂)
        (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
        u N T₁ hT₁ t = u N T₂ hT₂
          ⟨t.val, t.property.1, le_trans t.property.2 hT⟩) ∧
      (∀ N, Continuous (U N) ∧
        ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
          U N ⟨t.val, t.property.1⟩ = u N T hT t) ∧
      (∀ N T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          0 ≤ u N T hT t x ∧ u N T hT t x ≤ a) ∧
      (∀ N T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        (∀ x s, s ∈ Icc b t.val → ψ (x, s) = 0) → u N T hT t = 0) ∧
      (∀ N T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          (x, t.val) ∉ tsupport ψ →
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u N T hT) t x) = 0) ∧
      (∀ N T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          u N T hT t x ≤ u (N + 1) T hT t x) ∧
      (∀ N T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u N T hT) t x) =
            (N : ℝ) * max (ψ (x, t.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior (u N T hT) t x) 0) := by
  classical
  have hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left (by positivity) hden (by linarith)
    exact hfrac.trans hpc
  let pairData := fun N : ℕ =>
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_continuations n hn p hp R hR b c hbc a ha ψ
      hψ hcψ hsψ hψbounds N
  let u : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b := fun N => (pairData N).choose
  let pairTail := fun N => (pairData N).choose_spec
  let partner : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b := fun N => (pairTail N).choose
  have pairFacts (N : ℕ) := (pairTail N).choose_spec
  have hSolution : ∀ N T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (u N T hT) := by
    intro N T hT
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact hsol T hT
  have huniq : ∀ N T hT (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v →
      v = u N T hT := by
    intro N T hT v hv
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact huniq T hT v hv
  have hcompat : ∀ N T₁ T₂ (hT₁ : b < T₁) (hT₂ : b < T₂)
      (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
      u N T₁ hT₁ t = u N T₂ hT₂
        ⟨t.val, t.property.1, le_trans t.property.2 hT⟩ := by
    intro N T₁ T₂ hT₁ hT₂ hT t
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact hcompat T₁ T₂ hT₁ hT₂ hT t
  have hbounds : ∀ N T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u N T hT t x ∧ u N T hT t x ≤ a := by
    intro N T hT t
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact hbounds T hT t
  have hprefix : ∀ N T hT t,
      (∀ x s, s ∈ Icc b t.val → ψ (x, s) = 0) → u N T hT t = 0 := by
    intro N T hT t hfree
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact (hzero T hT t hfree).1
  have hoff : ∀ N T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      (x, t.val) ∉ tsupport ψ →
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u N T hT) t x) = 0 := by
    intro N T hT t
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact hoff T hT t
  have hpen : ∀ N T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u N T hT) t x) =
        (N : ℝ) * max (ψ (x,t.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior (u N T hT) t x) 0 := by
    intro N T hT t
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    exact hpen T hT t
  have horder : ∀ N T hT t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u N T hT t x ≤ u (N+1) T hT t x := by
    intro N T hT t
    rcases pairFacts N with ⟨hsol, hsol₂, horder, hcompat, hcompat₂,
      hzero, hoff, hoff₂, hbounds, hbounds₂, hpen, hpen₂, huniq, huniq₂⟩
    have heq : u (N+1) T hT = partner N T hT :=
      huniq₂ T hT (u (N+1) T hT) (hSolution (N+1) T hT)
    simpa only [heq] using horder T hT t
  let globalData : ∀ N : ℕ,
      ∃ V : Set.Ici b → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        Continuous V ∧
        ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
          V ⟨t.val, t.property.1⟩ = u N T hT t :=
    fun N => Wiener.Evolution.Penalty.compatible_penalty_horizon_path_gluing (PParabolic.euclideanBall R) b
      (u N) (hcompat N)
  let U : ℕ → Set.Ici b → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) :=
    fun N => (globalData N).choose
  have hglobal N := (globalData N).choose_spec
  exact ⟨hp, u, U, hSolution, huniq, hcompat, hglobal, hbounds, hprefix, hoff, horder, hpen⟩

end Wiener.Evolution.Penalty
end
