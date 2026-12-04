/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Original-data all-horizon composition of continuous penalty solutions,
spatial slices, and joint representatives. -/
module
public import PParabolic.Obstacle.Penalty.Sufficiency.PositivePartContinuation
public import PParabolic.Obstacle.Penalty.Sufficiency.SpatialTranslation
public import PParabolic.Obstacle.Penalty.JointRepresentative
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency
namespace Wiener.Sufficiency.Penalization
end Wiener.Sufficiency.Penalization

public section
noncomputable section
open MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty
open scoped ENNReal Topology NNReal
namespace Wiener.Sufficiency.Penalization

/-- The original sufficiency obstacle data give one compatible family of
finite-horizon penalty solutions. On every finite horizon, the same family has
Lipschitz spatial representatives at every time and a jointly continuous
zero extension. Thus the local representatives belong to one continuation
solution rather than unrelated horizon witnesses. -/
theorem _root_.PParabolic.Obstacle.Internal.Sufficiency.Penalization.continuous_penalization_original_representatives_extend
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 < a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ uFamily : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (uFamily T hT)) ∧
      (∀ T₁ T₂ hT₁ hT₂ (hT : T₁ ≤ T₂) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T₁),
        uFamily T₁ hT₁ t =
          uFamily T₂ hT₂ ⟨t.val,t.property.1,le_trans t.property.2 hT⟩) ∧
      (∀ T hT (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) v →
          v = uFamily T hT) ∧
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ uFamily T hT t x ∧ uFamily T hT t x ≤ a) ∧
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.Time b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (uFamily T hT) t x) =
          (N : ℝ) * max (ψ (x,t.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior (uFamily T hT) t x) 0) ∧
      (∀ T : ℝ,
        ∃ K_N : NNReal,
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1) → ℝ,
          LipschitzOnWith K_N (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
            (closure (PParabolic.euclideanBall R)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1), ∃ f : PParabolic.Space n → ℝ,
            (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
              f x = uFamily (max T c + 1) (by
                have hcT : c < max T c + 1 := by linarith [le_max_right T c]
                exact lt_trans hbc hcT) t x) ∧
            (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
            ∀ x y, |f x-f y| ≤ ((Kψ : ℝ)+(K_N : ℝ))*PParabolic.spatialLength (x-y)) ∧
          Continuous U ∧
          (∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            U (x,t) = uFamily (max T c + 1) (by
              have hcT : c < max T c + 1 := by linarith [le_max_right T c]
              exact lt_trans hbc hcT) t x) ∧
          (∀ t x, R ≤ PParabolic.spatialLength x → U (x,t)=0)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
    div_lt_div_of_pos_left (by positivity) hd1 (by linarith)
  have hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val := hfrac.trans hpc
  have hcontinuations :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_continuations
      n hn p hp R hR b c hbc a ha.le ψ hψ hcψ hsψ hψbounds N
  rcases hcontinuations with ⟨uFamily,uNext,hcontinuationData⟩
  rcases hcontinuationData with ⟨hsolFamily,hrest⟩
  rcases hrest with ⟨_hsolNext,hrest⟩
  rcases hrest with ⟨_horder,hrest⟩
  rcases hrest with ⟨hcompatFamily,hrest⟩
  rcases hrest with ⟨_hcompatNext,hrest⟩
  rcases hrest with ⟨_hprefix,hrest⟩
  rcases hrest with ⟨_hoffSource,hrest⟩
  rcases hrest with ⟨_hoffSourceNext,hrest⟩
  rcases hrest with ⟨hBounds,hrest⟩
  rcases hrest with ⟨_hBoundsNext,hrest⟩
  rcases hrest with ⟨hPenalty,hrest⟩
  rcases hrest with ⟨_hPenaltyNext,hrest⟩
  rcases hrest with ⟨huniqueFamily,_huniqueNext⟩
  refine ⟨hp,uFamily,hsolFamily,hcompatFamily,huniqueFamily,hBounds,hPenalty,?_⟩
  intro T
  have hcT : c < max T c + 1 := by linarith [le_max_right T c]
  have hbt : b < max T c + 1 := lt_trans hbc hcT
  have hlocal :=
    PParabolic.Obstacle.Internal.Sufficiency.Penalization.continuous_penalization_spatial_translation_original_data
      n hn p hpc hp2 R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds Kψ hKψ N hN T
  rcases hlocal with ⟨_hpLocal,uLocal,hLocalData⟩
  have huLocal : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) uLocal := by
    simpa only [hbt] using hLocalData.1
  have hsame := huniqueFamily (max T c + 1) hbt uLocal huLocal
  subst uLocal
  rcases hLocalData.2.2.2.2 with ⟨K_N,hKbundle⟩
  rcases hKbundle with ⟨hKN,_hsource,_hshift,hslices,hUexists⟩
  rcases hUexists with ⟨U,hU,hUrep,hUzero⟩
  exact ⟨K_N,U,hKN,hslices,hU,hUrep,hUzero⟩

end Wiener.Sufficiency.Penalization
end
