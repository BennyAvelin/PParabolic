/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.Existence
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Evolution.Penalty

/-- Penalized solutions begun before the source have zero past and agree with
the zero-data solution started at the later time. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_cross_start_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R b₀ b c T a : ℝ) (hR : 0 < R) (hbb : b₀ < b) (hbc : b < c)
    (hcT : c < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ) (hN : 1 ≤ N) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u₀ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b₀ T, ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (hbb.trans (hbc.trans hcT)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₀ ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (hbc.trans hcT) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b₀ T, t.val ≤ b → u₀ t = 0) ∧
      PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u₀ hbb.le le_rfl = u := by
  have hbT : b < T := hbc.trans hcT
  have hb₀c : b₀ < c := hbb.trans hbc
  have hb₀T : b₀ < T := hbb.trans hbT
  have hsψ₀ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ c := by
    intro z hz
    have hz' := hsψ hz
    exact ⟨hz'.1, hbb.trans hz'.2.1, hz'.2.2⟩
  obtain ⟨hp,hg,u₀,hu₀,_huniq₀⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc R hR b₀ c hb₀c a ha ψ hψ hcψ hsψ₀ hψa N hN T hb₀T
  obtain ⟨hp',_hg',u,hu,huniq⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc R hR b c hbc a ha ψ hψ hcψ hsψ hψa N hN T hbT
  have hpp : hp' = hp := Subsingleton.elim _ _
  subst hp'
  have hzeroψ (x : PParabolic.Space n) (t : ℝ) (ht : t ≤ b) : ψ (x,t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (not_lt_of_ge ht) (hsψ hmem).2.1
  have hprefix := hu₀.restrictHorizon hbb hbT.le
  have hgprefix := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon (hg := hg) (PParabolic.Analysis.isBounded_euclideanBall R) hbT.le)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x ∧
        (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl,le_rfl⟩
  have hsource (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b₀ b) :
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion hbT.le t) 0 = 0 := by
    change (N : ℝ) * max (ψ (x,t.val) - max 0 0) 0 = 0
    rw [hzeroψ x t.val t.property.2.le]
    simp only [max_self, sub_self, mul_zero]
  have hbounds := hprefix.interval_invariant hp hbb hgprefix hi
    (Filter.Eventually.of_forall fun y => (hsource y.1 y.2).ge)
    (Filter.Eventually.of_forall fun y => (hsource y.1 y.2).le)
  have hzero (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b₀ T) (ht : t.val ≤ b) : u₀ t = 0 := by
    let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b₀ b := ⟨t.val,t.property.1,ht⟩
    have he : (u₀.restrictHorizon hbT.le) s = u₀ t := by
      apply congrArg u₀
      apply Subtype.ext
      rfl
    apply Lp.ext
    filter_upwards [hbounds s, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))] with x hx hz
    rw [he] at hx
    change (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x = (0 : ℝ) at hz
    exact (le_antisymm hx.2 hx.1).trans hz.symm
  have hwin := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_restrict_window hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hb₀T hbb.le hbT le_rfl N ψ u₀ hu₀
  have hinit : (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u₀ hbb.le le_rfl) (PParabolic.FunctionSpaces.Evolution.initialTime hbT) = 0 := by
    apply hzero
    rfl
  have hreac : (fun x t s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x
        (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb.le (le_rfl : T ≤ T) t) s) =
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) := by
    funext x t s
    rfl
  rw [hreac] at hwin
  have hwin' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ)
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u₀ hbb.le le_rfl) := by
    refine ⟨hinit, ?_⟩
    exact hwin.2
  exact ⟨hp,u₀,u,hu₀,hu,hzero,huniq _ hwin'⟩

end Wiener.Evolution.Penalty
