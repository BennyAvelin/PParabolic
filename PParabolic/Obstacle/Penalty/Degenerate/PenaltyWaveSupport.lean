/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ExteriorComparison
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener.Evolution Wiener.BoundaryTrace Wiener.Replacement
open scoped ENNReal Topology NNReal
namespace Wiener.LocalEnergy.Degenerate

theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_reaction_support_subset_obstacle_pos {X : Type*} (N : ℝ) (ψ z : X → ℝ) :
    Function.support (fun y => N * max (ψ y-max (z y) 0) 0) ⊆ {y | 0 < ψ y} := by
  intro y hy
  change N * max (ψ y - max (z y) 0) 0 ≠ 0 at hy
  change 0 < ψ y
  by_contra hψ
  have harg : ψ y - max (z y) 0 ≤ 0 :=
    sub_nonpos.mpr (le_trans (le_of_not_gt hψ) (le_max_right (z y) 0))
  have hmax : max (ψ y - max (z y) 0) 0 = 0 := max_eq_right harg
  rw [hmax, mul_zero] at hy
  exact hy rfl

theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_whole_space_wave_support {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T)
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ)
    (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R1) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R1)
      (PParabolic.Analysis.isBounded_euclideanBall R1) hp hbt 0
      (fun x t z => N * max (ψ (x,t.val)-max z 0) 0) P) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      Function.support (fun x : PParabolic.Space n => N * max (ψ (x,t.val)-max (P.interior t x) 0) 0) ⊆
        {x | 0 < ψ (x,t.val)}) ∧
    (let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R ≤ PParabolic.spatialLength x → N * max (ψ (x,t.val)-max (P.interior t x) 0) 0 = 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R < PParabolic.spatialLength x → P t x ≤
        min a (a*(max 0 (d t.val-PParabolic.spatialLength x))^q)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      d t.val < PParabolic.spatialLength x → P t x = 0) ∧
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.euclideanBall R1 ×ˢ Icc b T) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1)] (P t : PParabolic.Space n → ℝ)) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        closure (Function.support ((PParabolic.euclideanBall R1).indicator (fun x => u (x,t.val)))) ⊆
          {x | PParabolic.spatialLength x ≤ d t.val})) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penalty_reaction_support_subset_obstacle_pos N
      (fun x : PParabolic.Space n => ψ (x,t.val))
      (fun x : PParabolic.Space n => P.interior t x)
  · exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.penalty_exterior_wave_support hn p hp R R1 a b T hR hRR1 ha hbt
      N hN ψ hψc hψb hψs P hP

end Wiener.LocalEnergy.Degenerate
