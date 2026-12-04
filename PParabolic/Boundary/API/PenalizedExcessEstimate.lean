/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.ExcessOneStepEstimateUse

/-! Public boundary theorem with the named vocabulary. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators NNReal
noncomputable section

/-- The boundary comparison statement with its original witnesses and hypotheses. -/
theorem _root_.PParabolic.Boundary.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧
      (      ∀ (R b S c H : ℝ) (_hR : 0 < R) (hS : 0 < S) (_hc : 0 ≤ c)
        (u0 : PParabolic.Space n → ℝ)
        (_hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
        (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (b + S))
        (zu : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
        (du : PParabolic.FunctionSpaces.Evolution.Time b (b + S) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
        (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b + S) → ℝ)
        (_henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show PParabolic.IsEnergyExponent n p from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) u zu du)
        (_hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
          (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show PParabolic.IsEnergyExponent n p from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) f zu du)
        (_hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hS)) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
        (_hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + S),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            0 ≤ u.interior t x ∧ u.interior t x ≤ H)
        (_hf : Integrable f
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)))
        (_hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S),
          0 ≤ f y),
        let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
        let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
        let cplus : ℝ := c + C *
          (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
            (S / R ^ p.val) ^ (1 / (2 - p.val)))
        ((∫ x in PParabolic.euclideanBall (n := n) (theta * R),
          max (u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x - cplus) 0) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)) ∧
          ∀ (g : PParabolic.Space n → ℝ), ContinuousOn g (PParabolic.euclideanBall (n := n) R) →
            ((fun x => g x) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
              fun x => u (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hS)) x) →
              (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
                max (g x - cplus) 0) ≤
              ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S)) ∧
      (    ∀     (R : ℝ) (_hR : 0 < R) (b c a : ℝ) (_hbc : b < c) (_ha : 0 < a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hcψ : HasCompactSupport ψ)
    (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (_hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (_hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))),
      ∀ (N : ℕ) (s S level : ℝ) (hbs : b ≤ s) (hS : 0 < S)
        (_hlevel : 0 ≤ level),
        let e : ℝ := s + S
        let H : ℝ := max e c + 1
        ∃ hH : b < H,
        ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b H,
        ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b H → ℝ,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall R)
            (show PParabolic.IsEnergyExponent n p from by
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
              have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                  2 * (n : ℝ) / ((n : ℝ) + 1) :=
                (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
              exact hcmp.trans hp) hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) P ∧
          (∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b H,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
              (PParabolic.Analysis.isBounded_euclideanBall R)
              (show PParabolic.IsEnergyExponent n p from by
                have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                    2 * (n : ℝ) / ((n : ℝ) + 1) :=
                  (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
                exact hcmp.trans hp) hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) Q → Q=P) ∧
          Continuous U ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            U (x,t) = P t x) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b H, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            0 ≤ P t x ∧ P t x ≤ a) ∧
          let hse : s < e := lt_add_of_pos_right s hS
          let heH : e ≤ H := by
            dsimp [H, e]
            have : e ≤ max e c := le_max_left e c
            linarith
          let hEnd : e ≤ H := heH
          let inc : PParabolic.FunctionSpaces.Evolution.Time s e → PParabolic.FunctionSpaces.Evolution.Time b H := fun t =>
            PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbs hEnd t
          ∃ Pwindow : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) s e,
          Pwindow = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs hEnd ∧
          let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s e → ℝ := fun y =>
            ((N+1 : ℕ) : ℝ) * max
              (ψ (y.1, (inc y.2).val) - U (y.1, PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc y.2))) 0
          let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
          let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R,
            max (Pwindow (PParabolic.FunctionSpaces.Evolution.initialTime hse) x - level) 0
          let cplus : ℝ := level + C *
            (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
              (S / R ^ p.val) ^ (1 / (2 - p.val)))
          (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
            max (U (x, PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs hEnd
              (PParabolic.FunctionSpaces.Evolution.terminalTime hse)) - cplus) 0) ≤
            ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e) :=
  PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hp hp2 theta htheta0 htheta1
