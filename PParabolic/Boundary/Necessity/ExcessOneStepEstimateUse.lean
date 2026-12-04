/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Necessity.ExcessOneStepEstimate
public import PParabolic.Capacity.Necessity.ContinuousPenaltyStepThree
public import PParabolic.Obstacle.Penalty.Sufficiency.JointRepresentative
import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.FunctionSpaces.TimeDependent.SpaceTimeWeakSubsequence
import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section

noncomputable section
open MeasureTheory Filter Set Wiener Wiener.Evolution Wiener.Evolution.Penalty
open scoped ENNReal Topology NNReal

namespace Wiener.Necessity

/-- The complete one-step excess estimate, including local terminal representatives
and its application to the original continuous-obstacle penalties, with one
constant shared by all clauses. -/
theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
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
            ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e) := by
  obtain ⟨C, hC, hsource⟩ := PParabolic.Boundary.Internal.Necessity.exists_one_step_excess_estimate_from_source_data
    n hn p hp hp2 theta htheta0 htheta1
  refine ⟨C, hC, ?_, ?_⟩
  · intro R b S c H _hR hS _hc u0 _hu0 u zu du f _henergy _hequ _hinitial
      _hbound _hf _hf0
    have hbase := hsource R b S c H _hR hS _hc u0 _hu0 u zu du f
      _henergy _hequ _hinitial _hbound _hf _hf0
    let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
    let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R, max (u0 x - c) 0
    let cplus : ℝ := c + C *
      (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
        (S / R ^ p.val) ^ (1 / (2 - p.val)))
    refine ⟨?_, ?_⟩
    · simpa only [lambda, E0, cplus] using hbase
    · intro g _hg _hterminal
      let hbt : b < b + S := lt_add_of_pos_right b hS
      have hbase' : (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
          max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S) := by
        simpa only [lambda, E0, cplus] using hbase
      have hsmall : PParabolic.euclideanBall (n := n) (theta * R) ⊆ PParabolic.euclideanBall (n := n) R := by
        intro x hx
        have hthetaR : theta * R < R := by
          calc
            theta * R < 1 * R := mul_lt_mul_of_pos_right htheta1 _hR
            _ = R := one_mul R
        exact hx.trans hthetaR
      have hterminalSmall : (fun x => max (g x - cplus) 0) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R))]
          fun x => max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 := by
        have htrace := _hterminal.filter_mono
          (ae_mono (Measure.restrict_mono hsmall le_rfl))
        filter_upwards [htrace] with x hx
        rw [hx]
      calc
        _ = ∫ x in PParabolic.euclideanBall (n := n) (theta * R),
            max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - cplus) 0 := integral_congr_ae hterminalSmall
        _ ≤ ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b (b + S) := hbase'
  · intro R hR b c a hbc ha ψ hψ hcψ hsψ hψbounds Kψ hKψ
      N s S level hbs hS _hlevel
    dsimp only
    let e : ℝ := s + S
    let H : ℝ := max e c + 1
    have hse : s < e := by dsimp [e]; exact lt_add_of_pos_right s hS
    have heH : e ≤ H := by
      dsimp [H]
      have : e ≤ max e c := le_max_left e c
      linarith
    have hEnd : e ≤ H := heH
    have hH : b < H := by
      dsimp [H]
      have hbe : b < e := lt_of_le_of_lt hbs hse
      have hemax : e ≤ max e c := le_max_left e c
      linarith
    have hRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
        2 < p.val := Or.inl ⟨hp,hp2⟩
    obtain ⟨hpR5, paths, rep, hsolPaths, _hglobalCont, _hrepBounds, _hrep,
        _hreaction, _hparabolic⟩ :=
      PParabolic.Capacity.Internal.Necessity.continuous_penalty_actual_reaction_all_horizons_source hn p hRange
        R hR b c a hbc ha.le ψ hψ hcψ hsψ hψbounds (fun _ => ⟨Kψ,hKψ⟩)
    have hpR5' : hpR5 = show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp := Subsingleton.elim _ _
    subst hpR5
    obtain ⟨hpFam, family, hsolFam, _hcompatFam, huniqFam, hBoundsFam,
        hPenaltyFam, hspatial⟩ :=
      PParabolic.Obstacle.Internal.Sufficiency.Penalization.continuous_penalization_original_representatives_extend
        n hn p hp hp2 R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds Kψ hKψ
        (N+1) (by omega)
    have hpFam' : hpFam = show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp := Subsingleton.elim _ _
    subst hpFam
    have hPathEq : paths N H hH = family H hH :=
      huniqFam H hH (paths N H hH) (hsolPaths N H hH)
    let P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b H := family H hH
    have hsolP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall R)
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hp) hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) P := by
      simpa [P] using hsolFam H hH
    have huniqP : ∀ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b H,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall R)
          (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) hH 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ) Q → Q=P := by
      intro Q hQ
      exact (huniqFam H hH Q hQ).trans (by simp [P])
    obtain ⟨K_N, U, _hKN, _hslices, hUcont, hUrep, _hUzero⟩ := hspatial e
    let hbs' : b ≤ s := hbs
    let Pwin : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) s e :=
      PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs' hEnd
    let inc : PParabolic.FunctionSpaces.Evolution.Time s e → PParabolic.FunctionSpaces.Evolution.Time b H :=
      PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbs' hEnd
    let incC : PParabolic.FunctionSpaces.Evolution.ClosedTime s e → PParabolic.FunctionSpaces.Evolution.ClosedTime b H :=
      PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs' hEnd
    have hpathInterior (t : PParabolic.FunctionSpaces.Evolution.Time s e) : Pwin.interior t = P.interior (inc t) := by
      change P (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs' hEnd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
        P (PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc t))
      apply congrArg P
      apply Subtype.ext
      rfl
    have hpathTerminal : Pwin (PParabolic.FunctionSpaces.Evolution.terminalTime hse) =
        P (incC (PParabolic.FunctionSpaces.Evolution.terminalTime hse)) := by
      change P (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs' hEnd
        (PParabolic.FunctionSpaces.Evolution.terminalTime hse)) = P (incC (PParabolic.FunctionSpaces.Evolution.terminalTime hse))
      rfl
    have hsolWin := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_restrict_window
      hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) hH hbs' hse hEnd (N+1) ψ P hsolP
    obtain ⟨_hstart, z, d, hw⟩ := hsolWin
    let zu : PParabolic.FunctionSpaces.Evolution.Time s e → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) :=
      fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
    let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s e → ℝ := fun y =>
      ((N+1 : ℕ) : ℝ) * max
        (ψ (y.1, (inc y.2).val) - U (y.1, PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc y.2))) 0
    have hUboundSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s e,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          0 ≤ F (x,t) ∧ F (x,t) ≤ ((N+1 : ℕ) : ℝ) * a := by
      apply Filter.Eventually.of_forall
      intro t
      have hrepU := hUrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc t))
      have hbnd := hBoundsFam H hH (PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc t))
      filter_upwards [hrepU, hbnd] with x hUx hPx
      constructor
      · dsimp [F]
        exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
      · dsimp [F]
        rw [hUx]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply max_le
        · have hψx := hψbounds (x, (inc t).val)
          linarith
        · exact ha.le
    have hFcont : Continuous F := by
      have hti : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time s e =>
          (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbs' hEnd t).val) :=
        continuous_subtype_val.comp
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hbs' hEnd)
      have hψcomp : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s e => ψ (y.1, (inc y.2).val)) :=
        hψ.comp (continuous_fst.prodMk (hti.comp continuous_snd))
      have hUcomp : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s e =>
          U (y.1, PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc y.2))) :=
        hUcont.comp (continuous_fst.prodMk
          ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b H).comp
            ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hbs' hEnd).comp
              continuous_snd)))
      change Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s e => ((N+1:ℕ):ℝ) *
        max (ψ (y.1, (inc y.2).val) - U (y.1, PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc y.2))) 0)
      exact continuous_const.mul ((hψcomp.sub hUcomp).max continuous_const)
    have hFmeas : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e) :=
      hFcont.aestronglyMeasurable
    have hFle : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e,
        F y ≤ ((N+1 : ℕ) : ℝ) * a :=
      let hUleSections := hUboundSections.mono fun t ht => ht.mono fun x hx => hx.2
      PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) (PParabolic.FunctionSpaces.Evolution.timeMeasure s e)
        F (fun _ => ((N+1 : ℕ) : ℝ) * a) hFmeas aestronglyMeasurable_const
        hUleSections
    have hFnonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e, 0 ≤ F y := by
      filter_upwards [] with y
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e) :=
      PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure
        (PParabolic.Analysis.isBounded_euclideanBall R) s e
    have hFnorm : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e,
        ‖F y‖ ≤ ((N+1 : ℕ) : ℝ) * a := by
      filter_upwards [hFle, hFnonneg] with y hle hnonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hle
    have hFint : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e) :=
      Integrable.of_bound hFmeas (((N+1 : ℕ) : ℝ) * a) hFnorm
    have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s e,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          0 ≤ Pwin.interior t x ∧ Pwin.interior t x ≤ a := by
      apply Filter.Eventually.of_forall
      intro t
      have hbnd := hBoundsFam H hH (PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc t))
      filter_upwards [hbnd] with x hx
      have hp := congrArg (fun V : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) => V x)
        (hpathInterior t)
      have hpx : 0 ≤ P.interior (inc t) x ∧ P.interior (inc t) x ≤ a := by
        simpa only [P, PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx
      change 0 ≤ Pwin.interior t x ∧ Pwin.interior t x ≤ a
      rw [hp]
      exact hpx
    let u0Lp : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) := Pwin (PParabolic.FunctionSpaces.Evolution.initialTime hse)
    let u0 : PParabolic.Space n → ℝ := u0Lp
    have hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) := by
      exact Lp.memLp u0Lp
    have hinitial : (Pwin (PParabolic.FunctionSpaces.Evolution.initialTime hse) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0 := by
      rfl
    have hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hp) F zu d := by
      filter_upwards [hw.2.2.2.2] with t ht
      intro v
      have hrepU := hUrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed (inc t))
      have hsrc : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x (inc t)
          (Pwin.interior t x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          fun x => F (x,t) := by
        have hpen := hPenaltyFam H hH (inc t)
        filter_upwards [hpen, hrepU] with x hp hu
        have hp' : PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x (inc t) (P.interior (inc t) x) =
            ((N+1 : ℕ) : ℝ) * max (ψ (x, (inc t).val) - P.interior (inc t) x) 0 := by
          simpa [P] using hp
        dsimp [F]
        rw [hu]
        rw [hpathInterior t]
        exact hp'
      calc
        d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
            (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) =
          ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x (inc t) (Pwin.interior t x) *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
              (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
                have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                    2 * (n : ℝ) / ((n : ℝ) + 1) :=
                  (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
                exact hcmp.trans hp) v) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) := by
            simpa only [zu, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
        _ = ∫ x, F (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
              have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                  2 * (n : ℝ) / ((n : ℝ) + 1) :=
                (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
              exact hcmp.trans hp) v) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) := by
            apply integral_congr_ae
            filter_upwards [hsrc] with x hx
            rw [hx]
    let g : PParabolic.Space n → ℝ := fun x => U (x, incC (PParabolic.FunctionSpaces.Evolution.terminalTime hse))
    have hg : Continuous g := by
      exact hUcont.comp (continuous_id.prodMk continuous_const)
    have hterm : (fun x => g x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        fun x => Pwin (PParabolic.FunctionSpaces.Evolution.terminalTime hse) x := by
      have hrepU := hUrep (incC (PParabolic.FunctionSpaces.Evolution.terminalTime hse))
      filter_upwards [hrepU] with x hx
      change U (x, incC (PParabolic.FunctionSpaces.Evolution.terminalTime hse)) = Pwin (PParabolic.FunctionSpaces.Evolution.terminalTime hse) x
      rw [hpathTerminal]
      simpa [g] using hx
    let lambda : ℝ := (n : ℝ) * (p.val - 2) + p.val
    let E0 : ℝ := ∫ x in PParabolic.euclideanBall (n := n) R,
      max (Pwin (PParabolic.FunctionSpaces.Evolution.initialTime hse) x - level) 0
    let cplus : ℝ := level + C *
      (S ^ (-(n : ℝ) / lambda) * E0 ^ (p.val / lambda) +
        (S / R ^ p.val) ^ (1 / (2 - p.val)))
    have hbase := hsource R s S level a hR hS _hlevel u0 hu0 Pwin zu d F
      (hw.toFullEnergyWitness (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp)) hequ hinitial hbound hFint
      (ae_of_all _ fun y => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hbase' : (∫ x in PParabolic.euclideanBall (n := n) (theta * R),
        max (Pwin (PParabolic.FunctionSpaces.Evolution.terminalTime hse) x - cplus) 0) ≤
        ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e := by
      simpa only [lambda, E0, cplus] using hbase
    have hsmall : PParabolic.euclideanBall (n := n) (theta * R) ⊆ PParabolic.euclideanBall (n := n) R := by
      intro x hx
      have hthetaR : theta * R < R := by
        calc
          theta * R < 1 * R := mul_lt_mul_of_pos_right htheta1 hR
          _ = R := one_mul R
      exact hx.trans hthetaR
    have htermSmall : (fun x => max (g x - cplus) 0) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (theta * R))]
        fun x => max (Pwin (PParabolic.FunctionSpaces.Evolution.terminalTime hse) x - cplus) 0 := by
      have htrace := hterm.filter_mono
        (ae_mono (Measure.restrict_mono hsmall le_rfl))
      filter_upwards [htrace] with x hx
      rw [hx]
    have hpenalty :
        (∫ x in PParabolic.euclideanBall (n := n) (theta * R), max (g x - cplus) 0) ≤
          ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e := by
      calc
        _ = ∫ x in PParabolic.euclideanBall (n := n) (theta * R),
            max (Pwin (PParabolic.FunctionSpaces.Evolution.terminalTime hse) x - cplus) 0 := integral_congr_ae htermSmall
        _ ≤ ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) s e := hbase'
    refine ⟨hH, P, U, hsolP, huniqP, hUcont, hUrep, ?_, ?_⟩
    · exact fun t => hBoundsFam H hH t
    · refine ⟨Pwin, rfl, ?_⟩
      simpa [P, Pwin, u0, u0Lp, inc, F, lambda, E0, cplus, g,
        PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath] using hpenalty
end Wiener.Necessity
end
