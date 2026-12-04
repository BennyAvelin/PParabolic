/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.MassGrowth
import Mathlib.Tactic
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The displayed growth-bootstrap inequality, with the original initial
capacity growth, forcing budget, and running weighted-radius supremum. -/
theorem exists_growth_bootstrap_equation
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C₀ C₁ C₂ cf Cf : ℝ,
      0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cf ∧ 0 < Cf ∧
    ∀ (b T : ℝ) (hT : 0 < T) (ρ : ℝ) (_hρ : 0 < ρ)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b (b+T) U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T)) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), y ∉ K → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b (b+T)) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b (b+T), |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b (b+T), 0 ≤ U y) →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath Set.univ b (b+T)),
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
        (P.interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,s.val)) →
      ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q s x) →
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T))) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ x in PParabolic.euclideanBall r.val,
          Q (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) x))
    let F_I := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
    let B := N₀ + F_I
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
    let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) => sSup (A (Q s))
    let M := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) =>
      sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) | s.val ≤ t.val})
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T),
      T*(M t+F_I)^(p.val-2) ≤ c →
      M t ≤ C₁*B + C₂*T^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (M t+F_I)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) := by
  obtain ⟨c,C₀,C₁,C₂,cf,Cf,hc,hC₀,hC₁,hC₂,hcf,hCf,H⟩ :=
    PParabolic.Boundary.Internal.Necessity.exists_whole_space_growth_bootstrap n hn p hp2
  refine ⟨c,C₀,C₁,C₂,cf,Cf,hc,hC₀,hC₁,hC₂,hcf,hCf,?_⟩
  intro b T hT ρ hρ U f G hE he hf hfc hf0 hcont hbounded hU0 P hP Q hQ0 hQ hN₀ hF
  have hbt : b < b+T := by linarith
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
      ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
  let F_I := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
  let B := N₀ + F_I
  let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
  let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) => sSup (A (Q s))
  let M := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) =>
    sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) | s.val ≤ t.val})
  have hsource := H b (b+T) hbt ρ hρ U f G hE he hf hfc hf0 hcont hbounded hU0
    P hP Q hQ0 hQ hN₀ hF
  change ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T),
    T*(M t+F_I)^(p.val-2) ≤ c →
    M t ≤ C₁*B + C₂*T^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
      (M t+F_I)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val)
  intro t hsmall
  have hboot := hsource.2.2.2.2.2.2.2.2
  have hsmall' : ((b+T)-b)*(M t+F_I)^(p.val-2) ≤ c := by
    simpa only [show (b+T)-b = T by ring] using hsmall
  have hresult := hboot t hsmall'
  simpa only [show (b+T)-b = T by ring] using hresult

end Wiener.Necessity
end
