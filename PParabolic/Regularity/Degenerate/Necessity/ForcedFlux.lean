/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.Decomposition
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Necessity
theorem _root_.PParabolic.forcedFlux_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (_hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      ∃ (A : PParabolic.Space n × ℝ → ℝ) (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t))) ∧
        Integrable (fun y => ‖Gu y‖^(p.val-1))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
        (∫ y, ‖Gu y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
          C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
            S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨c,C,hc,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_flux_difference_decomposition n hn p hp2
  refine ⟨c,(2:ℝ)^(p.val-1)*C,hc,mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC,?_⟩
  exact fun R hR b T hbt => by
    dsimp only
    intro u U f hcont hbound hshare hnonneg hf hf0 henergy hsmall
    obtain ⟨v,A,V,Gu,Gv,_,_,hraw,_,hsA,_,_,_,_,_,_,_,_,_,_,_,hgi,_,hfinal⟩ :=
      H R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy hsmall
    exact ⟨A,Gu,hraw,hsA,hgi,hfinal⟩
end Wiener.Necessity
