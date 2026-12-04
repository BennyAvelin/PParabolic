/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawTrace
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawOrder
public import PParabolic.Regularity.Degenerate.ForcedFlux.MixedJoint
public import PParabolic.Regularity.Degenerate.ForcedFlux.SourceBudget
public import PParabolic.Regularity.Degenerate.ReplacementFlux.OriginalMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity
open Evolution
/-- Original source data construct the actual zero-trace bounded forced raw
difference, retaining both ORIGINAL full energy profiles and the original f.
This theorem makes no quantitative gradient-flux claim. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_raw_difference_data (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
(R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T) :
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
      let M := ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+M
      ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
        (du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
        (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧ PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du ∧ PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V Gv ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t)) ∧
      (∃ H : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y ∧ V y ≤ A y ∧ A y-V y ≤ H) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => A (x,t)-V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          -(A (y.1,y.2.val)-V (y.1,y.2.val))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)+
          inner ℝ (PParabolic.Equation.pFlux p (Gu (y.1,y.2.val))-PParabolic.Equation.pFlux p (Gv (y.1,y.2.val)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y*(φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ 0 ≤ M ∧ M ≤ S := by
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨C,_,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_replacement_with_full_energy_and_source_mass n hn p hp2
  obtain ⟨v,zv,dv,B,hB,hinit,hlat,hEv,heqv,hrv,horder,V,Gv,hrawv,hweakv,hfi,hpo,hmass,hsv,_⟩ :=
    H R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨zu,du,hEu,hequ⟩ := henergy
  obtain ⟨A,Gu,hrawu,hsu⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile
    (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) zu hEu.1
  have hsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))] fun x => U (x,t) := by
    filter_upwards [hsu,hEu.2.2.1,hshare] with t ht hP hU
    exact ht.1.trans (hP.trans hU.symm)
  have hsP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsu,hEu.2.2.1] with t ht hP
    exact ⟨ht.1.trans hP,ht.2⟩
  refine ⟨v,zu,zv,du,dv,A,V,Gu,Gv,hinit,hlat,hEu,hEv,hequ,heqv,hrawu,hrawv,hweakv,hsu,hsv,hsA,?_,?_,?_,?_⟩
  · exact PParabolic.Regularity.Internal.Necessity.raw_forced_difference_order p (PParabolic.Analysis.isOpen_euclideanBall _) U A V Gu Gv hrawu hrawv hsA hbound hpo
  · exact PParabolic.Regularity.Internal.Necessity.raw_difference_zero_trace hn p (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _)
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hEu hEv hlat A V Gu Gv hsu hsv
  · intro φ
    exact PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_mixed_joint_equation hn p (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _)
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hbt u zu du hEu f hf hequ A Gu hrawu hsP V Gv hrawv hweakv φ
  · exact PParabolic.Regularity.Internal.Necessity.original_forcing_mass_le_budget (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hbt U f hbound hnonneg hf hf0
end Wiener.Necessity
