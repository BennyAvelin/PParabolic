/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.SourceBands
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicFlux
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity
open Evolution
/-- COMPLETE original source data yield the actual full-domain difference
flux with a structural constant. No distribution, test or flux premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_raw_difference_flux (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
:
    ∃ (C : ℝ≥0) (Cf : ℝ), 0 < C ∧ 0 < Cf ∧ ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (hbt : b < T),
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
      Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ 0 ≤ M ∧ M ≤ S ∧
      (∀ k : ℝ, 0 ≤ k →
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then
        ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then
        ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0 ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        (2:ℝ)^(p.val-2)*k*M ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        Integrable (fun x => A (x,t)-V (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∫ x, A (x,t)-V (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ M) ∧
      (∀ k : ℝ, 0 < k → (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).real
        {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T | k < A (y.1,y.2.val)-V (y.1,y.2.val)} ≤ (T-b)*M/k) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, A y-V y = 0 → Gu y-Gv y = 0) ∧
      (M=0 → ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, Gu y=Gv y) ∧
      (∀ k : ℝ, 0 ≤ k →
        (∫⁻ t, ∫⁻ x, ‖min (A (x,t)-V (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂volume.restrict (Ioo b T)) ≤
          (C:ℝ≥0∞)*(ENNReal.ofReal M)^(p.val/(n:ℝ))*
            ENNReal.ofReal ((2:ℝ)^(p.val-2)*k*M)) ∧
      (∀ k : ℝ, 0 < k →
        Integrable (fun y => |min (A y-V y) k|^(p.val+p.val/(n:ℝ)))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
        (∫ y, |min (A y-V y) k|^(p.val+p.val/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
          (C:ℝ)*(2:ℝ)^(p.val-2)*k*M^(1+p.val/(n:ℝ)) ∧
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).real {y | k < A y-V y} ≤
          ((C:ℝ)*(2:ℝ)^(p.val-2))*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ)))) ∧
      (0 < M → ∀ k : ℝ, 0 < k →
        Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1))
          ((PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).restrict {y | k < A y-V y ∧ A y-V y ≤ 2*k}) ∧
        (∫ y in {y | k < A y-V y ∧ A y-V y ≤ 2*k}, ‖Gu y-Gv y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
          (2*(2:ℝ)^(p.val-2))^((p.val-1)/p.val)*M*(T-b)^(1/p.val)*k^((p.val-2)/p.val) ∧
        (∫ y in {y | k < A y-V y ∧ A y-V y ≤ 2*k}, ‖Gu y-Gv y‖^(p.val-1)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
          ((2*(2:ℝ)^(p.val-2))^((p.val-1)/p.val)*((C:ℝ)*(2:ℝ)^(p.val-2))^(1/p.val))*
            M^(1+1/(n:ℝ))*k^(-1/(n:ℝ))) ∧
      Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        Cf*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*M^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_raw_difference_level_bands n hn p hp2
  have hCpos : 0 < (C:ℝ) := by exact_mod_cast hC
  let L := (2*(2:ℝ)^(p.val-2))^((p.val-1)/p.val)
  let B := L*((C:ℝ)*(2:ℝ)^(p.val-2))^(1/p.val)
  have hL : 0 < L := Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) _
  have hB : 0 < B := mul_pos hL (Real.rpow_pos_of_pos (mul_pos hCpos (Real.rpow_pos_of_pos (by norm_num) _)) _)
  obtain ⟨Cf,hCf,Hf⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_dyadic_flux_constant n hn p hp2 L B hL hB
  refine ⟨C,Cf,hC,hCf,?_⟩
  intro R hR b T hbt
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v,zu,zv,du,dv,A,V,Gu,Gv,hinit,hlat,hEu,hEv,hequ,heqv,hrawA,hrawV,hweakV,hsA,hsV,hsU,horder,htrace,hjoint,hfi,hM,hMS,htrunc,hmass,hlow,hzero,hzeroM,hmom,hhigh,hbands⟩ :=
    H R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  let D := PParabolic.euclideanBall (n := n) (4*R)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have hg := hrawA.gradient_memLp.sub hrawV.gradient_memLp
  have hi : Integrable (fun y => ‖Gu y-Gv y‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    simpa only [p.q_toReal,Pi.sub_apply] using hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hflux := (PParabolic.Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) p (fun y => Gu y-Gv y) hi).1
  refine ⟨v,zu,zv,du,dv,A,V,Gu,Gv,hinit,hlat,hEu,hEv,hequ,heqv,hrawA,hrawV,hweakV,hsA,hsV,hsU,horder,htrace,hjoint,hfi,hM,hMS,htrunc,hmass,hlow,hzero,hzeroM,hmom,hhigh,hbands,hflux,?_⟩
  by_cases hM0 : (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)=0
  · have he : (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hzeroM hM0] with y hy
      change ‖Gu y-Gv y‖^(p.val-1)=0
      rw [hy,sub_self,norm_zero,Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
    rw [he]
    positivity
  · have hMpos := lt_of_le_of_ne hM (Ne.symm hM0)
    obtain ⟨J,hJ⟩ := horder
    have hnraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ A y-V y :=
      hJ.mono fun _ h => sub_nonneg.mpr h.2.1
    exact Hf (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) (fun y => A y-V y)
      (hrawA.value_memLp.aestronglyMeasurable.sub hrawV.value_memLp.aestronglyMeasurable) hnraw (fun y => Gu y-Gv y) hflux hzero
      _ (T-b) hMpos (sub_pos.mpr hbt) (fun k hk => (hbands hMpos k hk).2.1)
      (fun k hk => (hbands hMpos k hk).2.2)
end Wiener.Necessity
