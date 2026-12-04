/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.JointEquation
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! Energy-to-raw homogeneous weak adapters, with all joint tests derived. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Energy
open Evolution

/-- Linearity in the actual compact smooth test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.weakIntegrand_add_test {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {φ ψ : PParabolic.Space n × ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (φ+ψ) y =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y+PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g ψ y := by
  have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ+ψ) y =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y := by
    rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,fderiv_add (hφ y) (hψ y)]
    rfl
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ+ψ) y =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y+PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ+ψ) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
      fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i,0)+fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [fderiv_add (hφ y) (hψ y)]
    rfl
  rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,ht,hg,inner_add_right,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
  ring

/-- Signed compact joint tests follow by a smooth nonnegative decomposition,
not by an additional equation premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_joint_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    φ.property.2.1 (ho.prod isOpen_Ioo) φ.property.2.2
  obtain ⟨M,hM⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  let A := max M 0
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨A • χ,hχ.const_smul A,hcχ.smul_left,
      (tsupport_smul_subset_right (fun _ => A) χ).trans hsχ⟩
  have hψ0 (y : PParabolic.Space n × ℝ) : 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) y :=
    mul_nonneg (le_max_right M 0) (hχ01 y).1
  have hsum0 (y : PParabolic.Space n × ℝ) : 0 ≤ ((φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) y := by
    change 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y+A*χ y
    by_cases hy : y ∈ tsupport (φ : PParabolic.Space n × ℝ → ℝ)
    · rw [subset_of_mem_nhdsSet hχ1 hy,mul_one]
      have hbound := hM y
      rw [Real.norm_eq_abs] at hbound
      have hneg := neg_abs_le ((φ : PParabolic.Space n × ℝ → ℝ) y)
      have hMA : M ≤ A := le_max_left M 0
      linarith only [hbound,hneg,hMA]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_add]
      exact hψ0 y
  have hplus := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_joint_equation_nonnegative hp hbt P z d hE heq u g hraw hshare
    (φ+ψ) hsum0
  have hminus := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_joint_equation_nonnegative hp hbt P z d hE heq u g hraw hshare
    ψ hψ0
  have hlin : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (φ+ψ) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)+
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (φ+ψ) =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ+PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g ψ :=
      funext fun y => PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.weakIntegrand_add_test p u g (φ.property.1.differentiable (by simp))
        (ψ.property.1.differentiable (by simp)) y
    rw [hfun]
    exact integral_add ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hraw) hb φ.property.1 φ.property.2.1))
      ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hraw) hb ψ.property.1 ψ.property.2.1))
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g
    ((φ : PParabolic.Space n × ℝ → ℝ)+(ψ : PParabolic.Space n × ℝ → ℝ)) y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 at hplus
  rw [hplus,hminus,add_zero] at hlin
  exact hlin.symm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_fullEnergy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T u g ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) := by
  obtain ⟨u,g,hraw,hs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile ho hb z hE.1
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hs,hE.2.2.1] with t ht hPt
    exact ⟨ht.1.trans hPt,ht.2⟩
  refine ⟨u,g,⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hraw)),?_⟩,hshare⟩
  intro φ
  exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_joint_equation hn p ho hb hp hbt P z d hE heq u g hraw hshare φ

end Wiener.LocalEnergy.Upper.Energy
