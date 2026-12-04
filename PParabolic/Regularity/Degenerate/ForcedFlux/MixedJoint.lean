/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution LocalEnergy
/-- The actual forced original and homogeneous replacement yield the mixed
joint equation with the SAME original f and ORIGINAL two physical fluxes. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_mixed_joint_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (A : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A G)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (V : PParabolic.Space n × ℝ → ℝ) (Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hrawv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (hweakv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V Gv)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, -(A (y.1,y.2.val)-V (y.1,y.2.val))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)+
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))-PParabolic.Equation.pFlux p (Gv (y.1,y.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f y*(φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hu := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation hn p ho hb hp hbt P z d hE f hf heq A G hraw hshare φ
  have hv := hweakv.equation φ
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V Gv φ)] at hv
  have hiu : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (D := D) (b := b) (T := T)
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ)).mpr (memLp_one_iff_integrable.mpr
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hraw) hb φ.property.1 φ.property.2.1))))
  have hiv : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V Gv φ (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (D := D) (b := b) (T := T)
      (f := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V Gv φ)).mpr (memLp_one_iff_integrable.mpr
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hrawv) hb φ.property.1 φ.property.2.1))))
  have he : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => -(A (y.1,y.2.val)-V (y.1,y.2.val))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)+
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))-PParabolic.Equation.pFlux p (Gv (y.1,y.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val))) =
      (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ (y.1,y.2.val)-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V Gv φ (y.1,y.2.val)) := by
    funext y
    rw [inner_sub_left]
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [he]
  have hisub := integral_sub hiu hiv
  change (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p A G φ (y.1,y.2.val)-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V Gv φ (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = _ at hisub
  rw [hisub,hv,sub_zero]
  exact hu
end Wiener.Necessity
