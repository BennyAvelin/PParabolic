/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.NonlinearTest
public import PParabolic.Comparison.DifferenceEnergy.SourcePrimitive
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
/-- The original source inequality with the genuine nonlinear time primitive,
obtained by product absolute integrability and Fubini, before taking h to zero. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_moving_power_inequality {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.toW1pFunction.grad)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta →
      Integrable (fun y => PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v y *
        PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun z => v z-u z) y)
        ((volume.restrict D).prod volume) ∧
      Integrable (fun y => (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h (fun z => v z-u z) y)^ell * deriv eta y.2)
        ((volume.restrict D).prod volume) ∧
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
        (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h (fun z => v z-u z) (x,t.val))^ell*deriv eta t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
        inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv (x,t.val))
          (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T h ell eta (fun z => v z-u z)
            (fun z => Gv z-Gu z) (x,t.val))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ≤ 0 := by
  obtain ⟨delta,B,hd,hB,hBe,hall⟩ := PParabolic.Comparison.Internal.Necessity.difference_moving_nonlinear_test p hp D hD b T hbt
    u v Gu Gv hu hv hL2 hbounded htrace hres ell hell eta heta hc hs heta0
  refine ⟨delta,hd,?_⟩
  intro h hh hhd
  obtain ⟨hsnew,Z,hZ,hsec,hpos,hQi,hFi,hineq⟩ := hall h hh hhd
  obtain ⟨M,hM⟩ := hbounded
  have hL := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  have hw := hL.2.sub hL.1
  have hprim := PParabolic.Comparison.Internal.source_steklov_power_primitive D b T (fun y => v y-u y) hw M hM h ell hh hell eta heta hc hsnew
  have hiQ : Integrable (fun y => PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v y *
      PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun z => v z-u z) y)
      ((volume.restrict D).prod volume) := by
    apply hprim.1.congr
    exact Eventually.of_forall fun y => by
      dsimp [PParabolic.Comparison.Internal.Necessity.differenceResidualValue,PParabolic.Comparison.Internal.Necessity.movingPowerTestValue,PParabolic.Comparison.Internal.zeroExtendedAverageValue]
      ring
  refine ⟨hiQ,hprim.2.1,?_⟩
  have hQeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
      PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v (x,t.val)*
        PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun y => v y-u y) (x,t.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
        (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h (fun y => v y-u y) (x,t.val))^ell*deriv eta t.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) := by
    calc
      _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
        PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v (x,t.val)*
          (ell*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h (fun y => v y-u y) (x,t.val))^(ell-1))*eta t.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun x => by
          dsimp [PParabolic.Comparison.Internal.Necessity.movingPowerTestValue]
          ring)
      _ = _ := hprim.2.2
  rw [integral_add hQi hFi,hQeq] at hineq
  exact hineq
end Wiener.Necessity
