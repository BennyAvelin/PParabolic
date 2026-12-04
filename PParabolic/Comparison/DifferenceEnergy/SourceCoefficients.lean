/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.ResidualCoefficients
public import PParabolic.Comparison.DifferenceEnergy.Coefficients
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_averaged_coefficient_classes {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (h : ℝ) (hh : 0 < h):
    ∃ Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)),
    ∃ F : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
        (Q t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv (x,t.val))) ∧
      MemLp (PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v) 2 ((volume.restrict D).prod volume) ∧
      MemLp (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv) p.dual.q ((volume.restrict D).prod volume) ∧
      ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b (T-h)),
        (∀ y, 0 ≤ phi.val y) →
        (∫ y, PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v y*phi.val y+
          inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv y)
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y) ∂(volume.restrict D).prod volume) ≤ 0 := by
  have havg := PParabolic.Comparison.Internal.Necessity.difference_averaged_residual p n D b T u v Gu Gv hu hv hL2 hres h hh
  change MemLp (PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v) 2 ((volume.restrict D).prod volume) ∧
    MemLp (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv) p.dual.q ((volume.restrict D).prod volume) ∧ _ at havg
  have hle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (T-h) ≤
      (volume.restrict D).prod (volume : Measure ℝ) :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  obtain ⟨Q,F,hQs,hFs⟩ := PParabolic.Comparison.Internal.exists_mixed_coefficient_classes p hp.le D b (T-h)
    (PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v) (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv)
    (havg.1.mono_measure hle) (havg.2.1.mono_measure hle)
  exact ⟨Q,F,hQs,hFs,havg.1,havg.2.1,havg.2.2⟩
end Wiener.Necessity
