/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.DifferenceQuotients
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
namespace Wiener.Evolution.AbstractEnergy

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.source_forward_difference_quotients {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (u d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hu : MemLp u q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : StrongDual ℝ X) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {a c : ℝ} (hba : b < a) (hac : a ≤ c) (hcT : c < T) :
    (∀ h : ℝ, 0 < h → c + h ≤ T →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val =
          h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a c, Integrable
        (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 h => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) < ∞ ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
        ENNReal.ofReal (h⁻¹) * ∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) ∧
    Tendsto (fun h : ℝ =>
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.forward_difference_quotients hbt q hq u d hu hd hweak hba hac hcT

end Wiener.Evolution.AbstractEnergy
