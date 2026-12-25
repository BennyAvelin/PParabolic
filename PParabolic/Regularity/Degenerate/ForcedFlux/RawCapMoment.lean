/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapMomentMembership
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity
/-- The actual finite cap moment agrees with its nested physical integral. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_capped_value_moment {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {b T : ℝ}
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (hn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ A y-V y)
    (k q : ℝ) (hk : 0 ≤ k) (hq : 0 ≤ q) :
    Integrable (fun y => |min (A y-V y) k|^q) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    (∫⁻ t, ∫⁻ x, ‖min (A (x,t)-V (x,t)) k‖ₑ^q
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂volume.restrict (Ioo b T)) =
    ENNReal.ofReal (∫ y, |min (A y-V y) k|^q ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have hi := PParabolic.Regularity.Internal.Necessity.integrable_capped_norm_rpow (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (fun y => A y-V y) (hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable) hn k q hk hq
  refine ⟨hi,?_⟩
  have he : (fun y : PParabolic.Space n × ℝ => ‖min (A y-V y) k‖ₑ^q) =
      (fun y => ENNReal.ofReal (|min (A y-V y) k|^q)) := by
    funext y
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq]
    rw [← Real.norm_eq_abs,ofReal_norm]
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)]
  have hm := hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change _ = ∫⁻ y, ENNReal.ofReal (|min (A y-V y) k|^q)
    ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))
  rw [lintegral_prod_symm _ hm]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  exact congrFun he (x,t)
end Wiener.Necessity
