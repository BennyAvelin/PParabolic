/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawCapMoment
public import PParabolic.Regularity.Degenerate.ForcedFlux.MomentCoefficient
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity
/-- Actual capped moment and genuine membership give both the finite real
moment and its high-level distribution, with the exact source powers. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.actual_forced_cap_distribution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {b T : ℝ}
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (hn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ A y-V y)
    (C : ℝ≥0) (M k : ℝ) (hM : 0 ≤ M) (hk : 0 < k)
    (hm : (∫⁻ t, ∫⁻ x, ‖min (A (x,t)-V (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂volume.restrict (Ioo b T)) ≤
      (C:ℝ≥0∞)*(ENNReal.ofReal M)^(p.val/(n:ℝ))*
        ENNReal.ofReal ((2:ℝ)^(p.val-2)*k*M)) :
    Integrable (fun y => |min (A y-V y) k|^(p.val+p.val/(n:ℝ)))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    (∫ y, |min (A y-V y) k|^(p.val+p.val/(n:ℝ)) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
      (C:ℝ)*(2:ℝ)^(p.val-2)*k*M^(1+p.val/(n:ℝ)) ∧
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).real {y | k < A y-V y} ≤
      ((C:ℝ)*(2:ℝ)^(p.val-2))*M^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ))) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have ha : 0 ≤ p.val/(n:ℝ) := div_nonneg p.pos.le (Nat.cast_nonneg n)
  have hq : 0 ≤ p.val+p.val/(n:ℝ) := add_nonneg p.pos.le ha
  obtain ⟨hi,he⟩ := PParabolic.Regularity.Internal.Necessity.raw_capped_value_moment p hb A V Gu Gv hu hv hn k _ hk.le hq
  rw [he,PParabolic.Regularity.Internal.Necessity.forced_cap_moment_coefficient C _ k M _ hM ha] at hm
  have hbnd : 0 ≤ (C:ℝ)*(2:ℝ)^(p.val-2)*k*M^(1+p.val/(n:ℝ)) := by positivity
  have hr := (ENNReal.ofReal_le_ofReal_iff hbnd).mp hm
  refine ⟨hi,hr,?_⟩
  apply (PParabolic.Regularity.Internal.Necessity.high_level_measure_le_capped_moment (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (fun y => A y-V y) k _ hk hi).trans
  apply (div_le_div_of_nonneg_right hr (Real.rpow_nonneg hk.le _)).trans_eq
  rw [PParabolic.Regularity.Internal.Necessity.forced_cap_distribution_normalization ((C:ℝ)*(2:ℝ)^(p.val-2)) M k _ _ hk]
  congr 2
  ring
end Wiener.Necessity
