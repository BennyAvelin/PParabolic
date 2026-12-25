/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.LocalizedDual
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! The original cutoff profile has bounded H values from the literal raw height.
This proves the H-infinity premise of the energy-path theorem locally; it does
not assume an H path or global energy on a boundary-touching cylinder. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Restrict a genuine real-time Bochner profile to the actual open time type. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    {r : ℝ≥0∞} (hf : MemLp f r (volume.restrict (Ioo b T))) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hf
  exact hf

/-- A literal finite raw height bounds the actual localized H profile. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_infty_cutoffValue
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho} (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |(z t).val.fst x| ≤ M) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq (z t))) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨A, hA⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
  have hA0 : 0 ≤ A := (norm_nonneg (q 0)).trans (hA (mem_range_self 0))
  let w := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq (z t)
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_cutoffProfile (hn := hn) (hb := hb) q hq hcq hsq hz
  have hmeas := ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).comp_memLp' hw).aestronglyMeasurable
  apply MemLp.of_bound hmeas (measureUnivNNReal (PParabolic.FunctionSpaces.spatialMeasure D) ^ (2 : ℝ≥0∞).toReal⁻¹ * (A * M))
  filter_upwards [hbound] with t ht
  apply Lp.norm_le_of_ae_bound (mul_nonneg hA0 hM)
  filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq (z t), ht] with x hx hqx hMx
  change ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) x‖ ≤ A * M
  change (w t).scalarLp x = q x * (z t).val.fst x at hqx
  rw [hx, hqx, norm_mul]
  exact mul_le_mul (hA (mem_range_self x)) hMx (norm_nonneg _) hA0

end Wiener.LocalEnergy.Weak.Trace
end
