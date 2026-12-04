/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellData
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Exact normalized-cell shift-energy accounting for the original full-cylinder
rough field. This identifies the shift term in the discrete dual bounds. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Replacement

/-- A normalized-cell Lp shift class retains exactly the original cell p-energy. -/
private theorem norm_cellShift_rpow_eq {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (p : PParabolic.Exponent) {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    ‖(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a‖ ^ p.val =
      (t.val - s.val)⁻¹ *
        ∫ xt, ‖a xt‖ ^ p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  rw [← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp]
  have he : (∫ xt, ‖((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a) xt‖ ^ p.val
      ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) =
      ∫ xt, ‖a xt‖ ^ p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) :=
    integral_congr_ae ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
  rw [he, PParabolic.Existence.Internal.Replacement.normalizedCellMeasure]
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  rw [Measure.prod_smul_right, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hst).le, smul_eq_mul]

/-- Weighted normalized shift energies sum to the original space-time energy
exactly, including rough shifts with no time regularity. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.sum_cellShift_rpow_eq {n : ℕ} {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K) (p : PParabolic.Exponent)
    {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K,
      ‖(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k)).toLp a‖ ^ p.val) =
      ∫ xt, ‖a xt‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ha
  have he (k : Fin K) :
      ‖(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k)).toLp a‖ ^ p.val =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ *
        ∫ τ, (∫ x, ‖a (x, τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ) := by
    rw [Wiener.Replacement.norm_cellShift_rpow_eq p ha, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
    congr 1
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) := by
      dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
    exact integral_prod_symm _ (hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  simp_rw [he]
  rw [← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne', one_mul,
    ← PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hi.integral_prod_right,
    ← integral_prod_symm _ hi]
  rfl

end Wiener.Replacement
