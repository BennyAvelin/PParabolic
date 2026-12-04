/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyBochnerL2Limit
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A bounded measurable cutoff on a finite source cylinder has one L2
spatial-section path belonging to every finite-exponent time class. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_cutoff_L2_time_path {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (a b : ℝ) (r : ℝ≥0∞)
    (B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (hBm : Measurable B)
    (C : ℝ) (_hC : 0 ≤ C) (hbound : ∀ z, ‖B z‖ ≤ C) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D),
      MemLp w r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (w t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => B (x,t)) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
  have hB : MemLp B 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    MemLp.of_bound hBm.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D a b (E := ℝ) 2 (by norm_num)
  let w := e (hB.toLp B)
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (w t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,t) := by
    have hreps : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (hB.toLp B) (x,t) = B (x,t) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB.coeFn_toLp)
    filter_upwards [he (hB.toLp B),hreps] with t ht hv
    exact ht.trans hv
  let one : Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D) := Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) 1
  have htime : MemLp (fun t => w t) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply MemLp.of_bound (Lp.aestronglyMeasurable w) (C * ‖one‖)
    filter_upwards [hs] with t ht
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht,Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) (1 : ℝ)] with x hx hone
    rw [hx,hone]
    simpa only [Function.const_apply, norm_one, mul_one] using hbound (x,t)
  exact ⟨w,htime,hs⟩
end Wiener.Resolutivity.Dirichlet
end
