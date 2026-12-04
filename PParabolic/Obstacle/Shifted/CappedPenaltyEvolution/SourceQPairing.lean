/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.Balance
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- Assuming `hW` identifies `W` with the source graph value, the time-dual
pairing of the original forcing equals its product integral against `W`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_source_q_pairing_product {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : d.X) (W : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hW : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      W (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) :
    (∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)).1 t (w.1 t)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) = ∫ y, d.q y * W y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let qLp := Classical.choose (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_source_q_test_pairing n p d)
  have hq := (Classical.choose_spec (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_source_q_test_pairing n p d)).1
  have hpair := (Classical.choose_spec (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_source_q_test_pairing n p d)).2
  let qTest := Classical.choose (hpair w)
  have ht := (Classical.choose_spec (hpair w)).1
  have hi := (Classical.choose_spec (hpair w)).2
  have hqq : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] d.q := by
    have hh : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] d.q := by
      change ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).toLp (fun y => d.q y) : PParabolic.Space n × ℝ → ℝ) =ᵐ[_] d.q
      exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).coeFn_toLp
    exact hq.trans hh
  have htw : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      qTest (x,t) = W (x,t) := by
    filter_upwards [ht, hW] with t ht hw
    filter_upwards [ht, hw] with x ht hw
    exact ht.trans hw.symm
  have hwt : (qTest : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] W := by
    have hm : MeasurableSet {y : PParabolic.Space n × ℝ | qTest y = W y} :=
      (Lp.stronglyMeasurable qTest).measurableSet_eq_fun (Lp.stronglyMeasurable W)
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htw)
  calc
    _ = ∫ y, qLp y * qTest y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hi
    _ = ∫ y, d.q y * W y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      apply integral_congr_ae
      filter_upwards [hqq, hwt] with y hq' hw'
      exact congrArg₂ (· * ·) hq' hw'
end Wiener.Resolutivity.Obstacle
end
