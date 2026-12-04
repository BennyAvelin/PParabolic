/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualLipschitzEstimate
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.Resolutivity.Obstacle

noncomputable section

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7BalanceGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7BalanceGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7BalanceDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7BalanceDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

private theorem c7_balance_eval_integrable {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} {q r : ℝ≥0∞}
    [ENNReal.HolderConjugate q r]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp (StrongDual ℝ E) r μ) (v : Lp E q μ) :
    Integrable (fun t => g t (v t)) μ := by
  let eval : StrongDual ℝ E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).flip
  exact memLp_one_iff_integrable.1
    (eval.memLp_of_bilin 1 (Lp.memLp g) (Lp.memLp v))

private noncomputable def c7_q_dualLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  exact ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)).mono_exponent le_top).toLp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)

private theorem c7_q_dualLp_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (c7_q_dualLp d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  exact ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)).mono_exponent le_top).coeFn_toLp

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_source_dual_time_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f b : d.XStar)
    (hfb : f + b = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
    (v : d.X) :
    (∫ t, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ t, b.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T =
    ∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)).1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hfInt : Integrable (fun t => f.1 t (v.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    Wiener.Resolutivity.Obstacle.c7_balance_eval_integrable f v
  have hbInt : Integrable (fun t => b.1 t (v.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    Wiener.Resolutivity.Obstacle.c7_balance_eval_integrable b v
  have hcoeAdd : (f + b : d.XStar) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => f.1 t + b.1 t) := Lp.coeFn_add f b
  have hbalance : (fun t => f.1 t (v.1 t) + b.1 t (v.1 t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)).1 t (v.1 t)) := by
    filter_upwards [hcoeAdd] with t ht
    have hpoint : (f + b : d.XStar).1 t =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)).1 t :=
      congrArg (fun g : d.XStar => g.1 t) hfb
    have hpoint' : f.1 t + b.1 t =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)).1 t := by
      exact ht.symm.trans hpoint
    exact congrArg (fun g : StrongDual ℝ d.V => g (v.1 t)) hpoint'
  calc
    (∫ t, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ t, b.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      ∫ t, (f.1 t (v.1 t) + b.1 t (v.1 t))
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := (integral_add hfInt hbInt).symm
    _ = _ := integral_congr_ae hbalance

/-- The original forcing has a time-dual pairing identity against each source
test, represented by a product integral. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_source_q_test_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      qLp =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) ∧
      ∀ v : d.X,
        ∃ qTest : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
            qTest (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.1 t) x) ∧
          (∫ t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)).1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, qLp y * qTest y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  refine ⟨Wiener.Resolutivity.Obstacle.c7_q_dualLp d, Wiener.Resolutivity.Obstacle.c7_q_dualLp_ae d, ?_⟩
  intro v
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_dual_pairing_eq_lp_integral p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d) (Wiener.Resolutivity.Obstacle.c7_q_dualLp d) (Wiener.Resolutivity.Obstacle.c7_q_dualLp_ae d) v

end
end Wiener.Resolutivity.Obstacle
end
