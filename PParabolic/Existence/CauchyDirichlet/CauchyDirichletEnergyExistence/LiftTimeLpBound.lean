/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftTimeDual
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Time Bochner membership of the actual lift derivative dual. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The actual lift derivative is bounded in its spatial Lp norm. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_time_Lp_uniform {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t‖ ≤ M := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := ⟨by
    rw [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_apply_univ]
    exact hDb.measure_lt_top⟩
  obtain ⟨_c, _C, _hc, _hC, hdata⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  obtain ⟨C, hC, hpoint⟩ := (hdata D hD hDb a b F).1
  let M : ℝ := (measureUnivNNReal (PParabolic.FunctionSpaces.spatialMeasure D) : ℝ) ^ p.dual.q.toReal⁻¹ * C
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (by positivity) _) hC
  refine ⟨M, hM, ?_⟩
  intro t
  apply Lp.norm_le_of_ae_bound hC
  filter_upwards [(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).coeFn_toLp,
    ae_restrict_mem hD.measurableSet] with x hx hxD
  change ‖(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t) x‖ ≤ C
  rw [hx]
  exact (hpoint t x hxD).2
end Wiener.Resolutivity.Dirichlet
end
