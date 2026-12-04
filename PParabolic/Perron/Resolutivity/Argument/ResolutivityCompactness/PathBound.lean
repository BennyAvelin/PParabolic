/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Analysis.Normed.Group.Defs
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Argument

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

private theorem rfub4_norm_bounded_by_constant {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (u : Lp E p.q μ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) :
    ‖u‖ ≤ M * μ.real Set.univ ^ (1 / p.val) := by
  let c := (Lp.const p.q μ) M
  have hc := Lp.coeFn_const p.q μ M
  have hn : ‖u‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu, hc] with x hx hy
    change c x = M at hy
    rw [hy, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hx
  have hcNorm := Lp.norm_const' p.q μ M p.q_ne_zero p.q_lt_top.ne
  simp only [PParabolic.Exponent.q_toReal, Real.norm_eq_abs, abs_of_nonneg hM] at hcNorm
  exact hn.trans hcNorm.le

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_path_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (S : ℝ) (hS : 0 ≤ S)
    (hU : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u.value u.path)
    (hsup : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t‖ ≤ S) :
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u.value‖ ≤
      S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hbound : ∀ᵐ t ∂ν, ‖(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u.value) t‖ ≤ S := by
    filter_upwards [hU.holds, ae_restrict_mem measurableSet_Ioo] with t hpath ht
    have heq : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u.value) t =
        u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) := by
      simpa only [dif_pos ht] using hpath
    rw [heq]
    exact hsup _
  exact Wiener.Resolutivity.Argument.rfub4_norm_bounded_by_constant p
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u.value)
    S hS hbound

end Wiener.Resolutivity.Argument
end
