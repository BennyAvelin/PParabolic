/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerFamilyUnscaled
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyIntegrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ForcingIntegrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.DualEvaluationIntegrable
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Integrability of the source terms on each time cell. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The shifted flux has integrable fixed-vector evaluations on a time cell. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_cell_flux_integrable {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (w v : PParabolic.MixedGraph p hD) (k : Fin (N + 1)) :
    Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t w v)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)
  have hμ : μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  have hB := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_integrable hn p hD hDb F w).mono_measure hμ
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_dual_evaluation_integrable (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    μ _ hB v
/-- The lift forcing has integrable fixed-vector evaluations on a time cell. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_cell_forcing_integrable {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : ℕ) (v : PParabolic.MixedGraph p hD) (k : Fin (N + 1)) :
    Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)
  have hμ : μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  have hQ := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable_minty hn p hD hDb F).mono_measure hμ
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_dual_evaluation_integrable (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    μ _ hQ v
end Wiener.Resolutivity.Dirichlet
end
