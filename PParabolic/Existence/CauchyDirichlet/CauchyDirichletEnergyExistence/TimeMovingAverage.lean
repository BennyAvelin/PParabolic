/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeCarrier
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MovingAverage
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeAverageLp
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Moving cell averages on the actual source time carrier. -/
@[expose] public section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The actual-time uniform average of a Bochner class. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hqfin : q ≠ ∞) (j : ℕ) (f : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j
    ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E).symm f))

private theorem dd12_movingProfile_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) {f g : PParabolic.FunctionSpaces.Evolution.Time a b → E}
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] g) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN f = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN g := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile
  congr 1
  funext k
  unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
  congr 1
  apply integral_congr_ae
  exact ae_restrict_of_ae hfg

/-- The time-class average is represented by the literal source-cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage_repr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → E) (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (j : ℕ) :
    let hN := Nat.zero_lt_succ j
    let profile := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN f
    let hp := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN f) q
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab q hqfin j (hf.toLp f) = hp.toLp profile := by
  let e := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E
  let g := e.symm (hf.toLp f)
  have hgf : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] f :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv_symm_coe a b q E (hf.toLp f)).trans hf.coeFn_toLp
  have heq := Wiener.Resolutivity.Dirichlet.dd12_movingProfile_congr hab (Nat.zero_lt_succ j) hgf
  have ha := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cellAverage_restrict hab q hqfin g j
  change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j g) = _
  rw [← ha]
  apply Lp.ext
  have h₁ := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ j)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ j) (fun t => g t.val)) q).coeFn_toLp
  have h₂ := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ j)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ j) f) q).coeFn_toLp
  filter_upwards [h₁, h₂] with t ht ht'
  exact ht.trans ((congrFun heq t).trans ht'.symm)

/-- Averaging strongly convergent source classes along the refining cells
preserves the same strong limit. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage_moving_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞)
    (f : ℕ → Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (u : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab q hqfin j (f j)) atTop (𝓝 u) := by
  let e := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E
  have hs : Tendsto (fun j => e.symm (f j)) atTop (𝓝 (e.symm u)) :=
    (e.symm.continuous.tendsto u).comp hf
  have h := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E).continuous.tendsto (e.symm u) |>.comp
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_movingCellAverage_tendsto hab q hqfin (fun j => e.symm (f j)) (e.symm u) hs)
  change Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab q hqfin j (f j)) atTop
    (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E (e.symm u))) at h
  rw [show PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E (e.symm u) = u from e.apply_symm_apply u] at h
  exact h
end Wiener.Resolutivity.Dirichlet
end
