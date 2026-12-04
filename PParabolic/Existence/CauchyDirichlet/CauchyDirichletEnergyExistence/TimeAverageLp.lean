/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeCarrier
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeAverageBridge
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Transport of source time-cell averages as Bochner Lp classes. -/
@[expose] public section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- Averaging and restriction commute for every literal uniform partition. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cellAverage_restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞)
    (f : Lp E q (volume.restrict (Ioc a b))) (j : ℕ) :
    let hN := Nat.zero_lt_succ j
    let profile := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN (fun t => f t.val)
    let hp := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t => f t.val)) q
    hp.toLp profile =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j f) := by
  let hN := Nat.zero_lt_succ j
  let profile := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN (fun t => f t.val)
  let hp := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t => f t.val)) q
  let g := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j f
  have hg : (g : ℝ → E) =ᵐ[volume.restrict (Ioc a b)]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t) := by
    change ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto (q := q)
      a b hab Fact.out hqfin (fun t => f t) (Lp.memLp f)).1 j |>.1).toLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t)) =ᵐ[_] _
    exact ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto (q := q)
      a b hab Fact.out hqfin (fun t => f t) (Lp.memLp f)).1 j).1.coeFn_toLp
  apply Lp.ext
  have h₁ := hp.coeFn_toLp
  have h₂ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_coe a b q E g
  have h₃ := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving a b).quasiMeasurePreserving.ae hg
  filter_upwards [h₁, h₂, h₃] with t ht ht' ht''
  calc
    (hp.toLp profile) t = profile t := ht
    _ = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile a b j (fun t => f t) t.val :=
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cellAverageProfile_eq_timeProfile hab j (fun t => f t) t).symm
    _ = g t.val := ht''.symm
    _ = (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E g) t := ht'.symm
private theorem dd12_timeAverageProfile_congr {E : Type*} [NormedAddCommGroup E]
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

private theorem dd12_cellAverage_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞)
    (f : Lp E q (volume.restrict (Ioc a b))) :
    Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j f) atTop (𝓝 f) := by
  have havg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_cell_average_contraction_and_tendsto (q := q)
    a b hab Fact.out hqfin (fun t => f t) (Lp.memLp f)
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverageProfile, Lp.toLp_coeFn] using
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun j t => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (j + 1)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12UniformNodes a b j) (fun t => f t) t)
      (fun j => (havg.1 j).1) (fun t => f t) (Lp.memLp f)).2 havg.2

/-- Uniform time averages of the original actual-time Lp profile converge
strongly to that profile. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_timeAverage_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → E) (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun j =>
      let hN := Nat.zero_lt_succ j
      let profile := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN f
      let hp := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN f) q
      hp.toLp profile) atTop (𝓝 (hf.toLp f)) := by
  let equiv := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E
  let u := hf.toLp f
  let v := equiv.symm u
  have hv : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => v t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] f := by
    have h₁ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_coe a b q E v
    have h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E v = u := equiv.apply_symm_apply u
    rw [h₂] at h₁
    exact h₁.symm.trans hf.coeFn_toLp
  have h := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E).continuous.tendsto v |>.comp
    (Wiener.Resolutivity.Dirichlet.dd12_cellAverage_tendsto hab q hqfin v)
  have he : ∀ j,
      (let hN := Nat.zero_lt_succ j
       let profile := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN f
       let hp := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN f) q
       hp.toLp profile) =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j v) := by
    intro j
    have ha := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_cellAverage_restrict hab q hqfin v j
    have heq := Wiener.Resolutivity.Dirichlet.dd12_timeAverageProfile_congr hab (Nat.zero_lt_succ j) hv
    apply Lp.ext
    have h₁ := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ j)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ j) f) q).coeFn_toLp
    have h₂ := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ j)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ j) (fun t => v t.val)) q).coeFn_toLp
    rw [← ha]
    filter_upwards [h₁, h₂] with t ht ht'
    exact ht.trans ((congrFun heq t).symm.trans ht'.symm)
  change Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j v)) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E v)) at h
  rw [show PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E v = u from equiv.apply_symm_apply u] at h
  have heq : (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CellAverage a b hab q hqfin j v)) = (fun j =>
        let hN := Nat.zero_lt_succ j
        let profile := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hN f
        let hp := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN f) q
        hp.toLp profile) := funext (fun j => (he j).symm)
  rw [heq] at h
  exact h

end Wiener.Resolutivity.Dirichlet
end
