/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerStepScalar
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TerminalSameKnotsBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The Minty limsup inequality for a fixed source Euler family. -/
@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Assuming `hdual`, `hweak`, and `hendpoint` give the discrete equations, weak limits, and endpoint bounds for one knot family, the forcing integrals converge and the shifted-flux limsup is bounded by the limiting flux pairing. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_limsup_same_knots
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (hdual : ∀ N : ℕ, knots N 0 = 0 ∧ ∀ k : Fin (N + 1),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc)) +
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ)) k =
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) k)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak :
      (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => knots (σ j) k.succ) p.q).toLp
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ)))) atTop (𝓝 (L (hu.toLp u)))) ∧
      (∃ (uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
        (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.zero_lt_succ (σ j))
            (knots (σ j)) p.q).toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (knots (σ j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))) atTop (𝓝 (L (huhat.toLp uhat)))) ∧
        huhat.toLp uhat = hu.toLp u) ∧
      (∃ hdn : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((hdn j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))))) atTop (𝓝 (L (hd.toLp d)))) ∧
      (∃ hbn : ∀ j, MemLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((hbn j).toLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))))) atTop (𝓝 (L (hflux.toLp flux)))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      ((fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)))
    (hendpoint :
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
      (∀ (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (knots (σ j)) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        Tendsto (fun j => ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
          (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.ValueLp D),
        Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1))))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
      ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1)))‖ ^ 2 : ℝ) : EReal)) atTop)
 :
    (Tendsto (fun j => (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop
       (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
    (limsup (fun j => (((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) : ℝ) : EReal)) atTop ≤
      ((∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) := by
  have hscalar : ∀ N : ℕ, knots N 0 = 0 ∧ ∀ k : Fin (N + 1),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1)
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.zero_lt_succ N) k.succ)
      ∀ v : PParabolic.MixedGraph p hD,
      tau⁻¹ * PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ - knots N k.castSucc)) v +
      tau⁻¹ * (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v ∂μ) =
      tau⁻¹ * (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v ∂μ) := by
    intro N
    refine ⟨(hdual N).1, ?_⟩
    intro k
    dsimp only
    intro v
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_step_scalar hn p hD hDb hab F N (knots N) k ((hdual N).2 k) v
  have hbound := fun N => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_terminal_same_knots_bound hn p hD hDb hab F N
    (knots N) (hdual N).1 (hdual N).2
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_source_limsup hn p hD hDb hab F knots hscalar σ hσ u d flux U
    hu hd hflux hweak hendpoint hbound
end Wiener.Resolutivity.Dirichlet
end
