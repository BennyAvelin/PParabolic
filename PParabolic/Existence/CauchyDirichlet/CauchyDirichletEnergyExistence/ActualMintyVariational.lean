/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiteralEulerCross
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPairExpansion
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source variational limit from its literal monotonicity and endpoint bounds. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The four actual source pairings yield the limiting integral inequality. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_minty_variational_limit {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hbn : ∀ j, MemLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t)))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((hbn j).toLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile
        (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD)
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t)))))
        atTop (𝓝 (L (hflux.toLp flux))))
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hstep : ∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j))
        (fun k => knots (σ j) k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ))))
        atTop (𝓝 (L (hu.toLp u))))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hmono : ∀ j, 0 ≤ ∫ t,
      ((@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j) t)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v (σ j) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    (ha : limsup (fun j => ((∫ t,
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) atTop ≤
      ((∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) :
    0 ≤ (∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, flux t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let B := fun j => @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
    a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))
  let C := fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j)
  let w := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ)
  let z := fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v (σ j)
  have hC : ∀ j, MemLp (C j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v (σ j)
  have hw : ∀ j, MemLp (w j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j)) _ p.q
  have hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v (σ j)
  have hf := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_flux_test_pairing hn p hD hDb hab F knots σ hσ flux hflux hbn hweak v hv
  have hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_weak_euler_pairing hn p hD hDb hab F knots σ hσ u hu hstep v hv
  have hk := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_test_pairing hn p hD hDb hab F σ hσ v hv
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_integral_minty_limit p B C w z hbn hC hw hz hmono _ _ _ _ hf hg hk ha
end Wiener.Resolutivity.Dirichlet
end
