/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyVariationalFromLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyWeakFluxProjection
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsupOnly
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Fold the source variational inequality before Minty's identification. -/
@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
private def dd12RawVariational {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) : Prop :=
  ∀ (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD), MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
    0 ≤ (∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, flux t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

private theorem dd12_raw_variational_of_limsup {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    (ha : limsup (fun j => ((∫ t,
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (σ j + 1) (Nat.zero_lt_succ (σ j))
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) atTop ≤
      ((∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) : dd12RawVariational hn p hD hDb F u flux := by
  intro v hv
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_variational_from_limsup hn p hD hDb hab F knots σ hσ flux hflux
    hbn hweak u hu hstep v hv ha

private theorem dd12_raw_variational_of_bundles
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
 : dd12RawVariational hn p hD hDb F u flux := by
  obtain ⟨hbn, hβ⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_weak_flux_projection hn p hD hDb hab F knots σ
    u d flux hu hd hflux hweak
  apply dd12_raw_variational_of_limsup hn p hD hDb hab F knots σ hσ flux hflux
    hbn hβ u hu hweak.1
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_limsup_only hn p hD hDb hab F knots hdual σ hσ u d flux U
    hu hd hflux hweak hendpoint

/-- The actual source variational inequality follows for all source tests. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_variational_same_knots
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
 : ∀ (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD), MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
    0 ≤ (∫ t, flux t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, flux t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  exact Wiener.Resolutivity.Dirichlet.dd12_raw_variational_of_bundles hn p hD hDb hab F knots hdual σ hσ u d flux U
    hu hd hflux hweak hendpoint

end Wiener.Resolutivity.Dirichlet
end
