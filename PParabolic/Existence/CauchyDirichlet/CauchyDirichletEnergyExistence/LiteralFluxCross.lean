/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiteralFluxLimit
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyCross
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Mixed source pairing limits for the literal averaged flux. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralCrossGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralCrossDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralCrossDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The literal averaged nonlinear flux pairs with the same weak Euler paths. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_weak_euler_pairing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j))
        (fun k => knots (σ j) k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ))))
        atTop (𝓝 (L (hu.toLp u))))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun j => ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
      (𝓝 (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  let z := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ)
  have hz (j : ℕ) : MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j)) _ p.q
  let β := fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j)
  have hβ (j : ℕ) : MemLp (β j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v (σ j)
  let B := fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t)
  have hB : MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F v hv
  have hs : Tendsto (fun j => (hβ j).toLp (β j)) atTop (𝓝 (hB.toLp B)) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_average_tendsto hn p hD hDb hab F v hv).comp hσ.tendsto_atTop
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_strong_dual_weak_pairing p z hz u hu β hβ B hB hweak hs
/-- The averaged nonlinear flux paired with the same averaged test converges
 to the source flux paired with the original test. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_test_pairing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun j => ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j) t
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v (σ j) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
      (𝓝 (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  let z := fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v (σ j)
  have hz (j : ℕ) : MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v (σ j)
  let β := fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v (σ j)
  have hβ (j : ℕ) : MemLp (β j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v (σ j)
  let B := fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t)
  have hB : MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F v hv
  have hs : Tendsto (fun j => (hβ j).toLp (β j)) atTop (𝓝 (hB.toLp B)) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_average_tendsto hn p hD hDb hab F v hv).comp hσ.tendsto_atTop
  have hzstrong : Tendsto (fun j => (hz j).toLp (z j)) atTop (𝓝 (hv.toLp v)) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_timeAverage_tendsto hab p.q (by simp [PParabolic.Exponent.q]) v hv).comp hσ.tendsto_atTop
  have hw : ∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((hz j).toLp (z j))) atTop (𝓝 (L (hv.toLp v))) :=
    fun L => (L.continuous.tendsto _).comp hzstrong
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_strong_dual_weak_pairing p z hz v hv β hβ B hB hw hs

end Wiener.Resolutivity.Dirichlet
end
