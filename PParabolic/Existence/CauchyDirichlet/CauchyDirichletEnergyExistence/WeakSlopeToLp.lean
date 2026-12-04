/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeClassBridge
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Weak convergence of the slopes of the actual Euler profiles. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Transport the fixed weak-limit slope classes to the actual Euler slopes. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_slope_convergence_actual_toLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD) (σ : ℕ → ℕ)
    (dN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hdN : ∀ N, (fun t => dN N t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab N (knots N))
    (hweak : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L (dN (σ j))) atTop (𝓝 (L dlim))) :
    ∃ hdn : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k =>
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
    ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((hdn j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k =>
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc))))))
        atTop (𝓝 (L ((Lp.memLp dlim).toLp (fun t => dlim t)))) := by
  have hex j := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_slope_class_eq p hD hab (σ j) (knots (σ j))
    (dN (σ j)) (hdN (σ j))
  choose hdn hEq using hex
  refine ⟨hdn, ?_⟩
  intro L
  simpa only [hEq, Lp.toLp_coeFn] using hweak L
end Wiener.Resolutivity.Dirichlet
end
