/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import Mathlib.Tactic
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Integral balance for the time duality pairing. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- A pointwise dual balance integrates against every Bochner test. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_pair_balance {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : PParabolic.Exponent) {a b : ℝ} (d z q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → V) (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hz : MemLp z p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (heq : (fun t => d t + z t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] q) :
    (∫ t, q t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) + ∫ t, z t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hv
  have hj := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hz hv
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [heq] with t ht
  rw [← ht]
  rfl
end Wiener.Resolutivity.Dirichlet
end
