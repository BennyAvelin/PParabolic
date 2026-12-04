/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeTools
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Integrated monotonicity for the generic Euler step profiles. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Wiener.Existence.Rothe
open Wiener.Evolution

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_stepLp_pairing_monotone {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (a b : Fin N → StrongDual ℝ V) (x y : Fin N → V)
    (hcell : ∀ k, 0 ≤ (a k - b k) (x k - y k)) :
    0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN a - PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN b).1 t
        ((PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN x - PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN y).1 t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  have ha := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN a r).coeFn_toLp
  have hb := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN b r).coeFn_toLp
  have hx := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN x q).coeFn_toLp
  have hy := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN y q).coeFn_toLp
  have hd := Lp.coeFn_sub (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN a)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN b)
  have hv := Lp.coeFn_sub (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN x)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN y)
  apply integral_nonneg_of_ae
  filter_upwards [ha, hb, hx, hy, hd, hv] with t ha hb hx hy hd hv
  change (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN a - PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN b).1 t =
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN a).1 t -
      (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN b).1 t at hd
  change (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN x - PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN y).1 t =
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN x).1 t -
      (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN y).1 t at hv
  change (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN a).1 t = _ at ha
  change (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := r) hT hN b).1 t = _ at hb
  change (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN x).1 t = _ at hx
  change (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN y).1 t = _ at hy
  rw [hd, hv, ha, hb, hx, hy]
  exact hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t)

end Wiener.Existence.Rothe
end
