/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.ConjugateExponent
import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- A dual Lp path induces the continuous source time-pairing functional. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.exists_sourceTimeDualPairing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {a b : ℝ} (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ J : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      ∀ (v : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        J (hv.toLp v) = ∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let J : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q p.q) (hd.toLp d)
  refine ⟨J,?_⟩
  intro v hv
  dsimp only [J]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp,hv.coeFn_toLp] with t ht hv'
  rw [ht,hv']
  rfl
end Wiener.Resolutivity.Dirichlet
end
