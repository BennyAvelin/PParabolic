/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyPairGeneric
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Pairing of Bochner representatives. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The dual pairing agrees with the integral of the fixed representatives. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lp_dual_pairing_raw {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure α) (p : PParabolic.Exponent)
    (f : α → StrongDual ℝ V) (hf : MemLp f p.dual.q μ)
    (v : α → V) (hv : MemLp v p.q μ) :
    let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    (((ContinuousLinearMap.apply ℝ ℝ).flip).lpPairing μ p.dual.q p.q)
      (hf.toLp f) (hv.toLp v) = ∫ t, f t (v t) ∂μ := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lp_dual_pairing_integral μ p (hf.toLp f) (hv.toLp v)
  calc
    _ = ∫ t, (hf.toLp f) t ((hv.toLp v) t) ∂μ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with t ht hu
      rw [ht, hu]
end Wiener.Resolutivity.Dirichlet
end
