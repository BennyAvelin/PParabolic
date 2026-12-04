/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! The actual Dirichlet gradient, repeated in time on a normalized cell. Its
Lp norm is exactly the original spatial gradient norm; no new carrier or
stronger assumption is imposed on the Dirichlet elements. -/

public section

open MeasureTheory

namespace Wiener.Replacement

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
  {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Literal repetition of the actual spatial gradient over a probability time
cell, as a linear isometry. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.cellGradient :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).comp
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry

/-- The product representative is exactly the actual spatial weak gradient
almost everywhere, independent of time. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.cellGradient_ae (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.Existence.Internal.Replacement.cellGradient ν z : PParabolic.Space n × β → PParabolic.HilbertVec n) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod ν]
      (fun xt => z.gradientLp xt.1) :=
  Lp.coeFn_compMeasurePreserving z.gradientLp measurePreserving_fst

/-- The source p>2 condition supplies the existing L2 Sobolev threshold. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have ht : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 :=
    (div_lt_iff₀ hd).mpr (by linarith only [hn0])
  exact ht.trans hp

end Wiener.Replacement
