/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.Analysis.DenseFiniteProjections
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Actual finite orthogonal approximations for the Dirichlet-to-L² value map.
Separability is produced from restricted Euclidean Lebesgue measure; the source
data need not supply a dense sequence, projections, or compactness. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace Wiener

/-- L² on any restricted Euclidean Lebesgue domain is separable, including the
empty domain. No geometric or Sobolev exponent assumption is needed here. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.separableSpace_valueLp {n : ℕ} (D : Set (PParabolic.Space n)) :
    TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) := by
  have : Fact ((2 : ENNReal) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

namespace DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The canonical dense Dirichlet value map produces increasing finite spans,
with actual H-orthogonal projections, both contraction bounds, and strong
convergence for every H datum. The exponent retains the strict source range. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_finite_value_projections
    (hp : PParabolic.IsEnergyExponent n p) :
    let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
    ∃ v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      DenseRange (fun k => J (v k)) ∧
      Monotone (PParabolic.Analysis.finiteRangeSpan J v) ∧
      (∀ m, FiniteDimensional ℝ (PParabolic.Analysis.finiteRangeSpan J v m)) ∧
      (∀ m, PParabolic.Analysis.finiteRangeSpan J v m ≤ J.toLinearMap.range) ∧
      (∀ m, ∃ Q : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        J.comp Q = PParabolic.Analysis.finiteRangeProjection J v m) ∧
      (∀ m x, ‖PParabolic.Analysis.finiteRangeProjection J v m x‖ ≤ ‖x‖) ∧
      (∀ m x, ‖x - PParabolic.Analysis.finiteRangeProjection J v m x‖ ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun m => PParabolic.Analysis.finiteRangeProjection J v m x) atTop (𝓝 x) := by
  let _ := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  exact PParabolic.Analysis.Internal.exists_finite_range_projections (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp)
    (PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp)

end DirichletSpace
end Wiener
end
