/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
public import PParabolic.Analysis.ProjectionLpError
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletCompactness
import PParabolic.Analysis.CompactStrongApproximation
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Finite-rank approximation and a quantitative error estimate for the
original Dirichlet embedding. One existential sequence precedes every index,
vector and time family. All projections are the literal
orthogonal projections of its initial image spans. The residual is exactly the
operator norm of (Id - P_m) composed with the canonical value map. No time
compactness or evolution conclusion is asserted. -/

@[expose] public section

open MeasureTheory Filter Wiener.Evolution
open scoped Topology

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- For a supplied dense generator sequence, actual spatial compactness makes
the residual operator norm tend to zero. Compactness is discharged internally. -/
private theorem tendsto_norm_projection_residual_of_dense_range
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ξ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hξ : DenseRange (fun k => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (ξ k))) :
    let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
    Tendsto (fun m => ‖(ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) -
      PParabolic.Analysis.finiteRangeProjection J ξ m).comp J‖) atTop (𝓝 0) := by
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  apply PParabolic.Analysis.Internal.tendsto_norm_comp_of_isCompactOperator J
    (PParabolic.FunctionSpaces.DirichletSpace.isCompactOperator_toValueContinuousLinearMap hp)
    (fun m => ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m) 1
    (PParabolic.Analysis.Internal.norm_id_sub_finiteRangeProjection_le J ξ)
  intro x
  exact PParabolic.Analysis.Internal.tendsto_sub_finiteRangeProjection J ξ hξ x

/-- One actual source sequence gives the finite spans, lifts, contractions,
strong convergence, vanishing exact residual norm, the source integral error
estimate for every time profile, and a uniform error limit for every family
with one common Lp(V) integral budget. There are no projection, density,
compactness or residual-limit premises in this existence theorem. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_finite_value_projections_with_residual
    (hp : PParabolic.IsEnergyExponent n p) :
    let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
    ∃ ξ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      DenseRange (fun k => J (ξ k)) ∧
      Monotone (PParabolic.Analysis.finiteRangeSpan J ξ) ∧
      (∀ m, FiniteDimensional ℝ (PParabolic.Analysis.finiteRangeSpan J ξ m)) ∧
      (∀ m, PParabolic.Analysis.finiteRangeSpan J ξ m ≤ J.toLinearMap.range) ∧
      (∀ m, ∃ Q : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        J.comp Q = PParabolic.Analysis.finiteRangeProjection J ξ m) ∧
      (∀ m, ‖PParabolic.Analysis.finiteRangeProjection J ξ m‖ ≤ 1) ∧
      (∀ m, ‖ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m‖ ≤ 1) ∧
      (∀ m x, ‖PParabolic.Analysis.finiteRangeProjection J ξ m x‖ ≤ ‖x‖) ∧
      (∀ m x, ‖x - PParabolic.Analysis.finiteRangeProjection J ξ m x‖ ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun m => PParabolic.Analysis.finiteRangeProjection J ξ m x) atTop (𝓝 x)) ∧
      Tendsto (fun m => ‖(ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) -
        PParabolic.Analysis.finiteRangeProjection J ξ m).comp J‖) atTop (𝓝 0) ∧
      (∀ (b T : ℝ) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) → ∀ m,
        Integrable (fun t => ‖J (z t) - PParabolic.Analysis.finiteRangeProjection J ξ m (J (z t))‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∫ t, ‖J (z t) - PParabolic.Analysis.finiteRangeProjection J ξ m (J (z t))‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          ‖(ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J‖ ^ p.val *
            ∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ (b T : ℝ) (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        (∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) → ∀ A : ℝ,
        (∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) →
        (∀ m j,
          (∫ t, ‖J (z j t) - PParabolic.Analysis.finiteRangeProjection J ξ m (J (z j t))‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
            ‖(ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J‖ ^ p.val * A) ∧
        Tendsto (fun m =>
          ‖(ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J‖ ^ p.val * A)
          atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ j,
          (∫ t, ‖J (z j t) - PParabolic.Analysis.finiteRangeProjection J ξ m (J (z j t))‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ε := by
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  obtain ⟨ξ, hξ, hmono, hdim, hrange, hlift, hP, hR, hstrong⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_finite_value_projections (hn := hn) (ho := ho) (hb := hb) hp
  have hlim := Wiener.DirichletSpace.tendsto_norm_projection_residual_of_dense_range hp ξ hξ
  refine ⟨ξ, hξ, hmono, hdim, hrange, hlift,
    PParabolic.Analysis.Internal.norm_finiteRangeProjection_le J ξ, PParabolic.Analysis.Internal.norm_id_sub_finiteRangeProjection_le J ξ,
    hP, hR, hstrong, hlim, ?_, ?_⟩
  · intro b T z hz m
    exact PParabolic.Analysis.Internal.integral_norm_rpow_comp_le_opNorm p (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      ((ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J) z hz
  · intro b T z hz A hA
    exact PParabolic.Analysis.Internal.uniform_integral_norm_rpow_comp_of_tendsto_opNorm p (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (fun m => (ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J)
      hlim z hz A hA

end Wiener.DirichletSpace
