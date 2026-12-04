/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph

import PParabolic.Analysis.BidualTransfer
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The mixed Sobolev and Hilbert graph used in the product bidual argument. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener

/-- Assuming `hX` and `hH` assert surjectivity of the canonical bidual maps for `X`
and `H`, the canonical bidual map of their `L¹` product `WithLp 1 (X × H)` is
surjective. -/
private theorem productBidualSurjective
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hH : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H)) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (WithLp 1 (X × H))) := by
  classical
  let Y := WithLp 1 (X × H)
  let e : Y ≃L[ℝ] X × H := WithLp.prodContinuousLinearEquiv 1 ℝ X H
  let projX : Y →L[ℝ] X := WithLp.fstL 1 ℝ X H
  let projH : Y →L[ℝ] H := WithLp.sndL 1 ℝ X H
  let injX : X →L[ℝ] Y :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X H)
  let injH : H →L[ℝ] Y :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X H)
  have hDecompose (y : Y) : y = injX (projX y) + injH (projH y) := by
    apply e.injective
    calc
      e y = (projX y, projH y) := by rfl
      _ = (projX y, 0) + (0, projH y) := by simp
      _ = e (injX (projX y) + injH (projH y)) := by
        simp [injX, injH, e]
  intro B
  let restrictX : (X →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Y X ℝ).flip projX
  let restrictH : (H →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Y H ℝ).flip projH
  obtain ⟨x, hx⟩ := hX (B.comp restrictX)
  obtain ⟨z, hz⟩ := hH (B.comp restrictH)
  have hEvalX (L : Y →L[ℝ] ℝ) :
      B ((L.comp injX).comp projX) = L (injX x) := by
    have h := congrArg (fun T : StrongDual ℝ (StrongDual ℝ X) =>
      T (L.comp injX)) hx
    simpa [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      restrictX] using h.symm
  have hEvalH (L : Y →L[ℝ] ℝ) :
      B ((L.comp injH).comp projH) = L (injH z) := by
    have h := congrArg (fun T : StrongDual ℝ (StrongDual ℝ H) =>
      T (L.comp injH)) hz
    simpa [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      restrictH] using h.symm
  have hFunctionalDecompose (L : Y →L[ℝ] ℝ) :
      L = (L.comp injX).comp projX + (L.comp injH).comp projH := by
    ext y
    calc
      L y = L (injX (projX y) + injH (projH y)) :=
        congrArg L (hDecompose y)
      _ = L (injX (projX y)) + L (injH (projH y)) := map_add L _ _
      _ = ((L.comp injX).comp projX + (L.comp injH).comp projH) y := by
        simp [ContinuousLinearMap.comp_apply]
  have hEvaluation (L : Y →L[ℝ] ℝ) :
      B L = L (injX x + injH z) := by
    calc
      B L = B ((L.comp injX).comp projX + (L.comp injH).comp projH) :=
        congrArg B (hFunctionalDecompose L)
      _ = B ((L.comp injX).comp projX) +
          B ((L.comp injH).comp projH) := map_add B _ _
      _ = L (injX x) + L (injH z) := by rw [hEvalX, hEvalH]
      _ = L (injX x + injH z) := (map_add L _ _).symm
  refine ⟨injX x + injH z, ?_⟩
  ext L
  simpa [NormedSpace.dual_def] using (hEvaluation L).symm

private theorem hilbert_bidual_surjective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro B
  let L : StrongDual ℝ H := B.comp (innerSL ℝ)
  let x := (InnerProductSpace.toDual ℝ H).symm L
  refine ⟨x, ?_⟩
  ext f
  let y := (InnerProductSpace.toDual ℝ H).symm f
  have hy : innerSL ℝ y = f := (InnerProductSpace.toDual ℝ H).apply_symm_apply f
  change f x = B f
  rw [← hy]
  change inner ℝ y x = B (innerSL ℝ y)
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

private theorem zeroTrace_bidual_surjective {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD)) := by
  let S := PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD
  let f : PParabolic.FunctionSpaces.ZeroTraceClass p hD →ₗᵢ[ℝ] S :=
    { toFun := fun v => ⟨PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD v, v.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := by intros; rfl }
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨⟨v.val.val, v.property⟩, ?_⟩
    rfl
  let e : PParabolic.FunctionSpaces.ZeroTraceClass p hD ≃ₗᵢ[ℝ] S := LinearIsometryEquiv.ofSurjective f hsurj
  have hs := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule S
    (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD) (PParabolic.FunctionSpaces.Internal.SobolevFoundations.full_sobolev_banach p hD).2.2.2.2.1
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    (X := S) (Y := PParabolic.FunctionSpaces.ZeroTraceClass p hD) e.symm.toContinuousLinearEquiv hs

private theorem sourceMixedAmbient_reflexive {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D))) := by
  apply productBidualSurjective
  · exact zeroTrace_bidual_surjective p hD
  · exact hilbert_bidual_surjective (PParabolic.FunctionSpaces.ValueLp D)

private theorem sourceMixedClosed_bidual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (S : Submodule ℝ (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)))
    (hS : IsClosed (S : Set (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) := by
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule S hS (sourceMixedAmbient_reflexive p hD)

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) :=
  Wiener.sourceMixedClosed_bidual p hD (PParabolic.MixedGraph p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_isClosed p hD)


end Wiener
end

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.ParabolicSobolev

/-- (manuscript, `subsec:capacity-foundations`) and (manuscript, `lem:penalty`):
The continuous linear map from a zero-trace Sobolev class to its scalar-value
component. -/
def zeroTraceToValueLp {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) :
    FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      Lp ℝ p.q (FunctionSpaces.spatialMeasure D) :=
  (WithLp.fstL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL

end PParabolic.FunctionSpaces.Internal.ParabolicSobolev

end
