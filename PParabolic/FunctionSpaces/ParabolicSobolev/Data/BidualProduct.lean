/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.BidualTransfer
public import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.MeasureTransfer
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.GraphClosed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity.Data

private theorem sumProduct_bidual_surjective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (WithLp 1 (X × Y))) := by
  classical
  let Z := WithLp 1 (X × Y)
  let e : Z ≃L[ℝ] X × Y := WithLp.prodContinuousLinearEquiv 1 ℝ X Y
  let projX : Z →L[ℝ] X := WithLp.fstL 1 ℝ X Y
  let projY : Z →L[ℝ] Y := WithLp.sndL 1 ℝ X Y
  let injX : X →L[ℝ] Z := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X Y)
  let injY : Y →L[ℝ] Z := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X Y)
  have hDecompose (z : Z) : z = injX (projX z) + injY (projY z) := by
    apply e.injective
    calc
      e z = (projX z, projY z) := by rfl
      _ = (projX z, 0) + (0, projY z) := by simp
      _ = e (injX (projX z) + injY (projY z)) := by simp [injX, injY, e]
  intro B
  let restrictX : (X →L[ℝ] ℝ) →L[ℝ] (Z →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Z X ℝ).flip projX
  let restrictY : (Y →L[ℝ] ℝ) →L[ℝ] (Z →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Z Y ℝ).flip projY
  obtain ⟨x, hx⟩ := hX (B.comp restrictX)
  obtain ⟨y, hy⟩ := hY (B.comp restrictY)
  have hEvalX (L : Z →L[ℝ] ℝ) :
      B ((L.comp injX).comp projX) = L (injX x) := by
    have h := congrArg (fun T : StrongDual ℝ (StrongDual ℝ X) =>
      T (L.comp injX)) hx
    simpa [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      restrictX] using h.symm
  have hEvalY (L : Z →L[ℝ] ℝ) :
      B ((L.comp injY).comp projY) = L (injY y) := by
    have h := congrArg (fun T : StrongDual ℝ (StrongDual ℝ Y) =>
      T (L.comp injY)) hy
    simpa [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      restrictY] using h.symm
  have hFunctionalDecompose (L : Z →L[ℝ] ℝ) :
      L = (L.comp injX).comp projX + (L.comp injY).comp projY := by
    ext z
    calc
      L z = L (injX (projX z) + injY (projY z)) := congrArg L (hDecompose z)
      _ = L (injX (projX z)) + L (injY (projY z)) := map_add L _ _
      _ = ((L.comp injX).comp projX + (L.comp injY).comp projY) z := by
        simp [ContinuousLinearMap.comp_apply]
  have hEvaluation (L : Z →L[ℝ] ℝ) : B L = L (injX x + injY y) := by
    calc
      B L = B ((L.comp injX).comp projX + (L.comp injY).comp projY) :=
        congrArg B (hFunctionalDecompose L)
      _ = B ((L.comp injX).comp projX) + B ((L.comp injY).comp projY) := map_add B _ _
      _ = L (injX x) + L (injY y) := by rw [hEvalX, hEvalY]
      _ = L (injX x + injY y) := (map_add L _ _).symm
  refine ⟨injX x + injY y, ?_⟩
  ext L
  simpa [NormedSpace.dual_def] using (hEvaluation L).symm

private theorem lebesgueLp_bidual_surjective
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure X) [SigmaFinite μ] (p : PParabolic.Exponent) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp E p.q μ)) := by
  obtain ⟨ν, hνfinite, _w, _hw, _hwpos, _hμ, _hae, e, _he, _hesymm⟩ :=
    PParabolic.FunctionSpaces.Internal.finite_measure_weighted_lp_transport (E := E) μ p
  have hν := @PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual
    X E inferInstance inferInstance inferInstance inferInstance ν hνfinite p
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    e.symm.toContinuousLinearEquiv hν

private theorem hilbert_bidual_surjective
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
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

/-- The sum-norm product and every closed subspace inherit bidual
surjectivity; in particular this gives the Lebesgue product and the closed
homogeneous graph used as `H_p` in the source. -/
private theorem sumProduct_and_closedSubspace_reflexive
    {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (hY₁ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y₁))
    (hY₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y₂)) :
    Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (WithLp 1 (Y₁ × Y₂))) ∧
      CompleteSpace (WithLp 1 (Y₁ × Y₂)) ∧
      (∀ z : WithLp 1 (Y₁ × Y₂), ‖z‖ = ‖z.fst‖ + ‖z.snd‖) ∧
      (∀ S : Submodule ℝ (WithLp 1 (Y₁ × Y₂)), IsClosed (S : Set (WithLp 1 (Y₁ × Y₂))) →
        CompleteSpace S ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S)) := by
  classical
  constructor
  · exact sumProduct_bidual_surjective hY₁ hY₂
  constructor
  · infer_instance
  constructor
  · intro z
    simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
      (WithLp.prod_norm_eq_add (p := 1) (by norm_num) z)
  · intro S hS
    have hScomplete : CompleteSpace S :=
      @IsClosed.completeSpace_coe (WithLp 1 (Y₁ × Y₂)) inferInstance
        (by infer_instance) (S : Set (WithLp 1 (Y₁ × Y₂))) hS
    exact ⟨hScomplete,
      PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule S hS
        (sumProduct_bidual_surjective hY₁ hY₂)⟩

/-- The sum-norm product and each closed subspace inherit bidual
surjectivity. The theorem also applies this result to the Lebesgue product and
the closed homogeneous graph used as `H_p` in the source. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.bidual_product_and_closed_subspace_reflexivity :
    (∀ {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y₁) →
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y₂) →
      Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (WithLp 1 (Y₁ × Y₂))) ∧
      CompleteSpace (WithLp 1 (Y₁ × Y₂)) ∧
      (∀ z : WithLp 1 (Y₁ × Y₂), ‖z‖ = ‖z.fst‖ + ‖z.snd‖) ∧
      (∀ S : Submodule ℝ (WithLp 1 (Y₁ × Y₂)), IsClosed (S : Set (WithLp 1 (Y₁ × Y₂))) →
        CompleteSpace S ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S))) ∧
      (∀ (n : ℕ) (p : PParabolic.Exponent), 1 ≤ n →
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
          (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
            Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))))) ∧
        CompleteSpace (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
          Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))) ∧
        (∀ z : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
            Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))),
          ‖z‖ = ‖z.fst‖ + ‖z.snd‖) ∧
        IsClosed (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p : Set
          (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
            Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))))) ∧
        CompleteSpace (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) ∧
        (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
          ‖z‖ = ‖z.val.fst‖ + ‖z.val.snd‖) ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
          (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro Y₁ Y₂ inst₁ inst₂ inst₃ inst₄ inst₅ inst₆ hY₁ hY₂
    exact Wiener.Resolutivity.Data.sumProduct_and_closedSubspace_reflexive hY₁ hY₂
  · intro n p hn
    have hscalar : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
        (Lp ℝ 2 (volume : Measure (PParabolic.Space n)))) :=
      Wiener.Resolutivity.Data.hilbert_bidual_surjective (Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    have hvector := Wiener.Resolutivity.Data.lebesgueLp_bidual_surjective
      (μ := (volume : Measure (PParabolic.Space n))) (E := PParabolic.HilbertVec n) p
    let A := WithLp 1
      (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
        Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)))
    have hA : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ A) :=
      Wiener.Resolutivity.Data.sumProduct_bidual_surjective hscalar hvector
    have hAcomplete : CompleteSpace A := by infer_instance
    let G := PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p
    have hGclosed : IsClosed (G : Set A) :=
      (PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousGraph_closed_linear_and_value_injective
        hn p).1
    have hGcomplete : CompleteSpace G :=
      @IsClosed.completeSpace_coe A inferInstance hAcomplete (G : Set A) hGclosed
    have hG : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ G) :=
      PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule G hGclosed hA
    refine ⟨hA, hAcomplete, ?_, hGclosed, hGcomplete, ?_, hG⟩
    · intro z
      simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
        (WithLp.prod_norm_eq_add (p := 1) (by norm_num) z)
    · intro z
      change ‖z.val‖ = ‖z.val.fst‖ + ‖z.val.snd‖
      simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
        (WithLp.prod_norm_eq_add (p := 1) (by norm_num) z.val)

end Wiener.Resolutivity.Data

end
