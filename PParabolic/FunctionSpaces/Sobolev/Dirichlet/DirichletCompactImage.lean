/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletProjectionResidual
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletCompactness
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NNNorm
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Actual compact unit-ball image and the complete finite-rank paragraph. -/
public section
open MeasureTheory Filter Set Wiener.Evolution
open scoped Topology

namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.isCompact_image_closedBall_of_surjective_bidualevaluation
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : V →L[ℝ] H) (hJ : IsCompactOperator J)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (r : ℝ) :
    IsCompact (J '' Metric.closedBall 0 r) := by
  let B : Set V := Metric.closedBall 0 r
  have hclosed : IsClosed ((toWeakSpace ℝ V) '' B) := by
    rw [← closure_eq_iff_isClosed,
      ← (convex_closedBall (0 : V) r).toWeakSpace_closure ℝ,
      Metric.isClosed_closedBall.closure_eq]
  have hweak : IsCompact ((toWeakSpace ℝ V) '' B) := by
    rw [← hclosed.closure_eq]
    apply NormedSpace.isCompact_closure_of_isBounded ℝ V
    · simpa only [B, Set.preimage_image_eq _ (toWeakSpace ℝ V).injective] using
        (Metric.isBounded_closedBall (x := (0 : V)) (r := r))
    · intro x _
      obtain ⟨v, hv⟩ := hV (StrongDual.toWeakDual.symm x)
      exact ⟨toWeakSpace ℝ V v, congrArg StrongDual.toWeakDual hv⟩
  have himage : IsClosed ((toWeakSpace ℝ H) '' (J '' B)) := by
    have hc := (hweak.image (WeakSpace.map J).continuous).isClosed
    convert hc using 1
    simp only [Set.image_image]
    rfl
  have hnorm : IsClosed (J '' B) := by
    convert himage.preimage (toWeakSpaceCLM ℝ H).continuous using 1
    exact ((toWeakSpace ℝ H).preimage_image (J '' B)).symm
  exact (hJ.isCompact_closure_image_of_bounded
    (f := J.toLinearMap) Metric.isBounded_closedBall).of_isClosed_subset hnorm subset_closure

theorem _root_.PParabolic.FunctionSpaces.Internal.sSup_ratio_eq_opNorm
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : V →L[ℝ] H) :
    sSup ((fun z : V => ‖R z‖ / ‖z‖) '' {z | z ≠ 0}) = ‖R‖ := by
  classical
  cases subsingleton_or_nontrivial V
  · have hset : {z : V | z ≠ 0} = ∅ := by
      ext z
      simp only [Subsingleton.elim z 0, ne_eq, not_true_eq_false,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    have hR : R = 0 := by
      ext z
      rw [Subsingleton.elim z 0, map_zero]
      rfl
    simp only [hset, Set.image_empty, Real.sSup_empty, hR, norm_zero]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let S := (fun z : V => ‖R z‖ / ‖z‖) '' {z | z ≠ 0}
    have hne : S.Nonempty := ⟨_, v, hv, rfl⟩
    have hbd : BddAbove S := ⟨‖R‖, by
      rintro _ ⟨z, _, rfl⟩
      exact R.ratio_le_opNorm z⟩
    have hnonneg : 0 ≤ sSup S :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (le_csSup hbd (show ‖R v‖ / ‖v‖ ∈ S from ⟨v, hv, rfl⟩))
    apply le_antisymm
    · apply csSup_le hne
      rintro _ ⟨z, _, rfl⟩
      exact R.ratio_le_opNorm z
    · apply R.opNorm_le_bound hnonneg
      intro z
      by_cases hz : z = 0
      · simp only [hz, map_zero, norm_zero, mul_zero, le_refl]
      · exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp
          (le_csSup hbd (show ‖R z‖ / ‖z‖ ∈ S from ⟨z, hz, rfl⟩))

namespace DirichletSpace
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The Dirichlet unit ball has compact image in the energy range. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.isCompact_image_toValueContinuousLinearMap_unitBall
    (hp : PParabolic.IsEnergyExponent n p) :
    IsCompact ((PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) ''
      Metric.closedBall 0 (1 : ℝ)) := by
  exact PParabolic.FunctionSpaces.Internal.isCompact_image_closedBall_of_surjective_bidualevaluation
    (PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap hp) (PParabolic.FunctionSpaces.DirichletSpace.isCompactOperator_toValueContinuousLinearMap hp)
    PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual 1

/-- Compact embedding and finite-rank approximations in the energy range. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_finite_value_projections_with_compact_image
    (hp : PParabolic.IsEnergyExponent n p) :
    let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap hp
    IsCompact (J '' Metric.closedBall 0 (1 : ℝ)) ∧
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
      (∀ m, sSup ((fun z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb =>
        ‖J z - PParabolic.Analysis.finiteRangeProjection J ξ m (J z)‖ / ‖z‖) '' {z | z ≠ 0}) =
        ‖(ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J‖) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        ‖z‖ ≤ 1 → ‖J z - PParabolic.Analysis.finiteRangeProjection J ξ m (J z)‖ < ε) ∧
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
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap hp
  obtain ⟨ξ, hξ, hmono, hdim, hrange, hlift, hPn, hRn, hP, hR, hstrong,
    hlim, hint, huniform⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_finite_value_projections_with_residual
      (hn := hn) (ho := ho) (hb := hb) hp
  refine ⟨PParabolic.FunctionSpaces.DirichletSpace.isCompact_image_toValueContinuousLinearMap_unitBall hp,
    ξ, hξ, hmono, hdim, hrange, hlift, hPn, hRn, hP, hR, hstrong,
    ?_, ?_, hlim, hint, huniform⟩
  · intro m
    simpa only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply] using
      PParabolic.FunctionSpaces.Internal.sSup_ratio_eq_opNorm
        ((ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J)
  · intro ε hε
    have hevent := (tendsto_order.mp hlim).2 ε hε
    filter_upwards [hevent] with m hm
    intro z hz
    exact lt_of_le_of_lt
      (((ContinuousLinearMap.id ℝ (PParabolic.FunctionSpaces.ValueLp D) - PParabolic.Analysis.finiteRangeProjection J ξ m).comp J).unit_le_opNorm z hz) hm

end DirichletSpace
end Wiener
