/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Weak subsequences and convex lower semicontinuity on the original Banach carrier.
The countable norming-family argument is adapted from Mathlib
MeasureTheory/Function/AEEqOfIntegral.lean (Apache-2.0), copyright (c) 2021 Rémy Degenne, released under Apache-2.0 as described
in Mathlib LICENSE. Local changes: countable dual-separation statement and real
scalar proof; no measure argument.
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Function
import PParabolic.Analysis.BidualTransfer
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Finite
namespace Wiener
end Wiener
namespace Wiener.BochnerFoundations
end Wiener.BochnerFoundations

public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations

/-- The norming-family proof follows Mathlib MeasureTheory/Function/AEEqOfIntegral.lean
(Apache-2.0): apply norm-one Hahn-Banach functionals at a countable dense set. -/
private theorem exists_countable_dual_separating {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] :
    ∃ f : ℕ → StrongDual ℝ X, ∀ x : X, (∀ n, f n x = 0) → x = 0 := by
  choose f hf using fun n => exists_dual_vector'' ℝ (denseSeq X n)
  refine ⟨f, fun x hx => ?_⟩
  by_contra hne
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
  obtain ⟨n,hn⟩ := (denseRange_denseSeq X).exists_dist_lt x (half_pos hpos)
  have hnlarge : ‖x‖/2 < ‖denseSeq X n‖ := by
    have ht := norm_le_insert' x (denseSeq X n)
    rw [dist_eq_norm] at hn
    linarith only [ht,hn]
  have hsmall : ‖f n (denseSeq X n)‖ < ‖x‖/2 := by
    calc
      ‖f n (denseSeq X n)‖ = ‖f n (denseSeq X n-x)‖ := by rw [map_sub,hx n,sub_zero]
      _ ≤ 1*‖denseSeq X n-x‖ := (f n).le_of_opNorm_le (hf n).1 _
      _ < ‖x‖/2 := by simpa only [one_mul, ← dist_eq_norm'] using hn
  rw [(hf n).2] at hsmall
  have hh : ‖denseSeq X n‖ < ‖x‖/2 := by simpa only [RCLike.norm_ofReal, abs_norm] using hsmall
  exact (lt_trans hnlarge hh).false

private theorem exists_separable_reflexive_weak_subsequence {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (u : ℕ → X) (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ L : StrongDual ℝ X, Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v)) := by
  classical
  let A : Set (WeakSpace ℝ X) := (toWeakSpace ℝ X) '' range u
  have hA : Bornology.IsBounded ((toWeakSpace ℝ X) ⁻¹' A) := by
    obtain ⟨C,hC⟩ := hbound
    have he : (toWeakSpace ℝ X) ⁻¹' A = range u :=
      (toWeakSpace ℝ X).injective.preimage_image _
    rw [he]
    exact isBounded_iff_forall_norm_le.mpr ⟨C,fun x hx => by obtain ⟨k,rfl⟩ := hx; exact hC k⟩
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ X) := by
    intro B
    obtain ⟨x,hx⟩ := hX (WeakDual.toStrongDual B)
    refine ⟨toWeakSpace ℝ X x,?_⟩
    apply DFunLike.ext
    intro L
    change L x = (WeakDual.toStrongDual B) L
    exact congrArg (fun Z : StrongDual ℝ (StrongDual ℝ X) => Z L) hx
  have hK : IsCompact (closure A) := NormedSpace.isCompact_closure_of_isBounded ℝ X A hA
    (by rw [Set.range_eq_univ.mpr hsurj]; exact subset_univ _)
  let K := closure A
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨f,hf⟩ := exists_countable_dual_separating (X := X)
  let F : ℕ → K → ℝ := fun n x => f n ((toWeakSpace ℝ X).symm x.val)
  have hF (n : ℕ) : Continuous (F n) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ X).flip (f n)).comp continuous_subtype_val
  have hsep : Pairwise (fun x y : K => ∃ n, F n x ≠ F n y) := by
    intro x y hxy
    by_contra heq
    push Not at heq
    have hh : (toWeakSpace ℝ X).symm x.val-(toWeakSpace ℝ X).symm y.val = 0 :=
      hf _ (fun n => by rw [map_sub]; exact sub_eq_zero.mpr (heq n))
    apply hxy
    apply Subtype.ext
    apply (toWeakSpace ℝ X).symm.injective
    exact sub_eq_zero.mp hh
  let : MetrizableSpace K :=
    Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating F hF hsep
  let w : ℕ → K := fun k => ⟨toWeakSpace ℝ X (u k),subset_closure ⟨u k,mem_range_self k,rfl⟩⟩
  obtain ⟨v,_hv,σ,hσ,ht⟩ := isCompact_univ.tendsto_subseq (x := w) (fun _ => mem_univ _)
  refine ⟨(toWeakSpace ℝ X).symm v.val,σ,hσ,fun L => ?_⟩
  have hL : Continuous (fun x : K => L ((toWeakSpace ℝ X).symm x.val)) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ X).flip L).comp continuous_subtype_val
  simpa only [Function.comp_def,w,LinearEquiv.symm_apply_apply] using (hL.tendsto v).comp ht


private theorem exists_reflexive_weak_subsequence_aux {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (u : ℕ → X) (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ L : StrongDual ℝ X, Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v)) := by
  let S := (Submodule.span ℝ (range u)).topologicalClosure
  have hclosed : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure _
  have hsep : IsSeparable (S : Set X) := ((countable_range u).isSeparable.span (R := ℝ)).closure
  let : SeparableSpace S := hsep.separableSpace
  let : CompleteSpace S := hclosed.completeSpace_coe
  have hmem (k : ℕ) : u k ∈ S :=
    (Submodule.span ℝ (range u)).le_topologicalClosure (Submodule.subset_span (mem_range_self k))
  let w : ℕ → S := fun k => ⟨u k,hmem k⟩
  have hR := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule S hclosed hX
  obtain ⟨v,σ,hσ,hv⟩ := exists_separable_reflexive_weak_subsequence hR w hbound
  refine ⟨v.val,σ,hσ,fun L => ?_⟩
  exact hv (L.comp S.subtypeL)


private theorem norm_le_of_weak_and_norm_tendsto {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : ℕ → X) (v : X) (a : ℝ)
    (hw : ∀ L : StrongDual ℝ X, Tendsto (fun k => L (u k)) atTop (𝓝 (L v)))
    (hn : Tendsto (fun k => ‖u k‖) atTop (𝓝 a)) : ‖v‖ ≤ a := by
  have ha : 0 ≤ a := ge_of_tendsto hn (Eventually.of_forall (fun k => norm_nonneg (u k)))
  apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) v ha
  intro L
  have hh := le_of_tendsto_of_tendsto (hw L).norm (hn.const_mul ‖L‖)
    (Eventually.of_forall (fun k => L.le_opNorm (u k)))
  simpa only [mul_comm] using hh

theorem _root_.PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (u : ℕ → X) (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ L : StrongDual ℝ X, Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v))) ∧
      ‖v‖ ≤ liminf (fun k => ‖u k‖) atTop := by
  obtain ⟨C,hC⟩ := hbound
  have hupper : IsBoundedUnder (· ≤ ·) atTop (fun k => ‖u k‖) :=
    ⟨C,by simpa only [Filter.eventually_map] using Eventually.of_forall hC⟩
  have hlower : IsBoundedUnder (· ≥ ·) atTop (fun k => ‖u k‖) :=
    ⟨0,by simpa only [Filter.eventually_map] using Eventually.of_forall (fun k => norm_nonneg (u k))⟩
  obtain ⟨κ,hκnorm,hκtop⟩ := exists_seq_tendsto_liminf hupper.isCoboundedUnder_ge hlower
  obtain ⟨η,hη,hκη⟩ := strictMono_subseq_of_tendsto_atTop hκtop
  let ρ := κ ∘ η
  have hρnorm : Tendsto (fun k => ‖u (ρ k)‖) atTop
      (𝓝 (liminf (fun k => ‖u k‖) atTop)) := hκnorm.comp hη.tendsto_atTop
  obtain ⟨v,τ,hτ,hw⟩ := Wiener.BochnerFoundations.exists_reflexive_weak_subsequence_aux hX (u ∘ ρ)
    ⟨C,fun k => hC (ρ k)⟩
  refine ⟨v,ρ ∘ τ,hκη.comp hτ,hw,?_⟩
  exact Wiener.BochnerFoundations.norm_le_of_weak_and_norm_tendsto (fun k => u (ρ (τ k))) v
    (liminf (fun k => ‖u k‖) atTop) hw (hρnorm.comp hτ.tendsto_atTop)

private theorem weak_lsc_of_continuous_convex {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → ℝ)
    (hF : Continuous F) (hc : ConvexOn ℝ univ F) :
    LowerSemicontinuous (fun x : WeakSpace ℝ X => F ((toWeakSpace ℝ X).symm x)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have hclosed : IsClosed {x : X | F x ≤ a} := isClosed_le hF continuous_const
  have hconv : Convex ℝ {x : X | F x ≤ a} := by
    simpa only [mem_univ, true_and] using hc.convex_le a
  have heq : (fun x : WeakSpace ℝ X => F ((toWeakSpace ℝ X).symm x)) ⁻¹' Iic a =
      (toWeakSpace ℝ X) '' {x : X | F x ≤ a} := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨(toWeakSpace ℝ X).symm x,hx,(toWeakSpace ℝ X).apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [LinearEquiv.symm_apply_apply] using hy
  rw [heq]
  have he := Convex.toWeakSpace_closure ℝ hconv
  rw [hclosed.closure_eq] at he
  rw [he]
  exact isClosed_closure

theorem _root_.PParabolic.Analysis.Internal.BochnerFoundations.weak_lowerSemicontinuity {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    LowerSemicontinuous (fun x : WeakSpace ℝ X => ‖(toWeakSpace ℝ X).symm x‖) ∧
      ∀ F : X → ℝ, Continuous F → ConvexOn ℝ univ F →
        LowerSemicontinuous (fun x : WeakSpace ℝ X => F ((toWeakSpace ℝ X).symm x)) := by
  exact ⟨Wiener.BochnerFoundations.weak_lsc_of_continuous_convex (fun x : X => ‖x‖) continuous_norm (convexOn_norm convex_univ),
    fun F hF hc => Wiener.BochnerFoundations.weak_lsc_of_continuous_convex F hF hc⟩

end Wiener.BochnerFoundations
end
