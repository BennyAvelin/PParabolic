/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
namespace Wiener.Comparison
@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ) :
    Set (PParabolic.Space n × ℝ → EReal) :=
  {v | v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ ∧ ∀ z ∈ U, v z ≤ (a : EReal)}
@[expose] def _root_.PParabolic.Obstacle.Comparison.boundedPointwiseReduction {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (z : PParabolic.Space n × ℝ) : EReal := ⨅ v : PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a, v.val z
@[expose] def _root_.PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (g : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) : EReal :=
  ⨆ r : {r : ℝ // 0 < r ∧ closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ⊆ U}, PParabolic.Analysis.Internal.Comparison.ballInfimum g z r.val
@[expose] def _root_.PParabolic.boundedBalayage {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ) : PParabolic.Space n × ℝ → EReal :=
  PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a)
theorem _root_.PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    (fun _ => (a : EReal)) ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a ∧
    (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ,
      (fun z => min (v z) (a : EReal)) ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a) ∧
    (∀ z ∈ U, PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z = PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z) ∧
    (∀ (g : PParabolic.Space n × ℝ → EReal) z, z ∈ U →
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z = PParabolic.Analysis.Comparison.lowerRegularization U g z) ∧
    LowerSemicontinuousOn (PParabolic.boundedBalayage p U ψ a) U := by
  classical
  have hconst := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p U hU ψ a ha (fun z hz => (hψ z hz).2)
  have hmin (v) (hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ) :
      (fun z => min (v z) (a : EReal)) ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a := by
    refine ⟨⟨hv.1.min hconst.1, ?_⟩, fun z _ => min_le_right _ _⟩
    intro z hz
    exact ⟨le_min (hv.2 z hz).1 (EReal.coe_le_coe_iff.mpr ha),
      le_min (hv.2 z hz).2 (EReal.coe_le_coe_iff.mpr (hψ z hz).2)⟩
  have heq (z) : PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z = PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z := by
    apply le_antisymm
    · apply le_iInf
      intro v
      exact iInf_le_of_le ⟨_, hmin v.val v.property⟩ (min_le_left _ _)
    · apply le_iInf
      intro v
      exact iInf_le_of_le ⟨v.val, v.property.1⟩ le_rfl
  have henv (g : PParabolic.Space n × ℝ → EReal) (z) (hz : z ∈ U) :
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z = PParabolic.Analysis.Comparison.lowerRegularization U g z := by
    apply le_antisymm
    · apply iSup_le
      intro r
      exact le_iSup_of_le ⟨r.val, r.property.1, subset_closure.trans r.property.2⟩ le_rfl
    · apply iSup_le
      intro r
      have hnb := (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r.val).mem_nhds (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1)
      obtain ⟨K, hK, hcK, hKU⟩ := exists_mem_nhds_isClosed_subset
        (Filter.inter_mem hnb (hU.mem_nhds hz))
      obtain ⟨s, hs, hsK⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z hK
      have hsU : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s) ⊆ U :=
        (closure_minimal hsK hcK).trans (fun x hx => (hKU hx).2)
      apply le_iSup_of_le ⟨s, hs, hsU⟩
      apply le_iInf
      intro y
      exact iInf_le_of_le ⟨y.val, (hKU (hsK y.property)).1⟩ le_rfl
  refine ⟨⟨hconst, fun _ _ => le_rfl⟩, hmin, fun z _ => heq z, henv, ?_⟩
  have hh := (PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a)).1
  intro z hz
  apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hh z hz) hz
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (henv _ y hy).symm
end Wiener.Comparison
