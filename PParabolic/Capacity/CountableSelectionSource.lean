/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Reduction.BoundedReductionCountableSelection
import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

private theorem real_coe_inf_range {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddBelow (range f)) :
    ((sInf (range f) : ℝ) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨i, rfl⟩)
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : c ≤ sInf (range f) := by
      apply le_csInf (range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ i))
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)

private theorem real_coe_sup_range {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (f i : EReal)) i).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun i => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨i, rfl⟩)

private theorem real_inf_range_bounds {ι : Type*} [Nonempty ι]
    (f : ι → ℝ) (a : ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ a) :
    0 ≤ sInf (range f) ∧ sInf (range f) ≤ a := by
  have hb : BddBelow (range f) := ⟨0, by rintro y ⟨i,rfl⟩; exact (hf i).1⟩
  refine ⟨le_csInf (range_nonempty f) (by rintro y ⟨i,rfl⟩; exact (hf i).1), ?_⟩
  let i : ι := Classical.choice inferInstance
  exact (csInf_le hb ⟨i,rfl⟩).trans (hf i).2

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, (he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hc hp hb z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

private theorem coe_source_reduction {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z : EReal) = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z := by
  classical
  let c := PParabolic.Obstacle.Internal.Comparison.constantSourceBoundedMajorant p U hU ψ a ha hψ
  let : Nonempty (PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a) := ⟨c⟩
  have hb : BddBelow (range fun v : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a => v.val z) :=
    ⟨0, by rintro y ⟨v,rfl⟩; exact (v.property.2 z hz).1⟩
  rw [PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction, real_coe_inf_range _ hb]
  apply le_antisymm
  · apply le_iInf
    intro v
    have hfinite (y) (hy : y ∈ U) : ((v.val y).toReal : EReal) = v.val y :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top a) (v.property.2 y hy))
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (v.property.1.2 y hy).1))
    let w : PParabolic.Space n × ℝ → ℝ := fun y => (v.val y).toReal
    have hw : w ∈ PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a := by
      refine ⟨superparabolic_congr_on v.property.1.1 (fun y hy => (hfinite y hy).symm), ?_⟩
      intro y hy
      refine ⟨?_, ?_, ?_⟩
      · apply EReal.coe_le_coe_iff.mp
        simpa only [EReal.coe_zero, w, hfinite y hy] using (v.property.1.2 y hy).1
      · apply EReal.coe_le_coe_iff.mp
        simpa only [w, hfinite y hy] using (v.property.1.2 y hy).2
      · apply EReal.coe_le_coe_iff.mp
        simpa only [w, hfinite y hy] using v.property.2 y hy
    exact (iInf_le_of_le (⟨w,hw⟩ : PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a)
      (le_of_eq (hfinite z hz)))
  · apply le_iInf
    intro v
    have hv : (fun y => (v.val y : EReal)) ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a := by
      refine ⟨⟨v.property.1, ?_⟩, ?_⟩
      · intro y hy
        exact ⟨by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (v.property.2 y hy).1,
          EReal.coe_le_coe_iff.mpr (v.property.2 y hy).2.1⟩
      · intro y hy
        exact EReal.coe_le_coe_iff.mpr (v.property.2 y hy).2.2
    exact iInf_le_of_le ⟨_, hv⟩ le_rfl

private theorem compact_envelope_congr_on {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (g h : PParabolic.Space n × ℝ → EReal) (he : EqOn g h U) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U h z := by
  apply congrArg (fun f => iSup f)
  funext r
  apply congrArg (fun f => iInf f)
  funext y
  exact he (r.property.2 (subset_closure y.property))

private theorem coe_compact_envelope {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (g : PParabolic.Space n × ℝ → ℝ) (a : ℝ) (hg : ∀ z ∈ U, 0 ≤ g z ∧ g z ≤ a)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (fun y => (g y : EReal)) z =
      (PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U g z : EReal) := by
  classical
  let radii := {r : ℝ // 0 < r ∧ IsCompact (closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r)) ∧
    closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ⊆ U}
  have hball (r : ℝ) (hr : 0 < r) (hsub : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U) :
      (PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) : EReal) =
        PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (g y : EReal)) z r := by
    let : Nonempty (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) := ⟨⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hr⟩⟩
    exact real_coe_inf_range _ ⟨0, by rintro y ⟨y,rfl⟩; exact (hg y (hsub y.property)).1⟩
  have hbounds (r : radii) : 0 ≤ PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ∧
      PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ≤ a := by
    let : Nonempty (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) := ⟨⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩⟩
    exact real_inf_range_bounds _ a (fun y => hg y (r.property.2.2 (subset_closure y.property)))
  have hsmall (r : ℝ) (hr : 0 < r) : ∃ s : radii, PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s ⊆ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r := by
    obtain ⟨K,hK,hzK,hKU⟩ := exists_compact_subset (hU.inter (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r))
      ⟨hz,PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hr⟩
    obtain ⟨s,hs,hsK⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z (isOpen_interior.mem_nhds hzK)
    have hcl : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s) ⊆ K := closure_minimal (hsK.trans interior_subset) hK.isClosed
    exact ⟨⟨s,hs,hK.of_isClosed_subset isClosed_closure hcl,fun y hy => (hKU (hcl hy)).1⟩,
      fun y hy => (hKU (hcl (subset_closure hy))).2⟩
  obtain ⟨r₀,_⟩ := hsmall 1 zero_lt_one
  let : Nonempty radii := ⟨r₀⟩
  have hsup : (PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U g z : EReal) =
      ⨆ r : radii, (PParabolic.Obstacle.Internal.Comparison.sourceInfimumOn g (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) : EReal) :=
    real_coe_sup_range _ ⟨a, by rintro y ⟨r,rfl⟩; exact (hbounds r).2⟩
  rw [hsup]
  apply le_antisymm
  · apply iSup_le
    intro r
    obtain ⟨s,hsr⟩ := hsmall r.val r.property.1
    apply le_iSup_of_le s
    rw [hball s s.property.1 (fun y hy => s.property.2.2 (subset_closure hy))]
    exact le_iInf fun y => iInf_le_of_le ⟨y.val,hsr y.property⟩ le_rfl
  · apply iSup_le
    intro r
    rw [hball r r.property.1 (fun y hy => r.property.2.2 (subset_closure hy))]
    exact le_iSup_of_le ⟨r.val,r.property.1,r.property.2.2⟩ le_rfl

private theorem finite_selection_inf_succ {α : Type*} (f : ℕ → α → EReal) (j : ℕ) (z : α) :
    (⨅ k : Fin (j+2), f k.val z) = min (⨅ k : Fin (j+1), f k.val z) (f (j+1) z) := by
  apply le_antisymm
  · refine le_min (le_iInf fun k => iInf_le_of_le k.castSucc le_rfl) ?_
    exact iInf_le_of_le (Fin.last (j+1)) le_rfl
  · apply le_iInf
    intro k
    by_cases hk : k.val < j+1
    · exact (min_le_left _ _).trans (iInf_le _ (⟨k.val,hk⟩ : Fin (j+1)))
    · have he : k.val = j+1 := by omega
      simpa only [he] using min_le_right (⨅ k : Fin (j+1), f k.val z) (f (j+1) z)

/-- Countable selection gives finite minima converging to the pointwise reduction.
before any assertion of weak membership. No PDE bridge is a hypothesis. -/
theorem _root_.PParabolic.Capacity.Internal.Comparison.bounded_reduction_countable_selection_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ (f : ℕ → PParabolic.Space n × ℝ → EReal) (v : ℕ → PParabolic.Space n × ℝ → EReal)
      (u : PParabolic.Space n × ℝ → EReal),
      (∀ j, f j ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a) ∧
      (∀ j z, v j z = ⨅ k : Fin (j+1), f k.val z) ∧
      (∀ j, v j ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a) ∧
      (∀ z ∈ U, Antitone (fun j => v j z) ∧
        u z = ⨅ j, v j z ∧ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a z ≤ u z) ∧
      (∀ z ∈ U, PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U u z = PParabolic.boundedBalayage p U ψ a z) := by
  classical
  obtain ⟨basis,F,_hf0,_htrigger,uR,huR,_hInfima,hEnvelope⟩ :=
    PParabolic.Obstacle.Internal.Comparison.bounded_reduction_countable_selection hn p U hU a ha ψ hψ
  let f : ℕ → PParabolic.Space n × ℝ → EReal := fun j z => ((F j).val z : EReal)
  let v : ℕ → PParabolic.Space n × ℝ → EReal := fun j z => ⨅ k : Fin (j+1), f k.val z
  let u : PParabolic.Space n × ℝ → EReal := fun z => ⨅ j, f j z
  have hf (j) : f j ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a := by
    refine ⟨⟨(F j).property.1, ?_⟩, ?_⟩
    · intro z hz
      exact ⟨by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr ((F j).property.2 z hz).1,
        EReal.coe_le_coe_iff.mpr ((F j).property.2 z hz).2.1⟩
    · intro z hz
      exact EReal.coe_le_coe_iff.mpr ((F j).property.2 z hz).2.2
  have hv0 : v 0 = f 0 := by
    funext z
    apply le_antisymm
    · exact iInf_le_of_le (0 : Fin 1) le_rfl
    · apply le_iInf
      intro k
      have hk : k.val = 0 := by omega
      simpa only [hk] using (le_refl (f 0 z))
  have hvs (j) : v (j+1) = fun z => min (v j z) (f (j+1) z) := by
    funext z
    exact Wiener.Comparison.finite_selection_inf_succ f j z
  have hv (j) : v j ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a := by
    induction j with
    | zero => simpa only [hv0] using hf 0
    | succ j ih =>
      rw [hvs]
      refine ⟨⟨ih.1.1.min (hf (j+1)).1.1, ?_⟩, ?_⟩
      · intro z hz
        exact ⟨le_min (ih.1.2 z hz).1 ((hf (j+1)).1.2 z hz).1,
          le_min (ih.1.2 z hz).2 ((hf (j+1)).1.2 z hz).2⟩
      · intro z hz
        exact (min_le_left _ _).trans (ih.2 z hz)
  have hucoe (z) (hz : z ∈ U) : (uR z : EReal) = u z := by
    rw [huR]
    exact Wiener.Comparison.real_coe_inf_range _ ⟨0, by rintro y ⟨j,rfl⟩; exact ((F j).property.2 z hz).1⟩
  have huBounds (z) (hz : z ∈ U) : 0 ≤ uR z ∧ uR z ≤ a := by
    rw [huR]
    exact Wiener.Comparison.real_inf_range_bounds _ a (fun j => ⟨((F j).property.2 z hz).1,
      ((F j).property.2 z hz).2.2⟩)
  let c := PParabolic.Obstacle.Internal.Comparison.constantSourceBoundedMajorant p U hU ψ a ha hψ
  let : Nonempty (PParabolic.Obstacle.Internal.Comparison.sourceBoundedMajorants p U ψ a) := ⟨c⟩
  have hRBounds (z) (hz : z ∈ U) : 0 ≤ PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z ∧
      PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a z ≤ a :=
    Wiener.Comparison.real_inf_range_bounds _ a (fun w => ⟨(w.property.2 z hz).1,(w.property.2 z hz).2.2⟩)
  refine ⟨f,v,u,hf,fun _ _ => rfl,hv,?_,?_⟩
  · intro z hz
    refine ⟨?_,?_,?_⟩
    · intro j k hjk
      apply le_iInf
      intro i
      exact iInf_le_of_le (⟨i.val,by omega⟩ : Fin (k+1)) le_rfl
    · apply le_antisymm
      · exact le_iInf fun j => le_iInf fun k => iInf_le _ k.val
      · apply le_iInf
        intro j
        exact iInf_le_of_le j (iInf_le_of_le (⟨j,by omega⟩ : Fin (j+1)) le_rfl)
    · exact le_iInf fun j => iInf_le_of_le ⟨f j,hf j⟩ le_rfl
  · intro z hz
    calc
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U u z = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (fun y => (uR y : EReal)) z :=
        Wiener.Comparison.compact_envelope_congr_on U _ _ (fun y hy => (hucoe y hy).symm) z
      _ = (PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U uR z : EReal) :=
        Wiener.Comparison.coe_compact_envelope U hU uR a huBounds z hz
      _ = (PParabolic.Obstacle.Internal.Comparison.sourceOrdinaryLowerRegularization U (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a) z : EReal) :=
        congrArg (fun x : ℝ => (x : EReal)) (hEnvelope z hz)
      _ = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (fun y => (PParabolic.Obstacle.Internal.Comparison.sourceBoundedReduction p U ψ a y : EReal)) z :=
        (Wiener.Comparison.coe_compact_envelope U hU _ a hRBounds z hz).symm
      _ = PParabolic.boundedBalayage p U ψ a z :=
        Wiener.Comparison.compact_envelope_congr_on U _ _ (fun y hy => Wiener.Comparison.coe_source_reduction p U hU a ha ψ hψ y hy) z
end Wiener.Comparison
