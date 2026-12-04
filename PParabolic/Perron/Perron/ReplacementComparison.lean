/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.Supersolutions.Classes
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Supersolutions.Comparison.BoundaryMetricMinorants
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.SetNotation
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.SetNotationForOrder
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Defs
import PParabolic.Perron.Perron.LocalBoxPoissonModification
public import PParabolic.Perron.Perron.ReplacementPatch
import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalRepresentativeSuprema
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology

namespace Wiener.Resolutivity.Perron

private theorem replacementPatch_eq_dp11Replacement {n : ℕ}
    (a d : PParabolic.Space n) (s b : ℝ) (h u : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u = PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b h u := by
  funext z
  simp [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement]

private theorem real_lsc_of_ereal_coe {α : Type*} [TopologicalSpace α]
    {s : Set α} (f : α → ℝ)
    (hf : LowerSemicontinuousOn (fun x => (f x : EReal)) s) :
    LowerSemicontinuousOn f s := by
  rw [lowerSemicontinuousOn_iff_preimage_Ioi] at hf ⊢
  intro r
  obtain ⟨V, hV, hEq⟩ := hf (r : EReal)
  refine ⟨V, hV, ?_⟩
  ext x
  have hMem := congrArg (fun A : Set α => x ∈ A) hEq
  exact Iff.of_eq (by
    simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      EReal.coe_lt_coe_iff] using hMem)

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.replacement_comparison_from_patch
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i)
    (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U) :
      ∃ c : ℝ, ∃ _hbc : b < c, ∃ hsc : s < c,
        ∃ _hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U,
        ∃ hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty,
        ∃ P : {u : PParabolic.Space n × ℝ → ℝ //
            PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
            (∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)} → PParabolic.Space n × ℝ → ℝ,
          ∀ w, ∃ hlower : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c),
            ∃ seq : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ h : PParabolic.Space n × ℝ → ℝ,
              (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
                PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
                ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
                  seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
                    w.val hlower k ζ) ∧
              (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c →
                seq k z ≤ seq (k + 1) z) ∧
              (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → seq k z ≤ w.val z) ∧
              (∀ k, ContinuousOn
                (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k)
                (PParabolic.Analysis.Comparison.comparisonBoundary a d s c)) ∧
              (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
                PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k z ≤
                  PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower
                    (k + 1) z) ∧
              (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
                Tendsto
                  (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
                    w.val hlower k z) atTop (𝓝 (w.val z))) ∧
              PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
              (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c →
                Tendsto (fun k => seq k z) atTop (𝓝 (h z))) ∧
              (∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c →
                (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
              (∀ z, P w z = PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h w.val z) ∧
              LowerSemicontinuousOn (fun z => (P w z : EReal)) U ∧
              (∃ M : ℝ, ∀ z ∈ U, |P w z| ≤ M) ∧
              (∀ z ∈ U, (P w z : EReal) ≠ ⊥ ∧ (P w z : EReal) ≠ ⊤) ∧
              U ⊆ closure {z | z ∈ U ∧ (P w z : EReal) ≠ ⊤} ∧
              (∀ rlo rhi : PParabolic.Space n, ∀ rs rt : ℝ,
                (∀ i, rlo i < rhi i) → rs < rt →
                closure (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt) ⊆ U →
                ∀ q : PParabolic.Space n × ℝ → ℝ,
                  ContinuousOn q (closure (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt)) →
                  PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt) q →
                  (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt, q z ≤ P w z) →
                  ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt, q z ≤ P w z) ∧
              PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) := by
  have hPatch :=
    PParabolic.Perron.Internal.Resolutivity.Perron.replacement_patch_operator
      (hn := hn) p U hU a d had s b hsb hQ
  rcases hPatch with ⟨c, hbc, hsc, hCU, hne, P, hForallInputs, _hMono⟩
  refine ⟨c, hbc, hsc, hCU, hne, P, ?_⟩
  intro w
  obtain ⟨hlower, seq, h, hseqData, _hseqUnique, hpar, hsup, hseqLe,
    _hhLe, hPatchId, _hTop, _hTopMem, _hSeqTop, _hContTop, _hPatchTop,
    _hBoundary, hPatchLsc, _hPatchSuper, _hUpperClass, hPatchBound,
    _hBoundaryPres, _hBoundaryLowerPres⟩ := hForallInputs w
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox a d
  have hBoxEq : PParabolic.Analysis.Comparison.comparisonBox a d s c = D ×ˢ Ioo s c := by
    ext z
    rcases z with ⟨x, t⟩
    rfl
  have hBoundaryClosure : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    intro z hz
    rcases hz with hbottom | hlateral
    · exact ⟨hbottom.1, by rw [hbottom.2]; exact ⟨le_rfl, hsc.le⟩⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hBoundaryU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U :=
    fun z hz => hCU (hBoundaryClosure hz)
  have hInputLscE :
      LowerSemicontinuousOn (fun z => (w.val z : EReal)) U := w.property.1.1
  have hInputLsc : LowerSemicontinuousOn w.val (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :=
    Wiener.Resolutivity.Perron.real_lsc_of_ereal_coe w.val (hInputLscE.mono hBoundaryU)
  have hBoxOpen : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d
  have hBoxBounded : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a d).isBounded.subset subset_closure
  have hSeqContinuous (k : ℕ) :
      ContinuousOn (seq k) (closure D ×ˢ Icc s c) := by
    rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    exact (hseqData k).1
  have hBoundarySeqOrder (k : ℕ) :
      ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
        seq k z ≤ seq (k + 1) z := by
    intro z hz
    calc
      seq k z = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
          w.val hlower k z := (hseqData k).2.2 z hz
      _ ≤ PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
          w.val hlower (k + 1) z :=
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone a d s c had hsc hne
          w.val hlower z (Nat.le_succ k)
      _ = seq (k + 1) z := (hseqData (k + 1)).2.2 z hz |>.symm
  have hSeqOrder (k : ℕ) :
      ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → seq k z ≤ seq (k + 1) z := by
    intro z hz
    have hBoundaryOrder :
        ∀ y, y ∈ (closure D ×ˢ ({s} : Set ℝ)) ∪ (frontier D ×ˢ Icc s c) →
          seq k y ≤ seq (k + 1) y := by
      intro y hy
      have hy' : y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
        simpa [D, PParabolic.Analysis.Comparison.comparisonBoundary] using hy
      exact hBoundarySeqOrder k y hy'
    have hWeakSub :
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo s c) (seq k) := by
      rw [← hBoxEq]
      rcases (hseqData k).2.1 with ⟨hLocal, G, hG, hEq⟩
      exact ⟨hLocal, G, hG, fun φ hφ => (hEq φ).le⟩
    have hWeakSuper :
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo s c) (seq (k + 1)) := by
      rw [← hBoxEq]
      rcases (hseqData (k + 1)).2.1 with ⟨hLocal, G, hG, hEq⟩
      exact ⟨hLocal, G, hG, fun φ hφ => (hEq φ).ge⟩
    have hOrderClosed := PParabolic.Supersolutions.Internal.Comparison.perron_continuous_local_comparison
      p D hBoxOpen hBoxBounded s c hsc (seq k) (seq (k + 1))
      (hSeqContinuous k) (hSeqContinuous (k + 1)) hWeakSub hWeakSuper
      (by simpa [D, PParabolic.Analysis.Comparison.comparisonBoundary] using hBoundaryOrder)
    have hzClosed : z ∈ closure D ×ˢ Icc s c := by
      rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
      exact subset_closure hz
    exact hOrderClosed z hzClosed
  have hMinorantContinuous (k : ℕ) :
      ContinuousOn
        (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k)
        (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :=
    (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous a d s c had hsc hne w.val hlower k).continuousOn
  have hMinorantMono (k : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :
      PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k z ≤
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower (k + 1) z :=
    PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone a d s c had hsc hne w.val hlower z
      (Nat.le_succ k)
  have hMinorantLimit (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :
      Tendsto
        (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlower k z)
        atTop (𝓝 (w.val z)) :=
    PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne w.val hlower
      hInputLsc z hz
  obtain ⟨M₀, hM₀⟩ := w.property.2
  have hSeqLimit (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c) :
      Tendsto (fun k => seq k z) atTop (𝓝 (h z)) := by
    have hzU : z ∈ U := hCU (subset_closure hz)
    have hMonoAt : Monotone (fun k => seq k z) :=
      monotone_nat_of_le_succ (fun k => hSeqOrder k z hz)
    have hUpper : BddAbove (Set.range (fun k => seq k z)) := by
      refine ⟨M₀, ?_⟩
      rintro y ⟨k, rfl⟩
      exact (hseqLe k z hz).trans ((abs_le.mp (hM₀ z hzU)).2)
    have hSupCoe :
        ((sSup (Set.range (fun k => seq k z)) : ℝ) : EReal) =
          ⨆ k : ℕ, (seq k z : EReal) :=
      PParabolic.Supersolutions.Internal.LocalEnergy.Weak.coe_sSup_range_eq_iSup (fun k => seq k z) M₀
        (fun k => (hseqLe k z hz).trans ((abs_le.mp (hM₀ z hzU)).2))
    have hSup : h z = sSup (Set.range (fun k => seq k z)) := by
      have hEq := hsup z hz
      rw [← hSupCoe] at hEq
      exact EReal.coe_injective hEq
    rw [hSup]
    exact tendsto_atTop_ciSup hMonoAt hUpper
  have hBoxBoundedInU : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, z ∈ U := by
    intro z hz
    exact hCU (subset_closure hz)
  have hBClosure : closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c ⊆ U := by
    rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    exact hCU
  have hComparison :
      ∀ rlo rhi : PParabolic.Space n, ∀ rs rt : ℝ,
        (∀ i, rlo i < rhi i) → rs < rt →
        closure (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt) ⊆ U →
        ∀ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt)) →
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt) q →
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt, q z ≤ P w z) →
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt, q z ≤ P w z := by
    intro rlo rhi rs rt hrbox hrtime hRcl q hqC hqW hqbd z hz
    have hqbd' : ∀ y, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt →
        q y ≤ PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b h w.val y := by
      intro y hy
      have hq := hqbd y hy
      rw [hPatchId y] at hq
      have heq := Wiener.Resolutivity.Perron.replacementPatch_eq_dp11Replacement
        a d s b h w.val
      simpa only [heq] using hq
    have hbox := PParabolic.Perron.Internal.Resolutivity.Perron.perron_DP11 p hn U hU w.val w.property.1 w.property.2
      a d had s b c hsb hbc hBClosure seq
      (fun k z => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
        w.val hlower k z)
      (fun k => hSeqContinuous k)
      (fun k => (hseqData k).2.1)
      hSeqOrder hseqLe
      hMinorantContinuous hMinorantMono
      (fun k z hz => (hseqData k).2.2 z hz)
      hMinorantLimit h (hpar.1) hSeqLimit
      rlo rhi rs rt hrbox hrtime hRcl q hqC hqW hqbd'
    have hPatchEq := Wiener.Resolutivity.Perron.replacementPatch_eq_dp11Replacement
      a d s b h w.val
    calc
      q z ≤ PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b h w.val z := hbox z hz
      _ = PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h w.val z := congrFun hPatchEq.symm z
      _ = P w z := (hPatchId z).symm
  have hFinite : ∀ z ∈ U,
      (P w z : EReal) ≠ ⊥ ∧ (P w z : EReal) ≠ ⊤ := by
    intro z hz
    simp
  have hDense : U ⊆ closure {z | z ∈ U ∧ (P w z : EReal) ≠ ⊤} := by
    intro z hz
    apply subset_closure
    exact ⟨hz, by simp⟩
  have hSuper : PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) := by
    refine ⟨hPatchLsc, ?_, hDense, ?_⟩
    · intro z hz
      exact hFinite z hz |>.1
    · intro rlo rhi rs rt hrbox hrtime hRcl q hqC hqP hqbd z hz
      have hqbdReal : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt,
          q y ≤ P w y := by
        intro y hy
        exact EReal.coe_le_coe_iff.mp (hqbd y hy)
      exact EReal.coe_le_coe_iff.mpr
        (hComparison rlo rhi rs rt hrbox hrtime hRcl q hqC hqP.2
          hqbdReal z hz)
  refine ⟨hlower, seq, h, hseqData, hSeqOrder, hseqLe, hMinorantContinuous,
    hMinorantMono, hMinorantLimit, hpar, hSeqLimit, hsup, hPatchId,
    hPatchLsc, hPatchBound, hFinite, hDense, hComparison, hSuper⟩

end Wiener.Resolutivity.Perron
end
