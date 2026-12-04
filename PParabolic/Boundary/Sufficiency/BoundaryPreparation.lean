/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
open Set Wiener
namespace Wiener.Sufficiency
/-- Boundary datum preparation on the actual frontier, including a closed cylinder. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.exists_boundary_preparation {n : ℕ} (Θ : Set (PParabolic.Space n × ℝ))
    (hΘ : IsOpen Θ) (hb : Bornology.IsBounded Θ) (h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (f : C(frontier Θ, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    BddAbove (Set.range (fun ξ : frontier Θ => |f ξ|)) ∧
    ∃ (k : ℕ) (d τ M H : ℝ), 0 < k ∧ 1/(k:ℝ) < ε ∧ 0 < d ∧ 0 < τ ∧
      (∀ ξ : frontier Θ, ξ.val ∈ closure (PParabolic.euclideanBall d ×ˢ Ioo (-τ) τ) →
        |f ξ-f ⟨0,h0⟩| < ε) ∧
      sSup (Set.range (fun ξ : frontier Θ => |f ξ|)) + |f ⟨0,h0⟩| + 2 < M ∧
      1/(k:ℝ) < H ∧ f ⟨0,h0⟩+ε+H > M+1 ∧ f ⟨0,h0⟩-ε-H < -M-1 := by
  classical
  have hcompact : IsCompact (frontier Θ) := by
    rw [hΘ.frontier_eq]
    exact hb.isCompact_closure.diff hΘ
  let : CompactSpace (frontier Θ) := isCompact_iff_compactSpace.mp hcompact
  have hbound : BddAbove (Set.range (fun ξ : frontier Θ => |f ξ|)) :=
    (isCompact_range f.continuous.abs).bddAbove
  have hfo : IsOpen {ξ : frontier Θ | |f ξ-f ⟨0,h0⟩| < ε} :=
    isOpen_lt (f.continuous.sub continuous_const).abs continuous_const
  obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp hfo
  have h0V : (0 : PParabolic.Space n × ℝ) ∈ V := by
    have hz : (⟨0,h0⟩ : frontier Θ) ∈ {ξ | |f ξ-f ⟨0,h0⟩| < ε} := by
      change |f ⟨0,h0⟩-f ⟨0,h0⟩| < ε
      simpa only [sub_self, abs_zero] using hε
    rw [← hpre] at hz
    exact hz
  obtain ⟨e, he, heV⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small 0 (hV.mem_nhds h0V)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let M := sSup (Set.range (fun ξ : frontier Θ => |f ξ|)) + |f ⟨0,h0⟩| + 3
  let H := |M| + |f ⟨0,h0⟩| + ε + 1/(k+1:ℝ) + 3
  have hk0 : 0 < (k+1:ℝ) := by positivity
  refine ⟨hbound, k+1, e/4, e/4, M, H, Nat.succ_pos _, ?_, by positivity,
    by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using hk
  · intro ξ hξ
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hh : closure (PParabolic.euclideanBall (n := n) (e/4) ×ˢ Ioo (-(e/4)) (e/4)) ⊆
        {z | PParabolic.spatialLength z.1 ≤ e/4 ∧ z.2 ∈ Icc (-(e/4)) (e/4)} := by
      apply closure_minimal
      · intro z hz
        exact ⟨(show PParabolic.spatialLength z.1 < e/4 from hz.1).le, hz.2.1.le, hz.2.2.le⟩
      · exact (isClosed_le (hc.comp continuous_fst) continuous_const).inter
          (isClosed_Icc.preimage continuous_snd)
    have hx := hh hξ
    have hn : 0 ≤ PParabolic.spatialLength ξ.val.1 := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
    have hball : ξ.val ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall 0 e := by
      change Real.sqrt (PParabolic.spatialLength (ξ.val.1-0)^2+(ξ.val.2-0)^2) < e
      simp only [sub_zero]
      apply (Real.sqrt_lt' he).mpr
      nlinarith [hx.1, hx.2.1, hx.2.2]
    have hv : ξ ∈ Subtype.val ⁻¹' V := heV hball
    rw [hpre] at hv
    exact hv
  · dsimp only [M]; linarith
  · dsimp only [H]; push_cast; linarith [abs_nonneg M, abs_nonneg (f ⟨0,h0⟩)]
  · dsimp only [H]; linarith [le_abs_self M, neg_abs_le (f ⟨0,h0⟩), one_div_pos.mpr hk0]
  · dsimp only [H]; linarith [le_abs_self M, le_abs_self (f ⟨0,h0⟩), one_div_pos.mpr hk0]
end Wiener.Sufficiency
