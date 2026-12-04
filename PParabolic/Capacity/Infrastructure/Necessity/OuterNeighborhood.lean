/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
open Set Wiener
namespace Wiener.Necessity
/-- F lies in the closed original band; L lies in the enlarged closed band. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.exists_outer_neighborhood {n : ℕ} (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hloc : ∀ z ∈ F, 2*r ≤ PParabolic.spatialLength z.1)
    (htime : ∀ z ∈ F, z.2 ∈ Icc (-4*s) (-2*s)) :
    ∃ L : Set (PParabolic.Space n × ℝ), IsCompact L ∧ F ⊆ interior L ∧
      L ⊆ {z | 3*r/2 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc (-9*s/2) (-3*s/2)} ∧
      (F = ∅ → L = ∅) := by
  classical
  by_cases he : F = ∅
  · exact ⟨∅, isCompact_empty, by simp only [he, empty_subset], empty_subset _, fun _ => rfl⟩
  have hc : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  let V : Set (PParabolic.Space n × ℝ) :=
    {z | 3*r/2 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Ioo (-9*s/2) (-3*s/2)}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const hc).inter (isOpen_Ioo.preimage continuous_snd)
  have hsub : F ⊆ V := by
    intro z hz
    have hx := hloc z hz
    have ht := htime z hz
    exact ⟨by linarith, by constructor <;> linarith [ht.1, ht.2]⟩
  obtain ⟨L, hLc, hFL, hLV⟩ := exists_compact_between hF ho hsub
  refine ⟨L, hLc, hFL, ?_, fun hf => (he hf).elim⟩
  intro z hz
  exact ⟨(hLV hz).1, (hLV hz).2.1.le, (hLV hz).2.2.le⟩
end Wiener.Necessity
