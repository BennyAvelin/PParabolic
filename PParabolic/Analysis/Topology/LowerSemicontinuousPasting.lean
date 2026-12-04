/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.Pasting
public import PParabolic.Analysis.Euclidean
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Semicontinuity.Defs

/-! Lower semicontinuity is preserved when functions are pasted across seams. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open Filter
open scoped Topology
/-- The local seam inequality makes the literal pasted minimum lower
semicontinuous on `Ω`. -/
theorem lowerSemicontinuousOn_paste_of_seam_le {n : ℕ} (Ω G : Set (PParabolic.Space n × ℝ))
    (hG : IsOpen G)
    (v w : PParabolic.Space n × ℝ → EReal)
    (hv : LowerSemicontinuousOn v Ω) (hw : LowerSemicontinuousOn w G)
    (hseam : ∀ z ∈ Ω, z ∉ G → ∃ O : Set (PParabolic.Space n × ℝ),
      O ∈ 𝓝 z ∧ ∀ y ∈ O ∩ Ω ∩ G, v y ≤ w y) :
    LowerSemicontinuousOn
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w) Ω := by
  classical
  intro z hz
  by_cases hzg : z ∈ G
  · intro a ha
    have heq : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z =
        min (v z) (w z) := by
      simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg]
    rw [heq] at ha
    have hav : a < v z := ha.trans_le (min_le_left _ _)
    have haw : a < w z := ha.trans_le (min_le_right _ _)
    have hwz : ∀ᶠ y in 𝓝 z, a < w y := by
      simpa only [hG.nhdsWithin_eq hzg] using hw z hzg a haw
    filter_upwards [hv z hz a hav, mem_nhdsWithin_of_mem_nhds hwz,
      mem_nhdsWithin_of_mem_nhds (hG.mem_nhds hzg)] with y hyv hyw hyG
    simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG] using
      lt_min hyv hyw
  · obtain ⟨O, hO, hle⟩ := hseam z hz hzg
    apply (hv z hz).congr_of_eventuallyEq hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with y hyO hyΩ
    by_cases hyG : y ∈ G
    · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG,
        min_eq_left (hle y ⟨⟨hyO, hyΩ⟩, hyG⟩)]
    · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG]
end PParabolic.Analysis

end
