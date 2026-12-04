/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CoreNeighborhoodCapacity
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener
open scoped Topology

/-- A source inner core and its compact neighborhood admit a smooth height obstacle
whose support ends strictly before the removal time. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle {n : ℕ} (C O : Set (PParabolic.Space n × ℝ))
    (hC : IsCompact C) (hCO : C ⊆ interior O) (s h : ℝ)
    (hs : 0 < s) (hh : 0 ≤ h)
    (hband : O ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2)) :
    ∃ θ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ O ∧
      (∀ z, 0 ≤ θ z ∧ θ z ≤ h) ∧
      (∀ᶠ z in 𝓝ˢ C, θ z = h) ∧
      (∀ z ∈ tsupport θ, z.2 < -s) := by
  obtain ⟨χ,hχ,hcompact,hsupp,hbounds,hone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hC isOpen_interior hCO
  refine ⟨fun z => h * χ z, contDiff_const.mul hχ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcompact.mul_left
  · exact tsupport_mul_subset_right.trans (hsupp.trans interior_subset)
  · intro z
    have hz := hbounds z
    exact ⟨mul_nonneg hh hz.1, by nlinarith [mul_nonneg hh (sub_nonneg.mpr hz.2)]⟩
  · filter_upwards [hone] with z hz
    simp [hz]
  · intro z hz
    have hzO : z ∈ O := (tsupport_mul_subset_right.trans (hsupp.trans interior_subset)) hz
    have hztime := (hband hzO).2.2
    linarith

end Wiener.Necessity
