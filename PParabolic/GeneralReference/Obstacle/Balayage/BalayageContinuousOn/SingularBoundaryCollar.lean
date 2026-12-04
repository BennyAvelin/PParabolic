/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Capacity.StationaryMajorant
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UniformSpace.HeineCantor

/-! This module contains the zero-extension collar and the spatial and
initial-time seam bounds used in the singular translation comparison. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

/-- The zero extension of a continuous cap with zero
frontier values is continuous, compactly supported, and uniformly continuous;
its modulus gives the exterior-point collar. -/
theorem singular_cap_zero_extension_collar {n : ℕ}
    (D : Set (Space n)) (_hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (W : Space n → ℝ) (hW : ContinuousOn W (closure D))
    (hWzero : ∀ x ∈ frontier D, W x = 0) :
    (letI : DecidablePred (fun x : Space n => x ∈ D) :=
        fun x => Classical.propDecidable (x ∈ D);
     let W₀ := D.piecewise W (fun _ => 0);
      Continuous W₀ ∧ HasCompactSupport W₀ ∧ UniformContinuous W₀) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ D, ∀ y ∉ D, dist x y < ρ → W x < ε) := by
  classical
  have hc : Continuous (D.piecewise W (fun _ => 0)) :=
    continuous_piecewise hWzero hW continuousOn_const
  have hs : HasCompactSupport (D.piecewise W (fun _ => 0)) := by
    apply HasCompactSupport.of_support_subset_isCompact hDb.isCompact_closure
    intro x hx
    have hxD : x ∈ D := by
      by_contra hxD
      exact hx (by simp [Set.piecewise, hxD])
    exact subset_closure hxD
  have hu : UniformContinuous (D.piecewise W (fun _ => 0)) :=
    hs.uniformContinuous_of_continuous hc
  refine ⟨?_, ?_⟩
  · change Continuous (D.piecewise W (fun _ => 0)) ∧ _
    exact ⟨hc, hs, hu⟩
  · intro ε hε
    obtain ⟨ρ, hρ, hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    refine ⟨ρ, hρ, ?_⟩
    intro x hx y hy hxy
    have h := hmod hxy
    change dist (D.piecewise W (fun _ => 0) x)
      (D.piecewise W (fun _ => 0) y) < ε at h
    simp only [Set.piecewise_eq_of_mem D W (fun _ => 0) hx,
      Set.piecewise_eq_of_notMem D W (fun _ => 0) hy, dist_zero_right] at h
    exact lt_of_le_of_lt (le_abs_self _) h

/-- The exterior collar controls the translated
comparison near the spatial boundary, while the initial zero strip controls
it near the bottom time boundary. -/
theorem singular_translation_seam {n : ℕ} (D : Set (Space n))
    (b σ ε ρ : ℝ) (u : Space n × ℝ → ℝ) (W : Space n → ℝ)
    (hu0 : ∀ z ∈ D ×ˢ Ioi b, 0 ≤ u z)
    (huW : ∀ z ∈ D ×ˢ Ioi b, u z ≤ W z.1)
    (hinit : ∀ z ∈ D ×ˢ Ioo b (b + σ), u z = 0)
    (hε : 0 < ε)
    (hcollar : ∀ x ∈ D, ∀ y ∉ D, dist x y < ρ → W x < ε)
    (a : Space n × ℝ) (ha : ‖a.1‖ < ρ) (hat : |a.2| < σ) :
    let Ω := D ×ˢ Ioi b
    let G := Ω ∩ (fun z => a + z) ⁻¹' Ω
    ∀ z ∈ Ω, z ∉ G → ∃ O : Set (Space n × ℝ),
      O ∈ 𝓝 z ∧ ∀ y ∈ O ∩ Ω ∩ G, u y ≤ u (a + y) + ε := by
  dsimp only
  intro z hz hzg
  by_cases hx : a.1 + z.1 ∈ D
  · have hzt : a.2 + z.2 ≤ b := by
      by_contra h
      exact hzg ⟨hz, hx, lt_of_not_ge h⟩
    have hzlt : z.2 < b + σ := by
      have habs := neg_le_abs a.2
      linarith
    refine ⟨{y | y.2 < b + σ},
      (isOpen_lt continuous_snd continuous_const).mem_nhds hzlt, ?_⟩
    intro y hy
    have hyΩ := hy.1.2
    have hyaΩ := hy.2.2
    have hyzero := hinit y ⟨hyΩ.1, hyΩ.2, hy.1.1⟩
    rw [hyzero]
    exact add_nonneg (hu0 (a + y) hyaΩ) hε.le
  · have hdist : dist z.1 (a.1 + z.1) < ρ := by
      have heq : dist z.1 (a.1 + z.1) = ‖a.1‖ := by
        rw [dist_comm, dist_eq_norm]
        congr 1
        abel
      rwa [heq]
    refine ⟨{y | dist y.1 (a.1 + z.1) < ρ},
      (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).mem_nhds hdist,
      ?_⟩
    intro y hy
    have hyΩ := hy.1.2
    have hyaΩ := hy.2.2
    have hsmall := hcollar y.1 hyΩ.1 (a.1 + z.1) hx hy.1.1
    exact (huW y hyΩ).trans
      (hsmall.le.trans (le_add_of_nonneg_left (hu0 (a + y) hyaΩ)))

end PParabolic.Internal.TierC.BalayageContinuousOn
