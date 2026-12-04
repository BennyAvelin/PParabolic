/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Monotone.Nemytskii.Vitali
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Module
namespace Wiener
end Wiener


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Minty's identification for a continuous monotone map into the continuous dual. -/
theorem _root_.PParabolic.Analysis.Internal.continuous_monotone_minty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (B : X → StrongDual ℝ X) (hcont : Continuous B)
    (hmono : ∀ x y, 0 ≤ (B x - B y) (x - y))
    (v : ℕ → X) (u : X) (b : StrongDual ℝ X)
    (hv : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (v j)) atTop (𝓝 (L u)))
    (hB : ∀ x : X, Tendsto (fun j => B (v j) x) atTop (𝓝 (b x)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop, B (v j) (v j) ≤ b u + eps) :
    b = B u := by
  have hvi (w : X) : 0 ≤ (b - B w) (u - w) := by
    have hc := ((hB w).add (hv (B w))).sub (tendsto_const_nhds (x := B w w))
    have hle (eps : ℝ) (heps : 0 < eps) : b w + B w u - B w w ≤ b u + eps := by
      apply le_of_tendsto hc
      filter_upwards [hdiag eps heps] with j hj
      have hm := hmono (v j) w
      simp only [sub_apply, map_sub] at hm
      linarith only [hm, hj]
    have h := le_of_forall_pos_le_add hle
    simp only [sub_apply, map_sub]
    linarith only [h]
  apply ContinuousLinearMap.ext
  intro x
  have hd (x : X) : 0 ≤ (b - B u) x := by
    let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hw : Tendsto (fun k => u - t k • x) atTop (𝓝 u) := by
      simpa only [zero_smul, sub_zero] using (tendsto_const_nhds (x := u)).sub (ht.smul (tendsto_const_nhds (x := x)))
    have hlim : Tendsto (fun k => (b - B (u - t k • x)) x) atTop
        (𝓝 ((b - B u) x)) := by
      exact (((ContinuousLinearMap.apply ℝ ℝ) x).continuous.tendsto _).comp
        ((tendsto_const_nhds (x := b)).sub ((hcont.tendsto u).comp hw))
    have hn (k : ℕ) : 0 ≤ (b - B (u - t k • x)) x := by
      have h := hvi (u - t k • x)
      have he : u - (u - t k • x) = t k • x := by module
      rw [he, map_smul, smul_eq_mul] at h
      exact (mul_nonneg_iff_of_pos_left (htpos k)).mp h
    exact ge_of_tendsto hlim (Eventually.of_forall hn)
  have h1 := hd x
  have h2 := hd (-x)
  simp only [map_neg] at h2
  simp only [sub_apply] at h1 h2
  linarith only [h1, h2]

end Wiener
