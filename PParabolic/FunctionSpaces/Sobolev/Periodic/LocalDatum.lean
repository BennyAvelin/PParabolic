/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.Periodization

@[expose] public section

open Set Metric
open scoped Topology

namespace PParabolic.FunctionSpaces.Internal.Periodic

theorem exists_period_for_compact_sets {n : ℕ} (c : Space n) {K L : Set (Space n)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ K ∪ L ⊆ cube ℓ c := by
  obtain ⟨r, hr, hball⟩ := (hK.union hL).isBounded.subset_ball_lt 0 c
  refine ⟨2 * r, by linarith, ?_⟩
  intro x hx
  have hxball : x ∈ Metric.ball c r := hball hx
  have hxnorm : ‖x - c‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxball
  have hcoord (i : Fin n) : |x i - c i| < r := by
    have h := (norm_le_pi_norm (x - c) i).trans_lt hxnorm
    simpa [Real.norm_eq_abs, Pi.sub_apply] using h
  rw [cube]
  intro i
  rw [mem_Ioo]
  have hcoord' := abs_lt.mp (hcoord i)
  constructor
  · have hhalf : (2 * r) / 2 = r := by ring
    rw [hhalf]
    linarith
  · have hhalf : (2 * r) / 2 = r := by ring
    rw [hhalf]
    linarith

theorem periodize_closed_slab_datum {n : ℕ} {ℓ T : ℝ} [Fact (0 < ℓ)]
    (c : Space n) (D : Set (Space n)) (hD : closure D ⊆ cube ℓ c)
    {f P : Space n × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set (Space n)} (hK : IsCompact K) (hsub : K ⊆ cube ℓ c)
    (hzero : ∀ x t, x ∉ K → f (x,t) = 0)
    (hnear : ∀ᶠ z in 𝓝ˢ (closure D ×ˢ Icc (0 : ℝ) T), f z = P z) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1,z.2)) ∧
    (∀ᶠ z in 𝓝ˢ (closure D ×ˢ Icc (0 : ℝ) T),
      periodize ℓ f (quotient ℓ z.1,z.2) = P z) := by
  have hG := (periodize_lift_smooth (ℓ := ℓ) hf hK hzero).1
  have hlocal := periodize_local c hf hK hsub (Set.Subset.rfl) hzero
  refine ⟨hG, ?_⟩
  have hchart : IsOpen (cube ℓ c ×ˢ (Set.univ : Set ℝ)) :=
    (isOpen_cube ℓ c).prod isOpen_univ
  have hslab : closure D ×ˢ Icc (0 : ℝ) T ⊆ cube ℓ c ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hD hx, Set.mem_univ t⟩
  have hchartNhds : cube ℓ c ×ˢ (Set.univ : Set ℝ) ∈
      𝓝ˢ (closure D ×ˢ Icc (0 : ℝ) T) := hchart.mem_nhdsSet.mpr hslab
  filter_upwards [hnear, hchartNhds] with z hz hzc
  calc
    periodize ℓ f (quotient ℓ z.1,z.2) = f z := by
      exact hlocal.1 z.1 hzc.1 z.2
    _ = P z := hz

end PParabolic.FunctionSpaces.Internal.Periodic
