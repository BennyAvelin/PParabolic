/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ObstacleDatum
import PParabolic.Analysis.SmoothCompactApproximation
import PParabolic.Obstacle.Reduction.CompactSupport

/-! Range-preserving smooth approximation of continuous compact obstacles. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PParabolic.GeneralReference.ObstacleDatum

private theorem scaled_smooth_approximation_bounds
    {E : Type*} (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε)
    (f g : E → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfa : ∀ x, f x ≤ a)
    (hg0 : ∀ x, 0 ≤ g x) (herr : ∀ x, |g x - f x| ≤ ε) :
    (∀ x, 0 ≤ (a / (a + ε)) * g x ∧ (a / (a + ε)) * g x ≤ a) ∧
      ∀ x, |(a / (a + ε)) * g x - f x| ≤ 2 * ε := by
  have hden : 0 < a + ε := by linarith
  have hc0 : 0 ≤ a / (a + ε) := div_nonneg ha hden.le
  have hc1 : a / (a + ε) ≤ 1 := (div_le_one hden).2 (by linarith)
  have hcancel : (a / (a + ε)) * (a + ε) = a := by
    field_simp
  have hcomplement : 1 - a / (a + ε) = ε / (a + ε) := by
    field_simp
    ring
  constructor
  · intro x
    have hg_le : g x ≤ a + ε := by
      have := (abs_le.mp (herr x)).2
      linarith [hfa x]
    constructor
    · exact mul_nonneg hc0 (hg0 x)
    · calc
        (a / (a + ε)) * g x ≤ (a / (a + ε)) * (a + ε) :=
          mul_le_mul_of_nonneg_left hg_le hc0
        _ = a := hcancel
  · intro x
    have hfirst : |(a / (a + ε)) * (g x - f x)| ≤ ε := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc
        (a / (a + ε)) * |g x - f x| ≤ (a / (a + ε)) * ε :=
          mul_le_mul_of_nonneg_left (herr x) hc0
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hc1 hε.le
        _ = ε := one_mul _
    have hsecond : |(a / (a + ε) - 1) * f x| ≤ ε := by
      rw [abs_mul, abs_of_nonpos (by linarith : a / (a + ε) - 1 ≤ 0),
        abs_of_nonneg (hf0 x)]
      calc
        -(a / (a + ε) - 1) * f x = (1 - a / (a + ε)) * f x := by ring
        _ = (ε / (a + ε)) * f x := by rw [hcomplement]
        _ ≤ (ε / (a + ε)) * a :=
          mul_le_mul_of_nonneg_left (hfa x) (div_nonneg hε.le hden.le)
        _ = ε * (a / (a + ε)) := by field_simp
        _ ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hden).2 (by linarith)) hε.le
        _ = ε := mul_one _
    calc
      |(a / (a + ε)) * g x - f x| =
          |(a / (a + ε)) * (g x - f x) +
            (a / (a + ε) - 1) * f x| := by congr 1; ring
      _ ≤ |(a / (a + ε)) * (g x - f x)| +
            |(a / (a + ε) - 1) * f x| := abs_add_le _ _
      _ ≤ ε + ε := add_le_add hfirst hsecond
      _ = 2 * ε := by ring

/-- (manuscript, `subsec:penalization`). One fixed compact neighborhood supports a sequence of
smooth, nonnegative obstacles with the exact common height bound and uniform convergence. -/
theorem exists_smooth_obstacle_approximation {n : ℕ}
    (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) :
    ∃ (ψseq : ℕ → PParabolic.GeneralReference.ObstacleDatum D b)
      (N : Set (PParabolic.Space n × ℝ)),
      IsCompact N ∧
      tsupport ψ.function ⊆ interior N ∧
      N ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψseq j).function ∧
        HasCompactSupport (ψseq j).function ∧
        tsupport (ψseq j).function ⊆ N ∧
        ∀ z, 0 ≤ (ψseq j).function z ∧ (ψseq j).function z ≤ a) ∧
      ∀ j z, |(ψseq j).function z - ψ.function z| ≤
        2 / ((j : ℝ) + 1) := by
  classical
  have ha : 0 ≤ a := (ψ.nonneg (0, 0)).trans (hψa (0, 0))
  obtain ⟨_, _, _, _, _, _, _, N, hNcompact, hKN, hNU, _, _, _, _, _, _⟩ :=
    PParabolic.GeneralReference.ObstacleDatum.exists_compact_obstacle_support_buffers D b ψ
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  choose g hgD hgC hgN hg0 hgerr using fun j : ℕ =>
    PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact
      hψcont ψ.compactSupport ψ.nonneg hNcompact hKN (hε j)
  let scale : ℕ → ℝ := fun j => a / (a + ε j)
  let ψseq : ℕ → PParabolic.GeneralReference.ObstacleDatum D b := fun j => {
    function := fun z => scale j * g j z
    nonneg := fun z => (scaled_smooth_approximation_bounds a (ε j) ha (hε j)
      ψ.function (g j) ψ.nonneg hψa (hg0 j) (hgerr j)).1 z |>.1
    bounded := ⟨a, by
      rintro _ ⟨z, rfl⟩
      exact (scaled_smooth_approximation_bounds a (ε j) ha (hε j)
        ψ.function (g j) ψ.nonneg hψa (hg0 j) (hgerr j)).1 z |>.2⟩
    compactSupport := by
      simpa only [Function.comp_def] using
        (hgC j).comp_left (g := fun x : ℝ => scale j * x) (by simp)
    support_subset := by
      intro z hz
      have hs : z ∈ tsupport (g j) := by
        change z ∈ tsupport (fun x => scale j * g j x) at hz
        exact (tsupport_mul_subset_right hz)
      exact hNU (hgN j hs)
  }
  refine ⟨ψseq, N, hNcompact, hKN, hNU, ?_, ?_⟩
  · intro j
    refine ⟨?_, (ψseq j).compactSupport, ?_, ?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞) (fun z => scale j * g j z)
      exact contDiff_const.mul (hgD j)
    · intro z hz
      have hs : z ∈ tsupport (g j) := by
        change z ∈ tsupport (fun x => scale j * g j x) at hz
        exact tsupport_mul_subset_right hz
      exact hgN j hs
    · intro z
      exact (scaled_smooth_approximation_bounds a (ε j) ha (hε j)
        ψ.function (g j) ψ.nonneg hψa (hg0 j) (hgerr j)).1 z
  · intro j z
    change |scale j * g j z - ψ.function z| ≤ 2 / ((j : ℝ) + 1)
    calc
      |scale j * g j z - ψ.function z| ≤ 2 * ε j :=
        (scaled_smooth_approximation_bounds a (ε j) ha (hε j)
          ψ.function (g j) ψ.nonneg hψa (hg0 j) (hgerr j)).2 z
      _ = 2 / ((j : ℝ) + 1) := by simp [ε]; ring


end PParabolic.GeneralReference.ObstacleDatum
