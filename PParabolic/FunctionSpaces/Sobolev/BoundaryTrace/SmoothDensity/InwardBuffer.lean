/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.LipschitzBoundary
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Quantitative inward buffers for Lipschitz epigraphs. -/
public section
open Set
open scoped NNReal
namespace Wiener.BoundaryTrace

/-- A normal shift exceeds the graph variation on a small Euclidean error ball. -/
private theorem epigraph_inward_buffer {n : ℕ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    {z w : PParabolic.HilbertVec n} (hz : g (PParabolic.Analysis.Internal.tangentialPart e z) < inner ℝ e z)
    {t : ℝ}
    (hw : ‖w - (z + t • e)‖ < t / (2 * (K : ℝ) + 2)) :
    g (PParabolic.Analysis.Internal.tangentialPart e w) < inner ℝ e w := by
  let v := w - (z + t • e)
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hden : 0 < 2 * (K : ℝ) + 2 := by positivity
  have hv : (2 * (K : ℝ) + 2) * ‖v‖ < t := by
    have h := (lt_div_iff₀ hden).mp hw
    simpa only [v, mul_comm] using h
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hin : |inner ℝ e v| ≤ ‖v‖ := by
    simpa only [he, one_mul] using abs_real_inner_le_norm e v
  have heq : w = z + t • e + v := by dsimp [v]; abel
  have hproj : PParabolic.Analysis.Internal.tangentialPart e w - PParabolic.Analysis.Internal.tangentialPart e z =
      v - inner ℝ e v • e := by
    rw [heq]
    simp only [PParabolic.Analysis.Internal.tangentialPart, inner_add_right, inner_smul_right, hee, mul_one,
      add_smul]
    abel
  have hnorm : ‖PParabolic.Analysis.Internal.tangentialPart e w - PParabolic.Analysis.Internal.tangentialPart e z‖ ≤ 2 * ‖v‖ := by
    rw [hproj]
    calc
      ‖v - inner ℝ e v • e‖ ≤ ‖v‖ + ‖inner ℝ e v • e‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, he, mul_one]
        exact add_le_add le_rfl hin
      _ = 2 * ‖v‖ := (two_mul _).symm
  have hg' : g (PParabolic.Analysis.Internal.tangentialPart e w) - g (PParabolic.Analysis.Internal.tangentialPart e z) ≤
      2 * (K : ℝ) * ‖v‖ := by
    have h := hg.dist_le_mul (PParabolic.Analysis.Internal.tangentialPart e w) (PParabolic.Analysis.Internal.tangentialPart e z)
    rw [Real.dist_eq, dist_eq_norm] at h
    exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hnorm hK).trans_eq (by ring)))
  have hinner : inner ℝ e w = inner ℝ e z + t + inner ℝ e v := by
    rw [heq, inner_add_right, inner_add_right, inner_smul_right, hee, mul_one]
  have hinlow : -‖v‖ ≤ inner ℝ e v := (abs_le.mp hin).1
  have hnv := norm_nonneg v
  rw [hinner]
  linarith only [hg', hz, hv, hinlow, hnv]


/-- Assuming `hl` gives a Lipschitz boundary for `D`, every `a` on the boundary
admits a local inward buffer. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_local_inward_buffer {n : ℕ} {D : Set (PParabolic.Space n)}
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) {a : PParabolic.Space n} (ha : a ∈ frontier D) :
    ∃ r : ℝ, 0 < r ∧ ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → t < r →
        ∀ x ∈ D, ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - a)‖ < r →
          ‖PParabolic.HilbertVec.ofVec (y - x) - t • e‖ < t / C → y ∈ D := by
  obtain ⟨r, hr, e, he, K, g, hg, _, hchart⟩ := hl a ha
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hden : 0 < 2 * (K : ℝ) + 2 := by positivity
  refine ⟨r / 4, by positivity, e, he, 2 * (K : ℝ) + 2, hden, ?_⟩
  intro t ht htr x hx y hy herror
  let z := PParabolic.HilbertVec.ofVec (x - a)
  let w := PParabolic.HilbertVec.ofVec (y - a)
  let v := w - (z + t • e)
  have hvexpr : v = PParabolic.HilbertVec.ofVec (y - x) - t • e := by
    apply PiLp.ext
    intro i
    change (y i - a i) - ((x i - a i) + t * e i) = (y i - x i) - t * e i
    ring
  have hvsmall : ‖v‖ < t / (2 * (K : ℝ) + 2) := by rw [hvexpr]; exact herror
  have hvlt : ‖v‖ < t := hvsmall.trans_le (div_le_self ht.le (by linarith only [hK]))
  have hzexpr : z = w - t • e - v := by dsimp [v]; abel
  have hnorm : ‖z‖ ≤ ‖w‖ + t + ‖v‖ := by
    rw [hzexpr]
    calc
      ‖w - t • e - v‖ ≤ ‖w - t • e‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ (‖w‖ + ‖t • e‖) + ‖v‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖w‖ + t + ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le, he, mul_one]
  have hzchart : ‖z‖ < r := by
    have hw : ‖w‖ < r / 4 := hy
    linarith only [hnorm, hw, htr, hvlt, hr]
  have hwchart : ‖w‖ < r := hy.trans (by linarith only [hr])
  have hze : g (PParabolic.Analysis.Internal.tangentialPart e z) < inner ℝ e z := (hchart x hzchart).mp hx
  apply (hchart y hwchart).mpr
  exact Wiener.BoundaryTrace.epigraph_inward_buffer he hg hze hvsmall

end Wiener.BoundaryTrace
