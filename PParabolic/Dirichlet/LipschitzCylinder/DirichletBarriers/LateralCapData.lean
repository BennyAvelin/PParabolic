/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

/-- Ordered parameter choice used by LB: choose L before A, independently of regularity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_lateral_cap_parameters (p : PParabolic.Exponent) (κ η M : ℝ)
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ M ≤ L*η ∧
      ∃ A : ℝ, 0 ≤ A ∧ L ≤ A^(p.val-1) ∧ M ≤ A*κ := by
  let L : ℝ := max 0 (M/η)
  have hL0 : 0 ≤ L := by dsimp [L]; exact le_max_left _ _
  have hML : M ≤ L*η := by
    dsimp [L]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)
  let q : ℝ := p.val-1
  have hq : 0 < q := by dsimp [q]; linarith [p.one_lt]
  let R : ℝ := (L+1)^(1/q)
  let A : ℝ := max R (max 0 (M/κ))
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by linarith [hL0]) _
  have hpowR : R^q = L+1 := by
    dsimp [R]
    rw [← Real.rpow_mul (by linarith [hL0] : 0 ≤ L+1)]
    have he : (1/q)*q = 1 := by field_simp [ne_of_gt hq]
    rw [he, Real.rpow_one]
  have hRA : R ≤ A := by dsimp [A]; exact le_max_left _ _
  have hA0 : 0 ≤ A := le_trans hR.le hRA
  have hLA : L ≤ A^q := by
    have h := Real.rpow_le_rpow hR.le hRA hq.le
    rw [hpowR] at h
    linarith
  have hMA : M ≤ A*κ := by
    have h' : M/κ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hκ).mp h'
  refine ⟨L,hL0,hML,A,hA0,?_,hMA⟩
  simpa only [q] using hLA

/-- Cutoff is produced on the original ambient space, with the literal radial condition. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_smooth_lateral_cap_datum {n : ℕ} (x0 : PParabolic.Space n)
    (r : ℝ) (hr : 0 < r) :
    ∃ g : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) := by
  let K : Set (PParabolic.Space n) :=
    (fun y : PParabolic.HilbertVec n => y.toVec+x0) '' Metric.closedBall 0 (r/2)
  have hK : IsCompact K := by
    exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) (r/2)).image
      ((PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.add continuous_const)
  have hKU : K ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
    rintro x ⟨y,hy,rfl⟩
    change PParabolic.spatialLength (y.toVec+x0-x0) < r
    rw [add_sub_cancel_right, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec]
    have hy' : ‖y‖ ≤ r/2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    linarith
  have hU : IsOpen (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) := PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r
  obtain ⟨χ,hχ,hcχ,hsχ,h01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  let g : PParabolic.Space n → ℝ := fun x => 1-χ x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    exact contDiff_const.sub hχ
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    have hx := h01 x
    rw [Set.mem_Icc] at hx
    constructor <;> dsimp [g] <;> linarith
  have hzero : ∀ x, PParabolic.spatialLength (x-x0) < r/2 → g x = 0 := by
    intro x hx
    have hxK : x ∈ K := by
      refine ⟨PParabolic.HilbertVec.ofVec (x-x0), ?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right, ← PParabolic.Analysis.spatialLength_eq_norm] using hx.le
      · simp only [PParabolic.HilbertVec.toVec_ofVec, sub_add_cancel]
    have hχx : χ x = 1 := subset_of_mem_nhdsSet hχ1 hxK
    simp [g,hχx]
  have hone : ∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1 := by
    intro x hx
    have hxnot : x ∉ tsupport χ := by
      intro hxs
      have : PParabolic.spatialLength (x-x0) < r := hsχ hxs
      linarith
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
    simp [g,hχx]
  refine ⟨g,hg,hg01,⟨r/2,by linarith, hzero⟩,hone⟩

end Wiener.Comparison
