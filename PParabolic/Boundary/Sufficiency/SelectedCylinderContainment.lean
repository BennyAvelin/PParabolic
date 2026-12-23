/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.SingularCylinderContainment
public import PParabolic.Boundary.Selection.CylinderContainment
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Wiener

/-- Both source containments for the original intrinsic cylinders. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.successive_selected_cylinder_containment_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (T : PParabolic.IntrinsicData n p) (j k m : ℕ) (qj qk η : ℝ)
    (hqj : 0 < qj) (hqk : 0 < qk) (hjk : j < k) (hgap : m ≤ k-j) :
    (2 < p.val → 3 ≤ m →
      PParabolic.intrinsicRadius p k qk hqk ≤ PParabolic.intrinsicRadius p j qj hqj / 16 →
      closure (PParabolic.intrinsicTestCylinder T k qk hqk) ⊆
        PParabolic.euclideanBall (n := n) (T.scale * PParabolic.intrinsicRadius p j qj hqj) ×ˢ
          Ioo (-PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j / 2)) ∧
    (p.val < 2 →
      PParabolic.intrinsicRadius p k qk hqk ≤ PParabolic.intrinsicRadius p j qj hqj / 128 →
      5 * (2 : ℝ)⁻¹ ^ m < η →
      closure (PParabolic.intrinsicTestCylinder T k qk hqk) ⊆
        PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j qj hqj) ×ˢ
          Ioo (-η * PParabolic.intrinsicTime j) (η * PParabolic.intrinsicTime j) ∧
      PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j qj hqj) ×ˢ
          Ioo (-η * PParabolic.intrinsicTime j) (η * PParabolic.intrinsicTime j) ⊆
        PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j qj hqj) ×ˢ
          Icc (-η * PParabolic.intrinsicTime j) (η * PParabolic.intrinsicTime j)) := by
  constructor
  · intro _hp hm hr
    let r : ℕ → ℝ := fun l => if l = j then PParabolic.intrinsicRadius p j qj hqj else PParabolic.intrinsicRadius p k qk hqk
    have hrj : r j = PParabolic.intrinsicRadius p j qj hqj := by simp [r]
    have hrk : r k = PParabolic.intrinsicRadius p k qk hqk := by simp [r, ne_of_gt hjk]
    have h := PParabolic.Boundary.Internal.Selection.degenerate_selected_cylinder_closure_containment n T.scale
      (by linarith [T.four_lt_scale]) r j k m hjk hgap hm (by simpa [hrj, hrk] using hr)
    have ht (i : ℕ) : PParabolic.Capacity.Necessity.dyadicTime i = PParabolic.intrinsicTime i := by
      simp [PParabolic.Capacity.Necessity.dyadicTime, PParabolic.intrinsicTime, Real.rpow_neg, Real.rpow_natCast, inv_pow]
    simpa [PParabolic.intrinsicTestCylinder, PParabolic.spaceTimeCylinder, hrj, hrk, ht] using h
  · intro hp hr heta
    have h := PParabolic.Boundary.Internal.Sufficiency.singular_cylinder_containment_proof_step hn p hpc hp T j k m qj qk η hqj hqk hjk hgap hr heta
    dsimp only at h
    exact ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
end Wiener.Sufficiency
