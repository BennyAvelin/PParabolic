/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.SignAndConstants
public import PParabolic.Analysis.Geometry.ComparisonTopology
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal
namespace Wiener.Sufficiency

/-- The fixed source geometric data. All fields are explicit source
premises; in the singular range the fixed reception scale is L=8. -/
structure _root_.PParabolic.IntrinsicData (n : ℕ) (p : PParabolic.Exponent) where
  theta : Set (PParabolic.Space n × ℝ)
  scale : ℝ
  threshold : ℝ
  isOpen : IsOpen theta
  isBounded : Bornology.IsBounded theta
  zero_mem_frontier : (0 : PParabolic.Space n × ℝ) ∈ frontier theta
  four_lt_scale : 4 < scale
  threshold_pos : 0 < threshold
  singular_scale : p.val < 2 → scale = 8

/-- The formula has its literal meaning also at j=0; source consumers use j≥1. -/
@[expose] def _root_.PParabolic.intrinsicTime (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

@[expose] def _root_.PParabolic.intrinsicRadius (p : PParabolic.Exponent) (j : ℕ) (q : ℝ) (_hq : 0 < q) : ℝ :=
  (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)

@[expose] def _root_.PParabolic.intrinsicTestSet {n : ℕ} {p : PParabolic.Exponent} (T : PParabolic.IntrinsicData n p)
    (j : ℕ) (q : ℝ) (hq : 0 < q) : Set (PParabolic.Space n × ℝ) :=
  T.thetaᶜ ∩ (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
    Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))

@[expose] def _root_.PParabolic.intrinsicTestCylinder {n : ℕ} {p : PParabolic.Exponent} (T : PParabolic.IntrinsicData n p)
    (j : ℕ) (q : ℝ) (hq : 0 < q) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * T.scale * PParabolic.intrinsicRadius p j q hq))
    (-5 * PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j)

theorem _root_.PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity (p : PParabolic.Exponent) (j : ℕ) (q : ℝ) (hq : 0 < q) :
    0 < PParabolic.intrinsicTime j ∧ 0 < PParabolic.intrinsicRadius p j q hq ∧
      q ^ (2 - p.val) * PParabolic.intrinsicRadius p j q hq ^ p.val = PParabolic.intrinsicTime j := by
  have htime : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  have hbase : 0 < q ^ (p.val - 2) * PParabolic.intrinsicTime j :=
    mul_pos (Real.rpow_pos_of_pos hq _) htime
  have hradius : 0 < PParabolic.intrinsicRadius p j q hq := by
    dsimp [PParabolic.intrinsicRadius]
    exact Real.rpow_pos_of_pos hbase _
  have hexp : (1 / p.val) * p.val = 1 := by
    field_simp [p.pos.ne']
  refine ⟨htime, hradius, ?_⟩
  dsimp [PParabolic.intrinsicRadius]
  calc
    q ^ (2 - p.val) * ((q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val)) ^ p.val =
        q ^ (2 - p.val) * (q ^ (p.val - 2) * PParabolic.intrinsicTime j) := by
          rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hq.le _) htime.le), hexp,
            Real.rpow_one]
    _ = (q ^ (2 - p.val) * q ^ (p.val - 2)) * PParabolic.intrinsicTime j := by ring
    _ = PParabolic.intrinsicTime j := by
      rw [← Real.rpow_add hq, show (2 - p.val) + (p.val - 2) = 0 by ring,
        Real.rpow_zero, one_mul]

theorem _root_.PParabolic.Equation.Internal.Sufficiency.intrinsic_compact_geometry {n : ℕ} {p : PParabolic.Exponent}
    (T : PParabolic.IntrinsicData n p) (j : ℕ) (q : ℝ) (hq : 0 < q) :
    0 < 8 * T.scale * PParabolic.intrinsicRadius p j q hq ∧
    -5 * PParabolic.intrinsicTime j < PParabolic.intrinsicTime j ∧
    IsCompact (PParabolic.intrinsicTestSet T j q hq) ∧
    PParabolic.intrinsicTestSet T j q hq ⊆ PParabolic.intrinsicTestCylinder T j q hq := by
  classical
  obtain ⟨htime, hradius, _⟩ := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hfactor : 1 < 8 * T.scale := by nlinarith [T.four_lt_scale]
  have hrad : PParabolic.intrinsicRadius p j q hq < 8 * T.scale * PParabolic.intrinsicRadius p j q hq := by
    nlinarith
  have hspaceContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosureBound : closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ PParabolic.intrinsicRadius p j q hq} := by
    apply closure_minimal
    · intro x hx
      exact (show PParabolic.spatialLength x < PParabolic.intrinsicRadius p j q hq from hx).le
    · exact isClosed_le hspaceContinuous continuous_const
  have hspace : closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq)) ⊆
      PParabolic.euclideanBall (n := n) (8 * T.scale * PParabolic.intrinsicRadius p j q hq) := by
    intro x hx
    exact (hclosureBound hx).trans_lt hrad
  have hslab : IsCompact
      (closure (PParabolic.euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) :=
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (PParabolic.intrinsicRadius p j q hq)).isCompact_closure.prod
      isCompact_Icc
  have hcompact : IsCompact (PParabolic.intrinsicTestSet T j q hq) := by
    apply hslab.of_isClosed_subset
    · exact T.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)
    · intro z hz
      exact hz.2
  have htimeSubset : ∀ t : ℝ,
      t ∈ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) →
        t ∈ Ioo (-5 * PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j) := by
    intro t ht
    rcases ht with ⟨ht₁, ht₂⟩
    constructor <;> nlinarith [htime, ht₁, ht₂]
  refine ⟨mul_pos (mul_pos (by norm_num) (by linarith [T.four_lt_scale])) hradius,
    ?_, hcompact, ?_⟩
  · nlinarith [htime]
  · intro z hz
    change z.1 ∈ PParabolic.euclideanBall (8 * T.scale * PParabolic.intrinsicRadius p j q hq) ∧
      z.2 ∈ Ioo (-5 * PParabolic.intrinsicTime j) (PParabolic.intrinsicTime j)
    rcases hz.2 with ⟨hzx, hzt⟩
    exact ⟨hspace hzx, htimeSubset z.2 hzt⟩

end Wiener.Sufficiency
