/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! Cube masses and centered-cylinder constants. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor (p : PParabolic.Exponent) : ℝ :=
  (3/8:ℝ) * Real.rpow 2 (-1/p.val)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 ≤ R) :
    volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R) = ENNReal.ofReal ((2*R)^n) := by
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R =
      univ.pi (fun i => Ioo (x₀ i-R) (x₀ i+R)) := by
    ext x
    constructor
    · intro hx i _hi
      obtain ⟨h1,h2⟩ := abs_lt.mp (hx i)
      exact ⟨by linarith only [h1],by linarith only [h2]⟩
    · intro hx i
      obtain ⟨h1,h2⟩ := hx i (mem_univ i)
      exact abs_lt.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
  rw [heq,Real.volume_pi_Ioo]
  have hlen (i : Fin n) : x₀ i+R-(x₀ i-R) = 2*R := by ring
  simp only [hlen,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR)]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ r p) =
      ENNReal.ofReal ((2*r)^n * Real.rpow r p.val) := by
  change ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ))
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r ×ˢ Ioo (t₀-Real.rpow r p.val) t₀) = _
  rw [Measure.prod_prod,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume x₀ hr,Real.volume_Ioo]
  have ht : t₀-(t₀-Real.rpow r p.val) = Real.rpow r p.val := by ring
  rw [ht,ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) hr) n)]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) =
      ENNReal.ofReal ((2*r)^n * (2*Real.rpow r p.val)) := by
  change ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ))
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r ×ˢ Ioo (t₀-Real.rpow r p.val) (t₀+Real.rpow r p.val)) = _
  rw [Measure.prod_prod,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_volume x₀ hr,Real.volume_Ioo]
  have ht : t₀+Real.rpow r p.val-(t₀-Real.rpow r p.val) = 2*Real.rpow r p.val := by ring
  rw [ht,ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) hr) n)]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_centered_volume_ratio {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t s : ℝ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ s (r*ρ) p) =
      ENNReal.ofReal (Real.rpow ρ ((n:ℝ)+p.val)/2) *
        volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t r p) := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ s (mul_pos hr hρ).le,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume p x₀ t hr.le]
  simp only [Real.rpow_eq_pow]
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hρ.le _) (by norm_num))]
  congr 1
  rw [Real.mul_rpow hr.le hρ.le,Real.rpow_add hρ,Real.rpow_natCast]
  rw [show 2*(r*ρ) = (2*r)*ρ by ring,mul_pow]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor_bounds (p : PParabolic.Exponent) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p < 3/8 := by
  have hp : -1/p.val < 0 := div_neg_of_neg_of_pos (by norm_num) p.pos
  have hpow : Real.rpow 2 (-1/p.val) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp
  exact ⟨mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _),
    by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor]; nlinarith only [hpow]⟩

private theorem measureToPointCenteredFactor_rpow (p : PParabolic.Exponent) {r : ℝ} (hr : 0 < r) :
    Real.rpow (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p.val = Real.rpow (3*r/8) p.val/2 := by
  have hcancel : (-1/p.val)*p.val = -1 := div_mul_cancel₀ (-1) p.pos.ne'
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor]
  simp only [Real.rpow_eq_pow]
  rw [show (3/8:ℝ)*2^(-1/p.val)*r = (3*r/8)*2^(-1/p.val) by ring,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),hcancel,Real.rpow_neg_one]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_centered_inner_subset {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ (t₀+Real.rpow (3*r/8) p.val/2) (3*r/8) p := by
  have hrad : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r < 3*r/8 := by
    have h := mul_lt_mul_of_pos_right (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor_bounds p).2 hr
    linarith only [h]
  intro y hy
  refine ⟨fun i => (hy.1 i).trans hrad,?_,?_⟩
  · have h := hy.2.1
    rw [Wiener.LocalEnergy.Degenerate.measureToPointCenteredFactor_rpow p hr] at h
    linarith only [h]
  · have h := hy.2.2
    rw [Wiener.LocalEnergy.Degenerate.measureToPointCenteredFactor_rpow p hr] at h
    exact h

/-- Exact real mass of the source nested cylinders, with the scaling factor
separated from the dimensionless radius. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_toReal {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal =
      (2:ℝ)^n * r^((n:ℝ)+p.val) * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j^((n:ℝ)+p.val) := by
  have hrad : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  change (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p)).toReal = _
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ (mul_pos hr hrad).le]
  simp only [Real.rpow_eq_pow]
  rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by positivity) n)
      (Real.rpow_nonneg (mul_pos hr hrad).le _))]
  rw [Real.mul_rpow hr.le hrad.le]
  simp only [Real.rpow_add hr,Real.rpow_add hrad,Real.rpow_natCast,mul_pow]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    let T := (2:ℝ)^n*r^((n:ℝ)+p.val)
    let η := (3/4:ℝ)^((n:ℝ)+p.val)
    0 < (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal ∧
      η*T ≤ (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal ∧
      (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal ≤ T := by
  dsimp only
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_toReal p x₀ t₀ hr j]
  have hd : 0 ≤ (n:ℝ)+p.val := add_nonneg (Nat.cast_nonneg n) p.pos.le
  have hrad0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    le_trans (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  have hT : 0 < (2:ℝ)^n*r^((n:ℝ)+p.val) :=
    mul_pos (pow_pos (by norm_num) n) (Real.rpow_pos_of_pos hr _)
  have hlo := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3/4)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1 hd
  have hhi := Real.rpow_le_one hrad0 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2 hd
  refine ⟨mul_pos hT (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1) _),?_,?_⟩
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlo hT.le
  · exact (mul_le_mul_of_nonneg_left hhi hT.le).trans_eq (mul_one _)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction {n : ℕ} (x₀ : PParabolic.Space n)
    (t₀ r : ℝ) (p : PParabolic.Exponent) (u : PParabolic.Space n × ℝ → ℝ) (μ M a : ℝ) (j : ℕ) : ℝ :=
  (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal /
    (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal

/-- The shifted outer centered cylinder is compactly contained in the original
centered cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_shifted_outer_closure_subset {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ (t₀+Real.rpow (3*r/8) p.val/2) (r/2) p) ⊆
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p := by
  let P := Real.rpow r p.val
  let S := Real.rpow (r/2) p.val
  let A := Real.rpow (3*r/8) p.val
  let τ := t₀+A/2
  have hP : 0 < P := Real.rpow_pos_of_pos hr _
  have hS : 0 < S := Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hAS : A < S := Real.rpow_lt_rpow (by positivity)
    (by linarith only [hr] : 3*r/8 < r/2) p.pos
  have hclock : 2*S < P := by
    dsimp only [S,P]
    simp only [Real.rpow_eq_pow]
    rw [Real.div_rpow hr.le (by norm_num)]
    have hd : 0 < (2:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
    have hp : (2:ℝ) < 2^p.val := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) p.one_lt
    rw [show 2*(r^p.val/(2:ℝ)^p.val) = (2*r^p.val)/(2:ℝ)^p.val by ring]
    apply (div_lt_iff₀ hd).2
    nlinarith only [mul_lt_mul_of_pos_left hp (Real.rpow_pos_of_pos hr p.val)]
  have hab : τ-S < τ+S := by linarith only [hS]
  change closure (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ (r/2) ×ˢ Ioo (τ-S) (τ+S)) ⊆
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ r ×ˢ Ioo (t₀-P) (t₀+P)
  rw [closure_prod_eq,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_closure x₀ (by positivity),closure_Ioo hab.ne]
  intro y hy
  dsimp only [τ] at hy
  exact ⟨fun i => (hy.1 i).trans_lt (by linarith only [hr]),
    by linarith only [hy.2.1,hA,hS,hclock],
    by linarith only [hy.2.2,hAS,hS,hclock]⟩

end Wiener.LocalEnergy.Degenerate
