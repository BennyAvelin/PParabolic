/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.HeightComparisonTransformUse
import PParabolic.Capacity.Infrastructure.Necessity.UnitHeightComparisonDisplay
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity
open scoped ENNReal

private theorem compactData_eq_fields {n : ℕ} (d e : PParabolic.CapacityDatum n)
    (hR : d.radius = e.radius) (hb : d.bottom = e.bottom)
    (ht : d.top = e.top) (ha : d.height = e.height)
    (hK : d.compactSet = e.compactSet) : d = e := by
  cases d
  cases e
  simp_all

/-- Height comparison in the source ball, with a structural constant. -/
private theorem height_comparison_ball_parent_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n) (h : ℝ) (hh : 0 < h),
      h ≤ d.height →
      let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dh).toReal ≤
        C * ((h/d.height) ^ (p.val-1) + (h/d.height) ^ (1/(p.val-1))) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dh).toReal ≤
        (2*C) * (h/d.height) ^ (1/(p.val-1)) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal ∧
      C * ((h/d.height) ^ (p.val-1) + (h/d.height) ^ (1/(p.val-1))) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal ≤
        (2*C) * (h/d.height) ^ (1/(p.val-1)) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := by
  classical
  obtain ⟨C,hC,hunit0⟩ := PParabolic.Capacity.Internal.Necessity.unit_height_comparison_display p hp2 n hn
  have hunit := fun d ell hell hell1 => (hunit0 d ell hell hell1).2.2
  refine ⟨C,hC,?_⟩
  intro d h hh hha
  dsimp only
  let a := d.height
  have ha : 0 < a := d.height_pos
  have hell : 0 < h/a := div_pos hh ha
  have hell1 : h/a ≤ 1 := (div_le_one ha).2 hha
  obtain ⟨_hS,d₁,dη,hR₁,hRη,hb₁,hbη,ht₁,htη,hheight₁,hheightη,hK₁,hKη,
    _hQ₁,_hQη,_hpot,_hm₁,_hmη,_hμ₁,_hμη,hr₁,hrη⟩ :=
      PParabolic.Capacity.Internal.Capacity.height_comparison_arbitrary_base_capacity_use hn p hp2 d a h ha hh hha
  let dl : PParabolic.CapacityDatum n := { d₁ with height := h/a, height_pos := hell }
  let done : PParabolic.CapacityDatum n := { d₁ with height := 1, height_pos := by norm_num }
  have heone : done = d₁ := by
    apply compactData_eq_fields <;> simp only [done, hheight₁]
  have hel : dl = dη := by
    apply compactData_eq_fields
    · simp only [dl,hR₁,hRη]
    · simp only [dl,hb₁,hbη]
    · simp only [dl,ht₁,htη]
    · simp only [dl,hheightη]
    · simp only [dl,hK₁,hKη]
  have hunit' := hunit d₁ (h/a) hell hell1
  change (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dl).toReal ≤
    C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) done).toReal at hunit'
  rw [hel,heone] at hunit'
  have hscaled := mul_le_mul_of_nonneg_left hunit' ha.le
  have hmain : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      { d with height := h, height_pos := hh }).toReal ≤
      C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := by
    have h1 : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal =
        a * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d₁).toReal := by simpa only [a] using hr₁
    have h2 : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
        { d with height := h, height_pos := hh }).toReal =
        a * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dη).toReal := hrη
    rw [h1,h2]
    nlinarith only [hscaled]
  have he : 1/(p.val-1) ≤ p.val-1 := by
    apply (div_le_iff₀ (by linarith : 0 < p.val-1)).2
    nlinarith
  have hpows : (h/a) ^ (p.val-1) ≤ (h/a) ^ (1/(p.val-1)) :=
    Real.rpow_le_rpow_of_exponent_ge hell hell1 he
  have hs : (h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1)) ≤
      2 * (h/a) ^ (1/(p.val-1)) := by linarith
  have hmult := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
    (ENNReal.toReal_nonneg : 0 ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal)
  have hchain : C * ((h/a) ^ (p.val-1) + (h/a) ^ (1/(p.val-1))) *
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal ≤
      (2*C) * (h/a) ^ (1/(p.val-1)) * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := by
    calc
      _ ≤ C * (2 * (h/a) ^ (1/(p.val-1))) *
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := hmult
      _ = _ := by ring
  exact ⟨hmain,hmain.trans hchain,hchain⟩

/-- The ball height comparison with one constant in both inequalities. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.height_comparison_ball_common_constant_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n) (h : ℝ)
      (hh : 0 < h) (_hha : h ≤ d.height),
      let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dh).toReal ≤
        C * ((h/d.height) ^ (p.val-1) + (h/d.height) ^ (1/(p.val-1))) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dh).toReal ≤
        C * (h/d.height) ^ (1/(p.val-1)) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := by
  obtain ⟨C,hC,hparent⟩ := Wiener.Necessity.height_comparison_ball_parent_source hn p hp2
  refine ⟨2*C,by positivity,?_⟩
  intro d h hh hha
  dsimp only
  have hbnd := hparent d h hh hha
  have hq : 0 ≤ h / d.height := (div_pos hh d.height_pos).le
  have hsum : 0 ≤ (h/d.height) ^ (p.val-1) + (h/d.height) ^ (1/(p.val-1)) :=
    add_nonneg (Real.rpow_nonneg hq _) (Real.rpow_nonneg hq _)
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show C ≤ 2*C by linarith) hsum)
    (ENNReal.toReal_nonneg : 0 ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal)
  exact ⟨hbnd.1.trans hscale,hbnd.2.1⟩

end Wiener.Necessity
