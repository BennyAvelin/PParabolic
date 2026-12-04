/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Scaling.Geometry

/-! Amplitude-dependent time scaling and its affine space-time transport.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped Topology

namespace PParabolic.Equation.LocalEnergy.Scaling

/-- The time scale associated with changing the amplitude by `a`. -/
def amplitudeTimeScale (p : Exponent) (a : ℝ) : ℝ := a ^ (p.val - 2)

/-- The amplitude time scale is positive for positive amplitudes. -/
theorem amplitudeTimeScale_pos (p : Exponent) (a : ℝ) (ha : 0 < a) :
    0 < amplitudeTimeScale p a := Real.rpow_pos_of_pos ha _

/-- The affine time homeomorphism `t ↦ a^(p-2) * (t-b)`. -/
def amplitudeTimeHomeomorph (p : Exponent) (a b : ℝ) (ha : 0 < a) : ℝ ≃ₜ ℝ where
  toFun t := amplitudeTimeScale p a * (t - b)
  invFun t := t / amplitudeTimeScale p a + b
  left_inv t := by
    have hs : 0 < amplitudeTimeScale p a := Real.rpow_pos_of_pos ha _
    dsimp [amplitudeTimeScale]
    field_simp [ne_of_gt hs]
    ring
  right_inv t := by
    have hs : 0 < amplitudeTimeScale p a := Real.rpow_pos_of_pos ha _
    dsimp [amplitudeTimeScale]
    field_simp [ne_of_gt hs]
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The space-time homeomorphism that leaves the spatial domain unchanged. -/
def amplitudeSpaceTimeHomeomorph {n : ℕ} (p : Exponent) (a b : ℝ) (ha : 0 < a) :
    (Space n × ℝ) ≃ₜ (Space n × ℝ) :=
  (Homeomorph.refl (Space n)).prodCongr (amplitudeTimeHomeomorph p a b ha)

@[simp] theorem amplitudeSpaceTimeHomeomorph_apply {n : ℕ} (p : Exponent) (a b : ℝ)
    (ha : 0 < a) (z : Space n × ℝ) :
    amplitudeSpaceTimeHomeomorph p a b ha z =
      (z.1, amplitudeTimeScale p a * (z.2 - b)) := rfl

@[simp] theorem amplitudeSpaceTimeHomeomorph_symm_apply {n : ℕ} (p : Exponent) (a b : ℝ)
    (ha : 0 < a) (z : Space n × ℝ) :
    (amplitudeSpaceTimeHomeomorph p a b ha).symm z =
      (z.1, z.2 / amplitudeTimeScale p a + b) := rfl

/-- For the positive time change (manuscript, `lem:height-capacity`), the open interval
`(b, c)` maps to `(0, amplitudeTimeScale p a * (c - b))` (manuscript,
`ext:height`).
-/
theorem amplitudeTimeHomeomorph_image_Ioo (p : Exponent) (a b c : ℝ)
    (ha : 0 < a) :
    amplitudeTimeHomeomorph p a b ha '' Ioo b c =
      Ioo 0 (amplitudeTimeScale p a * (c - b)) := by
  let T := amplitudeTimeHomeomorph p a b ha
  have hs : 0 < amplitudeTimeScale p a := Real.rpow_pos_of_pos ha _
  ext t
  constructor
  · rintro ⟨s, hs', rfl⟩
    constructor
    · change 0 < amplitudeTimeScale p a * (s - b)
      exact mul_pos hs (sub_pos.mpr hs'.1)
    · change amplitudeTimeScale p a * (s - b) < _
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hs'.2 b) hs
  · intro ht
    refine ⟨T.symm t, ?_, T.apply_symm_apply t⟩
    change b < t / amplitudeTimeScale p a + b ∧
      t / amplitudeTimeScale p a + b < c
    constructor
    · linarith [div_pos ht.1 hs]
    · have htop : t < (c - b) * amplitudeTimeScale p a := by
        simpa [mul_comm] using ht.2
      have hdiv : t / amplitudeTimeScale p a < c - b :=
        (div_lt_iff₀ hs).2 htop
      linarith

/-- For the positive time change (manuscript, `lem:height-capacity`), the open
half-line `(b, ∞)` maps to `(0, ∞)` (manuscript, `ext:height`).
-/
theorem amplitudeTimeHomeomorph_image_Ioi (p : Exponent) (a b : ℝ)
    (ha : 0 < a) :
    amplitudeTimeHomeomorph p a b ha '' Ioi b = Ioi 0 := by
  let T := amplitudeTimeHomeomorph p a b ha
  have hs : 0 < amplitudeTimeScale p a := Real.rpow_pos_of_pos ha _
  ext t
  constructor
  · rintro ⟨s, hs', rfl⟩
    change 0 < amplitudeTimeScale p a * (s - b)
    exact mul_pos hs (sub_pos.mpr hs')
  · intro ht
    refine ⟨T.symm t, ?_, T.apply_symm_apply t⟩
    change b < t / amplitudeTimeScale p a + b
    linarith [div_pos ht hs]

/-- The inverse amplitude change of variables (manuscript, `lem:height-capacity`) is
the affine space-time map with zero spatial translation, time translation `b`, and
time scale `a^(2-p.val) * 1^p.val` (manuscript, `ext:height`).
-/
theorem amplitudeSpaceTimeHomeomorph_symm_eq_affineSpaceTime {n : ℕ}
    (p : Exponent) (a b : ℝ) (ha : 0 < a) :
    ((amplitudeSpaceTimeHomeomorph p a b ha).symm : Space n × ℝ → Space n × ℝ) =
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b 1
        (a ^ (2 - p.val) * 1 ^ p.val) := by
  have hpow : a ^ (2 - p.val) * 1 ^ p.val = (amplitudeTimeScale p a)⁻¹ := by
    rw [show 2 - p.val = -(p.val - 2) by ring, Real.rpow_neg ha.le]
    simp [amplitudeTimeScale]
  funext z
  rcases z with ⟨x, t⟩
  rw [amplitudeSpaceTimeHomeomorph_symm_apply]
  simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
    PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add]
  rw [hpow]
  ext
  · simp
  · ring

end PParabolic.Equation.LocalEnergy.Scaling
