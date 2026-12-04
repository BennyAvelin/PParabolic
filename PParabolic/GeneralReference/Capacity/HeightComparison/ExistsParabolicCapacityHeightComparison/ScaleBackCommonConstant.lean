/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.GeneralReference.Capacity.TimeChange
import PParabolic.GeneralReference.Capacity.TimeScaling
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.UnitHeightUniformEstimate

/-! Common-constant rescaling for the parabolic capacity-height proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- (manuscript, `lem:height-capacity`):
one constant, chosen before the datum and heights, gives both height bounds. -/
theorem scale_back_common_constant {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : GeneralReference.CapacityDatum n)
      (h : ℝ) (hh : 0 < h), h ≤ d.height →
      let dh : GeneralReference.CapacityDatum n :=
        { d with height := h, height_pos := hh }
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C * ((h / d.height) ^ (p.val - 1) +
          (h / d.height) ^ (1 / (p.val - 1))) *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) dh).toReal ≤
        C * (h / d.height) ^ (1 / (p.val - 1)) *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal := by
  obtain ⟨C₀, hC₀, hUnit⟩ := unit_uniform_estimate hn p hp
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro d h hh hheight
  dsimp only
  let a : ℝ := d.height
  have ha : 0 < a := d.height_pos
  let dh : GeneralReference.CapacityDatum n :=
    { d with height := h, height_pos := hh }
  let dA : GeneralReference.CapacityDatum n :=
    { d with height := a, height_pos := ha }
  let dOne := GeneralReference.CapacityDatum.amplitudeTimeChange p a d 1 ha one_pos
  let dEta := GeneralReference.CapacityDatum.amplitudeTimeChange p a d (h / a) ha (div_pos hh ha)
  have hlambdaPos : 0 < h / a := div_pos hh ha
  have hlambdaLe : h / a ≤ 1 :=
    (div_le_iff₀ ha).2 (by simpa [a] using hheight)
  have hUnitEstimate := hUnit dEta (h / a) hlambdaPos hlambdaLe
  have hUnitEstimate' :
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) dEta).toReal ≤
        C₀ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal := by
    simpa [dEta, dOne, GeneralReference.CapacityDatum.amplitudeTimeChange] using hUnitEstimate
  have hScale := GeneralReference.capacitaryMeasure_mass_time_change
    hn p (Or.inr hp) d a h ha hh hheight
  dsimp only at hScale
  rcases hScale with ⟨_, _, _, _, _, _, hScaleA, hScaleH, _, _⟩
  have hDAeq : dA = d := by
    dsimp [dA, a]
  have hScaleA' :
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal =
        a * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal := by
    simpa [dA, dOne, GeneralReference.CapacityDatum.amplitudeTimeChange, hDAeq] using hScaleA
  have hScaleH' :
      (GeneralReference.parabolicCapacity hn p (Or.inr hp) dh).toReal =
        a * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dEta).toReal := by
    simpa [dh, dEta, dOne, GeneralReference.CapacityDatum.amplitudeTimeChange] using hScaleH
  have hExponent : 1 / (p.val - 1) ≤ p.val - 1 := by
    have hpden : 0 < p.val - 1 := by linarith
    rw [div_le_iff₀ hpden]
    nlinarith
  have hPower : (h / a) ^ (p.val - 1) ≤
      (h / a) ^ (1 / (p.val - 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hlambdaPos hlambdaLe hExponent
  have hPowerSum :
      (h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1)) ≤
        2 * (h / a) ^ (1 / (p.val - 1)) := by
    nlinarith [hPower]
  constructor
  · rw [hScaleH', hScaleA']
    have hnonneg :
        0 ≤ a * (C₀ * ((h / a) ^ (p.val - 1) +
          (h / a) ^ (1 / (p.val - 1))) *
          (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal) := by
      positivity
    calc
      a * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dEta).toReal ≤
          a * (C₀ * ((h / a) ^ (p.val - 1) +
            (h / a) ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal) :=
        mul_le_mul_of_nonneg_left hUnitEstimate' (le_of_lt ha)
      _ ≤ 2 * (a * (C₀ * ((h / a) ^ (p.val - 1) +
            (h / a) ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal)) := by
        nlinarith
      _ = (2 * C₀) * ((h / a) ^ (p.val - 1) +
            (h / a) ^ (1 / (p.val - 1))) *
            (a * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal) := by
        ring
  · rw [hScaleH', hScaleA']
    have hScaledPower :
        C₀ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal ≤
          C₀ * (2 * (h / a) ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowerSum (le_of_lt hC₀)) (by positivity)
    calc
      a * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dEta).toReal ≤
          a * (C₀ * ((h / a) ^ (p.val - 1) +
            (h / a) ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal) :=
        mul_le_mul_of_nonneg_left hUnitEstimate' (le_of_lt ha)
      _ ≤ a * (C₀ * (2 * (h / a) ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal) :=
        mul_le_mul_of_nonneg_left hScaledPower (le_of_lt ha)
      _ = (2 * C₀) * (h / a) ^ (1 / (p.val - 1)) *
            (a * (GeneralReference.parabolicCapacity hn p (Or.inr hp) dOne).toReal) := by
        ring

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
