/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.ZeroExtensionTranslation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener


/-! A single L1 translation constant, chosen before all raw witnesses. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Wiener

/-- One finite nonnegative scalar works for every actual zero-trace Sobolev
function on the bounded open set and every shift of spatial length at most
one. The scalar is constructed from a common enclosing ball for U before the
Sobolev witness is quantified. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.w10p_zero_extension_l1_translation_bound_uniform
    {n : ℕ} {U : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : PParabolic.FunctionSpaces.W10pFunction U p.q, ∀ h : PParabolic.Space n, PParabolic.spatialLength h ≤ 1 →
        eLpNorm (fun x => Set.indicator U u.toW1pFunction.toFun (x + h) -
          Set.indicator U u.toW1pFunction.toFun x) 1 volume ≤
          ENNReal.ofReal C * (ENNReal.ofReal (PParabolic.spatialLength h) *
            ∑ i : Fin n, eLpNorm
              (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict U)) := by
  obtain ⟨R, hRpos, hUball⟩ := hUb.subset_ball_lt 0 (0 : PParabolic.Space n)
  let S : Set (PParabolic.Space n) := Metric.closedBall 0 (R + 1)
  let C : ℝ≥0∞ := volume S ^ (1 - 1 / p.val)
  have hpval : 0 < p.val := lt_trans zero_lt_one p.one_lt
  have hexp_nonneg : 0 ≤ 1 - 1 / p.val := by
    have hinv : 1 / p.val ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num) p.one_lt.le
    linarith
  have hScompact : IsCompact S := by
    exact isCompact_closedBall 0 (R + 1)
  have hSfinite : volume S < ∞ := hScompact.measure_lt_top
  have hCfinite : C < ∞ := by
    exact ENNReal.rpow_lt_top_of_nonneg hexp_nonneg hSfinite.ne
  let C₀ : ℝ := C.toReal
  have hC₀_nonneg : 0 ≤ C₀ := ENNReal.toReal_nonneg
  have hC₀_cast : ENNReal.ofReal C₀ = C := ENNReal.ofReal_toReal hCfinite.ne
  have hq1 : (1 : ℝ≥0∞) ≤ p.q := by
    rw [PParabolic.Exponent.q, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal p.one_lt.le
  refine ⟨C₀, hC₀_nonneg, ?_⟩
  intro u h hh
  let value : PParabolic.Space n → ℝ := Set.indicator U u.toW1pFunction.toFun
  have hvalue : MemLp value p.q volume := by
    exact (MeasureTheory.memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2
      u.toW1pFunction.memLp
  let d : PParabolic.Space n → ℝ := fun x => value (x + h) - value x
  have hdelta_mem : MemLp d p.q volume := by
    exact (hvalue.comp_measurePreserving
      (MeasureTheory.measurePreserving_add_right volume h)).sub hvalue
  have hdelta_zero : ∀ x, x ∉ S → d x = 0 := by
    intro x hx
    have hxnorm : R + 1 ≤ ‖x‖ := by
      apply le_of_not_gt
      intro hlt
      apply hx
      exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hlt.le)
    have hxU : x ∉ U := by
      intro hxmem
      have hxball : x ∈ Metric.ball 0 R := hUball hxmem
      have hxlt : ‖x‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxball
      exact (not_lt_of_ge hxnorm) (by linarith)
    have hnormh : ‖h‖ ≤ 1 :=
      (PParabolic.FunctionSpaces.norm_le_spatialLength h).trans hh
    have hxplusU : x + h ∉ U := by
      intro hxmem
      have hxball : x + h ∈ Metric.ball 0 R := hUball hxmem
      have hxpluslt : ‖x + h‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxball
      have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
        calc
          ‖x‖ = ‖(x + h) - h‖ := by congr 1; abel
          _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
      exact (not_lt_of_ge hxnorm) (by linarith)
    simp [d, value, hxU, hxplusU]
  have hdelta_eq_indicator : d = Set.indicator S d := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hdelta_zero x hx]
  have hL1_restrict :
      eLpNorm d 1 volume = eLpNorm d 1 (volume.restrict S) := by
    calc
      eLpNorm d 1 volume =
          eLpNorm (Set.indicator S d) 1 volume := by
            exact congrArg (fun f : PParabolic.Space n → ℝ => eLpNorm f 1 volume)
              hdelta_eq_indicator
      _ = eLpNorm d 1 (volume.restrict S) :=
        MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hScompact.measurableSet.nullMeasurableSet
  have hcompare :
      eLpNorm d 1 (volume.restrict S) ≤
        eLpNorm d p.q (volume.restrict S) *
          (volume.restrict S Set.univ) ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / p.q.toReal) :=
    MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1
      (hdelta_mem.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
  have hpq_toReal : p.q.toReal = p.val := by
    rw [PParabolic.Exponent.q, ENNReal.toReal_ofReal hpval.le]
  have hexponent :
      1 / (1 : ℝ≥0∞).toReal - 1 / p.q.toReal = 1 - 1 / p.val := by
    rw [ENNReal.toReal_one, hpq_toReal]
    norm_num
  have hcompare' :
      eLpNorm d 1 (volume.restrict S) ≤ eLpNorm d p.q (volume.restrict S) * C := by
    simpa [C, hexponent, Measure.restrict_apply_univ, hpq_toReal] using hcompare
  have htranslation :
      eLpNorm d p.q volume ≤
        ENNReal.ofReal (PParabolic.spatialLength h) *
          ∑ i : Fin n, eLpNorm
            (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict U) := by
    exact PParabolic.FunctionSpaces.Internal.w10p_zero_extension_translation_bound p hU u h
  calc
    eLpNorm (fun x => Set.indicator U u.toW1pFunction.toFun (x + h) -
        Set.indicator U u.toW1pFunction.toFun x) 1 volume =
        eLpNorm d 1 volume := rfl
    _ = eLpNorm d 1 (volume.restrict S) := hL1_restrict
    _ ≤ eLpNorm d p.q (volume.restrict S) * C := hcompare'
    _ ≤ eLpNorm d p.q volume * C :=
      mul_le_mul_of_nonneg_right
        (eLpNorm_mono_measure d Measure.restrict_le_self) bot_le
    _ = C * eLpNorm d p.q volume := mul_comm _ _
    _ ≤ C * (ENNReal.ofReal (PParabolic.spatialLength h) *
          ∑ i : Fin n, eLpNorm
            (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict U)) :=
      mul_le_mul_of_nonneg_left htranslation bot_le
    _ = ENNReal.ofReal C₀ * (ENNReal.ofReal (PParabolic.spatialLength h) *
          ∑ i : Fin n, eLpNorm
            (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict U)) := by
      rw [← hC₀_cast]


end Wiener
end
