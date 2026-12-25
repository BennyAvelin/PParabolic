/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Normalized.OriginalData
public import PParabolic.Regularity.Singular.Lower.Existence
public import PParabolic.Regularity.Singular.Lower.EssentialInfimum
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! The truncated L² datum, with its original mass and order preserved. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open Evolution LocalEnergy.Singular.Lower

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_truncated_datum {n : ℕ}
    (a : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64)) (M : ℝ)
    (ha : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ a x ∧ a x ≤ M) :
    ∃ a0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64),
      (a0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (PParabolic.euclideanBall 2).indicator (a : PParabolic.Space n → ℝ) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ a0 x ∧ a0 x ≤ M) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → a0 x = 0) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), a0 x ≤ a x) ∧
      (∫ x in PParabolic.euclideanBall 2, a0 x) = ∫ x in PParabolic.euclideanBall 2, a x := by
  have hm := (Lp.memLp a).indicator (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet.nullMeasurableSet
  let a0 := hm.toLp ((PParabolic.euclideanBall 2).indicator (a : PParabolic.Space n → ℝ))
  have he : (a0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
      (PParabolic.euclideanBall 2).indicator (a : PParabolic.Space n → ℝ) := hm.coeFn_toLp
  have hM : 0 ≤ M := by
    have hnz : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64) ≠ 0 :=
      PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.spatialMeasure_ball_ne_zero (by norm_num)
    have : NeZero (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64)) := ⟨hnz⟩
    obtain ⟨x,hx⟩ := ha.exists
    exact hx.1.trans hx.2
  refine ⟨a0,he,?_,?_,?_,?_⟩
  · filter_upwards [he,ha] with x hx hb
    rw [hx]
    by_cases h : x ∈ PParabolic.euclideanBall 2
    · rw [indicator_of_mem h]
      exact hb
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl,hM⟩
  · filter_upwards [he] with x hx hn
    rw [hx,indicator_of_notMem hn]
  · filter_upwards [he,ha] with x hx hb
    rw [hx]
    by_cases h : x ∈ PParabolic.euclideanBall 2
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact hb.1
  · apply integral_congr_ae
    have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 64 :=
      fun _ hx => hx.trans (by norm_num : (2:ℝ)<64)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) 2).measurableSet] with x hx hB
    exact hx.trans (indicator_of_mem hB _)

end Wiener.Reception.Singular
