/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

/-! Bochner probability averages of time translates of Banach-valued profiles. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

/-- Integrate the time shifts of a global Banach-valued profile against `ν`. -/
def probabilityTimeAverage {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (ν : Measure ℝ)
    (f : ℝ → X) : ℝ → X := fun t => ∫ s, f (t + s) ∂ν

/-- Averaging time translates against a probability measure contracts the
global `Lᵖ` seminorm. -/
theorem eLpNorm_probabilityTimeAverage_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) (ν : Measure ℝ) [SFinite ν] [IsProbabilityMeasure ν]
    (f : ℝ → X) (hf : MemLp f p.q volume) :
    eLpNorm (probabilityTimeAverage ν f) p.q volume ≤ eLpNorm f p.q volume := by
  let F : ℝ × ℝ → X := fun z => f (z.1 + z.2)
  have hF : AEStronglyMeasurable F (volume.prod ν) := by
    exact hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
      (measurePreserving_add_prod volume ν)
  have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.probability_average_eLpNorm_le
    p hF (C := eLpNorm f p.q volume)
    (Eventually.of_forall fun s =>
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_add_right volume s)).le)
  change eLpNorm (fun t => ∫ s, f (t + s) ∂ν) p.q volume ≤ _ at h
  exact h

/-- Probability averages preserve time `Lᵖ` membership. -/
theorem memLp_probabilityTimeAverage
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) (ν : Measure ℝ) [SFinite ν] [IsProbabilityMeasure ν]
    (f : ℝ → X) (hf : MemLp f p.q volume) :
    MemLp (probabilityTimeAverage ν f) p.q volume := by
  let F : ℝ × ℝ → X := fun z => f (z.1 + z.2)
  have hF : AEStronglyMeasurable F (volume.prod ν) := by
    exact hf.aestronglyMeasurable.comp_fst.comp_measurePreserving
      (measurePreserving_add_prod volume ν)
  constructor
  · have hm := hF.integral_prod_right'
    change AEStronglyMeasurable (probabilityTimeAverage ν f) volume
    exact hm
  · exact (eLpNorm_probabilityTimeAverage_le p ν f hf).trans_lt hf.eLpNorm_lt_top

/-- A continuous linear map commutes almost everywhere on a bounded terminal
window with probability averaging of time translates. -/
theorem ae_comp_probabilityTimeAverage_restrict_Ioc
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (p : Exponent)
    (ν : Measure ℝ) [SFinite ν] [IsProbabilityMeasure ν]
    (f : ℝ → X) (hf : MemLp f p.q volume) (L : X →L[ℝ] Y) (T : ℝ) :
    (fun t => L (probabilityTimeAverage ν f t)) =ᵐ[volume.restrict (Ioc T (2 * T))]
      probabilityTimeAverage ν (fun t => L (f t)) := by
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hIocIcc : Ioc T (2 * T) ⊆ Icc T (2 * T) := by
    intro t ht
    exact ⟨ht.1.le, ht.2⟩
  have hμfinite : μ univ < ∞ := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hIocIcc) isCompact_Icc.measure_lt_top
  let _ : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hadd : MeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2)
      (volume.prod ν) volume :=
    measurePreserving_fst.comp (measurePreserving_add_prod volume ν)
  have hprod : MemLp (fun z : ℝ × ℝ => f (z.1 + z.2)) p.q (volume.prod ν) :=
    hf.comp_measurePreserving hadd
  have hmeasure : μ.prod ν =
      (volume.prod ν).restrict (Ioc T (2 * T) ×ˢ (Set.univ : Set ℝ)) := by
    dsimp [μ]
    rw [← Measure.prod_restrict]
    simp
  have hlocal : MemLp (fun z : ℝ × ℝ => f (z.1 + z.2)) p.q (μ.prod ν) := by
    rw [hmeasure]
    exact hprod.restrict (Ioc T (2 * T) ×ˢ (Set.univ : Set ℝ))
  have hqone : (1 : ℝ≥0∞) ≤ p.q := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal p.q_lt_top.ne, p.q_toReal]
    exact ENNReal.ofReal_le_ofReal p.one_lt.le
  have hlocalOne : MemLp (fun z : ℝ × ℝ => f (z.1 + z.2)) 1 (μ.prod ν) :=
    hlocal.mono_exponent hqone
  have hlocalIntegrable : Integrable (fun z : ℝ × ℝ => f (z.1 + z.2)) (μ.prod ν) :=
    memLp_one_iff_integrable.mp hlocalOne
  have hsections :=
    (integrable_prod_iff hlocal.aestronglyMeasurable).mp hlocalIntegrable |>.1
  filter_upwards [hsections] with t ht
  have hcommute := L.integral_comp_comm ht
  exact hcommute.symm

end PParabolic.FunctionSpaces.Evolution

end
