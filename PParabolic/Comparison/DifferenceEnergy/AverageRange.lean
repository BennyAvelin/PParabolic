/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Testing.Range
public import PParabolic.Equation.Weak.AveragedResidual.Membership
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Bounded raw scalar sections retain their actual range under averaging; no finite spatial measure is used. -/
theorem _root_.PParabolic.Comparison.Internal.raw_moving_average_range {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha) [SigmaFinite mu] (f : alpha × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (mu.prod volume)) (A : ℝ)
    (hb : ∀ᵐ y ∂mu.prod volume, 0 ≤ f y ∧ f y ≤ A) {h : ℝ} (hh : 0 < h) :
    ∀ t : ℝ, ∀ᵐ x ∂mu,
      0 ≤ PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t ∧
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t ≤ A := by
  intro t
  filter_upwards [hf.prodMk_left,Measure.ae_ae_of_ae_prod hb] with x hxm hxb
  have hm : MemLp (fun r => f (x,r)) ∞ volume :=
    memLp_top_of_bound hxm A (hxb.mono fun r hr => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2)
  have hshift := hm.comp_measurePreserving (measurePreserving_add_left volume t)
  have hi : IntegrableOn (fun s => f (x,t+s)) (Ioc 0 h) volume :=
    (hshift.restrict (Ioc 0 h)).integrable (by simp)
  have hbs := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae hxb
  have hl := integral_mono_ae (integrable_const (0 : ℝ)) hi
    ((ae_restrict_of_ae hbs).mono fun _ hx => hx.1)
  have hu := integral_mono_ae hi (integrable_const A)
    ((ae_restrict_of_ae hbs).mono fun _ hx => hx.2)
  have hl' := smul_le_smul_of_nonneg_left hl (inv_nonneg.mpr hh.le)
  have hu' := smul_le_smul_of_nonneg_left hu (inv_nonneg.mpr hh.le)
  change PParabolic.Analysis.Internal.movingTimeAverage h (fun _ : ℝ => (0 : ℝ)) t ≤
    PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t at hl'
  change PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t ≤
    PParabolic.Analysis.Internal.movingTimeAverage h (fun _ : ℝ => A) t at hu'
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_const hh] at hl' hu'
  exact ⟨hl',hu'⟩

/-- The original bounded difference supplies a positive internal cap even if M is nonpositive or D is empty. -/
theorem _root_.PParabolic.Comparison.Internal.source_average_range {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    {h : ℝ} (hh : 0 < h) :
    0 < max 1 M ∧ ∀ t : ℝ, ∀ᵐ x ∂volume.restrict D,
      0 ≤ PParabolic.Analysis.Internal.movingTimeAverage h (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w (x,r)) t ∧
      PParabolic.Analysis.Internal.movingTimeAverage h (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w (x,r)) t ≤ max 1 M := by
  have hA : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hA,?_⟩
  have hm : ((volume.restrict D).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  have hbr : ∀ᵐ y ∂(volume.restrict D).prod (volume : Measure ℝ),
      y ∈ univ ×ˢ Ioo b T → 0 ≤ w y ∧ w y ≤ M :=
    (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)).mp (by rw [hm];exact hb)
  have hbe : ∀ᵐ y ∂(volume.restrict D).prod (volume : Measure ℝ),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w y ≤ max 1 M := by
    filter_upwards [hbr] with y hy
    by_cases hyt : y ∈ univ ×ˢ Ioo b T
    · change 0 ≤ (univ ×ˢ Ioo b T).indicator w y ∧ (univ ×ˢ Ioo b T).indicator w y ≤ max 1 M
      rw [indicator_of_mem hyt]
      exact ⟨(hy hyt).1,(hy hyt).2.trans (le_max_right _ _)⟩
    · change 0 ≤ (univ ×ˢ Ioo b T).indicator w y ∧ (univ ×ˢ Ioo b T).indicator w y ≤ max 1 M
      rw [indicator_of_notMem hyt]
      exact ⟨le_refl 0,hA.le⟩
  exact PParabolic.Comparison.Internal.raw_moving_average_range (volume.restrict D) _
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw).aestronglyMeasurable (max 1 M) hbe hh
end Wiener
