/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Regularity.Power.BallCaccioppoli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

/-! Compact-cylinder continuity and raw strong L1 traces at interior times. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak
variable {n : ℕ} {U D : Set (PParabolic.Space n)} {u : PParabolic.Space n × ℝ → ℝ} {a c b T : ℝ}
/-- Continuity supplies its own bound on a closed compact cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder
    (hU : IsCompact (closure U))
    (hu : ContinuousOn u (closure U ×ˢ Icc a c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closure U ×ˢ Icc a c, |u y| ≤ M := by
  obtain ⟨M, hM⟩ := (hU.prod isCompact_Icc).bddAbove_image hu.abs
  refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
  exact (hM (mem_image_of_mem _ hy)).trans (le_max_left _ _)
/-- Every actual slice in the compact window is spatially integrable. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_slice_compact_cylinder
    (hU : IsCompact (closure U))
    (hu : ContinuousOn u (closure U ×ˢ Icc a c)) {t : ℝ} (ht : t ∈ Icc a c) :
    Integrable (fun x => u (x,t)) (volume.restrict U) := by
  have hs : ContinuousOn (fun x => u (x,t)) (closure U) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,ht⟩)
  exact (hs.integrableOn_compact hU).mono_set subset_closure
/-- Raw L1 slice convergence on the closed time window, with no supplied path or bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_slice_compact_cylinder
    (hU : IsCompact (closure U)) (hUm : MeasurableSet U)
    (hu : ContinuousOn u (closure U ×ˢ Icc a c)) {t : ℝ} (ht : t ∈ Icc a c) :
    Tendsto (fun s => eLpNorm (fun x => u (x,s)-u (x,t)) 1 (volume.restrict U))
      (𝓝[Icc a c] t) (𝓝 0) := by
  obtain ⟨M, hM, hb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hU hu
  have hslice : ∀ s ∈ Icc a c, ContinuousOn (fun x => u (x,s)) U := by
    intro s hs
    exact hu.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨subset_closure hx,hs⟩)
  have hmeas : ∀ᶠ s in 𝓝[Icc a c] t,
      AEMeasurable (fun x => ‖u (x,s)-u (x,t)‖ₑ) (volume.restrict U) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hslice s hs).sub (hslice t ht)).aestronglyMeasurable hUm |>.enorm
  have hbound : ∀ᶠ s in 𝓝[Icc a c] t, ∀ᵐ x ∂volume.restrict U,
      ‖u (x,s)-u (x,t)‖ₑ ≤ ENNReal.ofReal (2*M) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    calc
      |u (x,s)-u (x,t)| ≤ |u (x,s)|+|u (x,t)| := abs_sub _ _
      _ ≤ M+M := add_le_add (hb _ ⟨subset_closure hx,hs⟩)
        (hb _ ⟨subset_closure hx,ht⟩)
      _ = 2*M := (two_mul M).symm
  have hfinite : (∫⁻ _x : PParabolic.Space n, ENNReal.ofReal (2*M) ∂volume.restrict U) ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono subset_closure).trans_lt hU.measure_lt_top).ne
  have hlim : ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun s => ‖u (x,s)-u (x,t)‖ₑ) (𝓝[Icc a c] t) (𝓝 0) := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    have hv : ContinuousWithinAt (fun s => u (x,s)) (Icc a c) t :=
      (hu _ ⟨subset_closure hx,ht⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun s hs => ⟨subset_closure hx,hs⟩)
    simpa only [ContinuousWithinAt, Pi.sub_apply, sub_self, enorm_zero] using
      (hv.sub (continuousWithinAt_const (b := u (x,t)))).enorm
  have hl := tendsto_lintegral_filter_of_dominated_convergence'
    (fun _ : PParabolic.Space n => ENNReal.ofReal (2*M)) hmeas hbound hfinite hlim
  rw [lintegral_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (eLpNorm_one_eq_lintegral_eNorm
    (((hslice s hs).sub (hslice t ht)).aestronglyMeasurable hUm)).symm
/-- The actual spatial integral varies continuously on the compact time window. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.continuousOn_integral_compact_cylinder
    (hU : IsCompact (closure U)) (hUm : MeasurableSet U)
    (hu : ContinuousOn u (closure U ×ˢ Icc a c)) :
    ContinuousOn (fun t => ∫ x in U, u (x,t)) (Icc a c) := by
  obtain ⟨M, hM, hb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hU hu
  have hi : Integrable (fun _ : PParabolic.Space n => M) (volume.restrict U) :=
    ((continuousOn_const : ContinuousOn (fun _ : PParabolic.Space n => M) (closure U)).integrableOn_compact hU).mono_set subset_closure
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_slice_compact_cylinder hU hu hs).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem hUm] with x hx
    exact (Real.norm_eq_abs _).symm ▸ hb _ ⟨subset_closure hx,hs⟩
  · exact hi
  · filter_upwards [ae_restrict_mem hUm] with x hx
    exact (hu _ ⟨subset_closure hx,ht⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun s hs => ⟨subset_closure hx,hs⟩)
/-- Restrict original continuity through the terminal time and produce a compact bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder_of_continuousOn_Ioc
    (hU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hu : ContinuousOn u (D ×ˢ Ioc b T)) (hba : b < a) (hcT : c ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closure U ×ˢ Icc a c, |u y| ≤ M := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hU
  exact hu.mono (fun y hy => ⟨hUD hy.1,hba.trans_le hy.2.1,hy.2.2.trans hcT⟩)
/-- An interior bottom slice is the actual strong L1 trace under the original essential filter. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.strongL1_initialTrace_of_continuousOn_Ioc
    (hU : IsCompact (closure U)) (hUm : MeasurableSet U) (hUD : closure U ⊆ D)
    (hu : ContinuousOn u (D ×ˢ Ioc b T)) (hba : b < a) (hac : a < c) (hcT : c ≤ T) :
    Integrable (fun x => u (x,a)) (volume.restrict U) ∧
    Tendsto (fun t => eLpNorm (fun x => u (x,t)-u (x,a)) 1 (volume.restrict U))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a c) (𝓝 0) := by
  have hcont : ContinuousOn u (closure U ×ˢ Icc a c) :=
    hu.mono (fun y hy => ⟨hUD hy.1,hba.trans_le hy.2.1,hy.2.2.trans hcT⟩)
  have ha : a ∈ Icc a c := ⟨le_rfl,hac.le⟩
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_slice_compact_cylinder hU hcont ha,?_⟩
  exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_slice_compact_cylinder hU hUm hcont ha).mono_left
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin a c).trans
      (nhdsWithin_mono a Ioo_subset_Icc_self))
/-- The interior trace on a physical ball, with compactness and measurability proved internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.strongL1_initialTrace_ball_of_continuousOn_Ioc
    (x0 : PParabolic.Space n) (r : ℝ)
    (hBD : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D)
    (hu : ContinuousOn u (D ×ˢ Ioc b T)) (hba : b < a) (hac : a < c) (hcT : c ≤ T) :
    Integrable (fun x => u (x,a))
      (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) ∧
    Tendsto (fun t => eLpNorm (fun x => u (x,t)-u (x,a)) 1
      (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a c) (𝓝 0) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.strongL1_initialTrace_of_continuousOn_Ioc
    (PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball x0 r)
    (PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x0 r).measurableSet hBD hu hba hac hcT
/-- The interior trace on a physical ball in an open ambient time cylinder. -/
private theorem strongL1_initialTrace_ball_of_continuousOn_Ioo
    (x0 : PParabolic.Space n) (r : ℝ)
    (hBD : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D)
    (hu : ContinuousOn u (D ×ˢ Ioo b T)) (hba : b < a) (hac : a < c) (hcT : c < T) :
    Integrable (fun x => u (x,a))
      (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) ∧
    Tendsto (fun t => eLpNorm (fun x => u (x,t)-u (x,a)) 1
      (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a c) (𝓝 0) := by
  have hcont : ContinuousOn u (D ×ˢ Ioc b c) :=
    hu.mono (fun y hy => ⟨hy.1,hy.2.1,hy.2.2.trans_lt hcT⟩)
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.strongL1_initialTrace_ball_of_continuousOn_Ioc x0 r hBD hcont hba hac le_rfl
end Wiener.LocalEnergy.Weak
