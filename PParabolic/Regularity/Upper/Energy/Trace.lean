/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Regularity.Upper.Continuous.Singular.Exhaustion
public import PParabolic.Analysis.PositivePartEnergy
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Function.LpOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy

/-! Strong L1 traces and endpoint order for actual L2 energy paths. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Energy
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.tendsto_L1_of_L2 {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι}
    {f : ι → Lp ℝ 2 μ} {f0 : Lp ℝ 2 μ} (ht : Tendsto f l (𝓝 f0)) :
    Tendsto (fun i => eLpNorm (fun x => f i x-f0 x) 1 μ) l (𝓝 0) := by
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f f0).mp ht
  let a : ℝ≥0∞ := μ univ ^ (1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal)
  have ha : a ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · norm_num
    · exact measure_ne_top _ _
  have hmul : Tendsto (fun i => eLpNorm (fun x => f i x-f0 x) 2 μ*a) l (𝓝 0) := by
    have hh := (ENNReal.continuous_mul_const ha).continuousAt.tendsto.comp h2
    rw [zero_mul] at hh
    convert hh using 1
    funext i
    congr 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => bot_le)
  intro i
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
    ((Lp.aestronglyMeasurable (f i)).sub (Lp.aestronglyMeasurable f0))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.initial_L1_trace_of_HPath {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hb : Bornology.IsBounded D) (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u : PParabolic.Space n × ℝ → ℝ)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) :
    Tendsto (fun t => eLpNorm
      (fun x => u (x,t)-P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b T) (𝓝 0) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let F : ℝ → PParabolic.FunctionSpaces.ValueLp D := IccExtend hbt.le P
  have hF : Continuous F := P.continuous.Icc_extend'
  have h0 : F b = P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by
    exact congrArg P (projIcc_of_mem hbt.le ⟨le_rfl,hbt.le⟩)
  have ht : Tendsto F (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b T) (𝓝 (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) := by
    rw [← h0]
    exact hF.continuousAt.tendsto.mono_left
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin b T).trans nhdsWithin_le_nhds)
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.tendsto_L1_of_L2 ht
  apply hh.congr'
  have hshare' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (F t.val : PParabolic.Space n → ℝ) := by
    filter_upwards [hshare] with t ht
    have he : F t.val = P.interior t := congrArg P
      (projIcc_of_mem hbt.le ⟨t.property.1.le,t.property.2.le⟩)
    rw [he]
    exact ht
  have hs := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t : ℝ =>
    (fun x => u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (F t : PParabolic.Space n → ℝ)) |>.mp hshare').filter_mono
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initialTraceFilter_le_ae_restrict
  filter_upwards [hs] with t hs
  apply eLpNorm_congr_ae
  filter_upwards [hs] with x hx
  exact congrArg (fun y : ℝ => y-P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) hx.symm


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.terminal_le_of_ae_cylinder {n : ℕ} {D U : Set (PParabolic.Space n)}
    {b a T L : ℝ} (hUD : U ⊆ D) (hU : Bornology.IsBounded U)
    (hba : b ≤ a) (haT : a < T) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (P.interior t : PParabolic.Space n → ℝ))
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a T, u y ≤ L) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, P (PParabolic.FunctionSpaces.Evolution.terminalTime (hba.trans_lt haT)) x ≤ L := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let J : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] PParabolic.FunctionSpaces.ValueLp U :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
      (by simpa only [one_smul] using Measure.restrict_mono hUD le_rfl)
  have hJ (f : PParabolic.FunctionSpaces.ValueLp D) : (J f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  let F : ℝ → PParabolic.FunctionSpaces.ValueLp D := IccExtend (hba.trans_lt haT).le P
  have hF : Continuous F := P.continuous.Icc_extend'
  let c : PParabolic.FunctionSpaces.ValueLp U := (memLp_const L).toLp (fun _ => L)
  have hc : (c : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun _ => L :=
    MemLp.coeFn_toLp (memLp_const L)
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (F t.val : PParabolic.Space n → ℝ) := by
    filter_upwards [hshare] with t ht
    have he : F t.val = P.interior t := congrArg P
      (projIcc_of_mem (hba.trans_lt haT).le ⟨t.property.1.le,t.property.2.le⟩)
    rw [he]
    exact ht
  have hs' := ae_mono (Measure.restrict_mono
    (show Ioo a T ⊆ Ioo b T from fun _ ht => ⟨hba.trans_lt ht.1,ht.2⟩) le_rfl)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T) (P := fun t : ℝ =>
        (fun x => u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (F t : PParabolic.Space n → ℝ)) |>.mp hs)
  have ho : ∀ᵐ t ∂volume.restrict (Ioo a T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, (J (F t)) x ≤ c x := by
    filter_upwards [hs',PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound] with t ht hbt
    filter_upwards [ht,hbt,hJ (F t),hc] with x hx hbx hJx hcx
    rw [hJx,hcx,← hx]
    exact hbx
  have hall := PParabolic.Analysis.Internal.Analysis.order_on_closed_interval_of_ae haT
    (fun t => J (F t)) (fun _ => c) (J.continuous.comp hF).continuousOn
      continuousOn_const ho T ⟨haT.le,le_rfl⟩
  have he : F T = P (PParabolic.FunctionSpaces.Evolution.terminalTime (hba.trans_lt haT)) := congrArg P
    (projIcc_of_mem (hba.trans_lt haT).le ⟨(hba.trans_lt haT).le,le_rfl⟩)
  filter_upwards [hall,hJ (F T),hc] with x hx hJx hcx
  rw [hJx,hcx,he] at hx
  exact hx
end Wiener.LocalEnergy.Upper.Energy
