/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.LocalForcedWindowTrace
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak.Trace
open scoped ENNReal Topology

/-- An actual continuous energy path has the continuous physical representative
at every closed time, including its endpoints. -/
private theorem continuous_source_closed_path_slices {n : ℕ} {D : Set (PParabolic.Space n)} {a c : ℝ}
    (hD : MeasurableSet D) (hcD : IsCompact (closure D)) (hac : a < c)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : ContinuousOn U (closure D ×ˢ Icc a c))
    (P : PParabolic.FunctionSpaces.Evolution.HPath D a c)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  obtain ⟨M,hM,hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hcD hU
  have hslice (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : ContinuousOn (fun x => U (x,t.val)) D := by
    exact hU.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨subset_closure hx,t.property⟩)
  have hm (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : MemLp (fun x => U (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply MemLp.of_bound ((hslice t).aestronglyMeasurable hD) M
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [Real.norm_eq_abs] using hbound (x,t.val) ⟨subset_closure hx,t.property⟩
  let Pfun : PParabolic.FunctionSpaces.Evolution.ClosedTime a c → PParabolic.FunctionSpaces.ValueLp D := fun t => (hm t).toLp (fun x => U (x,t.val))
  have hPc : Continuous Pfun := by
    apply continuous_iff_seqContinuous.mpr
    intro s t hs
    have hlim : Tendsto (fun k => eLpNorm
        (fun x => U (x,(s k).val) - U (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (by norm_num) (by simp) (fun k => (hm (s k)).aestronglyMeasurable) (hm t) (memLp_const M)
      · intro k
        filter_upwards [ae_restrict_mem hD] with x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using
          hbound (x,(s k).val) ⟨subset_closure hx,(s k).property⟩
      · filter_upwards [ae_restrict_mem hD] with x hx
        have hc : Continuous (fun v : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => U (x,v.val)) :=
          hU.comp_continuous (continuous_const.prodMk continuous_subtype_val)
            (fun v => ⟨subset_closure hx,v.property⟩)
        exact (hc.tendsto t).comp hs
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k x => U (x,(s k).val)) (fun k => hm (s k))
      (fun x => U (x,t.val)) (hm t)).2 hlim
  let Q : PParabolic.FunctionSpaces.Evolution.HPath D a c := ⟨Pfun,hPc⟩
  have hQ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) := (hm t).coeFn_toLp
  have heq : P = Q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hac P Q hrep
    (Filter.Eventually.of_forall (fun t => hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  intro t
  rw [heq]
  exact hQ t
/-- The actual restricted energy path has the physical source slices at both
endpoints of every compactly contained space-time window. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_source_restricted_path_slices {n : ℕ}
    {D A : Set (PParabolic.Space n)} {b T a c : ℝ}
    (hA : MeasurableSet A) (hcA : IsCompact (closure A)) (hAD : A ⊆ D)
    (hba : b ≤ a) (hac : a < c) (hcT : c ≤ T)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : ContinuousOn U (closure A ×ˢ Icc a c))
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hAD (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hba hcT) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
        fun x => U (x,t.val) := by
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hba hcT).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U (x,t.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba hcT).ae hrep
  exact Wiener.Necessity.continuous_source_closed_path_slices hA hcA hac U hU _
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hAD _ htime)

/-- Zero initial value of the actual ambient path gives zero source trace on
any smaller iteration ball. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_source_zero_initial_restricted {n : ℕ}
    {D A : Set (PParabolic.Space n)} {b T a c : ℝ}
    (hA : MeasurableSet A) (hcA : IsCompact (closure A)) (hAD : A ⊆ D)
    (hba : b ≤ a) (hac : a < c) (hcT : c ≤ T)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : ContinuousOn U (closure A ×ˢ Icc a c))
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hzero : P ⟨a,⟨hba,hac.le.trans hcT⟩⟩ = 0) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, U (x,a) = 0 := by
  have hslice := PParabolic.Boundary.Internal.Necessity.continuous_source_restricted_path_slices hA hcA hAD hba hac hcT U hU P hrep
    (PParabolic.FunctionSpaces.Evolution.initialTime hac)
  have hp : PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hAD (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hba hcT) (PParabolic.FunctionSpaces.Evolution.initialTime hac) = 0 := by
    change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hAD (P ⟨a,⟨hba,hac.le.trans hcT⟩⟩) = 0
    rw [hzero, map_zero]
  rw [hp] at hslice
  filter_upwards [hslice, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure A)] with x hx hz
  exact hx.symm.trans hz

end Wiener.Necessity
end
