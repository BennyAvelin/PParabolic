/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
public import PParabolic.Regularity.Upper.Energy.Trace
import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Continuous source representatives give their own local energy and mass
traces on closed windows strictly inside the source time interval. -/

public section
noncomputable section
namespace Wiener.Evolution
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- On a compactly contained spatial set and a closed interior time window,
the continuous original representative induces the actual L² path. The given
open-time L¹ trace restricts to the same original slices, including both window
endpoints. -/
theorem _root_.PParabolic.Boundary.Internal.Evolution.interior_window_traces_of_continuous_source
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T a c : ℝ}
    (hD : MeasurableSet D) (hcD : IsCompact (closure D))
    (hba : b < a) (hac : a < c) (hcT : c < T)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hU : ContinuousOn U (closure D ×ˢ Icc a c))
    (Q : C(PParabolic.FunctionSpaces.Evolution.Time b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (Q t : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val)) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c)
      (Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (Qw t : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Qw t = Q ⟨t.val, hba.trans_le t.property.1, t.property.2.trans_lt hcT⟩) ∧
      (P (PParabolic.FunctionSpaces.Evolution.initialTime hac) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,a)) ∧
      (P (PParabolic.FunctionSpaces.Evolution.terminalTime hac) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,c)) ∧
      (Qw (PParabolic.FunctionSpaces.Evolution.initialTime hac) : PParabolic.Space n → ℝ) =ᵐ[volume] (fun x => U (x,a)) ∧
      (Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hac) : PParabolic.Space n → ℝ) =ᵐ[volume] (fun x => U (x,c)) := by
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
        (by norm_num) (by simp) (fun k => (hm (s k)).aestronglyMeasurable) (hm t)
        (memLp_const M)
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
  let P : PParabolic.FunctionSpaces.Evolution.HPath D a c := ⟨Pfun,hPc⟩
  let i : PParabolic.FunctionSpaces.Evolution.ClosedTime a c → PParabolic.FunctionSpaces.Evolution.Time b T := fun t =>
    ⟨t.val, hba.trans_le t.property.1, t.property.2.trans_lt hcT⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :=
    ⟨fun t => Q (i t), Q.continuous.comp hi⟩
  have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) :=
    (hm t).coeFn_toLp
  refine ⟨P,Qw,hP,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact hQ (i t)
  · intro t
    rfl
  · exact hP (PParabolic.FunctionSpaces.Evolution.initialTime hac)
  · exact hP (PParabolic.FunctionSpaces.Evolution.terminalTime hac)
  · exact hQ (i (PParabolic.FunctionSpaces.Evolution.initialTime hac))
  · exact hQ (i (PParabolic.FunctionSpaces.Evolution.terminalTime hac))

end Wiener.Evolution
end

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak.Trace
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution

/-- Local source energy and the raw forced equation produce the full forced
energy witness on every compactly contained finite cylinder. Its L² path and
its L¹ endpoint traces are the original continuous source slices. -/
theorem _root_.PParabolic.Boundary.Internal.LocalEnergy.Weak.Trace.interior_forced_window_from_local_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {D : Set (PParabolic.Space n)} (hDo : IsOpen D) (hcD : IsCompact (closure D))
    {b T a c : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b T U G)
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T))
    (hU : ContinuousOn U (Set.univ ×ˢ Ioo b T))
    (Q : C(PParabolic.FunctionSpaces.Evolution.Time b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (Q t : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val)) :
    let hb := hcD.isBounded.subset (subset_closure : D ⊆ closure D)
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c)
      (Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a c, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
      (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hDo)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hDo hb),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (Qw t : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Qw t = Q ⟨t.val, hba.trans_le t.property.1, t.property.2.trans_lt hcT⟩) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hDo hb hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hDo hb hp
        (fun y => f (y.1,y.2.val)) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => G (x,t.val)) := by
  let hb : Bornology.IsBounded D := hcD.isBounded.subset subset_closure
  have hcont : ContinuousOn U (closure D ×ˢ Icc a c) :=
    hU.mono (fun _ hy => ⟨mem_univ _,hba.trans_le hy.2.1,hy.2.2.trans_lt hcT⟩)
  obtain ⟨P,Qw,hP,hQw,hQid,_hPa,_hPc,_hQa,_hQc⟩ :=
    PParabolic.Boundary.Internal.Evolution.interior_window_traces_of_continuous_source hDo.measurableSet hcD hba hac hcT U hcont Q hQ
  have hEd : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U G :=
    hE.localEnergy D hDo hcD (subset_univ _) a c hba hac hcT
  have hed : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D a c U f G :=
    he.restrict (subset_univ D) hba.le hcT.le
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ D) (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a c))))
  have hfd : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) :=
    (hf.mono_measure hμ).mono_exponent le_top
  have hPa : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) :=
    Filter.Eventually.of_forall (fun t => hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  obtain ⟨z,d,hfull,hforced,hgrad⟩ :=
    PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.exists_forced_full_energy_witness_of_raw hn p hDo hb hp U f G hEd hfd hed P hPa
  exact ⟨P,Qw,z,d,hP,hQw,hQid,hfull,hforced,hgrad⟩

end Wiener.LocalEnergy.Weak.Trace
end

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak.Trace
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution

/-- An actual continuous local L² energy trace restricts to any interior
closed window, with the same almost-everywhere source slices and strong L¹
continuity at every window time. No pointwise continuity of the solution is
needed. -/
private theorem interior_window_of_open_energy_trace
    {n : ℕ} {D : Set (PParabolic.Space n)} (hbD : Bornology.IsBounded D)
    {b T a c : ℝ} (hba : b < a) (hac : a < c) (hcT : c < T)
    (U : PParabolic.Space n × ℝ → ℝ) (P : C(PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.ValueLp D))
    (hP : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P s : PParabolic.Space n → ℝ)) :
    ∃ Pw : PParabolic.FunctionSpaces.Evolution.HPath D a c,
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Pw s = P ⟨s.val,hba.trans_le s.property.1,s.property.2.trans_lt hcT⟩) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (fun x => U (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Pw.interior s : PParabolic.Space n → ℝ)) ∧
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, Tendsto (fun v : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
        eLpNorm (fun x => Pw v x-Pw s x) 1 (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝 s) (𝓝 0)) ∧
      Tendsto (fun t => eLpNorm (fun x => U (x,t)-Pw (PParabolic.FunctionSpaces.Evolution.initialTime hac) x) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a c) (𝓝 0) := by
  let i : PParabolic.FunctionSpaces.Evolution.ClosedTime a c → PParabolic.FunctionSpaces.Evolution.Time b T := fun s =>
    ⟨s.val,hba.trans_le s.property.1,s.property.2.trans_lt hcT⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Pw : PParabolic.FunctionSpaces.Evolution.HPath D a c := ⟨fun s => P (i s),P.continuous.comp hi⟩
  have hshare : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (fun x => U (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Pw.interior s : PParabolic.Space n → ℝ) := by
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba.le hcT.le).ae hP] with s hs
    change (fun x => U (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (P (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba.le hcT.le s) : PParabolic.Space n → ℝ)
    exact hs
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  refine ⟨Pw,?_,hshare,?_,?_⟩
  · intro s
    rfl
  · intro s
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.tendsto_L1_of_L2 (Pw.continuous.tendsto s)
  · exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.initial_L1_trace_of_HPath hbD hac Pw U hshare
end Wiener.LocalEnergy.Weak.Trace
end
