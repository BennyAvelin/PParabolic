/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
public import PParabolic.Boundary.Necessity.MassGrowth
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.Topology.Order.IntermediateValue
import PParabolic.Equation.Weak.Continuous.SliceTransfer
import PParabolic.Regularity.Degenerate.ReplacementFlux.LowerTime
import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import PParabolic.Regularity.Singular.Mass.Consumer
import PParabolic.Regularity.Singular.Lower.FinalConsumer
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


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
private theorem interior_window_traces_of_continuous_source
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
private theorem interior_forced_window_from_local_source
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
    interior_window_traces_of_continuous_source hDo.measurableSet hcD hba hac hcT U hcont Q hQ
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
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The forced-flux estimate on any finite interior window, derived for the
original local energy solution and physical gradient. -/
private theorem exists_interior_source_forced_flux_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ cf Cf : ℝ, 0 < cf ∧ 0 < Cf ∧
    ∀ (R b T a c : ℝ), 0 < R → b < a → a < c → c < T →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b T U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b T) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b T, |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
    ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.Time b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val)) →
    let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
      ∫ x, U (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) +
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) a c
    (c-a)*S^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) →
    Integrable (fun y => ‖G y‖^(p.val-1))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) a c) ∧
    (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) a c) ≤
      Cf*(c-a)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*S^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := PParabolic.Boundary.Internal.Necessity.exists_original_forced_flux_bound n hn p hp2
  refine ⟨cf,Cf,hcf,hCf,?_⟩
  intro R b T a c hR hba hac hcT U f G hE he hf hf0 hcont hbound hU0 Q hQ
  dsimp only
  intro hsmall
  let D := PParabolic.euclideanBall (n := n) (4*R)
  have hDo : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (4*R)
  have hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (4*R)
  have hcD : IsCompact (closure D) := hb.isCompact_closure
  have hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  obtain ⟨P,_Qw,z,d,hP,_hQw,_hQid,hfull,heq,_hgrad⟩ :=
    interior_forced_window_from_local_source hn p hp hDo hcD hba hac hcT U f G
      hE he hf hcont Q hQ
  have hEd : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U G :=
    hE.localEnergy D hDo hcD (subset_univ _) a c hba hac hcT
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ D) (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩)
  have hfT : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c => f (y.1,y.2.val)) ⊤
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a c) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime (hf.mono_measure hμ)
  have hf0T : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a c,
      0 ≤ f (y.1,y.2.val) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (ae_mono hμ hf0)
  have hshare : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (fun x => U (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior s : PParabolic.Space n → ℝ) :=
    Filter.Eventually.of_forall (fun s => (hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)).symm)
  have hcontw : ContinuousOn (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c => U (y.1,y.2.val))
      (D ×ˢ Set.univ) := by
    apply hcont.comp
    · exact (by fun_prop : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c => (y.1,y.2.val))).continuousOn
    · intro y _
      exact ⟨mem_univ _,hba.trans y.2.property.1,y.2.property.2.trans hcT⟩
  have hboundw : ∃ K : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c, y.1 ∈ D → |U (y.1,y.2.val)| ≤ K := by
    obtain ⟨K,hK⟩ := hbound
    exact ⟨K,fun y _ => hK _ ⟨mem_univ _,hba.trans y.2.property.1,y.2.property.2.trans hcT⟩⟩
  have hU0w : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c, y.1 ∈ D → 0 ≤ U (y.1,y.2.val) :=
    fun y _ => hU0 _ ⟨mem_univ _,hba.trans y.2.property.1,y.2.property.2.trans hcT⟩
  have hsmall' : (c-a)*(essSup
      (fun s : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) +
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a c, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a c))^(p.val-2)
      ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a c f]
    exact hsmall
  obtain ⟨hgi,hflux⟩ := HF R hR a c hac P U G
    (fun y => f (y.1,y.2.val)) hEd hcontw hboundw hshare hU0w hfT hf0T
    ⟨z,d,hfull,heq⟩ hsmall'
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a c f] at hflux
  exact ⟨hgi,hflux⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak

/-- An integrable physical density on a finite cylinder is recovered by
integrating over the source windows with lower endpoint tending to `b`. -/
private theorem tendsto_cylinder_integral_lower_energy_time
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : MeasurableSet D) {b t : ℝ}
    (hbt : b < t) (F : PParabolic.Space n × ℝ → ℝ)
    (hF : Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t)) :
    Tendsto (fun j : ℕ => ∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val t)
      atTop (𝓝 (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t)) := by
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => D ×ˢ Ioo (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val t
  have hmono : Monotone E := by
    intro i j hij y hy
    have hden : (i : ℝ)+2 ≤ (j : ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hij 2
    have hdiv : (t-b)/((j : ℝ)+2) ≤ (t-b)/((i : ℝ)+2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hbt.le) (by positivity) hden
    have hstart : (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val ≤ (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt i).val := by
      change b+(t-b)/((j : ℝ)+2) ≤ b+(t-b)/((i : ℝ)+2)
      linarith only [hdiv]
    exact ⟨hy.1,hstart.trans_lt hy.2.1,hy.2.2⟩
  have hUnion : (⋃ j, E j) = D ×ˢ Ioo b t := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact ⟨hj.1,(PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_pos hbt j).trans hj.2.1,hj.2.2⟩
    · intro hy
      have he : ∀ᶠ j in atTop, (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val < y.2 :=
        (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_tendsto hbt).eventually (eventually_lt_nhds hy.2.1)
      obtain ⟨j,hj⟩ := he.exists
      exact mem_iUnion.mpr ⟨j,hy.1,hj,hy.2.2⟩
  have hmeasure (a c : ℝ) : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c = volume.restrict (D ×ˢ Ioo a c) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hInt : IntegrableOn F (⋃ j, E j) := by
    rw [hUnion]
    change Integrable F (volume.restrict (D ×ˢ Ioo b t))
    rw [← hmeasure]
    exact hF
  have h := tendsto_setIntegral_of_monotone
    (fun j => hD.prod measurableSet_Ioo) hmono hInt
  rw [hUnion] at h
  simpa only [hmeasure] using h
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- Passing the local forced-flux estimate to the initial time under a
uniform upper bound on the actual interior-window mass and forcing budget. -/
private theorem exists_source_forced_flux_bound_of_window_budget
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ cf Cf : ℝ, 0 < cf ∧ 0 < Cf ∧
    ∀ (R b T t : ℝ), 0 < R → b < t → t < T →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b T U G →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b t U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b T) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b T, |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
    ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.Time b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b T,
        (Q s : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val)) →
    ∀ (A : ℝ), 0 ≤ A →
      (∀ a : ℝ, b < a → a < t →
        let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t =>
          ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) +
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) a t
        0 ≤ S ∧ S ≤ A) →
      (t-b)*A^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) →
      Integrable (fun y => ‖G y‖^(p.val-1))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ∧
      (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ≤
        Cf*(t-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*A^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := exists_interior_source_forced_flux_bound n hn p hp2
  refine ⟨cf,Cf,hcf,hCf,?_⟩
  intro R b T t hR hbt htT U f G hlocal hE he hf hf0 hcont hbound hU0 Q hQ A hA hbudget hsmall
  let D := PParabolic.euclideanBall (n := n) (2*R)
  have hEd : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b t U G := hE
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b t))))
  have hfluxint : Integrable (fun y => ‖G y‖^(p.val-1)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) := by
    have hh := ((PParabolic.Equation.Internal.memLp_pFlux p hEd.gradient_memLp).integrable p.dual.q_one_lt.le).norm
    apply hh.congr
    filter_upwards [] with y
    exact PParabolic.Equation.Internal.norm_pFlux p _
  have hL : 0 < PParabolic.Capacity.Internal.Necessity.growthLambda n p.val := by
    dsimp [PParabolic.Capacity.Internal.Necessity.growthLambda]
    positivity
  have hpow : 0 ≤ p.val-2 := by linarith
  have hα : 0 ≤ 1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val := by positivity
  have hboundj (j : ℕ) :
      (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val t) ≤
        Cf*(t-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*A^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
    let a := (PParabolic.Regularity.Internal.Necessity.lowerEnergyTime hbt j).val
    have hba : b < a := PParabolic.Regularity.Internal.Necessity.lowerEnergyTime_pos hbt j
    have hat : a < t := by
      change b+(t-b)/((j : ℝ)+2) < t
      have hden : (1 : ℝ) < (j : ℝ)+2 := by have h := Nat.cast_nonneg (α := ℝ) j; linarith
      have hdiv := div_lt_self (sub_pos.mpr hbt) hden
      linarith only [hdiv]
    let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t =>
      ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) +
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) a t
    have hS : 0 ≤ S ∧ S ≤ A := hbudget a hba hat
    have htimele : 0 ≤ t-a ∧ t-a ≤ t-b := ⟨sub_nonneg.mpr hat.le,by linarith⟩
    have hpower : S^(p.val-2) ≤ A^(p.val-2) := Real.rpow_le_rpow hS.1 hS.2 hpow
    have hsmallj : (t-a)*S^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
      have hh := mul_le_mul htimele.2 hpower (Real.rpow_nonneg hS.1 _) (sub_nonneg.mpr hbt.le)
      exact hh.trans hsmall
    obtain ⟨_hgj,hflux⟩ := HF R b T a t hR hba hat htT U f G
      hlocal he hf hf0 hcont hbound hU0 Q hQ hsmallj
    have htPow : (t-a)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) ≤ (t-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) :=
      Real.rpow_le_rpow htimele.1 htimele.2 (one_div_nonneg.mpr hL.le)
    have hSPow : S^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) ≤
        A^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := Real.rpow_le_rpow hS.1 hS.2 hα
    have hh := mul_le_mul htPow hSPow (Real.rpow_nonneg hS.1 _)
      (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _)
    have hh' := mul_le_mul_of_nonneg_left hh hCf.le
    exact hflux.trans (by nlinarith only [hh'])
  have hlim := tendsto_cylinder_integral_lower_energy_time
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*R)).measurableSet hbt
    (fun y => ‖G y‖^(p.val-1)) hfluxint
  exact ⟨hfluxint,le_of_tendsto hlim (Filter.Eventually.of_forall hboundj)⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Evolution
open MeasureTheory Set
open scoped ENNReal Topology

/-- Restriction of the source L¹ trace on `[b,T)` to any closed interval
`[b,t]` with `t<T`, retaining the initial datum and actual interior slices. -/
private theorem initial_window_mass_trace
    {n : ℕ} {b T t : ℝ} (hbt : b < t) (htT : t < T)
    (U : PParabolic.Space n × ℝ → ℝ)
    (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ s : PParabolic.FunctionSpaces.Evolution.Time b T,
      (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
        fun x => U (x,s.val)) :
    ∃ Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b t, Lp ℝ 1 (volume : Measure (PParabolic.Space n))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t,
        Qw s = Q ⟨s.val,s.property.1,s.property.2.trans_lt htT⟩) ∧
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t, b < s.val →
        (Qw s : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val)) ∧
      Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = Q ⟨b,le_rfl,hbt.trans htT⟩ ∧
      Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Q ⟨t,hbt.le,htT⟩ ∧
      (Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) =ᵐ[volume] (fun x => U (x,t)) := by
  let i : PParabolic.FunctionSpaces.Evolution.ClosedTime b t → Ico b T := fun s =>
    ⟨s.val,s.property.1,s.property.2.trans_lt htT⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b t, Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :=
    ⟨fun s => Q (i s), Q.continuous.comp hi⟩
  refine ⟨Qw,?_,?_,rfl,rfl,?_⟩
  · intro s
    rfl
  · intro s hs
    exact hQ ⟨s.val,hs,s.property.2.trans_lt htT⟩
  · exact hQ ⟨t,hbt,htT⟩

end Wiener.Evolution
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- A shorter interior window has a nonnegative mass-plus-forcing budget no
larger than the budget on the original finite window. -/
private theorem source_window_budget_le_full
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {b a t : ℝ} (hba : b < a) (hat : a < t)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b t, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ s : PParabolic.FunctionSpaces.Evolution.Time b t,
      (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val))
    (hU0 : ∀ y ∈ D ×ˢ Ioo b t, 0 ≤ U y)
    (hUb : ∃ K : ℝ, ∀ y ∈ D ×ˢ Ioo b t, |U y| ≤ K)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t, 0 ≤ f y) :
    let Sa := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t
    let Sb := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t
    0 ≤ Sa ∧ Sa ≤ Sb := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) := ⟨by
    intro hz
    have hh : PParabolic.FunctionSpaces.Evolution.timeMeasure b t univ = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hba.trans hat))).ne' hh⟩
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) := ⟨by
    intro hz
    have hh : PParabolic.FunctionSpaces.Evolution.timeMeasure a t univ = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hat)).ne' hh⟩
  obtain ⟨K,hK⟩ := hUb
  let mass : ℝ → ℝ := fun s => ∫ x, U (x,s) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hmass0 (s : PParabolic.FunctionSpaces.Evolution.Time b t) : 0 ≤ mass s.val := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hU0 (x,s.val) ⟨hx,s.property⟩
  have hmassi (s : PParabolic.FunctionSpaces.Evolution.Time b t) : Integrable (fun x => U (x,s.val)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hi : Integrable (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (L1.integrable_coeFn (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).integrableOn
    exact hi.congr (ae_mono Measure.restrict_le_self (hQ s))
  have hmassb (s : PParabolic.FunctionSpaces.Evolution.Time b t) : mass s.val ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real univ*K := by
    have hh := integral_mono_ae (hmassi s) (integrable_const K) (by
      filter_upwards [ae_restrict_mem hD] with x hx
      exact (le_abs_self _).trans (hK (x,s.val) ⟨hx,s.property⟩))
    simpa only [mass,integral_const,smul_eq_mul] using hh
  have hBdd : IsBoundedUnder (· ≤ ·) (ae (PParabolic.FunctionSpaces.Evolution.timeMeasure b t)) (fun s => mass s.val) :=
    ⟨(PParabolic.FunctionSpaces.spatialMeasure D).real univ*K,Filter.eventually_map.mpr (Filter.Eventually.of_forall hmassb)⟩
  have hFullAE : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
      mass s.val ≤ essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) :=
    ae_le_essSup hBdd
  have hShortAE : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a t,
      mass s.val ≤ essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba.le le_rfl).ae hFullAE
  have hShort0 : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a t, 0 ≤ mass s.val :=
    Filter.Eventually.of_forall (fun s => hmass0 ⟨s.val,hba.trans s.property.1,s.property.2⟩)
  have hShortBd : IsBoundedUnder (· ≤ ·) (ae (PParabolic.FunctionSpaces.Evolution.timeMeasure a t)) (fun s => mass s.val) :=
    ⟨essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t),Filter.eventually_map.mpr hShortAE⟩
  have hEssLe : essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) ≤
      essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) :=
    essSup_le_of_ae_le _ hShortAE (isCoboundedUnder_le_of_eventually_le _ hShort0)
  have hEss0 : 0 ≤ essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) := by
    obtain ⟨s,hs0,hs⟩ := (hShort0.and (ae_le_essSup hShortBd)).exists
    exact hs0.trans hs
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl) (fun _ hs => ⟨hba.trans hs.1,hs.2⟩)
  have hfshort0 : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t :=
    integral_nonneg_of_ae (ae_mono hμ hf0)
  have hfshort : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t) ≤
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t := integral_mono_measure hμ hf0 hf
  change 0 ≤ essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t => mass s.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t) ∧ _
  exact ⟨add_nonneg hEss0 hfshort0,add_le_add hEssLe hfshort⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The source forced-flux estimate on a window starting at the actual initial
time, derived from finite-cylinder energy and the open-end L¹ trace. -/
private theorem exists_local_source_forced_flux_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ cf Cf : ℝ, 0 < cf ∧ 0 < Cf ∧
    ∀ (R b T t : ℝ), 0 < R → b < t → t < T →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b T U G →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b t U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b T) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b T, |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
    ∀ (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b T,
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => U (x,s.val)) →
    let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t =>
      ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) +
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b t
    (t-b)*S^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) →
    Integrable (fun y => ‖G y‖^(p.val-1))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ∧
    (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ≤
      Cf*(t-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*S^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := exists_source_forced_flux_bound_of_window_budget n hn p hp2
  refine ⟨cf,Cf,hcf,hCf,?_⟩
  intro R b T t hR hbt htT U f G hlocal hE he hf hf0 hcont hbound hU0 Q hQ
  dsimp only
  intro hsmall
  let D := PParabolic.euclideanBall (n := n) (4*R)
  let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t
  let i : PParabolic.FunctionSpaces.Evolution.Time b T → Ico b T := fun s => ⟨s.val,s.property.1.le,s.property.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Qo : C(PParabolic.FunctionSpaces.Evolution.Time b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :=
    ⟨fun s => Q (i s),Q.continuous.comp hi⟩
  have hQo : ∀ s : PParabolic.FunctionSpaces.Evolution.Time b T, (Qo s : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) := hQ
  obtain ⟨Qw,_hQid,hQint,_hQinit,_hQterm,_hQt⟩ :=
    initial_window_mass_trace hbt htT U Q hQ
  have hQw : ∀ s : PParabolic.FunctionSpaces.Evolution.Time b t,
      (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) :=
    fun s => hQint (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) s.property.1
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ D) (fun _ hs => ⟨hs.1,hs.2.trans htT⟩)
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (4*R)
  have hDm : MeasurableSet D := (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)).measurableSet
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b t))))
  have hftop : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) := hf.mono_measure hμ
  have hf1 : MemLp f 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) := hftop.mono_exponent le_top
  have hfint : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) := hf1.integrable le_rfl
  have hf0d : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t, 0 ≤ f y := ae_mono hμ hf0
  have hU0d : ∀ y ∈ D ×ˢ Ioo b t, 0 ≤ U y :=
    fun y hy => hU0 y ⟨mem_univ _,hy.2.1,hy.2.2.trans htT⟩
  have hboundd : ∃ K : ℝ, ∀ y ∈ D ×ˢ Ioo b t, |U y| ≤ K := by
    obtain ⟨K,hK⟩ := hbound
    exact ⟨K,fun y hy => hK y ⟨mem_univ _,hy.2.1,hy.2.2.trans htT⟩⟩
  have hbudget (a : ℝ) (hba : b < a) (hat : a < t) :
      let Sa := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time a t => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a t) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a t
      0 ≤ Sa ∧ Sa ≤ S :=
    source_window_budget_le_full hDm hDb hba hat U f Qw hQw hU0d hboundd hfint hf0d
  have hmid1 : b < (b+t)/2 := by linarith
  have hmid2 : (b+t)/2 < t := by linarith
  have hS : 0 ≤ S := (hbudget ((b+t)/2) hmid1 hmid2).1.trans
    (hbudget ((b+t)/2) hmid1 hmid2).2
  exact HF R b T t hR hbt htT U f G hlocal hE he hf hf0 hcont hbound hU0
    Qo hQo S hS hbudget hsmall
end Wiener.Necessity
end

@[expose] public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The original cutoff mass estimate, using energy on each finite ball and
an L¹ trace with the initial value but no terminal value at the source end. -/
private theorem exists_local_source_cutoff_mass_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : PParabolic.Exponent) (b T t : ℝ)
      (hbt : b < t) (htT : t < T)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ R : ℝ, 0 < R → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b t U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
      ∀ (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b T,
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => U (x,s.val)) →
      ∀ (R : ℝ), 0 < R →
      ∃ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall R, η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C/R) ∧
        (∫ x in PParabolic.euclideanBall R, U (x,t)) ≤
          (∫ x in PParabolic.euclideanBall (2*R), Q ⟨b,le_rfl,hbt.trans htT⟩ x) +
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) +
          C/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_raw_forced_cutoff_mass_constant
  refine ⟨C,hC,?_⟩
  intro n p b T t hbt htT U f G hE he hf hf0 hU0 Q hQ R hR
  let D := PParabolic.euclideanBall (n := n) (2*R)
  obtain ⟨Qw,hQid,hQint,hQinit,_hQterm,hQterminal⟩ :=
    initial_window_mass_trace hbt htT U Q hQ
  have hQslice (s : PParabolic.FunctionSpaces.Evolution.Time b t) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) x := by
    filter_upwards [hQint (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) s.property.1] with x hx
    rw [hx]
    exact hU0 (x,s.val) ⟨mem_univ _,s.property.1,s.property.2.trans htT⟩
  have hQinterior : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
      Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ∈ Ici (0 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
    filter_upwards [ae_of_all (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) hQslice] with s hs
    exact (Lp.coeFn_nonneg (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).mp hs
  have hQclosed := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior hbt Qw isClosed_Ici hQinterior
  have hQ0 (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qw s x :=
    (Lp.coeFn_nonneg (Qw s)).mpr (hQclosed s)
  have hQlocal : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
      (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U (x,s.val) :=
    Filter.Eventually.of_forall (fun s => ae_mono Measure.restrict_le_self
      (hQint (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) s.property.1))
  have htime : Ioo b t ⊆ Ioo b T := fun _ hs => ⟨hs.1,hs.2.trans htT⟩
  have hEd : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b t U G := hE R hR
  have hed : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b t U f G :=
    he.restrict (subset_univ D) le_rfl htT.le
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ D) htime
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b t))))
  have hfd : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t) :=
    (hf.mono_measure hμ).mono_exponent le_top
  have hf0d : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t, 0 ≤ f y := ae_mono hμ hf0
  obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩ :=
    HC n p R hR b t hbt U f G hEd hed hfd hf0d Qw hQ0 hQlocal
  have hterm : (∫ x in PParabolic.euclideanBall (n := n) R, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) =
      ∫ x in PParabolic.euclideanBall R, U (x,t) :=
    integral_congr_ae (ae_mono Measure.restrict_le_self hQterminal)
  rw [hterm,hQinit] at hmass
  exact ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The growth-bootstrap equation on each source window ending before the
open terminal time, derived from finite-ball energy and the original trace. -/
private theorem exists_local_source_growth_bootstrap
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (b T t ρ : ℝ) (hbt : b < t) (htT : t < T) (_hρ : 0 < ρ)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b T U G →
      (∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < T →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b s U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, y ∉ K → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b T) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b T, |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
    ∀ (Q : C(Ico b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b T,
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val,
          Q ⟨b,le_rfl,hbt.trans htT⟩ x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) →
    ∃ Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b t, Lp ℝ 1 (volume : Measure (PParabolic.Space n))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t,
        Qw s = Q ⟨s.val,s.property.1,s.property.2.trans_lt htT⟩) ∧
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b t)) ∧
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b t))
    let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
    let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t => sSup (A (Qw s))
    let M := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b t | v.val ≤ s.val})
    0 ≤ N₀ ∧ 0 ≤ F ∧ F ≤ FI ∧
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t, (t-b)*(M s+F)^(p.val-2) ≤ c →
      M s ≤ C₁*(N₀+F)+C₂*(t-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (M s+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) := by
  obtain ⟨C₀,hC₀,HC⟩ := exists_local_source_cutoff_mass_constant
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := exists_local_source_forced_flux_bound n hn p hp2
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let L := PParabolic.Capacity.Internal.Necessity.growthLambda n p.val
  let A₄ := (4:ℝ)^ν
  let α := 1+1/ν
  let c := cf/A₄^(p.val-2)
  let C₁ := max 1 ((2:ℝ)^ν)
  let C₂ := C₀*Cf*A₄^α
  have hν : 0 < ν := by dsimp [ν]; rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp2).1]; positivity
  have hL : 0 < L := by dsimp [L,PParabolic.Capacity.Internal.Necessity.growthLambda]; positivity
  have hA₄ : 0 < A₄ := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos hcf (Real.rpow_pos_of_pos hA₄ _)
  have hC₁one : 1 ≤ C₁ := le_max_left _ _
  have hC₁two : (2:ℝ)^ν ≤ C₁ := le_max_right _ _
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by norm_num) hC₁one
  have hC₂ : 0 < C₂ := mul_pos (mul_pos hC₀ hCf) (Real.rpow_pos_of_pos hA₄ _)
  refine ⟨c,C₁,C₂,hc,hC₁,hC₂,?_⟩
  intro b T t ρ hbt htT hρ U f G hlocal hE he hf hfcompact hf0 hcont hbound hU0 Q hQ hN0 hFI
  obtain ⟨Qw,hQid,hQint,hQinit,_hQterm,_hQterminal⟩ :=
    initial_window_mass_trace hbt htT U Q hQ
  have hQall : ∀ s : PParabolic.FunctionSpaces.Evolution.Time b t,
      (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) :=
    fun s => hQint (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) s.property.1
  have hQslice (s : PParabolic.FunctionSpaces.Evolution.Time b t) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      0 ≤ Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) x := by
    filter_upwards [hQall s] with x hx
    rw [hx]
    exact hU0 (x,s.val) ⟨mem_univ _,s.property.1,s.property.2.trans htT⟩
  have hQinterior : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
      Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ∈ Ici (0 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
    filter_upwards [ae_of_all (PParabolic.FunctionSpaces.Evolution.timeMeasure b t) hQslice] with s hs
    exact (Lp.coeFn_nonneg (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).mp hs
  have hQclosed := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior hbt Qw isClosed_Ici hQinterior
  have hQ0 (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qw s x :=
    (Lp.coeFn_nonneg (Qw s)).mpr (hQclosed s)
  have hN0w : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)) := by
    rw [hQinit]
    exact hN0
  have hfint0 := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfcompact
  have hμ0 : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b t ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl) (fun _ hs => ⟨hs.1,hs.2.trans htT⟩)
  have hfint : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b t) := hfint0.mono_measure hμ0
  have hf0t : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b t, 0 ≤ f y := ae_mono hμ0 hf0
  let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  have hFterm (r : {r : ℝ // 0 < r}) :
      r.val^(-ν) * (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b t) ≤ FI := by
    have hspace : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r.val) b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) (Subset.rfl)
    have htime : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r.val) b t ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl) (fun _ hs => ⟨hs.1,hs.2.trans htT⟩)
    have hi := integral_mono_measure htime (ae_mono hspace hf0) (hfint0.mono_measure hspace)
    have hh := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg r.property.le (-ν))
    exact hh.trans (le_csSup hFI ⟨r,rfl⟩)
  have hFt : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b t)) :=
    ⟨FI,by rintro _ ⟨r,rfl⟩; exact hFterm r⟩
  refine ⟨Qw,hQid,hFt,?_⟩
  dsimp only
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b t))
  let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, v x)
  let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b t → ℝ := fun s => sSup (A (Qw s))
  let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b t → ℝ := fun s => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b t | v.val ≤ s.val})
  have hfirst0 := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms p.val b t b ρ hbt.le hρ
    (Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (hQ0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) f hfint hf0t hN0w hFt
  have hN₀0 : 0 ≤ N₀ := hfirst0.1
  have hF0 : 0 ≤ F := hfirst0.2.1
  have hFle : F ≤ FI := csSup_le (Set.range_nonempty _) (by rintro _ ⟨r,rfl⟩; exact hFterm r)
  have hB0 : 0 ≤ N₀+F := add_nonneg hN₀0 hF0
  have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbt p.val ρ hp2 hρ Qw
  change (∀ s, BddAbove (A (Qw s))) ∧
    (∀ s v, |N s-N v| ≤ ρ^(-ν)*‖Qw s-Qw v‖) ∧ Continuous N ∧
    (∀ s, ∃ v : PParabolic.FunctionSpaces.Evolution.ClosedTime b t, v.val ≤ s.val ∧ M s = N v) ∧ Continuous M at htrace
  have hNnonneg (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) : 0 ≤ N s := by
    have hm : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) ρ, Qw s x :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (hQ0 s))
    have hv : 0 ≤ ρ^(-ν)*(∫ x in PParabolic.euclideanBall (n := n) ρ, Qw s x) :=
      mul_nonneg (Real.rpow_nonneg hρ.le _) hm
    exact hv.trans (le_csSup (htrace.1 s) ⟨⟨ρ,le_rfl⟩,rfl⟩)
  have hMBdd (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) : BddAbove (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b t | v.val ≤ s.val}) := by
    have hI : IsCompact {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b t | v.val ≤ s.val} := by
      apply isCompact_univ.of_isClosed_subset
      · exact isClosed_le continuous_subtype_val continuous_const
      · exact subset_univ _
    exact (hI.image htrace.2.2.1).bddAbove
  have hMnonneg (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) : 0 ≤ M s :=
    (hNnonneg s).trans (le_csSup (hMBdd s) ⟨s,show s.val ≤ s.val from le_rfl,rfl⟩)
  have hMmono (s v : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) (hsv : s.val ≤ v.val) : M s ≤ M v := by
    apply csSup_le (show (N '' {a : PParabolic.FunctionSpaces.Evolution.ClosedTime b t | a.val ≤ s.val}).Nonempty from
      ⟨N (PParabolic.FunctionSpaces.Evolution.initialTime hbt),PParabolic.FunctionSpaces.Evolution.initialTime hbt,s.property.1,rfl⟩)
    rintro _ ⟨a,ha,rfl⟩
    exact le_csSup (hMBdd v) ⟨a,ha.trans hsv,rfl⟩
  have hNinit : N (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ := by
    let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ,le_rfl⟩⟩
    apply csSup_le (Set.range_nonempty (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
    rintro _ ⟨r,rfl⟩
    exact le_csSup hN0w ⟨⟨r.val,hρ.trans_le r.property⟩,rfl⟩
  have hnorm (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b t) (hbs : b < s.val) (R : ℝ) (hρR : ρ ≤ R)
      (hsmall : (t-b)*(M s+F)^(p.val-2) ≤ c) :
      R^(-ν)*(∫ x in PParabolic.euclideanBall R, Qw s x) ≤
        C₁*(N₀+F)+C₂*(t-b)^(1/L)*(M s+F)^α := by
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let S := essSup (fun v : PParabolic.FunctionSpaces.Evolution.Time b s.val => ∫ x, U (x,v.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b s.val) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b s.val
    have hR : 0 < R := hρ.trans_le hρR
    have hbudget := PParabolic.Boundary.Internal.Necessity.growth_source_budget_bound hbt p.val ρ hp2 hρ Qw hQ0 U
      (Filter.Eventually.of_forall hQall) f hfint hf0t hFt s hbs R hρR
    change 0 ≤ M s ∧ 0 ≤ F ∧ 0 ≤ S ∧ S ≤ A₄*R^ν*(M s+F) at hbudget
    have hH : 0 ≤ M s+F := add_nonneg hbudget.1 hbudget.2.1
    have hsmall' : (t-b)*(M s+F)^(p.val-2) ≤ cf/A₄^(p.val-2) := hsmall
    have hscale := PParabolic.Boundary.Internal.Necessity.growth_flux_scaling_algebra n p.val R S (M s+F) (s.val-b) (t-b)
      cf C₀ Cf hp2 hR hbudget.2.2.1 hH (sub_nonneg.mpr hbs.le)
      (sub_le_sub_right s.property.2 b) hC₀.le hCf.le hbudget.2.2.2 hsmall'
    have hsT : s.val < T := s.property.2.trans_lt htT
    obtain ⟨_hgin,hflux⟩ := HF R b T s.val hR hbs hsT U f G hlocal (hE R hR s.val hbs hsT)
      he hf hf0 hcont hbound hU0 Q hQ hscale.1
    change (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b s.val) ≤
      Cf*(s.val-b)^(1/L)*S^(1+(p.val-2)/L) at hflux
    obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩ :=
      HC n p b T s.val hbs hsT U f G (fun r hr => hE r hr s.val hbs hsT)
        he hf hf0 hU0 Q hQ R hR
    have hmassEq : (∫ x in PParabolic.euclideanBall R, Qw s x) =
        ∫ x in PParabolic.euclideanBall R, U (x,s.val) :=
      integral_congr_ae (ae_mono Measure.restrict_le_self (hQint s hbs))
    rw [← hmassEq, ← hQinit] at hmass
    have hfirst := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms p.val b t s.val R s.property.2 hR
      (Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (hQ0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) f hfint hf0t hN0w hFt
    have hfirst' : (∫ x in PParabolic.euclideanBall (n := n) (2*R), Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b s.val) ≤
          (2:ℝ)^ν*R^ν*(N₀+F) := hfirst.2.2.2.2
    have hfirst'' : (∫ x in PParabolic.euclideanBall (n := n) (2*R), Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b s.val) ≤
          C₁*R^ν*(N₀+F) := by
      have hh : (2:ℝ)^ν*(R^ν*(N₀+F)) ≤ C₁*(R^ν*(N₀+F)) :=
        mul_le_mul_of_nonneg_right hC₁two
          (mul_nonneg (Real.rpow_nonneg hR.le ν) hB0)
      nlinarith only [hfirst',hh]
    have hmass' : (∫ x in PParabolic.euclideanBall R, Qw s x) ≤ C₁*R^ν*(N₀+F) +
        C₀/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b s.val := by
      linarith only [hmass,hfirst'']
    have hRpow : 0 ≤ R^(-ν) := Real.rpow_nonneg hR.le _
    have hfactor : 0 ≤ R^(-ν)*(C₀/R) := mul_nonneg hRpow (div_nonneg hC₀.le hR.le)
    have hscaled := mul_le_mul_of_nonneg_left hmass' hRpow
    rw [mul_add] at hscaled
    have hfluxscaled := mul_le_mul_of_nonneg_left hflux hfactor
    have hcancel : R^(-ν)*R^ν = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    have hfirstNorm : R^(-ν)*(C₁*R^ν*(N₀+F)) = C₁*(N₀+F) := by
      calc
        _ = C₁*(R^(-ν)*R^ν)*(N₀+F) := by ring
        _ = _ := by rw [hcancel,mul_one]
    have hfluxNorm : R^(-ν)*(C₀/R)*(Cf*(s.val-b)^(1/L)*S^(1+(p.val-2)/L)) ≤
        C₂*(t-b)^(1/L)*(M s+F)^α := hscale.2
    rw [hfirstNorm] at hscaled
    nlinarith only [hscaled,hfluxscaled,hfluxNorm]
  refine ⟨hN₀0,hF0,hFle,?_⟩
  intro s hsmall
  obtain ⟨v,hvs,hMs⟩ := htrace.2.2.2.1 s
  by_cases hvb : v.val = b
  · have hvinit : v = PParabolic.FunctionSpaces.Evolution.initialTime hbt := Subtype.ext hvb
    rw [hvinit] at hMs
    have hBbound : N₀ ≤ C₁*(N₀+F) := by nlinarith [hC₁one,hN₀0,hF0,hB0]
    have hExtra : 0 ≤ C₂*(t-b)^(1/L)*(M s+F)^α :=
      mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _))
        (Real.rpow_nonneg (add_nonneg (hMnonneg s) hF0) _)
    linarith only [hMs,hNinit,hBbound,hExtra]
  · have hvpos : b < v.val := lt_of_le_of_ne v.property.1 (Ne.symm hvb)
    have hMvMs : M v ≤ M s := hMmono v s hvs
    have hHv0 : 0 ≤ M v+F := add_nonneg (hMnonneg v) hF0
    have hHle : M v+F ≤ M s+F := add_le_add hMvMs le_rfl
    have hsmallV : (t-b)*(M v+F)^(p.val-2) ≤ c :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHv0 hHle (by linarith))
        (sub_nonneg.mpr hbt.le)).trans hsmall
    have hα0 : 0 ≤ α := by dsimp [α]; positivity
    have hpower : (M v+F)^α ≤ (M s+F)^α := Real.rpow_le_rpow hHv0 hHle hα0
    have hfac : 0 ≤ C₂*(t-b)^(1/L) := mul_nonneg hC₂.le (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _)
    have hpower' := mul_le_mul_of_nonneg_left hpower hfac
    let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ,le_rfl⟩⟩
    have hNv : N v ≤ C₁*(N₀+F)+C₂*(t-b)^(1/L)*(M s+F)^α := by
      apply csSup_le (Set.range_nonempty (fun r : {r : ℝ // ρ ≤ r} =>
        r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Qw v x))
      rintro _ ⟨r,rfl⟩
      have hh := hnorm v hvpos r.val r.property hsmallV
      nlinarith only [hh,hpower']
    linarith only [hMs,hNv]
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Evolution
open scoped ENNReal Topology

private theorem continuous_Icc_hit {b T y : ℝ} (hT : 0 < T)
    (g : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), ℝ))
    (hlo : g (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) ≤ y)
    (hhi : y ≤ g (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T))) :
    ∃ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), g t = y := by
  let clamp : ℝ → ℝ := fun x => max b (min x (b+T))
  have hc : Continuous clamp := continuous_const.max
    (continuous_id.min continuous_const)
  have hmk (x : ℝ) (hx : x ∈ Icc b (b+T)) : clamp x = x := by
    simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  let ext : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) := fun x =>
    ⟨clamp x, le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hext : Continuous ext := hc.subtype_mk _
  let f : ℝ → ℝ := fun x => g (ext x)
  have hf : Continuous f := g.continuous.comp hext
  have ha : f b = g (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) := by
    apply congrArg g
    apply Subtype.ext
    exact hmk b ⟨le_rfl, by linarith⟩
  have hb : f (b+T) = g (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) := by
    apply congrArg g
    apply Subtype.ext
    exact hmk (b+T) ⟨by linarith, le_rfl⟩
  have hy : y ∈ Icc (f b) (f (b+T)) := by rw [ha, hb]; exact ⟨hlo, hhi⟩
  obtain ⟨x, hx, hfx⟩ := (intermediate_value_Icc (by linarith : b ≤ b+T) hf.continuousOn) hy
  refine ⟨⟨x, hx.1, hx.2⟩, ?_⟩
  have heq : ext x = ⟨x, hx.1, hx.2⟩ := by
    apply Subtype.ext
    exact hmk x hx
  simpa only [f, heq] using hfx

private theorem zero_of_local_bootstrap {b T c C L ν a : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hC : 0 < C) (hν : 0 < ν)
    (ha : 0 < a)
    (M : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), ℝ))
    (hM0 : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) = 0)
    (hMnonneg : ∀ t, 0 ≤ M t)
    (hMmono : ∀ s t, s.val ≤ t.val → M s ≤ M t)
    (hboot : ∀ t, T*(M t)^a ≤ c →
      M t ≤ C*T^(1/L)*M t^(1+1/ν)) :
    ∀ t, M t = 0 := by
  intro t
  by_contra hnot
  have htpos : 0 < M t := lt_of_le_of_ne (hMnonneg t) (Ne.symm hnot)
  let d₁ := (c/(2*T))^(1/a)
  let d₂ := (1/(2*C*T^(1/L)))^ν
  let d := min d₁ d₂
  have hbase₁ : 0 < c/(2*T) := by positivity
  have hbase₂ : 0 < 1/(2*C*T^(1/L)) := by positivity
  have hd₁ : 0 < d₁ := Real.rpow_pos_of_pos hbase₁ _
  have hd₂ : 0 < d₂ := Real.rpow_pos_of_pos hbase₂ _
  have hd : 0 < d := by dsimp [d]; exact lt_min hd₁ hd₂
  have hd₁pow : d₁^a = c/(2*T) := by
    dsimp [d₁]
    rw [← Real.rpow_mul hbase₁.le]
    have hexp : 1/a*a = (1:ℝ) := by field_simp
    rw [hexp, Real.rpow_one]
  have hd₂pow : d₂^(1/ν) = 1/(2*C*T^(1/L)) := by
    dsimp [d₂]
    rw [← Real.rpow_mul hbase₂.le]
    have hexp : ν*(1/ν) = (1:ℝ) := by field_simp
    rw [hexp, Real.rpow_one]
  let m := min (M t) d
  have hmpos : 0 < m := by dsimp [m]; exact lt_min htpos hd
  have hmleM : m ≤ M t := min_le_left _ _
  have hmled : m ≤ d := min_le_right _ _
  have hstart : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) ≤ m := by
    rw [hM0]
    exact le_of_lt hmpos
  have hend : m ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) :=
    hmleM.trans (hMmono t (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) t.property.2)
  obtain ⟨s, hMs⟩ := continuous_Icc_hit hT M hstart hend
  have hMsmall : M s ≤ d₁ := by rw [hMs]; exact hmled.trans (min_le_left _ _)
  have hpowM : (M s)^a ≤ d₁^a := Real.rpow_le_rpow (hMnonneg s) hMsmall ha.le
  have hsmall : T*(M s)^a ≤ c := by
    calc
      T*(M s)^a ≤ T*d₁^a := mul_le_mul_of_nonneg_left hpowM hT.le
      _ = c/2 := by rw [hd₁pow]; field_simp
      _ ≤ c := by linarith
  have hboot' := hboot s hsmall
  have hmEq : M s = m := hMs
  have hpowm : (M s)^(1+1/ν) = M s * (M s)^(1/ν) := by
    rw [Real.rpow_add (lt_of_lt_of_eq hmpos (hmEq.symm : m = M s)), Real.rpow_one]
  have hMpos : 0 < M s := by rw [hMs]; exact hmpos
  have hpowbound : (M s)^(1/ν) ≤ d₂^(1/ν) := by
    rw [hMs]
    exact Real.rpow_le_rpow hmpos.le (hmled.trans (min_le_right _ _))
      (one_div_nonneg.mpr hν.le)
  have hcoeff : C*T^(1/L)*(M s)^(1/ν) ≤ 1/2 := by
    calc
      C*T^(1/L)*(M s)^(1/ν) ≤ C*T^(1/L)*d₂^(1/ν) :=
        mul_le_mul_of_nonneg_left hpowbound (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))
      _ = 1/2 := by rw [hd₂pow]; field_simp
  have hcontr : M s ≤ C*T^(1/L)*(M s*(M s)^(1/ν)) := by
    simpa only [hpowm] using hboot'
  have hfinal : M s ≤ M s / 2 := by
    calc
      M s ≤ C*T^(1/L)*(M s*(M s)^(1/ν)) := hcontr
      _ = M s*(C*T^(1/L)*(M s)^(1/ν)) := by ring
      _ ≤ M s*(1/2) := mul_le_mul_of_nonneg_left hcoeff (hMnonneg s)
      _ = M s/2 := by ring
  linarith [hMs, hmpos]

private theorem normalized_smallness_strict
    {T B C₁ C₂ K c₀ L ν a : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hν : 0 < ν)
    (hK : C₁ < K) (hK1 : 0 < K+1) (hc₀ : 0 < c₀)
    (hc₀le : c₀ ≤ ((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)
    (hsmall : T*B^a ≤ c₀) :
    C₁ + C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K := by
  have hbase : 0 < (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by positivity
  have hbaseEq :
      (((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)^(1/L) =
        (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by
    rw [← Real.rpow_mul hbase.le]
    have hpow : L*(1/L) = 1 := by field_simp
    rw [hpow, Real.rpow_one]
  have hδ0 : (T*B^a)^(1/L) ≤ c₀^(1/L) :=
    Real.rpow_le_rpow (by positivity) hsmall (one_div_nonneg.mpr hL.le)
  have hδ1 : c₀^(1/L) ≤
      (((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)^(1/L) :=
    Real.rpow_le_rpow hc₀.le hc₀le (one_div_nonneg.mpr hL.le)
  rw [hbaseEq] at hδ1
  have hδ := hδ0.trans hδ1
  have hterm : C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) ≤ (K-C₁)/2 := by
    calc
      _ ≤ C₂*((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))*(K+1)^(1+1/ν) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hC₂.le)
          (Real.rpow_nonneg hK1.le _)
      _ = (K-C₁)/2 := by field_simp
  linarith

private theorem normalized_to_mass_form
    {T B C₁ C₂ K L ν a : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hL : 0 < L)
    (hν : 0 < ν) (hrel : ν*a = L)
    (hK1 : 0 < K+1)
    (hnorm : C₁ + C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K) :
    C₁*B + C₂*T^(1/L)*((K+1)*B)^(1+1/ν) < K*B := by
  have hratio : a/L = 1/ν := by
    have hh := hrel
    field_simp at hh ⊢
    nlinarith
  have hBpow : (B^a)^(1/L) = B^(1/ν) := by
    rw [← Real.rpow_mul hB.le]
    rw [show a*(1/L) = 1/ν by
      have hh := hratio
      field_simp at hh ⊢
      nlinarith]
  have hBalpha : B^(1+1/ν) = B * B^(1/ν) := by
    rw [Real.rpow_add hB, Real.rpow_one]
  have hKpow : ((K+1)*B)^(1+1/ν) =
      (K+1)^(1+1/ν)*B^(1+1/ν) :=
    Real.mul_rpow hK1.le hB.le
  have hTpow : (T*B^a)^(1/L) =
      T^(1/L)*(B^a)^(1/L) :=
    Real.mul_rpow hT.le (Real.rpow_nonneg hB.le _)
  have hid :
      T^(1/L)*((K+1)*B)^(1+1/ν) =
        (T*B^a)^(1/L)*(K+1)^(1+1/ν)*B := by
    rw [hKpow, hBalpha, hTpow, hBpow]
    ring
  have hterm : C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K-C₁ := by
    linarith
  have hmul := mul_lt_mul_of_pos_right hterm hB
  calc
    C₁*B + C₂*T^(1/L)*((K+1)*B)^(1+1/ν) =
        C₁*B + C₂*(T^(1/L)*((K+1)*B)^(1+1/ν)) := by ring
    _ = C₁*B + C₂*((T*B^a)^(1/L)*(K+1)^(1+1/ν)*B) := by rw [hid]
    _ = B*(C₁+C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν)) := by ring
    _ < B*K := by nlinarith
    _ = K*B := by ring

/-- The zero-budget and first-hit bootstrap on one finite window. The budget
`N₀+F` in the local estimate is controlled by the original full budget
`N₀+FI`; the running function is the caller's actual continuous supremum. -/
private theorem first_hit_window_bootstrap
    (c C₁ C₂ L ν a : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hL : 0 < L) (hν : 0 < ν) (ha : 0 < a) (hrel : ν*a = L) :
    ∃ K c₀ : ℝ, 4*C₁+2 < K ∧ 0 < c₀ ∧
    ∀ (b τ Td N₀ F FI : ℝ) (hτ : 0 < τ) (_hτTd : τ ≤ Td)
      (_hN₀ : 0 ≤ N₀) (_hF : 0 ≤ F) (_hFFI : F ≤ FI)
      (M : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), ℝ)),
      M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) ≤ N₀ →
      (∀ s, 0 ≤ M s) →
      (∀ s v, s.val ≤ v.val → M s ≤ M v) →
      (∀ s, τ*(M s+F)^a ≤ c →
        M s ≤ C₁*(N₀+F)+C₂*τ^(1/L)*(M s+F)^(1+1/ν)) →
    let B := N₀+FI
    (B = 0 → N₀ = 0 ∧ F = 0 ∧ FI = 0 ∧ ∀ s, M s = 0) ∧
    (0 < B → Td*B^a ≤ c₀ →
      FI ≤ B ∧
      C₁+C₂*(Td*B^a)^(1/L)*(K+1)^(1+1/ν) < K ∧
      (∀ s, M s < K*B) ∧
      (∀ s, M s ≤ K*B → Td*(M s+FI)^a ≤ c) ∧
      (∀ s, M s = K*B →
        M s ≤ C₁*B+C₂*Td^(1/L)*(M s+FI)^(1+1/ν)) ∧
      (∀ s, M s = K*B → False)) := by
  let K := 4*C₁+3
  let ccut := c/(2*(K+1)^a)
  let csmall := ((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L
  let c₀ := min ccut csmall
  have hK : 4*C₁+2 < K := by dsimp [K]; linarith
  have hKgt : 1 < K := by dsimp [K]; linarith
  have hKC₁ : C₁ < K := by dsimp [K]; linarith
  have hK1 : 0 < K+1 := by linarith
  have hcutpos : 0 < ccut := by dsimp [ccut]; positivity
  have hsmallpos : 0 < csmall := by
    dsimp [csmall]
    have : 0 < (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by positivity
    exact Real.rpow_pos_of_pos this _
  have hc₀ : 0 < c₀ := by dsimp [c₀]; exact lt_min hcutpos hsmallpos
  have hc₀cut : c₀ ≤ ccut := by dsimp [c₀]; exact min_le_left _ _
  have hc₀small : c₀ ≤ csmall := by dsimp [c₀]; exact min_le_right _ _
  refine ⟨K,c₀,hK,hc₀,?_⟩
  intro b τ Td N₀ F FI hτ hτTd hN₀ hF hFFI M hMinit hM0 hMmono hboot
  dsimp only
  let B := N₀+FI
  have hFI : 0 ≤ FI := hF.trans hFFI
  have hB0 : 0 ≤ B := add_nonneg hN₀ hFI
  have hFIle : FI ≤ B := by dsimp [B]; linarith
  have hTd : 0 < Td := hτ.trans_le hτTd
  constructor
  · intro hBzero
    have hNzero : N₀ = 0 := by linarith
    have hFIzero : FI = 0 := by linarith
    have hFzero : F = 0 := by linarith
    have hMinitial : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) = 0 :=
      le_antisymm (by simpa [hNzero] using hMinit) (hM0 _)
    have hboot0 : ∀ s, τ*(M s)^a ≤ c → M s ≤ C₂*τ^(1/L)*(M s)^(1+1/ν) := by
      intro s hs
      have hh := hboot s (by simpa [hFzero] using hs)
      simpa [hNzero,hFzero] using hh
    exact ⟨hNzero,hFzero,hFIzero,
      zero_of_local_bootstrap hτ hc hC₂ hν ha M hMinitial hM0 hMmono hboot0⟩
  · intro hBpos hsmall
    have hnorm := normalized_smallness_strict hTd hBpos hC₂ hL hν hKC₁ hK1 hc₀
      hc₀small hsmall
    have hmass := normalized_to_mass_form hTd hBpos hL hν hrel hK1 hnorm
    have hsmallOnBound (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hMs : M s ≤ K*B) :
        Td*(M s+FI)^a ≤ c := by
      have hupper : M s+FI ≤ (K+1)*B := by linarith
      have hbase : 0 ≤ M s+FI := add_nonneg (hM0 s) hFI
      have hpow := Real.rpow_le_rpow hbase hupper ha.le
      have hfac : 0 ≤ (K+1)^a := Real.rpow_nonneg hK1.le _
      have hmul : (K+1)^a*(Td*B^a) ≤ (K+1)^a*c₀ :=
        mul_le_mul_of_nonneg_left hsmall hfac
      have hpowprod : ((K+1)*B)^a = (K+1)^a*B^a := Real.mul_rpow hK1.le hBpos.le
      calc
        Td*(M s+FI)^a ≤ Td*((K+1)*B)^a := mul_le_mul_of_nonneg_left hpow hTd.le
        _ = (K+1)^a*(Td*B^a) := by rw [hpowprod]; ring
        _ ≤ (K+1)^a*c₀ := hmul
        _ ≤ c/2 := by
          have hpowpos : 0 < (K+1)^a := Real.rpow_pos_of_pos hK1 _
          have hh := mul_le_mul_of_nonneg_left hc₀cut hpowpos.le
          dsimp [ccut] at hh
          calc
            (K+1)^a*c₀ ≤ (K+1)^a*(c/(2*(K+1)^a)) := hh
            _ = c/2 := by field_simp
        _ ≤ c := by linarith
    have hbootAtBound (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hMs : M s ≤ K*B) :
        M s ≤ C₁*B+C₂*Td^(1/L)*(M s+FI)^(1+1/ν) := by
      have hbase : 0 ≤ M s+F := add_nonneg (hM0 s) hF
      have hbaseFI : 0 ≤ M s+FI := add_nonneg (hM0 s) hFI
      have hpow : (M s+F)^a ≤ (M s+FI)^a :=
        Real.rpow_le_rpow hbase (by linarith only [hFFI]) ha.le
      have hs : τ*(M s+F)^a ≤ c := by
        have hh := mul_le_mul hτTd hpow (Real.rpow_nonneg hbase _) hTd.le
        exact hh.trans (hsmallOnBound s hMs)
      have hraw := hboot s hs
      have hfirst : C₁*(N₀+F) ≤ C₁*B := by
        apply mul_le_mul_of_nonneg_left _ hC₁.le
        dsimp [B]
        linarith
      have htimepow : τ^(1/L) ≤ Td^(1/L) :=
        Real.rpow_le_rpow hτ.le hτTd (one_div_nonneg.mpr hL.le)
      have hmasspow : (M s+F)^(1+1/ν) ≤ (M s+FI)^(1+1/ν) :=
        Real.rpow_le_rpow hbase (by linarith only [hFFI]) (by positivity)
      have hmult := mul_le_mul htimepow hmasspow (Real.rpow_nonneg hbase _) 
        (Real.rpow_nonneg hTd.le _)
      have hsecond : C₂*τ^(1/L)*(M s+F)^(1+1/ν) ≤
          C₂*Td^(1/L)*(M s+FI)^(1+1/ν) := by
        have hh := mul_le_mul_of_nonneg_left hmult hC₂.le
        nlinarith only [hh]
      exact hraw.trans (add_le_add hfirst hsecond)
    have hMlt (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : M s < K*B := by
      by_contra hnlt
      have hge : K*B ≤ M s := le_of_not_gt hnlt
      have hstart : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) ≤ K*B := by
        have hh : B ≤ K*B := by nlinarith
        exact (hMinit.trans (by dsimp [B]; linarith)).trans hh
      have hend : K*B ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+τ)) :=
        hge.trans (hMmono s (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+τ)) s.property.2)
      obtain ⟨v,hv⟩ := continuous_Icc_hit hτ M hstart hend
      have hraw := hbootAtBound v (by rw [hv])
      have hbase : 0 ≤ M v+FI := add_nonneg (hM0 v) hFI
      have hupper : M v+FI ≤ (K+1)*B := by rw [hv]; linarith
      have hpower := Real.rpow_le_rpow hbase hupper (show 0 ≤ 1+1/ν by positivity)
      have hcoef : 0 ≤ C₂*Td^(1/L) := mul_nonneg hC₂.le (Real.rpow_nonneg hTd.le _)
      have hh := mul_le_mul_of_nonneg_left hpower hcoef
      have hcontr : K*B ≤ C₁*B+C₂*Td^(1/L)*((K+1)*B)^(1+1/ν) := by
        nlinarith only [hv,hraw,hh]
      linarith only [hcontr,hmass]
    refine ⟨hFIle,hnorm,hMlt,hsmallOnBound,?_,?_⟩
    · intro s hs
      exact hbootAtBound s (by rw [hs])
    · intro s hs
      exact (ne_of_lt (hMlt s)) hs
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The zero-budget and first-hit conclusions for every original interior
window and restricted radius supremum, using only finite-cylinder energy. -/
private theorem exists_local_source_first_hit
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C₁ C₂ K c₀ : ℝ,
      0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 4*C₁+2 < K ∧ 0 < c₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b (b+T) U G →
      (∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < b+T →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b s U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b (b+T)) →
      (∃ Ku : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b (b+T), |U y| ≤ Ku) →
      (∀ y ∈ Set.univ ×ˢ Ioo b (b+T), 0 ≤ U y) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val,
          Q ⟨b,le_rfl,by linarith⟩ x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T))) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x))
    let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
    let B := N₀+FI
    ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) (ρ : ℝ) (_hρ : 0 < ρ),
    let τ := t.val-b
    ∃ Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), Lp ℝ 1 (volume : Measure (PParabolic.Space n))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ),
        Qw s = Q ⟨s.val,s.property.1,by dsimp [τ]; linarith [s.property.2,t.property.2]⟩) ∧
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
    let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) => sSup (A (Qw s))
    let M := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
    0 ≤ N₀ ∧ 0 ≤ FI ∧
    (B = 0 → ∀ s, M s = 0) ∧
    (0 < B → T*B^(p.val-2) ≤ c₀ →
      FI ≤ B ∧ C₁+C₂*(T*B^(p.val-2))^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (K+1)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) < K ∧
      (∀ s, M s < K*B) ∧
      (∀ s, T*(M s+FI)^(p.val-2) ≤ c) ∧
      (∀ s, M s = K*B → M s ≤ C₁*B+C₂*T^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (M s+FI)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val)) ∧
      (∀ s, M s = K*B → False)) := by
  obtain ⟨c,C₁,C₂,hc,hC₁,hC₂,Hboot⟩ := exists_local_source_growth_bootstrap n hn p hp2
  have hν : 0 < PParabolic.Capacity.Internal.Necessity.growthNu n p.val := by
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp2).1]
    positivity
  have hL : 0 < PParabolic.Capacity.Internal.Necessity.growthLambda n p.val := by dsimp [PParabolic.Capacity.Internal.Necessity.growthLambda]; positivity
  have ha : 0 < p.val-2 := by linarith
  have hrel : PParabolic.Capacity.Internal.Necessity.growthNu n p.val*(p.val-2) = PParabolic.Capacity.Internal.Necessity.growthLambda n p.val :=
    (PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp2).2.1
  obtain ⟨K,c₀,hK,hc₀,Hhit⟩ := first_hit_window_bootstrap c C₁ C₂
    (PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) (PParabolic.Capacity.Internal.Necessity.growthNu n p.val) (p.val-2) hc hC₁ hC₂ hL hν ha hrel
  refine ⟨c,C₁,C₂,K,c₀,hc,hC₁,hC₂,hK,hc₀,?_⟩
  intro b T hT U f G hlocal hE he hf hfcompact hf0 hcont hbound hU0 Q hQ hN0 hFI
  dsimp only
  intro t ρ hρ
  let τ := t.val-b
  have hτ : 0 < τ := sub_pos.mpr t.property.1
  have hbtau : b < b+τ := by linarith
  have hτT : b+τ < b+T := by dsimp [τ]; linarith [t.property.2]
  have hτle : τ ≤ T := by dsimp [τ]; linarith [t.property.2]
  obtain ⟨Qw,hQid,_hFt,hN₀0,hFt0,hFtFI,hboot⟩ :=
    Hboot b (b+T) (b+τ) ρ hbtau hτT hρ U f G hlocal hE he hf hfcompact hf0
      hcont hbound hU0 Q hQ hN0 hFI
  refine ⟨Qw,hQid,?_⟩
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν)*∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x))
  let N₀w := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν)*∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbtau) x))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν)*∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+τ)))
  let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν)*∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
  let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} => r.val^(-ν)*∫ x in PParabolic.euclideanBall r.val, v x)
  let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (A (Qw s))
  let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
  have hQinit : Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbtau) = Q ⟨b,le_rfl,by linarith⟩ := hQid (PParabolic.FunctionSpaces.Evolution.initialTime hbtau)
  have hNsame : N₀w = N₀ := by dsimp [N₀w,N₀]; rw [hQinit]
  have hQall (s : PParabolic.FunctionSpaces.Evolution.Time b (b+τ)) :
      (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) := by
    rw [hQid]
    exact hQ ⟨s.val,s.property.1,s.property.2.trans hτT⟩
  have hQslice (s : PParabolic.FunctionSpaces.Evolution.Time b (b+τ)) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      0 ≤ Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) x := by
    filter_upwards [hQall s] with x hx
    rw [hx]
    exact hU0 (x,s.val) ⟨mem_univ _,s.property.1,s.property.2.trans hτT⟩
  have hQinterior : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+τ),
      Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ∈ Ici (0 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
    filter_upwards [ae_of_all (PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+τ)) hQslice] with s hs
    exact (Lp.coeFn_nonneg (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).mp hs
  have hQclosed := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior hbtau Qw isClosed_Ici hQinterior
  have hQ0 (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qw s x :=
    (Lp.coeFn_nonneg (Qw s)).mpr (hQclosed s)
  have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbtau p.val ρ hp2 hρ Qw
  change (∀ s, BddAbove (A (Qw s))) ∧
    (∀ s v, |N s-N v| ≤ ρ^(-ν)*‖Qw s-Qw v‖) ∧ Continuous N ∧
    (∀ s, ∃ v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), v.val ≤ s.val ∧ M s = N v) ∧ Continuous M at htrace
  let Mc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), ℝ) := ⟨M,htrace.2.2.2.2⟩
  have hNnonneg (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : 0 ≤ N s := by
    have hm : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) ρ, Qw s x :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (hQ0 s))
    have hv : 0 ≤ ρ^(-ν)*(∫ x in PParabolic.euclideanBall (n := n) ρ, Qw s x) :=
      mul_nonneg (Real.rpow_nonneg hρ.le _) hm
    exact hv.trans (le_csSup (htrace.1 s) ⟨⟨ρ,le_rfl⟩,rfl⟩)
  have hMBdd (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : BddAbove (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val}) := by
    have hI : IsCompact {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val} := by
      apply isCompact_univ.of_isClosed_subset
      · exact isClosed_le continuous_subtype_val continuous_const
      · exact subset_univ _
    exact (hI.image htrace.2.2.1).bddAbove
  have hM0 (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : 0 ≤ M s :=
    (hNnonneg s).trans (le_csSup (hMBdd s) ⟨s,show s.val ≤ s.val from le_rfl,rfl⟩)
  have hMmono (s v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hsv : s.val ≤ v.val) : M s ≤ M v := by
    apply csSup_le (show (N '' {a : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | a.val ≤ s.val}).Nonempty from
      ⟨N (PParabolic.FunctionSpaces.Evolution.initialTime hbtau),PParabolic.FunctionSpaces.Evolution.initialTime hbtau,s.property.1,rfl⟩)
    rintro _ ⟨a,ha,rfl⟩
    exact le_csSup (hMBdd v) ⟨a,ha.trans hsv,rfl⟩
  have hNinit : N (PParabolic.FunctionSpaces.Evolution.initialTime hbtau) ≤ N₀w := by
    let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ,le_rfl⟩⟩
    apply csSup_le (Set.range_nonempty (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν)*∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbtau) x))
    rintro _ ⟨r,rfl⟩
    have hh := le_csSup hN0 ⟨⟨r.val,hρ.trans_le r.property⟩,rfl⟩
    simpa only [hNsame,N₀,ν,hQinit] using hh
  have hMinit : M (PParabolic.FunctionSpaces.Evolution.initialTime hbtau) ≤ N₀w := by
    obtain ⟨s,hs,heq⟩ := htrace.2.2.2.1 (PParabolic.FunctionSpaces.Evolution.initialTime hbtau)
    have hsEq : s = PParabolic.FunctionSpaces.Evolution.initialTime hbtau := Subtype.ext (le_antisymm hs s.property.1)
    rw [hsEq] at heq
    exact heq.le.trans hNinit
  have hN₀src : 0 ≤ N₀ := by
    change 0 ≤ N₀w at hN₀0
    rwa [hNsame] at hN₀0
  have hFIsrc : 0 ≤ FI := hFt0.trans hFtFI
  change ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), ((b+τ)-b)*(M s+F)^(p.val-2) ≤ c →
    M s ≤ C₁*(N₀w+F)+C₂*((b+τ)-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
      (M s+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) at hboot
  have hboot' : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), τ*(M s+F)^(p.val-2) ≤ c →
      M s ≤ C₁*(N₀w+F)+C₂*τ^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (M s+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) := by
    simpa only [show (b+τ)-b=τ by ring] using hboot
  have hhit := Hhit b τ T N₀w F FI hτ hτle hN₀0 hFt0 hFtFI Mc hMinit hM0 hMmono hboot'
  dsimp only at hhit
  rw [hNsame] at hhit
  refine ⟨hN₀src,hFIsrc,?_,?_⟩
  · intro hB
    exact (hhit.1 hB).2.2.2
  · intro hB hsmall
    obtain ⟨hFIle,hnorm,hMlt,hsmallM,hbootM,hnohit⟩ := hhit.2 hB hsmall
    refine ⟨hFIle,hnorm,hMlt,?_,hbootM,hnohit⟩
    intro s
    exact hsmallM s (le_of_lt (hMlt s))
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

private theorem forcing_ae_zero_of_growth_sup_zero {n : ℕ} (_p ν : ℝ)
    (b T : ℝ) (_hT : 0 < T) (f : PParabolic.Space n × ℝ → ℝ)
    (hfint : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b (b+T)))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b (b+T), 0 ≤ f y)
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r.val) b (b+T))))
    (hFzero : sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r.val) b (b+T))) = 0) :
    f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b (b+T)] 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b (b+T)
  have hμle : μ ≤ volume := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_le_self
  have hμeq : μ = volume.restrict (Set.univ ×ˢ Ioo b (b+T)) := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have htime : ∀ᵐ y ∂μ, y.2 ∈ Ioo b (b+T) := by
    rw [hμeq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with y hy
    exact hy.2
  have hlocal (R : ℝ) (hR : 0 < R) :
      ∀ᵐ y ∂μ, y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (b+T) → f y = 0 := by
    have hμR : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T) =
        volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (b+T)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hRmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T) ≤ μ :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) le_rfl
    have hfi : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T)) :=
      hfint.mono_measure hRmeasure
    have hfR : 0 ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T)] f :=
      ae_mono hRmeasure hf0
    have hterm : R^(-ν) *
        ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T) ≤ 0 := by
      rw [← hFzero]
      exact le_csSup hF ⟨⟨R,hR⟩,rfl⟩
    have hfactor : 0 < R^(-ν) := Real.rpow_pos_of_pos hR _
    have hintnonneg : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T) :=
      integral_nonneg_of_ae hfR
    have hintzero : ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T) = 0 :=
      le_antisymm (le_of_mul_le_mul_left (by simpa using hterm) hfactor) hintnonneg
    have hzeroAE : f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (b+T)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hfR hfi).mp hintzero
    have hzeroVol : f =ᵐ[volume.restrict
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b (b+T))] 0 := by
      simpa only [hμR, PParabolic.spaceTimeCylinder] using hzeroAE
    have hvolAE : ∀ᵐ y ∂volume,
        y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (b+T) → f y = 0 := by
      have hh := (ae_restrict_iff'
        ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioo)).mp hzeroVol
      simpa [PParabolic.spaceTimeCylinder, Pi.zero_apply] using hh
    have hμAE := ae_mono hμle hvolAE
    filter_upwards [hμAE,htime] with y hy hty
    intro hyR
    exact hy ⟨hyR.1,hty⟩
  have hballAE : ∀ᵐ y ∂μ, ∀ k : ℕ,
      y.1 ∈ PParabolic.euclideanBall (n := n) ((k:ℝ)+1) → f y = 0 := by
    apply ae_all_iff.mpr
    intro k
    have hk : 0 < (k:ℝ)+1 := by positivity
    filter_upwards [hlocal ((k:ℝ)+1) hk,htime] with y hy hty
    intro hball
    exact hy ⟨hball,hty⟩
  filter_upwards [hballAE] with y hy
  obtain ⟨k,hk⟩ := exists_nat_gt (PParabolic.spatialLength y.1)
  have hball : y.1 ∈ PParabolic.euclideanBall (n := n) ((k:ℝ)+1) := by
    change PParabolic.spatialLength y.1 < (k:ℝ)+1
    linarith
  exact hy k hball

private theorem nonneg_trace_ae_zero_of_ball_integrals {n : ℕ}
    (q : Lp ℝ 1 (volume : Measure (PParabolic.Space n)))
    (hq0 : 0 ≤ᵐ[volume] q)
    (hball : ∀ r : ℝ, 0 < r → ∫ x in PParabolic.euclideanBall r, q x = 0) :
    q =ᵐ[volume] 0 := by
  have hlocal (R : ℝ) (hR : 0 < R) :
      ∀ᵐ x ∂volume, x ∈ PParabolic.euclideanBall R → q x = 0 := by
    have hqnonneg : 0 ≤ᵐ[volume.restrict (PParabolic.euclideanBall R)] q :=
      ae_mono Measure.restrict_le_self hq0
    have hqi : Integrable q (volume.restrict (PParabolic.euclideanBall R)) :=
      (L1.integrable_coeFn q).integrableOn
    have hzeroAE : q =ᵐ[volume.restrict (PParabolic.euclideanBall R)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hqnonneg hqi).mp (by simpa using hball R hR)
    have hzeroPoint : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), q x = 0 := by
      filter_upwards [hzeroAE] with x hx
      exact hx
    apply (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).mp
    exact hzeroPoint
  have hballAE : ∀ᵐ x ∂volume, ∀ k : ℕ,
      x ∈ PParabolic.euclideanBall ((k:ℝ)+1) → q x = 0 := by
    apply ae_all_iff.mpr
    intro k
    have hk : 0 < (k:ℝ)+1 := by positivity
    exact hlocal ((k:ℝ)+1) hk
  filter_upwards [hballAE] with x hx
  obtain ⟨k,hk⟩ := exists_nat_gt (PParabolic.spatialLength x)
  have hball : x ∈ PParabolic.euclideanBall ((k:ℝ)+1) := by
    change PParabolic.spatialLength x < (k:ℝ)+1
    linarith
  exact hx k hball

/-- The source zero-budget and positive-budget first-hit paragraph, for the
original whole-space solution with finite-cylinder energy and its actual
open-end L¹ trace. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.growth_zero_budget_and_first_hit_local_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C₁ C₂ K c₀ : ℝ,
      0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 4*C₁+2 < K ∧ 0 < c₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b (b+T) U G →
      (∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < b+T →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b s U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b (b+T)) →
      (∃ Ku : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b (b+T), |U y| ≤ Ku) →
      (∀ y ∈ Set.univ ×ˢ Ioo b (b+T), 0 ≤ U y) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val,
          Q ⟨b,le_rfl,by linarith⟩ x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)) ) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x))
    let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
    let B := N₀+FI
    (B = 0 →
      N₀ = 0 ∧ FI = 0 ∧ (Q ⟨b,le_rfl,by linarith⟩ =ᵐ[volume] 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b (b+T), f y = 0) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) (x : PParabolic.Space n), U (x,t.val) = 0)) ∧
    (0 < B → T*B^(p.val-2) ≤ c₀ →
      FI ≤ B ∧
      C₁+C₂*(T*B^(p.val-2))^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (K+1)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) < K ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) (ρ : ℝ) (_hρ : 0 < ρ),
        let τ := t.val-b
        ∃ Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), Lp ℝ 1 (volume : Measure (PParabolic.Space n))),
          (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ),
            Qw s = Q ⟨s.val,s.property.1,by dsimp [τ]; linarith [s.property.2,t.property.2]⟩) ∧
        let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
          Set.range (fun r : {r : ℝ // ρ ≤ r} =>
            r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
        let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) => sSup (A (Qw s))
        let M := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
        (∀ s, M s < K*B) ∧
        (∀ (s v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)), v.val ≤ s.val → N v ≤ K*B) ∧
        (∀ s, T*(M s+FI)^(p.val-2) ≤ c) ∧
        (∀ s, M s = K*B → M s ≤ C₁*B+C₂*T^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
          (M s+FI)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val)) ∧
        (∀ s, M s = K*B →
          (C₁*B+C₂*T^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*(M s+FI)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val))/B ≤
            C₁+C₂*(T*B^(p.val-2))^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
              (K+1)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val)) ∧
        (∀ s, M s = K*B → False)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall r.val, U (x,t.val))) ≤ K*B) ∧
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.Time b (b+T) =>
        sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall r.val, U (x,t.val))))) ≤ K*B) := by
  obtain ⟨c,C₁,C₂,K,c₀,hc,hC₁,hC₂,hK,hc₀,H⟩ :=
    Wiener.Necessity.exists_local_source_first_hit n hn p hp2
  refine ⟨c,C₁,C₂,K,c₀,hc,hC₁,hC₂,hK,hc₀,?_⟩
  intro b T hT U f G hlocal hE he hf hfcompact hf0 hcont hbound hU0 Q hQ hN0 hFI
  dsimp only
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν)*∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x))
  let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν)*∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
  let B := N₀+FI
  let tmid : PParabolic.FunctionSpaces.Evolution.Time b (b+T) := ⟨b+T/2,by constructor <;> linarith⟩
  have hsource := H b T hT U f G hlocal hE he hf hfcompact hf0 hcont hbound hU0 Q hQ hN0 hFI
  obtain ⟨Qm,hQmid,hN₀0,hFI0,_hz,_hp⟩ := hsource tmid 1 (by norm_num)
  have hQm0 : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+(tmid.val-b)),
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qm s x := by
    have hmidT : b+(tmid.val-b) < b+T := by linarith [tmid.property.2]
    have hmidpos : b < b+(tmid.val-b) := by linarith [tmid.property.1]
    have hslice (s : PParabolic.FunctionSpaces.Evolution.Time b (b+(tmid.val-b))) :
        ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qm (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) x := by
      have hraw : (Qm (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) := by
        rw [hQmid]
        exact hQ ⟨s.val,s.property.1,s.property.2.trans hmidT⟩
      filter_upwards [hraw] with x hx
      rw [hx]
      exact hU0 (x,s.val) ⟨mem_univ _,s.property.1,s.property.2.trans hmidT⟩
    have hinterior : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+(tmid.val-b)),
        Qm (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ∈ Ici (0 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
      filter_upwards [ae_of_all _ hslice] with s hs
      exact (Lp.coeFn_nonneg (Qm (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).mp hs
    have hcQ := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior hmidpos Qm isClosed_Ici hinterior
    intro s
    exact (Lp.coeFn_nonneg (Qm s)).mpr (hcQ s)
  have hq0 : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q ⟨b,le_rfl,by linarith⟩ x := by
    have hmidpos : b < b+(tmid.val-b) := by linarith [tmid.property.1]
    have hh := hQm0 (PParabolic.FunctionSpaces.Evolution.initialTime hmidpos)
    rw [hQmid] at hh
    exact hh
  have hfint := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfcompact
  constructor
  · intro hBzero
    have hNzero : N₀ = 0 := by linarith
    have hFzero : FI = 0 := by linarith
    have hqballs : ∀ r : ℝ, 0 < r → ∫ x in PParabolic.euclideanBall r, Q ⟨b,le_rfl,by linarith⟩ x = 0 := by
      intro r hr
      have hle : r^(-ν)*(∫ x in PParabolic.euclideanBall r, Q ⟨b,le_rfl,by linarith⟩ x) ≤ 0 := by
        have hh := le_csSup hN0 ⟨⟨r,hr⟩,rfl⟩
        change r^(-ν)*(∫ x in PParabolic.euclideanBall r, Q ⟨b,le_rfl,by linarith⟩ x) ≤ N₀ at hh
        simpa only [hNzero] using hh
      have hn : 0 ≤ ∫ x in PParabolic.euclideanBall r, Q ⟨b,le_rfl,by linarith⟩ x :=
        integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hq0)
      have hp : 0 < r^(-ν) := Real.rpow_pos_of_pos hr _
      have hz : r^(-ν)*(∫ x in PParabolic.euclideanBall r, Q ⟨b,le_rfl,by linarith⟩ x) = 0 :=
        le_antisymm hle (mul_nonneg hp.le hn)
      exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hp)
    have hqzero := Wiener.Necessity.nonneg_trace_ae_zero_of_ball_integrals
      (Q ⟨b,le_rfl,by linarith⟩) hq0 hqballs
    have hfzero := Wiener.Necessity.forcing_ae_zero_of_growth_sup_zero p.val ν b T hT f hfint hf0 hFI hFzero
    have hUzero (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) (x : PParabolic.Space n) : U (x,t.val) = 0 := by
      let R := PParabolic.spatialLength x+1
      have hlen : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
      have hR : 0 < R := by dsimp [R]; linarith
      have hxR : x ∈ PParabolic.euclideanBall (n := n) R := by change PParabolic.spatialLength x < R; dsimp [R]; linarith
      let τ := t.val-b
      have hτ : 0 < τ := sub_pos.mpr t.property.1
      have hbtau : b < b+τ := by linarith
      have htime : b+τ=t.val := by dsimp [τ]; ring
      obtain ⟨Qw,hQid,_hN,_hF,hMzero,_hpositive⟩ := hsource t R hR
      let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
        Set.range (fun r : {r : ℝ // R ≤ r} => r.val^(-ν)*∫ y in PParabolic.euclideanBall r.val, v y)
      let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (A (Qw s))
      let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
      have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbtau p.val R hp2 hR Qw
      change (∀ s, BddAbove (A (Qw s))) ∧ _ ∧ Continuous N ∧
        (∀ s, ∃ v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), v.val ≤ s.val ∧ M s = N v) ∧ Continuous M at htrace
      have hMBdd : BddAbove (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val}) := by
        have hI : IsCompact {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val} := by
          apply isCompact_univ.of_isClosed_subset
          · exact isClosed_le continuous_subtype_val continuous_const
          · exact subset_univ _
        exact (hI.image htrace.2.2.1).bddAbove
      have hterm : R^(-ν)*(∫ y in PParabolic.euclideanBall R, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y) ≤ 0 := by
        have hh := le_csSup (htrace.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)) ⟨⟨R,le_rfl⟩,rfl⟩
        have hm : N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
          le_csSup hMBdd ⟨PParabolic.FunctionSpaces.Evolution.terminalTime hbtau,show (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val from le_rfl,rfl⟩
        have hz : M (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) = 0 := hMzero hBzero (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)
        exact hh.trans (hz ▸ hm)
      have hQterm : (Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) : PParabolic.Space n → ℝ) =ᵐ[volume] fun y => U (y,t.val) := by
        rw [hQid]
        simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,show b+(t.val-b)=t.val by ring] using hQ t
      have hQnonneg : 0 ≤ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)]
          (fun y : PParabolic.Space n => Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y) := by
        filter_upwards [ae_mono Measure.restrict_le_self hQterm] with y hy
        rw [hy]
        exact hU0 (y,t.val) ⟨mem_univ _,t.property⟩
      have hQint : Integrable (fun y : PParabolic.Space n => Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y)
          (volume.restrict (PParabolic.euclideanBall R)) :=
        (L1.integrable_coeFn (Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau))).integrableOn
      have hmass0 : 0 ≤ ∫ y in PParabolic.euclideanBall R, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y :=
        integral_nonneg_of_ae hQnonneg
      have hpow : 0 < R^(-ν) := Real.rpow_pos_of_pos hR _
      have hmassz : (∫ y in PParabolic.euclideanBall R, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y) = 0 := by
        have hh : R^(-ν)*(∫ y in PParabolic.euclideanBall R, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y) = 0 :=
          le_antisymm hterm (mul_nonneg hpow.le hmass0)
        exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hpow)
      have hzeroAE : (fun y : PParabolic.Space n => Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) y) =ᵐ[
          volume.restrict (PParabolic.euclideanBall R)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hQnonneg hQint).mp (by simpa using hmassz)
      let g : PParabolic.Space n → ℝ := fun y => U (y,t.val)
      have hgcont : ContinuousOn g (PParabolic.euclideanBall (n := n) R) := by
        apply hcont.comp ((continuous_id.prodMk continuous_const).continuousOn)
        intro y _
        exact ⟨mem_univ _,t.property⟩
      have hUle : g ≤ᵐ[volume.restrict (PParabolic.euclideanBall R)] fun _ => 0 := by
        filter_upwards [hzeroAE,ae_mono Measure.restrict_le_self hQterm] with y hy hqy
        change U (y,t.val) ≤ 0
        rw [← hqy]
        exact le_of_eq hy
      have hle := PParabolic.Equation.Internal.LocalEnergy.Singular.continuous_ae_slice_order_pointwise
        (PParabolic.euclideanBall (n := n) R) (PParabolic.Analysis.isOpen_euclideanBall R) g (fun _ => 0)
        hgcont continuousOn_const hUle
      exact le_antisymm (by simpa [g] using hle x hxR) (hU0 (x,t.val) ⟨mem_univ _,t.property⟩)
    exact ⟨hNzero,hFzero,hqzero,hfzero,hUzero⟩
  · intro hBpos hsmall
    have hmid := _hp hBpos hsmall
    refine ⟨hmid.1,hmid.2.1,?_,?_,?_⟩
    · intro t ρ hρ
      obtain ⟨Qw,hQid,_hN,_hF,_hzero,hpositive⟩ := hsource t ρ hρ
      refine ⟨Qw,hQid,?_⟩
      have hp := hpositive hBpos hsmall
      let τ := t.val-b
      have hbtau : b < b+τ := by dsimp [τ]; linarith [t.property.1]
      let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
        Set.range (fun r : {r : ℝ // ρ ≤ r} => r.val^(-ν)*∫ x in PParabolic.euclideanBall r.val, v x)
      let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (A (Qw s))
      let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
      have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbtau p.val ρ hp2 hρ Qw
      change (∀ s, BddAbove (A (Qw s))) ∧ _ ∧ Continuous N ∧
        (∀ s, ∃ v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), v.val ≤ s.val ∧ M s = N v) ∧ Continuous M at htrace
      have hMBdd (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : BddAbove (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val}) := by
        have hI : IsCompact {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val} := by
          apply isCompact_univ.of_isClosed_subset
          · exact isClosed_le continuous_subtype_val continuous_const
          · exact subset_univ _
        exact (hI.image htrace.2.2.1).bddAbove
      refine ⟨hp.2.2.1,?_,hp.2.2.2.1,hp.2.2.2.2.1,?_,hp.2.2.2.2.2⟩
      · intro s v hv
        have hh : N v ≤ M s := le_csSup (hMBdd s) ⟨v,hv,rfl⟩
        exact (hh.trans_lt (hp.2.2.1 s)).le
      · intro s hs
        exact False.elim (hp.2.2.2.2.2 s hs)
    · intro t
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨r,rfl⟩
      obtain ⟨Qw,hQid,_hN,_hF,_hzero,hpositive⟩ := hsource t r.val r.property
      have hp := hpositive hBpos hsmall
      let τ := t.val-b
      have hbtau : b < b+τ := by dsimp [τ]; linarith [t.property.1]
      have htime : b+τ=t.val := by dsimp [τ]; ring
      let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
        Set.range (fun q : {q : ℝ // r.val ≤ q} => q.val^(-ν)*∫ x in PParabolic.euclideanBall q.val, v x)
      let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (A (Qw s))
      let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
      have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbtau p.val r.val hp2 r.property Qw
      change (∀ s, BddAbove (A (Qw s))) ∧ _ ∧ Continuous N ∧
        (∀ s, ∃ v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), v.val ≤ s.val ∧ M s = N v) ∧ Continuous M at htrace
      have hMBdd : BddAbove (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val}) := by
        have hI : IsCompact {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val} := by
          apply isCompact_univ.of_isClosed_subset
          · exact isClosed_le continuous_subtype_val continuous_const
          · exact subset_univ _
        exact (hI.image htrace.2.2.1).bddAbove
      have hNle : N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
        le_csSup hMBdd ⟨PParabolic.FunctionSpaces.Evolution.terminalTime hbtau,show (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val from le_rfl,rfl⟩
      have hterm : r.val^(-ν)*(∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) ≤ N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
        le_csSup (htrace.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)) ⟨⟨r.val,le_rfl⟩,rfl⟩
      have hQterm : (Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val) := by
        rw [hQid]
        simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,show b+(t.val-b)=t.val by ring] using hQ t
      have hQint : (∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) =
          ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) :=
        integral_congr_ae (ae_mono Measure.restrict_le_self hQterm)
      change r.val^(-ν)*(∫ x in PParabolic.euclideanBall r.val, U (x,t.val)) ≤ K*B
      rw [← hQint]
      exact (hterm.trans_lt (hNle.trans_lt (hp.2.2.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)))).le
    · let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b (b+T)) := ⟨tmid⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨t,rfl⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨r,rfl⟩
      obtain ⟨Qw,hQid,_hN,_hF,_hzero,hpositive⟩ := hsource t r.val r.property
      have hp := hpositive hBpos hsmall
      let τ := t.val-b
      have hbtau : b < b+τ := by dsimp [τ]; linarith [t.property.1]
      have htime : b+τ=t.val := by dsimp [τ]; ring
      let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
        Set.range (fun q : {q : ℝ // r.val ≤ q} => q.val^(-ν)*∫ x in PParabolic.euclideanBall q.val, v x)
      let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (A (Qw s))
      let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | v.val ≤ s.val})
      have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbtau p.val r.val hp2 r.property Qw
      change (∀ s, BddAbove (A (Qw s))) ∧ _ ∧ Continuous N ∧
        (∀ s, ∃ v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), v.val ≤ s.val ∧ M s = N v) ∧ Continuous M at htrace
      have hMBdd : BddAbove (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val}) := by
        have hI : IsCompact {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) | s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val} := by
          apply isCompact_univ.of_isClosed_subset
          · exact isClosed_le continuous_subtype_val continuous_const
          · exact subset_univ _
        exact (hI.image htrace.2.2.1).bddAbove
      have hNle : N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
        le_csSup hMBdd ⟨PParabolic.FunctionSpaces.Evolution.terminalTime hbtau,show (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau).val from le_rfl,rfl⟩
      have hterm : r.val^(-ν)*(∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) ≤ N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
        le_csSup (htrace.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)) ⟨⟨r.val,le_rfl⟩,rfl⟩
      have hQterm : (Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val) := by
        rw [hQid]
        simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,show b+(t.val-b)=t.val by ring] using hQ t
      have hQint : (∫ x in PParabolic.euclideanBall r.val, Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) =
          ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) :=
        integral_congr_ae (ae_mono Measure.restrict_le_self hQterm)
      change r.val^(-ν)*(∫ x in PParabolic.euclideanBall r.val, U (x,t.val)) ≤ K*B
      rw [← hQint]
      exact (hterm.trans_lt (hNle.trans_lt (hp.2.2.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)))).le
end Wiener.Necessity
end
