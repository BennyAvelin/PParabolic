/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.WeakMajorantDistribution
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.WidthFamily
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Comparison.DifferenceEnergy.L2Sections
public import PParabolic.Existence.Reaction.IntervalInvariance
public import PParabolic.Equation.Weak.Basic.Adapters
import Mathlib.Tactic
public import PParabolic.Obstacle.LocalEnergy.Weak.AveragedResidual.BoundedSourceResidual
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open Wiener.LocalEnergy.Weak
open Wiener.Evolution.Penalty
open Wiener.Evolution.AbstractEnergy.R2WorkConvolution
open scoped ENNReal Topology ContDiff

namespace Wiener.Evolution.Penalty

private def weakMajorant_rawExtension {n : ℕ} {b T : ℝ} {E : Type*} [Zero E]
    (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.Space n × ℝ → E := fun y =>
  if ht : y.2 ∈ Ioo b T then F (y.1, ⟨y.2, ht⟩) else 0

private theorem weakMajorant_rawExtension_aestronglyMeasurable
    {n : ℕ} {b T : ℝ} {D : Set (PParabolic.Space n)} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    AEStronglyMeasurable (weakMajorant_rawExtension F) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mpr
  have heq : weakMajorant_rawExtension F ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := T) = F := by
    funext y
    rcases y with ⟨x,t⟩
    simp [weakMajorant_rawExtension,PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime]
  simpa only [heq] using hF

private theorem weakMajorant_cappedEnergy_bottom_average
    {b T : ℝ} (hbt : b < T) (F : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : Integrable F (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFnonneg : ∀ t, 0 ≤ F t)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val < b + δ → F t < ε) :
    Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo b (b+δ), PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend F t
        ∂volume.restrict (Ioo b T))) (𝓝[>] 0) (𝓝 0) := by
  let F0 := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend F
  have hF0 : Integrable F0 volume := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hF
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ₀,hδ₀,hnear⟩ := hsmall (ε/2) (by linarith)
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < min δ₀ (T-b) :=
    (eventually_lt_nhds (lt_min hδ₀ (sub_pos.mpr hbt))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hδpos,hδsmall] with δ hδ hδsmall'
  have hδT : δ < T-b := (lt_of_lt_of_le hδsmall' (min_le_right _ _))
  have hsubset : Ioo b (b+δ) ⊆ Ioo b T := by
    intro t ht
    exact ⟨ht.1, by linarith only [ht.2,hδT]⟩
  have hnearR : ∀ᵐ t ∂volume.restrict (Ioo b T),
      t < b+δ₀ → F0 t < ε/2 := by
    rw [ae_restrict_iff_subtype measurableSet_Ioo]
    filter_upwards [hnear] with t ht htime
    simpa [F0,PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,t.property] using ht htime
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo b T), t ∈ Ioo b (b+δ) → F0 t ≤ ε/2 := by
    filter_upwards [hnearR] with t ht hcollar
    have htδ : t < b+δ₀ := by
      have := hδsmall'
      have hδ₀' : δ < δ₀ := lt_of_lt_of_le hδsmall' (min_le_left _ _)
      linarith only [hcollar.2,hδ₀']
    have hf := ht htδ
    linarith
  have hsubsetmeas : MeasurableSet (Ioo b (b+δ)) := measurableSet_Ioo
  have hrestrict : (volume.restrict (Ioo b T)).restrict (Ioo b (b+δ)) =
      volume.restrict (Ioo b (b+δ)) := by
    rw [Measure.restrict_restrict hsubsetmeas, inter_eq_left.mpr hsubset]
  have hI : (∫ t in Ioo b (b+δ), F0 t ∂volume.restrict (Ioo b T)) =
      ∫ t in Ioo b (b+δ), F0 t ∂volume := by
    rw [hrestrict]
  have hFset : IntegrableOn F0 (Ioo b (b+δ)) volume := hF0.integrableOn
  have hconst : IntegrableOn (fun _ : ℝ => ε/2) (Ioo b (b+δ)) volume :=
    integrableOn_const measure_Ioo_lt_top.ne (by simp)
  have hboundC := hbound.filter_mono (ae_mono (Measure.restrict_mono_set volume hsubset))
  have hboundS : ∀ᵐ t ∂volume.restrict (Ioo b (b+δ)), F0 t ≤ ε/2 := by
    filter_upwards [hboundC, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht hmem
  have hmono := integral_mono_ae hFset hconst hboundS
  have hconstval' : (∫ t in Ioo b (b+δ), (ε/2) ∂volume) = (ε/2)*δ := by
    simp [hδ.le]
    ring
  have hle : (∫ t in Ioo b (b+δ), F0 t ∂volume.restrict (Ioo b T)) ≤ (ε/2)*δ := by
    rw [hI]
    exact hmono.trans_eq hconstval'
  have hF0nonneg : ∀ t : ℝ, 0 ≤ F0 t := by
    intro t
    by_cases ht : t ∈ Ioo b T
    · simp only [F0,PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,dif_pos ht]
      exact hFnonneg ⟨t,ht⟩
    · simp [F0,PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,ht]
  have hnonneg : 0 ≤ ∫ t in Ioo b (b+δ), F0 t ∂volume.restrict (Ioo b T) := by
    exact integral_nonneg_of_ae (Eventually.of_forall hF0nonneg)
  have hdiv : δ⁻¹ * (∫ t in Ioo b (b+δ), F0 t ∂volume.restrict (Ioo b T)) ≤ ε/2 := by
    have := hle
    have hδ' : 0 < δ := hδ
    have hmul := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hδ'.le)
    rw [show δ⁻¹*((ε/2)*δ)=ε/2 by field_simp [ne_of_gt hδ']] at hmul
    exact hmul
  have hdist : dist (δ⁻¹ *
      (∫ t in Ioo b (b+δ), F0 t ∂volume.restrict (Ioo b T))) 0 ≤ ε/2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) hnonneg)]
    exact hdiv
  exact lt_of_le_of_lt hdist (by linarith)

/-- For each fixed cap, the distribution inequality and the actual zero initial
trace give the corresponding terminal energy inequality on almost every slice. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.weakMajorant_capped_terminal_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hu0 : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v)
    (hve : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G)
    (hv0 : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z)
    (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hzv : MemLp zv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)))
    (k : ℝ) (hk : 0 < k) :
    let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
    let E := fun t => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let A := fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
      (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x ≤ k then (w t).gradientLp x else 0)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
    let L := fun t => ∫ x, g x t (u.interior t x)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k ((w t).scalarLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
    Integrable E (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ Integrable A (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable L (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      E t + (∫ τ, A τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
        ∫ τ, L τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  dsimp only
  let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zv t) (-zu t)
  let E := fun t => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let A := fun t => ∫ x, inner ℝ
    (PParabolic.Equation.pFlux p ((zu t).gradientLp x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
    (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x ≤ k then (w t).gradientLp x else 0)
    ∂PParabolic.FunctionSpaces.spatialMeasure D
  let L := fun t => ∫ x, g x t (u.interior t x)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k ((w t).scalarLp x)
    ∂PParabolic.FunctionSpaces.spatialMeasure D
  obtain ⟨Utime,GUtime,hreps,hUmem,hGUmem⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u zu hu.1
  let U := Wiener.Evolution.Penalty.weakMajorant_rawExtension Utime
  let GU := Wiener.Evolution.Penalty.weakMajorant_rawExtension GUtime
  let zProfile : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)
  have hzProfile : MemLp zProfile p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hu.1
  let zRaw : ℝ → PParabolic.Sobolev p ho := fun t =>
    if ht : t ∈ Ioo b T then zProfile ⟨t,ht⟩ else 0
  have hzRawSub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zRaw t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zRaw t.val) = zProfile := by
      funext t
      dsimp [zRaw,zProfile]
      rw [dif_pos t.property]
    rw [heq]
    exact hzProfile
  have hzRaw : MemLp zRaw p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff (b := b) (T := T) (f := zRaw)).mp hzRawSub
  have hUmeas := Wiener.Evolution.Penalty.weakMajorant_rawExtension_aestronglyMeasurable Utime hreps.1
  have hGUmeas := Wiener.Evolution.Penalty.weakMajorant_rawExtension_aestronglyMeasurable GUtime hreps.2.1
  have hshareT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hreps.2.2] with t ht
    have hUeq : (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Utime (x,t)) := by
      filter_upwards with x
      simp [U,Wiener.Evolution.Penalty.weakMajorant_rawExtension,t.property]
    have hGUeq : (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GUtime (x,t)) := by
      filter_upwards with x
      simp [GU,Wiener.Evolution.Penalty.weakMajorant_rawExtension,t.property]
    exact ⟨hUeq.trans ht.1,hGUeq.trans ht.2⟩
  have hprofileShare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zRaw t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)) ∧
      ((zRaw t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => GU (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hu.2.2.1, hreps.2.2] with t htShare htRep
    have hzAt : zRaw t.val = PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t) := by
      dsimp [zRaw,zProfile]
      rw [dif_pos t.property]
    have hvalue : ((zRaw t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
      rw [hzAt, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (zu t)).symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => (v : PParabolic.Space n → ℝ)) htShare))
    have hgradient : ((zRaw t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
      rw [hzAt, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
    constructor
    · have hUeq : (fun x : PParabolic.Space n => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (u.interior t : PParabolic.Space n → ℝ) := by
        simpa only [U,Wiener.Evolution.Penalty.weakMajorant_rawExtension,dif_pos t.property] using htRep.1
      exact hvalue.trans hUeq.symm
    · have hGeq : (fun x : PParabolic.Space n => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((zu t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
        simpa only [GU,Wiener.Evolution.Penalty.weakMajorant_rawExtension,dif_pos t.property] using htRep.2
      exact hgradient.trans hGeq.symm
  have hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile ho hb zRaw hzRaw hUmeas hGUmeas hprofileShare
  obtain ⟨hE,hA,hL,hweak⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.weakMajorant_capped_time_distribution
    hn p D ho hb hp b T hbt M g hg u hu0 zu du hu v G hv hve hv0 zv hzv hzvs
      k hk U GU hU hshareT
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := Measure.prod_restrict D (Ioo b T)
  have hv0C : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ v z := by
    rw [hmeasure]
    exact hv0
  have h0s : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (zv t).val.fst x := by
    have hvs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hv0C)
    filter_upwards [hzvs,hvs] with t hs ht
    filter_upwards [hs.1,ht] with x hx h
    rw [hx]
    exact h
  have hsmallW := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_bottom_strip_control hbt hp u hu0 zu zv
    hu.2.2.1 h0s
  have hEbound (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E t ≤ (1/2:ℝ)*‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by
    let μ := PParabolic.FunctionSpaces.spatialMeasure D
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hcint : Integrable (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x)) μ := by
      have hm : MemLp (fun x => -((w t).scalarLp x)) p.q μ := (Lp.memLp (w t).scalarLp).neg
      simpa only [zero_sub,neg_neg] using PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hm 0 k hk.le
    have hvLp : MemLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) 2 μ :=
      Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp))
    have hsq : Integrable (fun x => (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) x)^2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hvLp.integrable_sq
    have hcap : ∀ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((w t).scalarLp x) ≤
        (1/2:ℝ)*(((w t).scalarLp x)^2) := by
      intro x
      have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic hk.le ((w t).scalarLp x)
      have hm : (max ((w t).scalarLp x) 0)^2 ≤ ((w t).scalarLp x)^2 := by
        by_cases hx : 0 ≤ (w t).scalarLp x
        · rw [max_eq_left hx]
        · rw [max_eq_right (le_of_not_ge hx)]
          nlinarith [sq_nonneg ((w t).scalarLp x)]
      nlinarith only [hh,hm]
    have hsval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[μ]
        ((w t).scalarLp : PParabolic.Space n → ℝ) := (w t).toValueLp_ae hp
    have hsqScalar : Integrable (fun x => ((w t).scalarLp x)^2) μ :=
      hsq.congr (hsval.fun_comp fun r : ℝ => r^2)
    have hhalf : Integrable (fun x => (1/2:ℝ)*((w t).scalarLp x)^2) μ :=
      hsqScalar.const_mul _
    have hsqval : (∫ x, ((w t).scalarLp x)^2 ∂μ) = ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by
      calc
        (∫ x, ((w t).scalarLp x)^2 ∂μ) =
            ∫ x, (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) x)^2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [hsval] with x hx
          rw [hx]
        _ = ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by
          have hh := PParabolic.Comparison.Internal.norm_sq_toLp_two μ (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
          simpa only [Lp.toLp_coeFn, Real.norm_eq_abs, sq_abs] using hh.symm
    calc
      E t ≤ ∫ x, (1/2:ℝ)*((w t).scalarLp x)^2 ∂μ := by
        exact integral_mono_ae hcint hhalf (Eventually.of_forall hcap)
      _ = (1/2:ℝ)*‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 := by rw [integral_const_mul,hsqval]
  have hsmallE : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val < b+δ → E t < ε := by
    intro ε hε
    obtain ⟨δ,hδ,hs⟩ := hsmallW (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hs] with t ht htime
    have hb := hEbound t
    have hsqr : (Real.sqrt ε)^2 = ε := Real.sq_sqrt hε.le
    have hn : 0 ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖ := norm_nonneg _
    have ht' := ht htime
    have hnormsq : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)‖^2 < ε := by
      rw [← hsqr]
      simpa only [pow_two] using mul_self_lt_mul_self hn ht'
    nlinarith [hb, hnormsq]
  have hbottom := Wiener.Evolution.Penalty.weakMajorant_cappedEnergy_bottom_average hbt E hE
    (fun _ => integral_nonneg_of_ae
      (Eventually.of_forall fun _ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hk.le _)) hsmallE
  have hF0 : ∀ t, 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend E t := by
    intro t
    by_cases ht : t ∈ Ioo b T
    · simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,dif_pos ht]
      apply integral_nonneg_of_ae
      filter_upwards with x
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hk.le _
    · simp [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,ht]
  have hweak' : ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ t in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A t*θ t) ≤
        (∫ t in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend E t*deriv θ t)+
          ∫ t in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L t*θ t := by
    intro θ hθ hcθ hsθ hθ01
    have hweighted (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (φ : ℝ → ℝ) :
        (∫ r in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f r*φ r) =
          ∫ t, f t*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun r => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f r*φ r)]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by simp [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,t.property]
    have hdist := hweak θ hθ hcθ hsθ hθ01
    calc
      (∫ r in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r*θ r) =
          ∫ t, A t*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hweighted A θ
      _ ≤ (∫ t, E t*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)+
          ∫ t, L t*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hdist
      _ = (∫ r in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend E r*deriv θ r)+
          ∫ r in Ioo b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r*θ r := by
        rw [hweighted E (deriv θ),hweighted L θ]
  have hterm := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_terminal_energy_of_capped_distribution hbt
    ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hE).integrableOn)
    ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hA).integrableOn)
    ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hL).integrableOn) hF0 hbottom hweak'
  have htermT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend E t.val +
        (∫ r in Ioo b t.val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r) ≤
        ∫ r in Ioo b t.val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r := by
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T)).mpr hterm]
      with t ht
    rcases ht with ⟨_, _, ht⟩
    simpa only [E,A,L,w] using ht
  refine ⟨hE,hA,hL,?_⟩
  filter_upwards [htermT] with t ht
  have hEval : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend E t.val = E t := by
    exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value E t
  have hAval : ∀ r : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r.val = A r :=
    fun r => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value A r
  have hLval : ∀ r : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r.val = L r :=
    fun r => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value L r
  have hprefixA : (∫ r in Ioo b t.val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r) =
      ∫ r, A r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.property.1.le]
    calc
      (∫ r in b..t.val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r) =
          ∫ r in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..(PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r := by
        simp [PParabolic.FunctionSpaces.Evolution.initialTime, PParabolic.FunctionSpaces.Evolution.Time.toClosed]
      _ = ∫ r, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A r ∂
          PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
        (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
          t.property.1.le (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend A)).symm
      _ = ∫ r, A r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun r => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value A r
  have hprefixL : (∫ r in Ioo b t.val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r) =
      ∫ r, L r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.property.1.le]
    calc
      (∫ r in b..t.val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r) =
          ∫ r in (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val..(PParabolic.FunctionSpaces.Evolution.Time.toClosed t).val, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r := by
        simp [PParabolic.FunctionSpaces.Evolution.initialTime, PParabolic.FunctionSpaces.Evolution.Time.toClosed]
      _ = ∫ r, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L r ∂
          PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
        (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
          t.property.1.le (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend L)).symm
      _ = ∫ r, L r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun r => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value L r
  have ht' := ht
  rw [hEval,hprefixA,hprefixL] at ht'
  exact ht'

end Wiener.Evolution.Penalty
