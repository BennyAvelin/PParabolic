/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Obstacle.Penalty.HorizonCoherence
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Existence.Reaction.JointEnergyIdentity
import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Obstacle.Penalty.ClippedPaths

/-! Finite-horizon energy and residual bounds for the obstacle penalty paths. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace PParabolic.Obstacle.Penalty

private def energyFiniteRawScalar {n : ℕ} {b T : ℝ}
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  if ht : y.2 ∈ Ioo b T then U (y.1, ⟨y.2, ht.1, ht.2⟩) else 0

private def energyFiniteRawGradient {n : ℕ} {b T : ℝ}
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  if ht : y.2 ∈ Ioo b T then G (y.1, ⟨y.2, ht.1, ht.2⟩) else 0

private theorem energy_finite_raw_has_energy_on {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T : ℝ}
    (hp : PParabolic.IsEnergyExponent n p)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p hD hDb hp g u z d)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hD hDb u z U G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (energyFiniteRawScalar U) (energyFiniteRawGradient G) := by
  classical
  let zSob : ℝ → PParabolic.Sobolev p hD := fun t =>
    if ht : t ∈ Ioo b T then
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
        (z ⟨t, ht.1, ht.2⟩).toClass
    else 0
  let embed : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ]
      PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.toContinuousLinearMap
  have hzTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => embed (z t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := embed.comp_memLp' hw.1
  have hzSob : MemLp zSob p.q (volume.restrict (Ioo b T)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff]
    have hzSub : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zSob t.val) =
        fun t => embed (z t) := by
      funext t
      have ht : t.val ∈ Ioo b T := ⟨t.property.1, t.property.2⟩
      simp only [zSob, dif_pos ht, embed]
      have htime : (⟨t.val, ht.1, ht.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t :=
        Subtype.ext rfl
      rw [htime]
      rfl
    rw [hzSub]
    exact hzTime
  have hU : AEStronglyMeasurable (energyFiniteRawScalar U)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def,
          PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          energyFiniteRawScalar] using hrep.1)
  have hG : AEStronglyMeasurable (energyFiniteRawGradient G)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def,
          PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          energyFiniteRawGradient] using hrep.2.1)
  have hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zSob t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => energyFiniteRawScalar U (x, t)) ∧
      ((zSob t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          volume.restrict D] (fun x => energyFiniteRawGradient G (x, t)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
    filter_upwards [hw.2.2.1, hrep.2.2] with t hpath hsections
    have hval := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)
    have hpathFun :
        (fun x : PParabolic.Space n =>
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) x) =
        fun x => (PParabolic.FunctionSpaces.Evolution.HPath.interior u t :
          PParabolic.Space n → ℝ) x :=
      congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D =>
        (f : PParabolic.Space n → ℝ)) hpath
    have ht : (t.val : ℝ) ∈ Ioo b T := ⟨t.property.1, t.property.2⟩
    have htime : (⟨t.val, ht.1, ht.2⟩ : PParabolic.FunctionSpaces.Evolution.Time b T) = t :=
      Subtype.ext rfl
    refine ⟨?_, ?_⟩
    · filter_upwards [hsections.1, hval] with x hU hscalar
      simp only [zSob, dif_pos ht, htime, energyFiniteRawScalar]
      change ((z t).toClass.val.fst : PParabolic.Space n → ℝ) x = _
      exact hscalar.symm.trans ((congrFun hpathFun x).trans hU.symm)
    · filter_upwards [hsections.2] with x hG
      simp only [zSob, dif_pos ht, htime, energyFiniteRawGradient]
      change ((z t).toClass.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
      exact hG.symm
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
    hD hDb zSob hzSob hU hG hshare

private theorem energy_finite_aeeq_of_sections {n : ℕ} {b T : ℝ}
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U (x, t)) :
    u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)]
      energyFiniteRawScalar U := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let st := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let uST : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => u (y.1, y.2.val)
  have huST : AEStronglyMeasurable uST st := by
    have hQ : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Set.Ioi b := by
      intro y hy
      exact ⟨hy.1, hy.2.1⟩
    have huQ : AEStronglyMeasurable u
        (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
      exact hu.mono_measure (Measure.restrict_mono hQ le_rfl)
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    exact huQ
  have hsections' : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u (x, t.val) = U (x, t) := hsections
  have huSections :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections huST.ae_eq_mk
  have hUSections :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hU.ae_eq_mk
  have hmkSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (huST.mk uST) (x, t) = (hU.mk U) (x, t) := by
    filter_upwards [hsections', huSections, hUSections] with t ht hu hraw
    filter_upwards [ht, hu, hraw] with x hEq hxU hxRaw
    exact hxU.symm.trans (hEq.trans hxRaw)
  have hmk : huST.mk uST =ᵐ[st] hU.mk U := by
    have hm : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T |
        (huST.mk uST) y = (hU.mk U) y} :=
      measurableSet_eq_fun huST.stronglyMeasurable_mk.measurable hU.stronglyMeasurable_mk.measurable
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmkSections)
  have hstEq : uST =ᵐ[st] fun y => energyFiniteRawScalar U (y.1, y.2.val) := by
    filter_upwards [huST.ae_eq_mk, hmk, hU.ae_eq_mk] with y hu hEq hraw
    have htime : (y.2 : ℝ) ∈ Ioo b T := ⟨y.2.property.1, y.2.property.2⟩
    simpa [uST, energyFiniteRawScalar, htime] using hu.trans (hEq.trans hraw.symm)
  have hCyl :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T)
      (P := fun y => u y = energyFiniteRawScalar U y)).mp hstEq
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  rw [hmeasure] at hCyl
  exact hCyl

private theorem energy_finite_integrable_on_time {n : ℕ} {b T : ℝ}
    (D : Set (PParabolic.Space n))
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (volume.restrict (D ×ˢ Ioi b))) :
    Integrable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        f (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  have hQ : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Ioi b := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hQvol : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfQ : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hQvol]
    exact hf.mono_measure (Measure.restrict_mono hQ le_rfl)
  apply memLp_one_iff_integrable.mp
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
    (D := D) (b := b) (T := T) (q := 1) (f := f)).mpr
  exact memLp_one_iff_integrable.mpr hfQ

private theorem energy_finite_horizon_source_integral_le {n : ℕ} {b T : ℝ}
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (volume.restrict (D ×ˢ Ioi b)))
    (hfNonneg : ∀ y, 0 ≤ f y) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∫ x : PParabolic.Space n, f (x, t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ y, f y ∂(volume.restrict (D ×ˢ Ioi b)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let st := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let Q := PParabolic.spaceTimeCylinder D b T
  let Ω := D ×ˢ Ioi b
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hQΩ : Q ⊆ Ω := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hQvol : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hFQ : Integrable f (volume.restrict Q) :=
    hf.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have hFst : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1, y.2.val)) st := by
    apply memLp_one_iff_integrable.mp
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (q := 1) (f := f)).mpr
    rw [← hQvol] at hFQ
    exact memLp_one_iff_integrable.mpr hFQ
  have hnonneg : 0 ≤ᵐ[volume.restrict Ω] f :=
    Filter.Eventually.of_forall fun y => hfNonneg y
  have hmeasure : volume.restrict Q ≤ volume.restrict Ω :=
    Measure.restrict_mono hQΩ le_rfl
  calc
    _ = ∫ y, f (y.1, y.2.val) ∂st := by
      simpa only [st, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,
        μ, ν] using (integral_prod_symm _ hFst).symm
    _ = ∫ y, f y ∂(volume.restrict Q) := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure,
        hQvol]
    _ ≤ ∫ y, f y ∂(volume.restrict Ω) :=
      integral_mono_measure hmeasure hnonneg hf

private theorem energy_finite_iterated_work_bound {n : ℕ} (D : Set (PParabolic.Space n))
    (b T a : ℝ)
    (f U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ U (x, t) ∧ U (x, t) ≤ a)
    (hf : ∀ z, 0 ≤ f z)
    (hfU : Integrable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      f z * U z) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfI : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    (∫ t, ∫ x, f (x,t) * U (x,t)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
    a * (∫ t, ∫ x, f (x,t)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hwi := hfU.integral_prod_right
  have hfi' := hfI.integral_prod_right
  have hfi := hfI.prod_left_ae
  have hprodAE := hfU.prod_left_ae
  have hinner : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, f (x,t) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      a * (∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hU, hfi, hprodAE] with t htU htf hprod
    have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ f (x,t) * U (x,t) := by
      filter_upwards [htU] with x hx
      exact mul_nonneg (hf (x,t)) hx.1
    have hle : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f (x,t) * U (x,t) ≤ a * f (x,t) := by
      filter_upwards [htU] with x hx
      calc
        f (x,t) * U (x,t) ≤ f (x,t) * a :=
          mul_le_mul_of_nonneg_left hx.2 (hf (x,t))
        _ = a * f (x,t) := by ring
    have hright : Integrable (fun x => a * f (x,t))
        (PParabolic.FunctionSpaces.spatialMeasure D) := htf.const_mul a
    exact (integral_mono_of_nonneg hnonneg hright hle).trans_eq (by rw [integral_const_mul])
  have houter := integral_mono_ae hwi (hfi'.const_mul a) hinner
  simpa only [integral_const_mul] using houter

private theorem energy_finite_clipped_to_actual {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T a : ℝ}
    (hp : PParabolic.IsEnergyExponent n p) (hT : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (j : ℕ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hclip : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hT 0
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - max s 0) 0) u)
    (hslice : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ u t x ∧ u t x ≤ a) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hT 0
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) u := by
  rcases hclip with ⟨hinit, z, d, hw⟩
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let ψT : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun x t => ψ (x, (t : ℝ))
  let gactual : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - s) 0
  rcases hw with ⟨hz, hd, hvalue, hderiv, hequation⟩
  have hactual : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hT 0
      gactual u := by
    refine ⟨hinit, z, d, hz, hd, hvalue, hderiv, ?_⟩
    filter_upwards [hequation] with t ht
    intro v
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hslice (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    have hx' : 0 ≤ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t :
        PParabolic.Space n → ℝ) x := by
      simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx.1
    simp only [gactual, ψT, N]
    rw [max_eq_left hx']
  simpa only [gactual, ψT, N] using hactual

private theorem energy_finite_source_integrable {n : ℕ} {b : ℝ}
    (D : Set (PParabolic.Space n)) (a : ℝ) (ha : 0 ≤ a)
    (ψ u : PParabolic.Space n × ℝ → ℝ)
    (hψm : Measurable ψ) (hψcompact : HasCompactSupport ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (huBounds : ∀ y, 0 ≤ u y ∧ u y ≤ a) (j : ℕ) :
    Integrable
      (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u y) 0)
      (volume.restrict (D ×ˢ Ioi b)) := by
  let μ := volume.restrict (D ×ˢ Ioi b)
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  have hψon : IntegrableOn ψ (tsupport ψ) volume := by
    apply Measure.integrableOn_of_bounded (μ := volume) (s := tsupport ψ)
    · exact hψcompact.measure_lt_top.ne
    · exact hψm.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hψbounds y).1], (hψbounds y).2⟩
  have hψint : Integrable ψ volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).mp hψon
  have hψintμ : Integrable ψ μ := hψint.mono_measure Measure.restrict_le_self
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hmaj : Integrable (fun y => N * ψ y) μ := hψintμ.const_mul N
  have hmeas : AEStronglyMeasurable (fun y => N * max (ψ y - u y) 0) μ := by
    exact aestronglyMeasurable_const.mul
      ((((hψm.aestronglyMeasurable.mono_measure Measure.restrict_le_self).aemeasurable.sub
        hu.aemeasurable).max aemeasurable_const).aestronglyMeasurable)
  have hnonneg : ∀ y, 0 ≤ N * max (ψ y - u y) 0 := fun y =>
    mul_nonneg hN (le_max_right _ _)
  have hle : ∀ y, N * max (ψ y - u y) 0 ≤ N * ψ y := by
    intro y
    exact mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (huBounds y).1) (hψbounds y).1) hN
  apply hmaj.mono' hmeas
  exact Filter.Eventually.of_forall fun y => by
    calc
      ‖N * max (ψ y - u y) 0‖ = N * max (ψ y - u y) 0 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg y)]
      _ ≤ N * ψ y := hle y

private theorem energy_finite_horizon_energy_bound {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {b T a : ℝ} (ha : 0 ≤ a) (hT : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (j : ℕ)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfdef : f = fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u y) 0)
    (hinit : path (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0)
    (hidentity : PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
      (fun x t s => ((j + 1 : ℕ) : ℝ) *
        max (ψ (x, (t : ℝ)) - max s 0) 0) path U G)
    (hscalarEq : u =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)]
      energyFiniteRawScalar U)
    (hgradientEq : H =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)]
      energyFiniteRawGradient G)
    (huMeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (huBounds : ∀ y, 0 ≤ u y ∧ u y ≤ a)
    (hf : Integrable f (volume.restrict (D ×ˢ Ioi b)))
    (m : ℝ) (hm : m = ∫ y, f y ∂volume.restrict (D ×ˢ Ioi b))
    (hGlobalEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u H)
    (hRawEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (energyFiniteRawScalar U) (energyFiniteRawGradient G)) :
    ‖path (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
      (∫ τ, ∫ x, ‖H (x, τ.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Evolution.initialTime hT)
          (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) ≤ a * m := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let st := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let Ω := D ×ˢ Ioi b
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have huEqST : ∀ᵐ y ∂st, u (y.1, y.2.val) =
      energyFiniteRawScalar U (y.1, y.2.val) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T)
      (P := fun y => u y = energyFiniteRawScalar U y)).2
    rw [hQmeasure]
    exact hscalarEq
  have hHEqST : ∀ᵐ y ∂st, H (y.1, y.2.val) =
      energyFiniteRawGradient G (y.1, y.2.val) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T)
      (P := fun y => H y = energyFiniteRawGradient G y)).2
    rw [hQmeasure]
    exact hgradientEq
  have hrawBounds : ∀ᵐ y ∂st,
      0 ≤ energyFiniteRawScalar U (y.1, y.2.val) ∧
        energyFiniteRawScalar U (y.1, y.2.val) ≤ a := by
    exact huEqST.mono fun y hy => by
      rw [← hy]
      exact huBounds (y.1, y.2.val)
  have hfST : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1, y.2.val)) st :=
    energy_finite_integrable_on_time D f hf
  have huST : AEStronglyMeasurable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => u (y.1, y.2.val)) st :=
    PParabolic.Equation.Internal.aestronglyMeasurable_on_time_of_aestronglyMeasurable_on_ray
      D u huMeas
  have huNorm : ∀ᵐ y ∂st, ‖u (y.1, y.2.val)‖ ≤ a := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (huBounds (y.1, y.2.val)).1]
    exact (huBounds (y.1, y.2.val)).2
  have hworkGlobal : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        f (y.1, y.2.val) * u (y.1, y.2.val)) st := hfST.mul_bdd huST huNorm
  have hworkAE : (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        ((j + 1 : ℕ) : ℝ) *
          max (ψ (y.1, (y.2 : ℝ)) - max (energyFiniteRawScalar U (y.1, y.2.val)) 0) 0 *
          energyFiniteRawScalar U (y.1, y.2.val)) =ᵐ[st]
      (fun y => f (y.1, y.2.val) * u (y.1, y.2.val)) := by
    filter_upwards [huEqST, hrawBounds] with y heq hy
    rw [hfdef, max_eq_left hy.1, ← heq]
  have hworkRaw : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        ((j + 1 : ℕ) : ℝ) *
          max (ψ (y.1, (y.2 : ℝ)) - max (energyFiniteRawScalar U (y.1, y.2.val)) 0) 0 *
          energyFiniteRawScalar U (y.1, y.2.val)) st := hworkGlobal.congr hworkAE.symm
  have hworkIterEq :
      (∫ τ, ∫ x, ((j + 1 : ℕ) : ℝ) *
          max (ψ (x, (τ : ℝ)) - max (energyFiniteRawScalar U (x, τ)) 0) 0 *
          energyFiniteRawScalar U (x, τ) ∂μ ∂ν) =
        ∫ τ, ∫ x, f (x, (τ : ℝ)) * u (x, (τ : ℝ)) ∂μ ∂ν := by
    calc
      _ = ∫ y, ((j + 1 : ℕ) : ℝ) *
          max (ψ (y.1, (y.2 : ℝ)) - max (energyFiniteRawScalar U (y.1, y.2.val)) 0) 0 *
          energyFiniteRawScalar U (y.1, y.2.val) ∂st := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,
          μ, ν, st] using (integral_prod_symm _ hworkRaw).symm
      _ = ∫ y, f (y.1, (y.2 : ℝ)) * u (y.1, (y.2 : ℝ)) ∂st :=
        integral_congr_ae hworkAE
      _ = _ := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,
          μ, ν, st] using integral_prod_symm _ hworkGlobal
  have hfNonneg : ∀ y, 0 ≤ f y := by
    intro y
    rw [hfdef]
    positivity
  have hsourceBound := energy_finite_horizon_source_integral_le (T := T) D hDb f hf hfNonneg
  have hfullWorkBound := energy_finite_iterated_work_bound D b T a
    (fun y => f (y.1, (y.2 : ℝ)))
    (fun y => u (y.1, (y.2 : ℝ)))
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x =>
      huBounds (x, t.val))
    (fun z => hfNonneg (z.1, z.2.val))
    hworkGlobal hfST
  have hworkBound :
      (∫ τ, ∫ x, f (x, (τ : ℝ)) * u (x, (τ : ℝ)) ∂μ ∂ν) ≤ a * m := by
    calc
      _ ≤ a * (∫ τ, ∫ x, f (x, (τ : ℝ)) ∂μ ∂ν) := hfullWorkBound
      _ ≤ a * m := by
        apply mul_le_mul_of_nonneg_left _ ha
        calc
          _ ≤ ∫ y, f y ∂volume.restrict Ω := hsourceBound
          _ = m := hm.symm
  have hGlobalGradLp : MemLp (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => H (y.1, y.2.val)) p.q st :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (f := H)).2 hGlobalEnergy.gradient_memLp
  have hRawGradLp : MemLp (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        energyFiniteRawGradient G (y.1, y.2.val)) p.q st :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (f := energyFiniteRawGradient G)).2
      hRawEnergy.gradient_memLp
  have hGlobalGradInt : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        ‖H (y.1, y.2.val)‖ ^ p.val) st := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hGlobalGradLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
        ENNReal.ofReal_ne_top
  have hRawGradInt : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        ‖energyFiniteRawGradient G (y.1, y.2.val)‖ ^ p.val) st := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hRawGradLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
        ENNReal.ofReal_ne_top
  have hgradIterEq :
      (∫ τ, ∫ x, ‖H (x, τ.val)‖ ^ p.val ∂μ ∂ν) =
        ∫ τ, ∫ x, ‖energyFiniteRawGradient G (x, τ.val)‖ ^ p.val ∂μ ∂ν := by
    calc
      _ = ∫ y, ‖H (y.1, y.2.val)‖ ^ p.val ∂st := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,
          μ, ν, st] using (integral_prod_symm _ hGlobalGradInt).symm
      _ = ∫ y, ‖energyFiniteRawGradient G (y.1, y.2.val)‖ ^ p.val ∂st := by
        apply integral_congr_ae
        filter_upwards [hHEqST] with y hy
        rw [hy]
      _ = _ := by
        simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,
          μ, ν, st] using integral_prod_symm _ hRawGradInt
  have hgradIterEqNative := by
    simpa [energyFiniteRawGradient] using hgradIterEq
  have hslice :
      PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.initialTime hT)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = ν := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
        (PParabolic.FunctionSpaces.Evolution.initialTime hT)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = Set.univ := by
      ext t
      change (b < t.val ∧ t.val ≤ T) ↔ True
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨t.property.1, t.property.2.le⟩
    rw [hset, Measure.restrict_univ]
  have henergy := hidentity
      (PParabolic.FunctionSpaces.Evolution.initialTime hT)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hT) hT.le
  have hworkEnergyEq :
      (∫ τ, ∫ x, ((j + 1 : ℕ) : ℝ) *
          max (ψ (x, (τ : ℝ)) - max (U (x, τ)) 0) 0 * U (x, τ) ∂μ ∂ν) =
        ∫ τ, ∫ x, f (x, (τ : ℝ)) * u (x, (τ : ℝ)) ∂μ ∂ν := by
    calc
      _ = ∫ τ, ∫ x, ((j + 1 : ℕ) : ℝ) *
          max (ψ (x, (τ : ℝ)) - max (energyFiniteRawScalar U (x, τ.val)) 0) 0 *
          energyFiniteRawScalar U (x, τ.val) ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards with τ
        apply integral_congr_ae
        filter_upwards with x
        simp [energyFiniteRawScalar]
      _ = _ := hworkIterEq
  rw [hslice] at henergy
  dsimp only [] at henergy
  rw [hinit, norm_zero, ← hgradIterEqNative] at henergy
  rw [hworkEnergyEq] at henergy
  rw [hslice]
  linarith [hworkBound]

/-- (manuscript, `subsec:penalization`): the fixed globally glued penalty paths have compactly
supported integrable residuals, and their values and coherent gradients obey the finite-horizon
energy bound. -/
theorem penalty_energy_bound_on_finite_horizon {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Ioi b) :
    ∃ hp : PParabolic.IsEnergyExponent n p,
      ∃ paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ f : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ M : ℕ → ℝ,
        ((∀ j T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hp hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
            (paths j T hT)) ∧
        (∀ j T (hT : b < T) v,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hp hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) v →
          v = paths j T hT) ∧
        (∀ j T₁ (hT₁ : b < T₁) T₂ (hT₂ : b < T₂) (hT : T₁ ≤ T₂),
          paths j T₁ hT₁ = (paths j T₂ hT₂).restrictHorizon hT) ∧
        (∀ j T (hT : b < T),
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (paths j T hT).interior t) ∧
        (∀ j, AEStronglyMeasurable (u j) (volume.restrict (D.carrier ×ˢ Ioi b))) ∧
        (∀ j z, 0 ≤ u j z ∧ u j z ≤ a) ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (D.carrier ×ˢ Ioi b) (u j) (G j)) ∧
        (∀ j T (_hT : b < T),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j)) ∧
        (∀ j z, z ∉ D.carrier ×ˢ Ioi b → u j z = 0)) ∧
        f = (fun j y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u j y) 0) ∧
        M = (fun j => ∫ y, f j y ∂volume.restrict (D.carrier ×ˢ Ioi b)) ∧
        (∀ j, (∀ y, 0 ≤ f j y) ∧ tsupport (f j) ⊆ tsupport ψ ∧
          (∀ y, f j y ≤ ((j + 1 : ℕ) : ℝ) * ψ y) ∧
          Integrable (f j) (volume.restrict (D.carrier ×ˢ Ioi b))) ∧
        (∀ j, 0 ≤ M j) ∧
        (∀ j T (hT : b < T),
          ‖paths j T hT (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 +
            (∫ τ, ∫ x, ‖G j (x, τ.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                (PParabolic.FunctionSpaces.Evolution.initialTime hT)
                (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) ≤ a * M j) := by
  classical
  obtain ⟨hp, paths, u, G, hGlue⟩ :=
    PParabolic.Obstacle.Penalty.exists_coherent_penalty_horizons hn p hpW D b a ha ψ hψm
      hψbounds hψcompact hψsupport
  obtain ⟨hsolve, hunique, hcompat, hsections, huMeas, huBounds,
      hGcoh, henergyOn, huOutside⟩ := hGlue
  obtain ⟨hpClip, hclipPaths⟩ :=
    PParabolic.Obstacle.Penalty.clipped_penalty_paths_bounds hn p hpW D b a ha ψ hψm
      hψbounds hψcompact hψsupport
  have hpEq : hpClip = hp := Subsingleton.elim _ _
  subst hpClip
  let f : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u j y) 0
  let M : ℕ → ℝ := fun j =>
    ∫ y, f j y ∂volume.restrict (D.carrier ×ˢ Ioi b)
  let clipPath : ∀ j T (hT : b < T),
      PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T :=
    fun j T hT => Classical.choose (ExistsUnique.exists (hclipPaths j T hT))
  have hclipData j T (hT : b < T) :=
    Classical.choose_spec (ExistsUnique.exists (hclipPaths j T hT))
  let clipZ : ∀ j T (hT : b < T),
      PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun j T hT => Classical.choose (hclipData j T hT).2
  have hclipZ j T hT := Classical.choose_spec (hclipData j T hT).2
  let clipD : ∀ j T (hT : b < T),
      PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1 :=
    fun j T hT => Classical.choose (hclipZ j T hT)
  have hclipD j T hT := Classical.choose_spec (hclipZ j T hT)
  let clipU : ∀ j T (hT : b < T),
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun j T hT => Classical.choose (hclipD j T hT)
  have hclipU j T hT := Classical.choose_spec (hclipD j T hT)
  let clipG : ∀ j T (hT : b < T),
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n :=
    fun j T hT => Classical.choose (hclipU j T hT)
  have hclipG j T hT := Classical.choose_spec (hclipU j T hT)
  have hclipPayload j T hT := hclipG j T hT
  let rawU : ∀ j T (hT : b < T), PParabolic.Space n × ℝ → ℝ :=
    fun j T hT => energyFiniteRawScalar (clipU j T hT)
  let rawG : ∀ j T (hT : b < T), PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun j T hT => energyFiniteRawGradient (clipG j T hT)
  have hclipActual j T (hT : b < T) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        (clipPath j T hT) := by
    rcases hclipData j T hT with ⟨hclipSol, ⟨_z, _d, _U, _G, _hw, _hrep,
      _hidentity, hslice, _hrawBounds⟩⟩
    exact energy_finite_clipped_to_actual hn p D.geometry.1 D.geometry.2.2.1
      (a := a) hp hT ψ j (clipPath j T hT) hclipSol hslice
  have hclipPathEq j T (hT : b < T) : clipPath j T hT = paths j T hT :=
    hunique j T hT (clipPath j T hT) (hclipActual j T hT)
  have hrawHasEnergyOn j T (hT : b < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T
        (rawU j T hT) (rawG j T hT) := by
    rcases hclipPayload j T hT with ⟨hw, hrep, _hidentity, _hslice, _hrawBounds⟩
    exact energy_finite_raw_has_energy_on hn p D.geometry.1 D.geometry.2.2.1 hp
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - max s 0) 0)
      (clipPath j T hT) (clipZ j T hT) (clipD j T hT) hw
      (clipU j T hT) (clipG j T hT) hrep
  have hrawScalarEq j T (hT : b < T) :
      u j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)]
        rawU j T hT := by
    rcases hclipPayload j T hT with ⟨_hw, hrep, _hidentity, _hslice, _hrawBounds⟩
    have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => clipU j T hT (x, t) := by
      filter_upwards [hsections j T hT, hrep.2.2] with t h1 hrepSections
      have h2 := hrepSections.1
      have hpath : (paths j T hT).interior t = (clipPath j T hT).interior t := by
        rw [← hclipPathEq j T hT]
      have hpathAE : (paths j T hT).interior t =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (clipPath j T hT).interior t := by
        exact Filter.Eventually.of_forall fun x =>
          congrFun (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D.carrier =>
            (v : PParabolic.Space n → ℝ)) hpath) x
      exact h1.trans (hpathAE.trans h2.symm)
    exact energy_finite_aeeq_of_sections D.carrier D.geometry.2.2.1 (u j)
      (huMeas j) (clipU j T hT) hrep.1 hsec
  have hlocal (j : ℕ) :=
    PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local p
      D.carrier D.geometry.1 b b (u j) (fun T hT => rawU j T hT) (huMeas j)
      (fun T hT => hrawScalarEq j T hT)
      (fun T hT => ⟨rawG j T hT, hrawHasEnergyOn j T hT⟩)
  have hrawGradientEq j T (hT : b < T) :
      G j =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)]
        rawG j T hT := by
    have hpair := PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons
      p D.carrier D.geometry.1 b b (u j) (G j)
      (fun T hT => rawU j T hT) (fun T hT => rawG j T hT)
      (hlocal j).1 (hGcoh j) (fun T hT => hrawScalarEq j T hT)
      (fun T hT => hrawHasEnergyOn j T hT)
    exact hpair.1 T hT
  have hfIntegrable (j : ℕ) :
      Integrable (f j) (volume.restrict (D.carrier ×ˢ Ioi b)) := by
    exact energy_finite_source_integrable D.carrier a ha ψ (u j) hψm hψcompact
      hψbounds (huMeas j) (huBounds j) j
  have hfNonneg (j : ℕ) (y : PParabolic.Space n × ℝ) : 0 ≤ f j y := by
    dsimp [f]
    exact mul_nonneg (by positivity) (le_max_right _ _)
  have hfBound (j : ℕ) (y : PParabolic.Space n × ℝ) :
      f j y ≤ ((j + 1 : ℕ) : ℝ) * ψ y := by
    have hN : 0 ≤ ((j + 1 : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (huBounds j y).1) (hψbounds y).1) hN
  have hfSupport (j : ℕ) : tsupport (f j) ⊆ tsupport ψ := by
    apply closure_mono
    intro y hy
    change f j y ≠ 0 at hy
    change ψ y ≠ 0
    intro hψzero
    have hzero : f j y = 0 := by
      calc
        f j y = ((j + 1 : ℕ) : ℝ) * max ((0 : ℝ) - u j y) 0 := by
          simp [f, hψzero]
        _ = ((j + 1 : ℕ) : ℝ) * 0 := by
          rw [max_eq_right (sub_nonpos.mpr (huBounds j y).1)]
        _ = 0 := mul_zero _
    exact hy hzero
  have hMnonneg (j : ℕ) : 0 ≤ M j := by
    dsimp [M]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall (hfNonneg j))
  refine ⟨hp, paths, u, G, f, M, ?_⟩
  refine ⟨?_, rfl, rfl, ?_, hMnonneg, ?_⟩
  · exact ⟨hsolve, hunique, hcompat, hsections, huMeas, huBounds,
      hGcoh, henergyOn, huOutside⟩
  · intro j
    exact ⟨hfNonneg j, hfSupport j, hfBound j, hfIntegrable j⟩
  · intro j T hT
    rcases hclipPayload j T hT with ⟨_hw, _hrep, hidentity, _hslice, _hrawBounds⟩
    have hinit : clipPath j T hT
        (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 :=
      (hclipData j T hT).1.1
    have hbound := energy_finite_horizon_energy_bound p D.geometry.2.2.1 ha hT ψ j
      (clipPath j T hT) (clipU j T hT) (clipG j T hT) (u j) (G j)
      (f j) (rfl) hinit hidentity
      (hrawScalarEq j T hT) (hrawGradientEq j T hT) (huMeas j) (huBounds j)
      (hfIntegrable j) (M j) rfl (henergyOn j T hT) (hrawHasEnergyOn j T hT)
    simpa only [hclipPathEq j T hT] using hbound

end PParabolic.Obstacle.Penalty
end
