/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.Continuation
public import PParabolic.Obstacle.Penalty.FiniteEnergy

import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Capacity.Sufficiency.Penalization.PenaltyGlobalMass
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Existence.Rothe.Variational.EulerDual
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import PParabolic.Regularity.Singular.Reception.Flux.Identity

/-! Density measures and fixed-cutoff mass bounds for the supplied penalty family. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Obstacle.Penalty

private def densityRawScalar {n : ℕ} {b T : ℝ}
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  if ht : y.2 ∈ Ioo b T then U (y.1, ⟨y.2, ht.1, ht.2⟩) else 0

private def densityRawGradient {n : ℕ} {b T : ℝ}
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  if ht : y.2 ∈ Ioo b T then G (y.1, ⟨y.2, ht.1, ht.2⟩) else 0

private theorem density_joint_has_energy_on {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T : ℝ}
    (hp : PParabolic.IsEnergyExponent n p)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p hD hDb hp g path z d)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p hD hDb path z U G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
      (densityRawScalar U) (densityRawGradient G) := by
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
      have htime : (⟨t.val, ht.1, ht.2⟩ :
          PParabolic.FunctionSpaces.Evolution.Time b T) = t := Subtype.ext rfl
      rw [htime]
      rfl
    rw [hzSub]
    exact hzTime
  have hU : AEStronglyMeasurable (densityRawScalar U)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def,
          PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          densityRawScalar] using hrep.1)
  have hG : AEStronglyMeasurable (densityRawGradient G)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mpr (by
        simpa [Function.comp_def,
          PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime,
          densityRawGradient] using hrep.2.1)
  have hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((zSob t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => densityRawScalar U (x, t)) ∧
      ((zSob t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          volume.restrict D] (fun x => densityRawGradient G (x, t)) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
    filter_upwards [hw.2.2.1, hrep.2.2] with t hpath hsections
    have hval := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)
    have hpathFun :
        (fun x : PParabolic.Space n =>
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) x) =
        fun x => (PParabolic.FunctionSpaces.Evolution.HPath.interior path t :
          PParabolic.Space n → ℝ) x :=
      congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D =>
        (f : PParabolic.Space n → ℝ)) hpath
    have ht : (t.val : ℝ) ∈ Ioo b T := ⟨t.property.1, t.property.2⟩
    have htime : (⟨t.val, ht.1, ht.2⟩ :
        PParabolic.FunctionSpaces.Evolution.Time b T) = t := Subtype.ext rfl
    refine ⟨?_, ?_⟩
    · filter_upwards [hsections.1, hval] with x hU hscalar
      simp only [zSob, dif_pos ht, htime, densityRawScalar]
      change ((z t).toClass.val.fst : PParabolic.Space n → ℝ) x = _
      exact hscalar.symm.trans ((congrFun hpathFun x).trans hU.symm)
    · filter_upwards [hsections.2] with x hG
      simp only [zSob, dif_pos ht, htime, densityRawGradient]
      change ((z t).toClass.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
      exact hG.symm
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
    hD hDb zSob hzSob hU hG hshare

private theorem density_finite_weak_identity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T a : ℝ}
    (hT : b < T) (hp : PParabolic.IsEnergyExponent n p)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × ℝ → ℝ) (j : ℕ)
    (hsolve : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
      hn p hD hDb hp hT 0
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) path)
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior path t))
    (huBounds : ∀ y, 0 ≤ u y ∧ u y ≤ a)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (hfdef : f = fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u y) 0) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  classical
  rcases hsolve with ⟨_hinit, z, d, hw⟩
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0
  let zSob : ℝ → PParabolic.Sobolev p hD := fun t =>
    if ht : t ∈ Ioo b T then
      PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD
        (z ⟨t, ht.1, ht.2⟩).toClass
    else 0
  obtain ⟨U, G₀, hrep, hUmem, hGmem⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives path z hw.1
  let rawU := densityRawScalar U
  let rawG := densityRawGradient G₀
  have hrawEnergy := density_joint_has_energy_on hn p hD hDb hp g path z d hw U G₀ hrep
  have hrawUmeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        rawU (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa [rawU, densityRawScalar] using hUmem.aestronglyMeasurable
  have huST : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        u (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have huCylinder : AEStronglyMeasurable u
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      henergy.value_memLp.aestronglyMeasurable
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at huCylinder
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp huCylinder
  have hsectionU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u (x, t.val) = rawU (x, t.val) := by
    filter_upwards [hsections, hrep.2.2] with t hu hrepU
    filter_upwards [hu, hrepU.1] with x hux hUx
    have hraw : rawU (x, t.val) = U (x, t) := by
      simp [rawU, densityRawScalar]
    exact hux.trans (hUx.symm.trans hraw.symm)
  have hUeqST :
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        u (y.1, y.2.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => rawU (y.1, y.2.val) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      huST hrawUmeas hsectionU
  have hUeq : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] rawU :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => u y = rawU y)).mp hUeqST
  have hrawUenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u rawG :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      hrawEnergy hUeq.symm EventuallyEq.rfl
  have hGdiff : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] rawG := by
    have h := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique
      p hD hD u G rawG henergy hrawUenergy).1
    simpa only [inter_self, max_self, min_self] using h
  have hGdiffST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      G (y.1, y.2.val) = rawG (y.1, y.2.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => G y = rawG y)).mpr hGdiff
  have hGsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hGdiffST
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior path t) ∧
      (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsections, hGsections, hrep.2.2] with t hu hG hrepT
    refine ⟨hu, ?_⟩
    filter_upwards [hG, hrepT.2] with x hx hG₀
    have ht : (⟨t.val, t.property.1, t.property.2⟩ :
        PParabolic.FunctionSpaces.Evolution.Time b T) = t := Subtype.ext rfl
    change G (x, t.val) = _ at hx
    change G₀ (x, t) = _ at hG₀
    have hraw : rawG (x, t.val) = G₀ (x, t) := by
      simp [rawG, densityRawGradient, ht]
    exact hx.trans (hraw.trans hG₀)
  have hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    simpa [PParabolic.IsEnergyExponent] using hp
  let zTimeSob : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p hD hDb hp path
      zTimeSob d :=
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.toFullEnergyWitness
      hp' hw
  let fPath : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => ((j + 1 : ℕ) : ℝ) *
      max (ψ (y.1, y.2.val) - U y) 0
  rcases hw with ⟨_hz, _hd, _hvalue, _hderivative, hequation⟩
  have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
      hn p hD hDb hp fPath zTimeSob d := by
    filter_upwards [hequation, hrep.2.2] with t heq hsectionsT
    intro v
    have hsource : (fun x => fPath (x, t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((j + 1 : ℕ) : ℝ) *
          max (ψ (x, (t : ℝ)) -
            (PParabolic.FunctionSpaces.Evolution.HPath.interior path t :
              PParabolic.Space n → ℝ) x) 0 := by
      filter_upwards [hsectionsT.1] with x hx
      simp only [fPath]
      rw [hx]
    have hsourceV : (fun x => fPath (x, t)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((j + 1 : ℕ) : ℝ) *
          max (ψ (x, (t : ℝ)) -
            (PParabolic.FunctionSpaces.Evolution.HPath.interior path t :
              PParabolic.Space n → ℝ) x) 0 := by
      filter_upwards [hsectionsT.1] with x hx
      simp only [fPath]
      rw [hx]
    have hload :
        (∫ x, fPath (x, t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            hp' v) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, ((j + 1 : ℕ) : ℝ) *
          max (ψ (x, (t : ℝ)) -
            (PParabolic.FunctionSpaces.Evolution.HPath.interior path t :
              PParabolic.Space n → ℝ) x) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            hp' v) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      exact hsourceV.mono fun x hx => congrArg
        (fun s => s * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          hp' v) x) hx
    rw [hload]
    simpa only [zTimeSob,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using heq v
  have hN : 0 ≤ ((j + 1 : ℕ) : ℝ) := by positivity
  have hUeqU : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      u (y.1, y.2.val) = U y := by
    filter_upwards [hUeqST] with y hy
    have hraw : rawU (y.1, y.2.val) = U y := by
      simp [rawU, densityRawScalar]
    exact hy.trans hraw
  have hUbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ U y ∧ U y ≤ a := by
    filter_upwards [hUeqU] with y hy
    rw [← hy]
    exact huBounds (y.1, y.2.val)
  have hψTmeas : Measurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hfPathMeas : AEStronglyMeasurable fPath
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp only [fPath]
    exact aestronglyMeasurable_const.mul
      (((hψTmeas.aemeasurable.sub hUmem.aemeasurable).max
        aemeasurable_const).aestronglyMeasurable)
  have hfPathBound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      |fPath y| ≤ ((j + 1 : ℕ) : ℝ) * a := by
    filter_upwards [hUbound] with y hy
    dsimp only [fPath]
    rw [abs_of_nonneg (mul_nonneg (by positivity) (le_max_right _ _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le
    · exact (sub_le_self _ hy.1).trans (hψbounds (y.1, y.2.val)).2
    · exact (hψbounds (y.1, y.2.val)).1.trans
        (hψbounds (y.1, y.2.val)).2
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hfPath : MemLp fPath ⊤
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    exact MemLp.of_bound hfPathMeas (((j + 1 : ℕ) : ℝ) * a) hfPathBound
  intro φ
  have hfinite := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation
    hn p hD hDb hp' hT path zTimeSob d hfull fPath hfPath hforced u G henergy hshare φ
  have hsource : fPath =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => f (y.1, y.2.val) := by
    filter_upwards [hUeqU] with y hy
    simp only [fPath, hfdef]
    rw [hy]
  have hfinite' :
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val
          (y.1, y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        f (y.1, y.2.val) * φ.val (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          fPath y * φ.val (y.1, y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using hfinite
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsource] with y hy
        rw [hy]
  calc
    _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val
          (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
        D b T (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ)).symm
    _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        f (y.1, y.2.val) * φ.val (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hfinite'
    _ = ∫ y, f y * φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
        D b T (fun y => f y * φ.val y)

/-- (manuscript, `lem:penalty`; `subsec:penalization`): for the fixed energy-finite penalty family,
the literal residual densities define finite regular measures on the continuation, supported in
`tsupport ψ`, with their actual masses and the full signed smooth-test equation. -/
theorem exists_penalty_density_measures {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b a : ℝ) (hp : PParabolic.IsEnergyExponent n p)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Ioi b)
    (paths : ∀ _j T, b < T → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : ℕ → PParabolic.Space n × ℝ → ℝ) (M : ℕ → ℝ)
    (hsolve : ∀ j T (hT : b < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        (paths j T hT))
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (huMeas : ∀ j, AEStronglyMeasurable (u j)
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (huBounds : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a)
    (hGcoh : ∀ j,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Ioi b) (u j) (G j))
    (henergyOn : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T (u j) (G j))
    (hfdef : f = fun j y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u j y) 0)
    (hMdef : M = fun j => ∫ y, f j y ∂volume.restrict (D.carrier ×ˢ Ioi b))
    (hfprops : ∀ j, (∀ y, 0 ≤ f j y) ∧ tsupport (f j) ⊆ tsupport ψ ∧
      (∀ y, f j y ≤ ((j + 1 : ℕ) : ℝ) * ψ y) ∧
      Integrable (f j) (volume.restrict (D.carrier ×ˢ Ioi b))) :
    ∀ j, let Ω := PParabolic.GeneralReference.continuation D b
      let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun y => ENNReal.ofReal (f j y)))
      ν Set.univ < ⊤ ∧ IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧
      ν Set.univ = ENNReal.ofReal (M j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ y in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y) =
          ∫ z : Ω, φ.val z.val ∂ν) := by
  classical
  intro j
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.GeneralReference.continuation D b
  let K : Set (PParabolic.Space n × ℝ) := tsupport ψ
  have hΩ : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hK : IsCompact K := hψcompact
  have hKΩ : K ⊆ Ω := by
    intro y hy
    change y.1 ∈ D.carrier ∧ b < y.2
    exact hψsupport hy
  have hmeasure := PParabolic.Capacity.Internal.supported_density_measure_properties Ω hΩ K hK hKΩ (f j)
    (hfprops j).2.2.2 (fun y => (hfprops j).1 y) (hfprops j).2.1
  rcases hmeasure with ⟨hfinite, hlocal, hregular, hsupport, hmass, hpair⟩
  refine ⟨hfinite, hlocal, hregular, hsupport, ?_, ?_⟩
  · simpa [Ω, PParabolic.GeneralReference.continuation, hMdef] using hmass
  · intro φ
    have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
      (huMeas j) (hGcoh j)
    have hWeakInt :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand
        hΩ hraw φ
    let Kφ : Set (PParabolic.Space n × ℝ) := tsupport φ.val
    let Q : Set (PParabolic.Space n × ℝ) :=
      PParabolic.spaceTimeCylinder D.carrier b (max b (sSup (Prod.snd '' Kφ)) + 1)
    let T : ℝ := max b (sSup (Prod.snd '' Kφ)) + 1
    have hKφ : IsCompact Kφ := φ.property.2.1.isCompact
    have hS : IsCompact (Prod.snd '' Kφ) := hKφ.image continuous_snd
    have hbT : b < T := by
      dsimp [T]
      linarith [le_max_left b (sSup (Prod.snd '' Kφ))]
    have htime (y : PParabolic.Space n × ℝ) (hy : y ∈ Kφ) : y.2 < T := by
      have hyS : y.2 ∈ Prod.snd '' Kφ := ⟨y, hy, rfl⟩
      have hySup : y.2 ≤ sSup (Prod.snd '' Kφ) := le_csSup hS.bddAbove hyS
      dsimp [T]
      linarith [le_max_right b (sSup (Prod.snd '' Kφ))]
    have hφQ : Kφ ⊆ Q := by
      intro y hy
      have hyΩ := φ.property.2.2 hy
      change y.1 ∈ D.carrier ∧ b < y.2 at hyΩ
      exact ⟨hyΩ.1, hyΩ.2, htime y hy⟩
    let φQ : PParabolic.Analysis.smoothTestSubmodule Q :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφQ⟩
    have hfiniteEq := density_finite_weak_identity hn p D.geometry.1 D.geometry.2.2.1
      hbT hp ψ hψm hψbounds (paths j T hbT) (u j) (G j) (f j) j
      (hsolve j T hbT) (hsections j T hbT) (huBounds j) (henergyOn j T hbT)
      (congrFun hfdef j) φQ
    have hQΩ : Q ⊆ Ω := by
      intro y hy
      exact ⟨hy.1, hy.2.1⟩
    have hweakzero (y : PParabolic.Space n × ℝ) (hy : y ∉ Q) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p (u j) (G j) φ.val (fun h => hy (hφQ h))
    have hforcezero (y : PParabolic.Space n × ℝ) (hy : y ∉ Q) :
        f j y * φ.val y = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφQ h)), mul_zero]
    have hweakGlobal :
        (∫ y in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y) =
          ∫ y in Q,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y := by
      calc
        _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y :=
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => hweakzero y (fun h => hy (hQΩ h)))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hweakzero).symm
    have hforceGlobal :
        (∫ y in Ω, f j y * φ.val y) = ∫ y in Q, f j y * φ.val y := by
      calc
        _ = ∫ y, f j y * φ.val y :=
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => hforcezero y (fun h => hy (hQΩ h)))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hforcezero).symm
    have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict Q := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hweakEq :
        (∫ y in Ω,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y) =
          ∫ y in Ω, f j y * φ.val y := by
      calc
        _ = ∫ y in Q,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val y :=
          hweakGlobal
        _ = ∫ y in Q, f j y * φ.val y := by
          simpa only [φQ, Q, hCM] using hfiniteEq
        _ = ∫ y in Ω, f j y * φ.val y := hforceGlobal.symm
    obtain ⟨hφν, hνφ⟩ := hpair φ
    refine ⟨hWeakInt, hφν, ?_⟩
    exact hweakEq.trans hνφ.symm

private theorem fixed_horizon_integral_eq {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) {b T : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (volume.restrict (D ×ˢ Ioi b)))
    (hfsupport : tsupport f ⊆ PParabolic.spaceTimeCylinder D b T) :
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      f (y.1, y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      f (y.1, y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, f y ∂volume.restrict (D ×ˢ Ioi b) := by
  let Q := PParabolic.spaceTimeCylinder D b T
  let Ω := D ×ˢ Ioi b
  let st := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  have hQΩ : Q ⊆ Ω := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hQvol : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfQ : Integrable f (volume.restrict Q) :=
    hf.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have hfST : Integrable (fun y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1, y.2.val)) st := by
    apply memLp_one_iff_integrable.mp
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (q := 1) (f := f)).mpr
    rw [hQvol]
    exact memLp_one_iff_integrable.mpr hfQ
  have hQmeas : MeasurableSet Q := (hD.prod isOpen_Ioo).measurableSet
  have hΩmeas : MeasurableSet Ω := (hD.prod isOpen_Ioi).measurableSet
  have hind : Q.indicator f = Ω.indicator f := by
    funext y
    by_cases hyQ : y ∈ Q
    · have hyΩ : y ∈ Ω := hQΩ hyQ
      simp [hyQ, hyΩ]
    · by_cases hyΩ : y ∈ Ω
      · have hyf : y ∉ tsupport f := fun hyf => hyQ (hfsupport hyf)
        have hzero := image_eq_zero_of_notMem_tsupport hyf
        simpa [hyQ, hyΩ] using hzero.symm
      · have hyf : y ∉ tsupport f := fun hyf => hyQ (hfsupport hyf)
        simp [hyQ, hyΩ]
  refine ⟨hfST, ?_⟩
  calc
    _ = ∫ y, f y ∂volume.restrict Q := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure,
        hQvol]
    _ = ∫ y, Q.indicator f y ∂volume := (integral_indicator hQmeas).symm
    _ = ∫ y, Ω.indicator f y ∂volume := by rw [hind]
    _ = ∫ y, f y ∂volume.restrict Ω := integral_indicator hΩmeas

private theorem fixed_cutoff_absorption (p : PParabolic.Exponent)
    (a M E C F : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hEbound : E ≤ a * M)
    (hF : |F| ≤ C * E ^ ((p.val - 1) / p.val)) :
    |F| ≤ M / 2 +
      (((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val) *
        (C * a ^ ((p.val - 1) / p.val)) ^ p.val := by
  let α : ℝ := (p.val - 1) / p.val
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hpair : p.conjugate.HolderConjugate p.val :=
    (Real.HolderConjugate.conjExponent p.one_lt).symm
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
    p.conjugate p.val (1 / 2) (M ^ α) (C * a ^ α) hpair hε
    (Real.rpow_nonneg hM α) (mul_nonneg hC (Real.rpow_nonneg ha α))
  have hαpair : α * p.conjugate = 1 := by
    dsimp [α]
    rw [PParabolic.Exponent.conjugate]
    field_simp [sub_ne_zero.mpr p.one_lt.ne']
    exact mul_inv_cancel₀ p.pos.ne'
  have hx : (M ^ α) ^ p.conjugate = M := by
    rw [← Real.rpow_mul hM, hαpair, Real.rpow_one]
  have hprod : C * (a * M) ^ α = M ^ α * (C * a ^ α) := by
    rw [Real.mul_rpow ha hM]
    ring
  have hflux : C * E ^ α ≤ C * (a * M) ^ α := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow hE hEbound hα
  calc
    |F| ≤ C * E ^ α := hF
    _ ≤ C * (a * M) ^ α := hflux
    _ = M ^ α * (C * a ^ α) := hprod
    _ ≤ (1 / 2 : ℝ) * (M ^ α) ^ p.conjugate +
        (((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val) *
          (C * a ^ α) ^ p.val := by
      have hcoef : p.conjugate * (1 / 2 : ℝ) = p.conjugate / 2 := by ring
      rw [hcoef] at hy
      exact hy
    _ = M / 2 +
        (((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val) *
          (C * a ^ α) ^ p.val := by rw [hx]; ring

private theorem fixed_aeeq_of_sections {n : ℕ} {b T : ℝ}
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hU : AEStronglyMeasurable U
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U (x, t)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      u (y.1, y.2.val) = U y := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let st := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let uST : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => u (y.1, y.2.val)
  have huST : AEStronglyMeasurable uST st := PParabolic.Equation.Internal.aestronglyMeasurable_on_time_of_aestronglyMeasurable_on_ray D u hu
  have hsections' : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u (x, t.val) = U (x, t) := hsections
  have huSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
    huST.ae_eq_mk
  have hUSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
    hU.ae_eq_mk
  have hmkSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (huST.mk uST) (x, t) = (hU.mk U) (x, t) := by
    filter_upwards [hsections', huSections, hUSections] with t ht hu hraw
    filter_upwards [ht, hu, hraw] with x hEq hxU hxRaw
    exact hxU.symm.trans (hEq.trans hxRaw)
  have hmk : huST.mk uST =ᵐ[st] hU.mk U := by
    have hm : MeasurableSet {y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T |
        (huST.mk uST) y = (hU.mk U) y} :=
      measurableSet_eq_fun huST.stronglyMeasurable_mk.measurable
        hU.stronglyMeasurable_mk.measurable
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmkSections)
  filter_upwards [huST.ae_eq_mk, hmk, hU.ae_eq_mk] with y hu hEq hraw
  exact hu.trans (hEq.trans hraw.symm)

private theorem fixed_path_energy_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpEnergy : PParabolic.IsEnergyExponent n p)
    {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T a : ℝ}
    (ha : 0 ≤ a) (hT : b < T) (j : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.Space n × ℝ → ℝ)
    (huMeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (huBounds : ∀ y, 0 ≤ u y ∧ u y ≤ a)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (path.interior t : PParabolic.Space n → ℝ) x)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfdef : f = fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u y) 0)
    (hf : Integrable f (volume.restrict (D ×ˢ Ioi b)))
    (hfsupport : tsupport f ⊆ PParabolic.spaceTimeCylinder D b T)
    (M : ℝ) (hM : M = ∫ y, f y ∂volume.restrict (D ×ˢ Ioi b))
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hpEnergy hT 0
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) path) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb,
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
    ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hD hDb
        hpEnergy
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) path z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p hD hDb path z U G ∧
      MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        u (y.1, y.2.val) = U y) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        0 ≤ U y ∧ U y ≤ a) ∧
      (∫ y, ‖G y‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ a * M := by
  classical
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  let gActual : PParabolic.Space n →
      PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψ (x, (t : ℝ)) - s) 0
  have hsol' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hpEnergy hT 0 gActual path := by
    simpa only [gActual, N] using hsol
  rcases hsol' with ⟨hinit, z, d, hw⟩
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := hpEnergy
  have hpathBounds : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (path.interior t : PParabolic.Space n → ℝ) x ∧
          (path.interior t : PParabolic.Space n → ℝ) x ≤ a := by
    filter_upwards [hsections] with t ht
    filter_upwards [ht] with x hx
    rw [← hx]
    exact huBounds (x, t.val)
  obtain ⟨U, G, hrep, hUmem, hG⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives
      path z hw.1
  have hsectionU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U (x, t) := by
    filter_upwards [hsections, hrep.2.2] with t hu hrepT
    exact hu.trans hrepT.1.symm
  have hEqU : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      u (y.1, y.2.val) = U y :=
    fixed_aeeq_of_sections D hDb u huMeas U hUmem.aestronglyMeasurable hsectionU
  have hUbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ U y ∧ U y ≤ a := by
    filter_upwards [hEqU] with y hy
    rw [← hy]
    exact huBounds (y.1, y.2.val)
  let fPath : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => N * max (ψ (y.1, y.2.val) - U y) 0
  have hfPathEq : fPath =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => f (y.1, y.2.val) := by
    filter_upwards [hEqU] with y hy
    simp only [fPath, hfdef, N]
    rw [hy]
  have hfiniteIntegral := fixed_horizon_integral_eq D hD f hf hfsupport
  have hfPathInt : Integrable fPath
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hfiniteIntegral.1.congr hfPathEq.symm
  have hMassPath :
      (∫ y, fPath y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = M := by
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          f (y.1, y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_congr_ae hfPathEq
      _ = ∫ y, f y ∂volume.restrict (D ×ˢ Ioi b) := hfiniteIntegral.2
      _ = M := hM.symm
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let ψT : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun x t => ψ (x, (t : ℝ))
  let gClip : PParabolic.Space n →
      PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
    fun x t s => N * max (ψT x t - max s 0) 0
  have hψTmeas : Measurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTbounds : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ψ (y.1, (y.2 : ℝ)) ∧ ψ (y.1, (y.2 : ℝ)) ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hclipWitness : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p hD hDb hpLower gClip path z d := by
    rcases hw with ⟨hz, hd, hvalue, hderiv, hequation⟩
    refine ⟨hz, hd, hvalue, hderiv, ?_⟩
    filter_upwards [hequation, hpathBounds] with t heq ht
    intro v
    have hload :
        (∫ x, gClip x t (path.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpLower v) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, gActual x t (path.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpLower v) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      simp only [gClip, gActual, ψT, N]
      rw [max_eq_left hx.1]
    rw [hload]
    exact heq v
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T
      (N * a) gClip := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        exact (measurable_const.mul
          ((hψTmeas.sub measurable_const).max measurable_const)).nullMeasurable
      · exact Filter.Eventually.of_forall fun y =>
          continuous_const.mul
            ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const)
    · filter_upwards [hψTbounds] with y hy
      constructor
      · intro s
        have hnonneg : 0 ≤ max (ψT y.1 y.2 - max s 0) 0 := le_max_right _ _
        have hupper : max (ψT y.1 y.2 - max s 0) 0 ≤ a :=
          max_le ((sub_le_self _ (le_max_right s 0)).trans hy.2) ha
        rw [abs_of_nonneg (mul_nonneg hN hnonneg)]
        exact mul_le_mul_of_nonneg_left hupper hN
      · intro s t hst
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) hN
  have henergyId := hclipWitness.has_energy_identity hpLower hT hreaction hrep hUmem hG
  have hUnorm : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      ‖U y‖ ≤ a := by
    filter_upwards [hUbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  have hworkInt : Integrable (fun y => fPath y * U y)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hfPathInt.mul_bdd hUmem.aestronglyMeasurable hUnorm
  have hworkAE : (fun y => gClip y.1 y.2 (U y) * U y) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => fPath y * U y := by
    filter_upwards [hUbound] with y hy
    simp only [gClip, fPath, ψT, N]
    rw [max_eq_left hy.1]
  have hworkInt' : Integrable (fun y => gClip y.1 y.2 (U y) * U y)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hworkInt.congr hworkAE.symm
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let st := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let E : ℝ := ∫ y, ‖G y‖ ^ p.val ∂st
  have hgradInt : Integrable (fun y => ‖G y‖ ^ p.val) st := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hGradIter :
      (∫ τ, ∫ x, ‖G (x, τ)‖ ^ p.val ∂μ ∂ν) = E := by
    dsimp [E, st, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,
      PParabolic.FunctionSpaces.spatialMeasure]
    exact (integral_prod_symm _ hgradInt).symm
  have hWorkIter :
      (∫ τ, ∫ x, gClip x τ (U (x, τ)) * U (x, τ) ∂μ ∂ν) =
        ∫ y, fPath y * U y ∂st := by
    calc
      _ = ∫ y, gClip y.1 y.2 (U y) * U y ∂st :=
        (integral_prod_symm _ hworkInt').symm
      _ = ∫ y, fPath y * U y ∂st := integral_congr_ae hworkAE
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Evolution.initialTime hT)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = ν := by
    have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
        (PParabolic.FunctionSpaces.Evolution.initialTime hT)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = Set.univ := by
      ext τ
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
        Set.mem_ofPred_eq, Set.mem_univ,
        PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,
        PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨τ.property.1, τ.property.2.le⟩
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    rw [hset, Measure.restrict_univ]
  have hEid := henergyId
    (PParabolic.FunctionSpaces.Evolution.initialTime hT)
    (PParabolic.FunctionSpaces.Evolution.terminalTime hT) hT.le
  rw [hinit] at hEid
  norm_num at hEid
  rw [hfull, hGradIter, hWorkIter] at hEid
  have hworkBound : ∫ y, fPath y * U y ∂st ≤
      a * (∫ y, fPath y ∂st) := by
    calc
      _ ≤ ∫ y, a * fPath y ∂st := by
        apply integral_mono_ae hworkInt (hfPathInt.const_mul a)
        filter_upwards [hUbound] with y hy
        have hfp0 : 0 ≤ fPath y := mul_nonneg hN (le_max_right _ _)
        calc
          fPath y * U y ≤ fPath y * a := mul_le_mul_of_nonneg_left hy.2 hfp0
          _ = a * fPath y := by ring
      _ = a * (∫ y, fPath y ∂st) := by rw [integral_const_mul]
  rw [hMassPath] at hworkBound
  have hterminal : 0 ≤
      ‖path (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 := by
    positivity
  have hEbound : E ≤ a * M := by
    linarith
  refine ⟨z, d, U, G, hw, hrep, hUmem, hEqU, hG, hUbound, hEbound⟩

private theorem fixed_cutoff_estimate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpEnergy : PParabolic.IsEnergyExponent n p)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b T a : ℝ} (ha : 0 ≤ a) (hT : b < T)
    (j : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.Space n × ℝ → ℝ)
    (huMeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (huBounds : ∀ y, 0 ≤ u y ∧ u y ≤ a)
    (path : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (path.interior t : PParabolic.Space n → ℝ) x)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hfdef : f = fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u y) 0)
    (hf : Integrable f (volume.restrict (D ×ˢ Ioi b)))
    (hfsupport : tsupport f ⊆ PParabolic.spaceTimeCylinder D b T)
    (hfsupportψ : tsupport f ⊆ tsupport ψ)
    (M : ℝ) (hM : M = ∫ y, f y ∂volume.restrict (D ×ˢ Ioi b))
    (hMnonneg : 0 ≤ M)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hpEnergy hT 0
      (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0) path)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ D)
    (hξ01 : ∀ x, ξ x ∈ Icc 0 1)
    (hξsource : ∀ y ∈ tsupport ψ, ξ y.1 = 1)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo b T)
    (hθ01 : ∀ t, θ t ∈ Icc 0 1)
    (hθsource : ∀ y ∈ tsupport ψ, θ y.2 = 1) :
    M ≤ a * (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        |ξ y.1 * deriv θ y.2.val|
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        ‖θ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ^ (1 / p.val) *
        (a * M) ^ ((p.val - 1) / p.val) := by
  classical
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  let N : ℝ := ((j + 1 : ℕ) : ℝ)
  have hfN : f = fun y => N * max (ψ y - u y) 0 := by
    simpa [N] using hfdef
  have hpathData := fixed_path_energy_bound hn p hpEnergy hD hDb ha hT j ψ hψm
    hψbounds u huMeas huBounds path hsections f hfN hf hfsupport M hM hsol
  obtain ⟨z, d, U, G, hw, hrep, hUmem, hEqU, hG, hUbound, hEbound⟩ := hpathData
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := hpEnergy
  let fPath : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => N * max (ψ (y.1, y.2.val) - U y) 0
  have hfPathEq : fPath =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => f (y.1, y.2.val) := by
    filter_upwards [hEqU] with y hy
    simp only [fPath, hfN, N]
    rw [hy]
  have hfiniteIntegral := fixed_horizon_integral_eq D hD f hf hfsupport
  have hMassPath :
      (∫ y, fPath y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = M := by
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          f (y.1, y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_congr_ae hfPathEq
      _ = ∫ y, f y ∂volume.restrict (D ×ˢ Ioi b) := hfiniteIntegral.2
      _ = M := hM.symm
  let zSob : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p hD hDb hpLower path zSob d :=
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.toFullEnergyWitness
      hpLower hw
  rcases hw with ⟨hz, hd, hvalue, hderiv, hequation⟩
  have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
      hn p hD hDb hpLower fPath zSob d := by
    filter_upwards [hequation, hrep.2.2] with t heq hsectionsT
    intro v
    have hsource : (fun x => fPath (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => N * max (ψ (x, t.val) - (path.interior t : PParabolic.Space n → ℝ) x) 0 := by
      filter_upwards [hsectionsT.1] with x hx
      simp only [fPath, N]
      rw [hx]
    have hload :
        (∫ x, fPath (x, t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpLower v) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, N * max (ψ (x, t.val) - (path.interior t :
          PParabolic.Space n → ℝ) x) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpLower v) x
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      exact hsource.mono fun x hx => congrArg
        (fun s => s * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          hpLower v) x) hx
    rw [hload]
    simpa only [zSob,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using heq v
  have hψTmeas : Measurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTbounds : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ψ (y.1, (y.2 : ℝ)) ∧ ψ (y.1, (y.2 : ℝ)) ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hfPathMeas : AEStronglyMeasurable fPath
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp [fPath]
    exact aestronglyMeasurable_const.mul
      (((hψTmeas.aemeasurable.sub hUmem.aemeasurable).max
        aemeasurable_const).aestronglyMeasurable)
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hfPathBound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      |fPath y| ≤ N * a := by
    filter_upwards [hUbound, hψTbounds] with y hy hψy
    dsimp only [fPath]
    rw [abs_of_nonneg (mul_nonneg hN0 (le_max_right _ _))]
    apply mul_le_mul_of_nonneg_left _ hN0
    apply max_le
    · exact sub_le_iff_le_add.mpr (hψy.2.trans (le_add_of_nonneg_right hy.1))
    · exact ha
  have hGshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (z t).gradientLp := by
    filter_upwards [hrep.2.2] with t hrepT
    exact hrepT.2
  have hUshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        path.interior t := by
    filter_upwards [hrep.2.2] with t hrepT
    exact hrepT.1
  let hsourceId := PParabolic.Regularity.Internal.Reception.Singular.forced_separable_test_identity
    hpLower (N * a) hfull hforced hUmem.aestronglyMeasurable hUshare hfPathMeas
    hfPathBound hG hGshare
    ξ θ hξ hcξ hsξ hθ hcθ hsθ
  let temp : ℝ := ∫ y, U y * ξ y.1 * deriv θ y.2.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let flux : ℝ := ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1) * θ y.2.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  have hMassIdentity : M = -temp + flux := by
    calc
      M = ∫ y, fPath y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        hMassPath.symm
      _ = ∫ y, fPath y * ξ y.1 * θ y.2.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        symm
        apply integral_congr_ae
        filter_upwards [hfPathEq] with y hy
        by_cases hyψ : (y.1, y.2.val) ∈ tsupport ψ
        · rw [hξsource (y.1, y.2.val) hyψ,
            hθsource (y.1, y.2.val) hyψ]
          ring
        · have hzero : f (y.1, y.2.val) = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            exact fun hmem => hyψ (hfsupportψ hmem)
          rw [hy, hzero]
          simp
      _ = -temp + flux := hsourceId.2.2
  let timeTest : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => ξ y.1 * deriv θ y.2.val
  let test : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n := fun y => θ y.2.val •
        PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1
  let A : ℝ := ∫ y, |timeTest y|
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let C : ℝ := (∫ y, ‖test y‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ^ (1 / p.val)
  let α : ℝ := (p.val - 1) / p.val
  let E : ℝ := ∫ y, ‖G y‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg fun y => abs_nonneg _
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) _
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have htempBound : |temp| ≤ a * A := by
    have htempAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        |U y * ξ y.1 * deriv θ y.2.val| ≤ a * |timeTest y| := by
      filter_upwards [hUbound] with y hy
      have hUy : |U y| ≤ a := by
        rw [abs_of_nonneg hy.1]
        exact hy.2
      dsimp only [timeTest]
      rw [abs_mul, abs_mul]
      calc
        |U y| * |ξ y.1| * |deriv θ y.2.val| ≤
            a * |ξ y.1| * |deriv θ y.2.val| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hUy (abs_nonneg _)) (abs_nonneg _)
        _ = a * |ξ y.1 * deriv θ y.2.val| := by rw [abs_mul]; ring
    let w : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
      fun y => a * |timeTest y|
    have hwcont : Continuous w := by
      dsimp only [w, timeTest]
      exact continuous_const.mul
        (((hξ.continuous.comp continuous_fst).mul
          ((hθ.continuous_deriv (by norm_num)).comp
            (continuous_subtype_val.comp continuous_snd))).abs)
    have hwmeas : AEStronglyMeasurable w
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      hwcont.aestronglyMeasurable
    obtain ⟨Kderiv, hKderiv⟩ :=
      (hθ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
        hcθ.deriv.norm
    have hderivBound (t : ℝ) : |deriv θ t| ≤ Kderiv := by
      simpa only [Real.norm_eq_abs] using hKderiv (Set.mem_range_self t)
    have hwbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        ‖w y‖ ≤ a * Kderiv := by
      filter_upwards with y
      dsimp only [w, timeTest]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (abs_nonneg _)), abs_mul,
        abs_of_nonneg (hξ01 y.1).1]
      calc
        a * (ξ y.1 * |deriv θ y.2.val|) ≤
            a * (1 * |deriv θ y.2.val|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hξ01 y.1).2 (abs_nonneg _)) ha
        _ ≤ a * (1 * Kderiv) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hderivBound y.2.val) zero_le_one) ha
        _ = a * Kderiv := by ring
    have hwint : Integrable w
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      (MemLp.of_bound hwmeas (a * Kderiv) hwbound :
        MemLp w 1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)).integrable le_rfl
    calc
      |temp| ≤ ∫ y, |U y * ξ y.1 * deriv θ y.2.val|
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        abs_integral_le_integral_abs
      _ ≤ ∫ y, w y
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_mono_ae hsourceId.1.norm hwint
        filter_upwards [htempAE] with y hy
        exact hy
      _ = a * A := by rw [integral_const_mul]
  let hgradCont :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hξ.of_le (by norm_num))
  have hgradCompact :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcξ
  obtain ⟨Kgrad, hKgrad⟩ :=
    hgradCont.norm.bddAbove_range_of_hasCompactSupport hgradCompact.norm
  have htestMeas : AEStronglyMeasurable test
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp only [test]
    exact ((hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul
      (hgradCont.comp continuous_fst)).aestronglyMeasurable
  have htestBound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      ‖test y‖ ≤ Kgrad := by
    filter_upwards with y
    dsimp only [test]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |θ y.2.val| * ‖PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ≤
          1 * Kgrad :=
        mul_le_mul
          (abs_le.mpr (by
            constructor
            · linarith [(hθ01 y.2.val).1]
            · exact (hθ01 y.2.val).2))
          (hKgrad (Set.mem_range_self y.1))
          (norm_nonneg _)
          (by norm_num)
      _ = Kgrad := one_mul _
  have htestLp : MemLp test p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound htestMeas Kgrad htestBound
  let Gp := hG.toLp G
  let testLp := htestLp.toLp test
  have hfluxTerm :
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (test y)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = flux := by
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [test, flux]
    rw [real_inner_smul_right]
    ring
  have hfluxLpEq :
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gp y)) (testLp y)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = flux := by
    calc
      _ = ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (test y)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp, htestLp.coeFn_toLp] with y hGy hty
        rw [hGy, hty]
      _ = flux := hfluxTerm
  have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hGradNorm : ‖Gp‖ ^ (p.val - 1) = E ^ α := by
    dsimp only [Gp, E, α]
    rw [Lp.norm_toLp,
      hG.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top,
      PParabolic.Exponent.q_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hE0 _),
      ← Real.rpow_mul hE0]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hTestNorm : ‖testLp‖ = C := by
    dsimp only [testLp, C]
    rw [Lp.norm_toLp,
      htestLp.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top,
      PParabolic.Exponent.q_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) _)]
    congr 1
    simp [one_div]
  have hfluxHolder := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le
    p Gp testLp
  have hfluxBound : |flux| ≤ C * E ^ α := by
    calc
      |flux| = |∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gp y))
          (testLp y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T| :=
        congrArg abs hfluxLpEq.symm
      _ ≤ ‖Gp‖ ^ (p.val - 1) * ‖testLp‖ := hfluxHolder
      _ = C * E ^ α := by rw [hGradNorm, hTestNorm]; ring
  have hfluxAbs : |flux| ≤ C * (a * M) ^ α := by
    calc
      |flux| ≤ C * E ^ α := hfluxBound
      _ ≤ C * (a * M) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE0 hEbound hα0) hC0
  have hmassSplit : M ≤ a * A + |flux| := by
    calc
      M = abs M := (abs_of_nonneg hMnonneg).symm
      _ = abs (-temp + flux) := by rw [hMassIdentity]
      _ ≤ abs (-temp) + abs flux := abs_add_le (-temp) flux
      _ ≤ a * A + |flux| := by
        exact add_le_add (by simpa only [abs_neg] using htempBound) le_rfl
  exact hmassSplit.trans (add_le_add le_rfl hfluxAbs)

/-- (manuscript, `subsec:penalization`): the fixed finite-energy family admits one smooth compactly
supported plateau, its actual equation gives the cutoff mass inequality, and Young absorption
gives one index-independent mass bound. -/
theorem penalty_mass_le_of_fixed_cutoff {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
                (PParabolic.FunctionSpaces.Evolution.terminalTime hT)) ≤ a * M j) ∧
        ∃ T, b < T ∧
        ∃ χ : PParabolic.Space n × ℝ → ℝ,
        ∃ ξ : PParabolic.Space n → ℝ,
        ∃ θ : ℝ → ℝ,
        ∃ B : ℝ,
          χ = (fun y => ξ y.1 * θ y.2) ∧
          ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          tsupport χ ⊆ D.carrier ×ˢ Ioi b ∧
          (∀ y, χ y ∈ Icc 0 1) ∧
          (∀ᶠ y in 𝓝ˢ (tsupport ψ), χ y = 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧
          tsupport ξ ⊆ D.carrier ∧ (∀ x, ξ x ∈ Icc 0 1) ∧
          ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
          tsupport θ ⊆ Ioo b T ∧ (∀ t, θ t ∈ Icc 0 1) ∧
          (∀ j, M j ≤ a * (∫ y : PParabolic.Space n ×
              PParabolic.FunctionSpaces.Evolution.Time b T,
                |ξ y.1 * deriv θ y.2.val|
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
            (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
              ‖θ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ^ p.val
                ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ^ (1 / p.val) *
              (a * M j) ^ ((p.val - 1) / p.val)) ∧
          B = 2 * (a * (∫ y : PParabolic.Space n ×
              PParabolic.FunctionSpaces.Evolution.Time b T,
                |ξ y.1 * deriv θ y.2.val|
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
            (((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val) *
              (((∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
                ‖θ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ^ p.val
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ^
                    (1 / p.val)) * a ^ ((p.val - 1) / p.val)) ^ p.val) ∧
          0 ≤ B ∧ ∀ j, M j ≤ B := by
  classical
  obtain ⟨hp, paths, u, G, f, M, hfinite⟩ :=
    PParabolic.Obstacle.Penalty.penalty_energy_bound_on_finite_horizon hn p hpW D b a ha ψ hψm
      hψbounds hψcompact hψsupport
  rcases hfinite with ⟨hfamily, hfdef, hMdef, hfprops, hMnonneg, henergyBound⟩
  rcases hfamily with
    ⟨hsolve, hunique, hcompat, hsections, huMeas, huBounds, hGcoh,
      henergyOn, huOutside⟩
  let Kx : Set (PParabolic.Space n) := Prod.fst '' tsupport ψ
  let Kt : Set ℝ := Prod.snd '' tsupport ψ
  have hKx : IsCompact Kx := hψcompact.isCompact.image continuous_fst
  have hKt : IsCompact Kt := hψcompact.isCompact.image continuous_snd
  have hKxD : Kx ⊆ D.carrier := by
    rintro x ⟨y, hy, rfl⟩
    exact (hψsupport hy).1
  obtain ⟨r, hr⟩ := hKt.isBounded.subset_ball (0 : ℝ)
  let T : ℝ := max b |r| + 1
  have hT : b < T := by
    dsimp [T]
    exact lt_of_le_of_lt (le_max_left b |r|) (lt_add_one (max b |r|))
  have hKtT : Kt ⊆ Ioo b T := by
    rintro t ⟨y, hy, rfl⟩
    refine ⟨(hψsupport hy).2, ?_⟩
    have hball := hr ⟨y, hy, rfl⟩
    have htimeAbs : |y.2| < r := by simpa using hball
    calc
      y.2 ≤ |y.2| := le_abs_self y.2
      _ < r := htimeAbs
      _ ≤ |r| := le_abs_self r
      _ ≤ max b |r| := le_max_right b |r|
      _ < T := by dsimp [T]; exact lt_add_one (max b |r|)
  obtain ⟨ξ, hξ, hcξ, hsξ, hξ01, hξone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      hKx D.geometry.1 hKxD
  obtain ⟨θ, hθ, hcθ, hsθ, hθ01, hθone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      hKt isOpen_Ioo hKtT
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => ξ y.1 * θ y.2
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
    dsimp [χ]
    exact (hξ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hχprodSupport : tsupport χ ⊆ tsupport ξ ×ˢ tsupport θ := by
    have hprod : IsCompact (tsupport ξ ×ˢ tsupport θ) := hcξ.isCompact.prod hcθ.isCompact
    apply hprod.isClosed.closure_subset_iff.mpr
    intro y hy
    change χ y ≠ 0 at hy
    by_contra hnot
    rcases not_and_or.mp hnot with hx | ht
    · have hz := image_eq_zero_of_notMem_tsupport hx
      exact hy (by simp [χ, hz])
    · have hz := image_eq_zero_of_notMem_tsupport ht
      exact hy (by simp [χ, hz])
  have hχcompact : HasCompactSupport χ := by
    have hprod : IsCompact (tsupport ξ ×ˢ tsupport θ) := hcξ.isCompact.prod hcθ.isCompact
    exact hprod.of_isClosed_subset isClosed_closure hχprodSupport
  have hχsupport : tsupport χ ⊆ D.carrier ×ˢ Ioi b := by
    intro y hy
    rcases hχprodSupport hy with ⟨hx, ht⟩
    exact ⟨hsξ hx, (hsθ ht).1⟩
  have hχ01 : ∀ y, χ y ∈ Icc 0 1 := by
    intro y
    rcases hξ01 y.1 with ⟨hξ0, hξ1⟩
    rcases hθ01 y.2 with ⟨hθ0, hθ1⟩
    constructor
    · exact mul_nonneg hξ0 hθ0
    · calc
        ξ y.1 * θ y.2 ≤ ξ y.1 * 1 := mul_le_mul_of_nonneg_left hθ1 hξ0
        _ ≤ 1 := by simpa using hξ1
  have hχnear : ∀ y ∈ tsupport ψ, ∀ᶠ z in 𝓝 y, χ z = 1 := by
    intro y hy
    have hx : y.1 ∈ Kx := ⟨y, hy, rfl⟩
    have ht : y.2 ∈ Kt := ⟨y, hy, rfl⟩
    have hξlocal := (eventually_nhdsSet_iff_forall.mp hξone) y.1 hx
    have hθlocal := (eventually_nhdsSet_iff_forall.mp hθone) y.2 ht
    have hξpull := continuous_fst.continuousAt.eventually hξlocal
    have hθpull := continuous_snd.continuousAt.eventually hθlocal
    filter_upwards [hξpull, hθpull] with z hzξ hzθ
    simp [χ, hzξ, hzθ]
  have hχone : ∀ᶠ z in 𝓝ˢ (tsupport ψ), χ z = 1 := by
    apply (eventually_nhdsSet_iff_forall).2
    intro y hy
    have hyS : y ∈ tsupport ψ := by
      simpa only [(isClosed_tsupport ψ).closure_eq] using hy
    exact hχnear y hyS
  have hξsource : ∀ y ∈ tsupport ψ, ξ y.1 = 1 := by
    intro y hy
    exact hξone.self_of_nhdsSet y.1 ⟨y, hy, rfl⟩
  have hθsource : ∀ y ∈ tsupport ψ, θ y.2 = 1 := by
    intro y hy
    exact hθone.self_of_nhdsSet y.2 ⟨y, hy, rfl⟩
  have hψQ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D.carrier b T := by
    intro y hy
    rcases hψsupport hy with ⟨hyD, hyb⟩
    have hyt : y.2 ∈ Kt := ⟨y, hy, rfl⟩
    exact ⟨hyD, ⟨hyb, (hKtT hyt).2⟩⟩
  have hcutoffEstimate (j : ℕ) :
      M j ≤ a * (∫ y : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b T,
            |ξ y.1 * deriv θ y.2.val|
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
        (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          ‖θ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ^
          (1 / p.val) * (a * M j) ^ ((p.val - 1) / p.val) := by
    obtain ⟨hfnonneg, hfsupp, hfupper, hfint⟩ := hfprops j
    have hfdefj : f j = fun y => ((j + 1 : ℕ) : ℝ) * max (ψ y - u j y) 0 := by
      rw [hfdef]
    have hMj : M j = ∫ y, f j y ∂volume.restrict (D.carrier ×ˢ Ioi b) :=
      congrFun hMdef j
    have hfsuppHorizon : tsupport (f j) ⊆
        PParabolic.spaceTimeCylinder D.carrier b T := hfsupp.trans hψQ
    exact fixed_cutoff_estimate hn p hp D.geometry.1 D.geometry.2.2.1 ha hT j
      ψ hψm hψbounds (u j) (huMeas j) (fun y => huBounds j y)
      (paths j T hT) (hsections j T hT) (f j) hfdefj hfint hfsuppHorizon hfsupp
      (M j) hMj (hMnonneg j) (hsolve j T hT) ξ hξ hcξ hsξ hξ01 hξsource
      θ hθ hcθ hsθ hθ01 hθsource
  let A : ℝ := ∫ y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T,
        |ξ y.1 * deriv θ y.2.val|
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  let C : ℝ := (∫ y : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T,
        ‖θ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient ξ y.1‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ^ (1 / p.val)
  let α : ℝ := (p.val - 1) / p.val
  let K : ℝ := ((p.conjugate / 2) ^ (-p.val / p.conjugate)) / p.val
  let B : ℝ := 2 * (a * A + K * (C * a ^ α) ^ p.val)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg fun _ => abs_nonneg _
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hpconj0 : 0 ≤ p.conjugate := by
    unfold PParabolic.Exponent.conjugate
    exact div_nonneg p.pos.le (sub_nonneg.mpr p.one_lt.le)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (Real.rpow_nonneg (div_nonneg hpconj0 (by norm_num)) _)
      p.pos.le
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have haA : 0 ≤ a * A := mul_nonneg ha hA0
    have hCa : 0 ≤ C * a ^ α := mul_nonneg hC0 (Real.rpow_nonneg ha α)
    have hterm : 0 ≤ K * (C * a ^ α) ^ p.val :=
      mul_nonneg hK0 (Real.rpow_nonneg hCa p.val)
    positivity
  have hmassBound : ∀ j, M j ≤ B := by
    intro j
    let F : ℝ := C * (a * M j) ^ α
    have hAM0 : 0 ≤ a * M j := mul_nonneg ha (hMnonneg j)
    have hF0 : 0 ≤ F := by
      dsimp [F]
      exact mul_nonneg hC0 (Real.rpow_nonneg hAM0 α)
    have hYoung := fixed_cutoff_absorption p a (M j) (a * M j) C F ha
      (hMnonneg j) hAM0 hC0 le_rfl (by rw [abs_of_nonneg hF0])
    have hYoung' : F ≤ M j / 2 + K * (C * a ^ α) ^ p.val := by
      rw [abs_of_nonneg hF0] at hYoung
      simpa [F, K, α] using hYoung
    have hcut : M j ≤ a * A + F := by
      simpa [F, A, C, α] using hcutoffEstimate j
    have hsum : M j ≤ a * A + (M j / 2 + K * (C * a ^ α) ^ p.val) :=
      hcut.trans (add_le_add le_rfl hYoung')
    calc
      M j ≤ a * A + F := hcut
      _ ≤ a * A + (M j / 2 + K * (C * a ^ α) ^ p.val) :=
        add_le_add le_rfl hYoung'
      _ ≤ B := by
        dsimp [B]
        linarith [hsum]
  refine ⟨hp, paths, u, G, f, M, ?_⟩
  refine ⟨?_, hfdef, hMdef, hfprops, hMnonneg, henergyBound, ?_⟩
  · exact ⟨hsolve, hunique, hcompat, hsections, huMeas, huBounds,
      hGcoh, henergyOn, huOutside⟩
  · refine ⟨T, hT, χ, ξ, θ, B, ?_⟩
    refine ⟨rfl, hχsmooth, hχcompact, hχsupport, hχ01, hχone, hξ, hcξ, hsξ,
      hξ01, hθ, hcθ, hsθ, hθ01, ?_, ?_, hB0, hmassBound⟩
    · intro j
      simpa [A, C, α] using hcutoffEstimate j
    · rfl

end PParabolic.Obstacle.Penalty
