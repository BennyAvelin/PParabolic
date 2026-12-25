/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.Equation.Weak.Testing.TruncationLevelRemoval

import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.Testing.TemporalTruncationPairing

/-! Fixed-level limits for smooth obstacle-energy tests. -/

public section

set_option autoImplicit false
noncomputable section
open PParabolic MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace PParabolic.Equation.LocalEnergy.Weak

private theorem fixedLevelPositiveApprox_zero_of_le {ε δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≤ ε) :
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t = 0 := by
  unfold FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [← intervalIntegral.integral_zero (a := ε) (b := t) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_ge ht] at hs
  exact FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (by linarith [hs.2])

private theorem fixedLevelPrimitive_zero {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    obstacleEnergyPrimitive ε δ 0 = 0 := by
  unfold obstacleEnergyPrimitive
  rw [intervalIntegral.integral_zero_ae]
  filter_upwards with s hs
  have hs' : s ∈ Ioc 0 ε := by
    simpa [uIoc, min_eq_right hε.le, max_eq_left hε.le] using hs
  exact fixedLevelPositiveApprox_zero_of_le hδ hs'.2

private theorem fixedLevelPrimitive_hasDerivAt (ε δ t : ℝ) :
    HasDerivAt (obstacleEnergyPrimitive ε δ) (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t) t := by
  unfold obstacleEnergyPrimitive
  exact intervalIntegral.integral_hasDerivAt_right
    ((FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.intervalIntegrable _ _)
    ((FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.stronglyMeasurableAtFilter _ _)
    ((FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous.continuousAt)

private theorem fixedLevelPrimitive_contDiff_one (ε δ : ℝ) :
    ContDiff ℝ 1 (obstacleEnergyPrimitive ε δ) := by
  rw [contDiff_one_iff_deriv]
  have hderiv : deriv (obstacleEnergyPrimitive ε δ) =
      FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ := by
    funext t
    exact (fixedLevelPrimitive_hasDerivAt ε δ t).deriv
  refine ⟨fun t => (fixedLevelPrimitive_hasDerivAt ε δ t).differentiableAt, ?_⟩
  rw [hderiv]
  exact (FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ).continuous

private theorem fixedLevelPrimitive_lipschitzOn_Icc {a ε δ : ℝ} (hε : 0 < ε)
    {x y : ℝ} (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 a) :
    ‖obstacleEnergyPrimitive ε δ x - obstacleEnergyPrimitive ε δ y‖ ≤ (a + ε) * ‖x - y‖ := by
  have hbound (t : ℝ) (ht : t ∈ Icc 0 a) :
      ‖FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t‖ ≤ a + ε := by
    rw [Real.norm_eq_abs]
    calc
      |FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ t| ≤ |t - ε| :=
        FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_le ε δ t
      _ ≤ |t| + |ε| := abs_sub _ _
      _ ≤ a + ε := by rw [abs_of_nonneg ht.1, abs_of_pos hε]; linarith [ht.2]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := obstacleEnergyPrimitive ε δ) (f' := FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ)
    (s := Icc (0 : ℝ) a) (x := y) (y := x)
    (fun t _ => (fixedLevelPrimitive_hasDerivAt ε δ t).hasDerivWithinAt)
    hbound (convex_Icc 0 a) hy hx

set_option linter.style.haveILetI false in
private theorem memLp_compact_support_of_bound {n : ℕ}
    {g : Space n × ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    (hgc : HasCompactSupport g) {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ z, ‖g z‖ ≤ B) : MemLp g 2 volume := by
  let K := tsupport g
  have hK : IsCompact K := hgc
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hKl : MemLp g 2 (volume.restrict K) :=
    MemLp.of_bound hg.restrict B (Eventually.of_forall hbound)
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support
    (isClosed_tsupport g).measurableSet hKl
  exact subset_tsupport g

set_option linter.style.haveILetI false in
private theorem fixedLevel_memLp_of_bounded_compact_support {n : ℕ} (p : Exponent)
    {f : Space n × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hfc : HasCompactSupport f) {a : ℝ}
    (hr : ∀ z, 0 ≤ f z ∧ f z ≤ a) : MemLp f p.q volume := by
  let K := tsupport f
  have hK : IsCompact K := hfc
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hbound : ∀ᵐ z ∂(volume.restrict K), ‖f z‖ ≤ a := by
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hr z).1, (hr z).2], (hr z).2⟩
  have hKlp : MemLp f p.q (volume.restrict K) :=
    MemLp.of_bound hf.aestronglyMeasurable.restrict a hbound
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support
    (isClosed_tsupport f).measurableSet hKlp
  exact subset_tsupport f

private theorem smoothPullback_eLpNorm_tendsto {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) {f : Space n × ℝ → X} (hf : MemLp f p.q volume) :
    Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j)
        (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) - f z)
      p.q volume) atTop (𝓝 0) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fe : Space (n + 1) → X := fun y => f (e.symm y)
  have hfe : MemLp fe p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hconv := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hfe
  apply hconv.congr
  intro j
  have hmeas : AEStronglyMeasurable
      (fun y : Space (n + 1) => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j) fe y - fe y) volume :=
    ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hfe _).aestronglyMeasurable.sub hfe.aestronglyMeasurable)
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
    (q := p.q) hmeas
  simpa only [e, fe, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply]
    using he.symm

private theorem coefficientGradient_limit {n : ℕ} (p : Exponent)
    {f : Space n × ℝ → ℝ} (hf2 : MemLp f 2 volume) (hfc : HasCompactSupport f)
    {H : Space n × ℝ → HilbertVec n} (hH : MemLp H p.q volume)
    {a : ℝ} (hrange : ∀ z, 0 ≤ f z ∧ f z ≤ a)
    {ε δ : ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun j => eLpNorm (fun z =>
      χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ
        (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z) •
        Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
          (fun y => H (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
          (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z))
      - χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) • H z))
      p.q volume) atTop (𝓝 0) := by
  let e := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fe : Space (n + 1) → ℝ := fun y => f (e.symm y)
  let He : Space (n + 1) → HilbertVec n := fun y => H (e.symm y)
  have hfp : MemLp f p.q volume := fixedLevel_memLp_of_bounded_compact_support p hf2 hfc hrange
  have hfe : MemLp fe p.q volume :=
    Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hfp
  have hHe : MemLp He p.q volume :=
    Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hH
  have hfConv := smoothPullback_eLpNorm_tendsto p hfp
  have hHConv := Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hHe
  have hHConv' : Tendsto (fun j => eLpNorm (fun z =>
      Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) He (e z) - H z)
      p.q volume) atTop (𝓝 0) := by
    apply hHConv.congr
    intro j
    have hm : AEStronglyMeasurable
        (fun y : Space (n + 1) => Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) He y - He y) volume :=
      ((Analysis.Internal.SpatialLpMollification.memLp_smooth p hHe _).aestronglyMeasurable.sub hHe.aestronglyMeasurable)
    have heq := Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := p.q) hm
    simpa only [e, He, Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply]
      using heq.symm
  have hfj (j : ℕ) : MemLp
      (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f) p.q volume := by
    have hs := Analysis.Internal.SpatialLpMollification.memLp_smooth p hfe
      (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
    have hmp := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n)
    have hcomp := hs.comp_measurePreserving hmp
    change MemLp (fun z => Analysis.Internal.SpatialLpMollification.smooth
      (Analysis.Internal.SpatialLpMollification.sequenceRadius j) fe (e z)) p.q volume
    exact hcomp
  have hHj (j : ℕ) : MemLp
      (fun z => Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) He (e z)) p.q volume := by
    exact (Analysis.Internal.SpatialLpMollification.memLp_smooth p hHe _).comp_measurePreserving
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n))
  have hbase := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    (fun j => (hfj j).aestronglyMeasurable) hf2.aestronglyMeasurable hHj hH hfConv hHConv'
    (FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ)
    (FunctionSpaces.Internal.SobolevTruncation.abs_deriv_positiveApprox_le ε δ)
  have hbase' : Tendsto (fun j => eLpNorm (fun z =>
      FunctionSpaces.Internal.SobolevTruncation.gStep ε δ
        (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z) •
        Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) He (e z) -
      FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) • H z)
      p.q volume) atTop (𝓝 0) := by
    simpa only [FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox] using hbase
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hbound (j : ℕ) : ∀ᵐ z ∂volume,
      ‖χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
            (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z) •
          Analysis.Internal.SpatialLpMollification.smooth
            (Analysis.Internal.SpatialLpMollification.sequenceRadius j) He (e z)) -
        χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) • H z)‖ ≤
        C * ‖FunctionSpaces.Internal.SobolevTruncation.gStep ε δ
            (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
              (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z) •
            Analysis.Internal.SpatialLpMollification.smooth
              (Analysis.Internal.SpatialLpMollification.sequenceRadius j) He (e z) -
          FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) • H z‖ := by
    filter_upwards with z
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hC z.2)
      (norm_nonneg _)
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
    hbase' (Eventually.of_forall hbound) (Eventually.of_forall fun j => by
      have hStep := FunctionSpaces.Internal.SobolevTruncation.gStep_continuous ε δ
      have hcut : AEStronglyMeasurable (fun z : Space n × ℝ => χ z.2) volume :=
        (hχ.continuous.comp continuous_snd).aestronglyMeasurable
      have hleft := (hStep.comp_aestronglyMeasurable (hfj j).aestronglyMeasurable).smul
        (hHj j).aestronglyMeasurable
      have hright := (hStep.comp_aestronglyMeasurable hf2.aestronglyMeasurable).smul
        hH.aestronglyMeasurable
      exact (hcut.smul hleft).sub (hcut.smul hright))

private theorem fixedLevelPrimitive_comp_hasCompactSupport {n : ℕ}
    {f : Space n × ℝ → ℝ} (hfc : HasCompactSupport f)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    HasCompactSupport (fun z => obstacleEnergyPrimitive ε δ (f z)) := by
  apply HasCompactSupport.of_support_subset_isCompact hfc.isCompact
  intro z hz
  by_contra hznot
  have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hznot
  have hne : obstacleEnergyPrimitive ε δ (f z) ≠ 0 := Function.mem_support.mp hz
  rw [hfz, fixedLevelPrimitive_zero hε hδ] at hne
  exact hne rfl

/-- Pairing the second primitive of the mollified function with the derivative of
the time cutoff converges to the pairing for the original function. The limit
integrand is integrable. -/
theorem obstacle_energy_scalar_primitive_pairing_limit {n : ℕ}
    {f : Space n × ℝ → ℝ} (hf2 : MemLp f 2 volume)
    (hfc : HasCompactSupport f) {a : ℝ} (_ha : 0 ≤ a)
    (hrange : ∀ z, 0 ≤ f z ∧ f z ≤ a)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun j => ∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ
      (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z))
      atTop (𝓝 (∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z))) ∧
    Integrable (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) volume := by
  let two : Exponent := ⟨2, by norm_num⟩
  have hf2' : MemLp f two.q volume := by simpa [two, Exponent.q] using hf2
  have hPcont : Continuous (obstacleEnergyPrimitive ε δ) :=
    (fixedLevelPrimitive_contDiff_one ε δ).continuous
  obtain ⟨M, hM0, hM⟩ :=
    (((isCompact_Icc : IsCompact (Icc (0 : ℝ) a)).image
      (continuous_norm.comp hPcont)).bddAbove).exists_ge (0 : ℝ)
  have hPbound {t : ℝ} (ht : t ∈ Icc 0 a) : ‖obstacleEnergyPrimitive ε δ t‖ ≤ M := by
    exact hM _ (mem_image_of_mem (fun s => ‖obstacleEnergyPrimitive ε δ s‖) ht)
  let S : ℕ → Space n × ℝ → ℝ := fun j =>
    Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
      (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f
  have hSrange (j : ℕ) (z : Space n × ℝ) : S j z ∈ Icc 0 a := by
    have hnonneg := Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_nonneg
      (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
      (fun z => (hrange z).1) z
    have hbound := PParabolic.Regularity.Internal.LocalEnergy.Weak.jointSmooth_abs_le_of_bound
      two hf2' (fun z => by rw [abs_of_nonneg (hrange z).1]; exact (hrange z).2)
      (Analysis.Internal.SpatialLpMollification.sequenceRadius j) z
    exact ⟨hnonneg, (le_abs_self (S j z)).trans hbound⟩
  have hfConv0 := smoothPullback_eLpNorm_tendsto two hf2'
  have hfConv : Tendsto (fun j => eLpNorm (fun z => S j z - f z) 2 volume)
      atTop (𝓝 0) := by
    simpa only [S, Equation.Internal.LocalEnergy.Weak.Density.jointSmooth,
      two, Exponent.q, ENNReal.ofReal_ofNat] using hfConv0
  have hprimitiveDiff : Tendsto (fun j => eLpNorm (fun z =>
      obstacleEnergyPrimitive ε δ (S j z) - obstacleEnergyPrimitive ε δ (f z)) 2 volume)
      atTop (𝓝 0) := by
    have hbound (j : ℕ) : ∀ᵐ z ∂volume,
        ‖obstacleEnergyPrimitive ε δ (S j z) - obstacleEnergyPrimitive ε δ (f z)‖ ≤
          (a + ε) * ‖S j z - f z‖ := by
      filter_upwards with z
      exact fixedLevelPrimitive_lipschitzOn_Icc hε (hSrange j z) (hrange z)
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
      hfConv (Eventually.of_forall hbound) (Eventually.of_forall fun j =>
        (hPcont.comp_aestronglyMeasurable
          (Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth two hf2' _).continuous.aestronglyMeasurable).sub
          (hPcont.comp_aestronglyMeasurable hf2.aestronglyMeasurable))
  obtain ⟨V, hV, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hfc.isCompact
  let C := closure V
  have hC : IsCompact C := hVc
  let μ : Measure (Space n × ℝ) := volume.restrict C
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hSsupport := Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_support_eventually
    hfc V hV hKV
  have hSsupportC : ∀ᶠ j in atTop, tsupport (S j) ⊆ C :=
    hSsupport.2.mono (fun j hj => hj.trans subset_closure)
  have hP0c : HasCompactSupport (fun z => obstacleEnergyPrimitive ε δ (f z)) :=
    fixedLevelPrimitive_comp_hasCompactSupport hfc hε hδ
  have hP0bound (z : Space n × ℝ) : ‖obstacleEnergyPrimitive ε δ (f z)‖ ≤ max M 0 := by
    have hp := hPbound (hrange z)
    exact hp.trans (le_max_left M 0)
  have hP0 : MemLp (fun z => obstacleEnergyPrimitive ε δ (f z)) 2 volume :=
    memLp_compact_support_of_bound
      (hPcont.comp_aestronglyMeasurable hf2.aestronglyMeasurable) hP0c (le_max_right M 0) hP0bound
  have hPjcont (j : ℕ) : Continuous (fun z => obstacleEnergyPrimitive ε δ (S j z)) := by
    exact hPcont.comp (Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth
      two hf2' (Analysis.Internal.SpatialLpMollification.sequenceRadius j)).continuous
  have hPjc (j : ℕ) : HasCompactSupport (fun z => obstacleEnergyPrimitive ε δ (S j z)) :=
    fixedLevelPrimitive_comp_hasCompactSupport (hSsupport.1 j) hε hδ
  have hPj (j : ℕ) : MemLp (fun z => obstacleEnergyPrimitive ε δ (S j z)) 2 volume :=
    (hPjcont j).memLp_of_hasCompactSupport (hPjc j)
  have hχderivCont : Continuous (fun z : Space n × ℝ => deriv χ z.2) :=
    (hχ.continuous_deriv (by norm_num)).comp continuous_snd
  obtain ⟨B, hB⟩ := (hχ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    hχc.deriv.norm
  have hχderivTop : MemLp (fun z : Space n × ℝ => deriv χ z.2) ∞ volume :=
    memLp_top_of_bound hχderivCont.aestronglyMeasurable (max B 0) <|
      Eventually.of_forall fun z => (hB (Set.mem_range_self z.2)).trans (le_max_left B 0)
  have hχderivμ : MemLp (fun z : Space n × ℝ => deriv χ z.2) 2 μ := by
    simpa only [two, Exponent.q, Exponent.dual_q] using
      (hχderivTop.restrict C).mono_exponent le_top
  have hprimitiveDiffμ : Tendsto (fun j => eLpNorm (fun z =>
      obstacleEnergyPrimitive ε δ (S j z) - obstacleEnergyPrimitive ε δ (f z)) 2 μ)
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprimitiveDiff
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hprimitiveDiffμ' : Tendsto (fun j => eLpNorm (fun z =>
      obstacleEnergyPrimitive ε δ (S j z) - obstacleEnergyPrimitive ε δ (f z)) two.q μ)
      atTop (𝓝 0) := by
    simpa [two, Exponent.q] using hprimitiveDiffμ
  have hP0μ : MemLp (fun z => obstacleEnergyPrimitive ε δ (f z)) two.q μ := by
    simpa [two, Exponent.q] using (hP0.restrict C)
  have hpairμ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually
    two (hχderivTop.restrict C |>.mono_exponent le_top) hP0μ
    (Eventually.of_forall fun j => by simpa [two, Exponent.q] using (hPj j).restrict C)
    hprimitiveDiffμ'
  have hPjzero (j : ℕ) (hj : tsupport (S j) ⊆ C) (z : Space n × ℝ)
      (hz : z ∉ C) : obstacleEnergyPrimitive ε δ (S j z) = 0 := by
    have hznot : z ∉ tsupport (S j) := fun hzS => hz (hj hzS)
    have hSz : S j z = 0 := image_eq_zero_of_notMem_tsupport hznot
    rw [hSz, fixedLevelPrimitive_zero hε hδ]
  have hP0zero (z : Space n × ℝ) (hz : z ∉ C) : obstacleEnergyPrimitive ε δ (f z) = 0 := by
    have hznot : z ∉ tsupport f := fun hzf => hz (subset_closure (hKV hzf))
    have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hznot
    rw [hfz, fixedLevelPrimitive_zero hε hδ]
  have hμtoVol (g : Space n × ℝ → ℝ) (hzero : ∀ z ∉ C, g z = 0) :
      (∫ z, deriv χ z.2 * g z ∂μ) = ∫ z, deriv χ z.2 * g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [hzero z hz, mul_zero]
  have hpairFull : Tendsto (fun j => ∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (S j z))
      atTop (𝓝 (∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z))) := by
    have hseqEq : (fun j => ∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (S j z)) =ᶠ[atTop]
        (fun j => ∫ z in C, deriv χ z.2 * obstacleEnergyPrimitive ε δ (S j z)) := by
      filter_upwards [hSsupportC] with j hj
      exact (hμtoVol _ (hPjzero j hj)).symm
    have hlimEq : (∫ z in C, deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) =
        ∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z) := hμtoVol _ hP0zero
    simpa only [hlimEq] using Filter.Tendsto.congr' hseqEq.symm hpairμ
  have htargetSupport : HasCompactSupport
      (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) := hP0c.mul_left
  have htargetMeas : AEStronglyMeasurable
      (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) volume := hχderivTop.aestronglyMeasurable.mul hP0.aestronglyMeasurable
  have htargetBound (z : Space n × ℝ) :
      ‖deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)‖ ≤ max B 0 * max M 0 := by
    rw [norm_mul]
    have hD : ‖deriv χ z.2‖ ≤ max B 0 :=
      (hB (Set.mem_range_self z.2)).trans (le_max_left B 0)
    exact mul_le_mul hD (hP0bound z) (norm_nonneg _)
      (le_max_right B 0)
  have htargetMem : MemLp
      (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) 2 volume :=
    memLp_compact_support_of_bound htargetMeas htargetSupport
      (mul_nonneg (le_max_right B 0) (le_max_right M 0)) htargetBound
  let K := tsupport (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z))
  have hK : IsCompact K := htargetSupport
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have htargetOneK : MemLp
      (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) 1 (volume.restrict K) :=
    (htargetMem.restrict K).mono_exponent (by norm_num)
  have htargetOne : MemLp
      (fun z => deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) 1 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support
      (isClosed_tsupport _).measurableSet htargetOneK (subset_tsupport _)
  refine ⟨?_, memLp_one_iff_integrable.mp htargetOne⟩
  simpa only [S] using hpairFull

private def innerTest {n : ℕ} (ε δ : ℝ)
    (r : Analysis.Internal.SpatialLpMollification.Radius) (χ : ℝ → ℝ)
    (f : Space n × ℝ → ℝ) : Space n × ℝ → ℝ :=
  fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
    (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z)

private def innerGradient {n : ℕ} (ε δ : ℝ)
    (r : Analysis.Internal.SpatialLpMollification.Radius) (χ : ℝ → ℝ)
    (f : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n) :
    Space n × ℝ → HilbertVec n := fun z =>
  χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ
    (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z) •
    Analysis.Internal.SpatialLpMollification.smooth r
      (fun y => H (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z))

private theorem innerTest_has_spatial_gradient {n : ℕ} (p : Exponent)
    {f : Space n × ℝ → ℝ} (hf2 : MemLp f 2 volume) (hfc : HasCompactSupport f)
    {H : Space n × ℝ → HilbertVec n} (hH : MemLp H p.q volume)
    (hweak : Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f H)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (r : Analysis.Internal.SpatialLpMollification.Radius) :
    MemLp (innerTest ε δ r χ f) 2 volume ∧
    MemLp (innerGradient ε δ r χ f H) p.q volume ∧
    Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient
      (innerTest ε δ r χ f) (innerGradient ε δ r χ f H) := by
  let e := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let two : Exponent := ⟨2, by norm_num⟩
  let S : Space n × ℝ → ℝ := Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f
  let A : Space n × ℝ → ℝ := fun z => χ z.2
  let B : Space n × ℝ → ℝ := fun z =>
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ (S z)
  have hfe : MemLp (fun y => f (e.symm y)) two.q volume := by
    simpa [two, Exponent.q] using
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf2)
  have hfTwo : MemLp f two.q volume := by
    simpa [two, Exponent.q] using hf2
  have hfcE : HasCompactSupport (fun y => f (e.symm y)) :=
    hfc.comp_homeomorph e.toHomeomorph.symm
  have hScompactE : HasCompactSupport
      (Analysis.Internal.SpatialLpMollification.smooth r (fun y => f (e.symm y))) :=
    (Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n + 1) r).convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hfcE
  have hScompact : HasCompactSupport S := by
    change HasCompactSupport
      (Analysis.Internal.SpatialLpMollification.smooth r (fun y => f (e.symm y)) ∘ e)
    exact hScompactE.comp_homeomorph e.toHomeomorph
  have hS : ContDiff ℝ (⊤ : ℕ∞) S := by
    exact Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth two hfTwo r
  have hβ : ContDiff ℝ 1
      (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ) :=
    FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one ε δ
  have hA : ContDiff ℝ 1 A := by
    exact (hχ.of_le (by norm_num)).comp contDiff_snd
  have hB : ContDiff ℝ 1 B := by
    exact hβ.comp (hS.of_le (by norm_num))
  have hinner : ContDiff ℝ 1 (innerTest ε δ r χ f) := by
    exact hA.mul hB
  have hβzero : FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ 0 = 0 :=
    fixedLevelPositiveApprox_zero_of_le hδ (le_of_lt hε)
  have hinnerCompact : HasCompactSupport (innerTest ε δ r χ f) := by
    apply HasCompactSupport.of_support_subset_isCompact hScompact.isCompact
    intro z hz
    by_contra hzS
    have hSz : S z = 0 := image_eq_zero_of_notMem_tsupport hzS
    have hval : innerTest ε δ r χ f z = 0 := by
      simp [innerTest, S, hSz, hβzero]
    exact (Function.mem_support.mp hz) hval
  have hinnerMem : MemLp (innerTest ε δ r χ f) 2 volume :=
    hinner.continuous.memLp_of_hasCompactSupport hinnerCompact
  have hHe : MemLp (fun y => H (e.symm y)) p.q volume :=
    Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hH
  have hHj : MemLp
      (fun z => Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => H (e.symm y)) (e z)) p.q volume :=
    (Analysis.Internal.SpatialLpMollification.memLp_smooth p hHe r).comp_measurePreserving
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n))
  have hχcont : Continuous χ := hχ.continuous
  obtain ⟨C, hC⟩ := hχcont.bounded_above_of_compact_support hχc
  let M := max C 0
  have hcoeffCont : Continuous (fun z => χ z.2 *
      FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)) := by
    exact (hχcont.comp continuous_snd).mul
      ((FunctionSpaces.Internal.SobolevTruncation.gStep_continuous ε δ).comp hS.continuous)
  have hcoeffBound (z : Space n × ℝ) :
      ‖χ z.2 * FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_mul]
    have hχz : |χ z.2| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (hC z.2).trans (le_max_left C 0)
    have hstep : |FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)| ≤ 1 := by
      rw [abs_of_nonneg (FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg ε δ (S z))]
      exact FunctionSpaces.Internal.SobolevTruncation.gStep_le_one ε δ (S z)
    calc
      |χ z.2| * |FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)| ≤ M * 1 :=
        mul_le_mul hχz hstep (abs_nonneg _) (by positivity)
      _ = M := mul_one M
  have hcoeffTop : MemLp (fun z => χ z.2 *
      FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)) ∞ volume :=
    memLp_top_of_bound hcoeffCont.aestronglyMeasurable M
      (Eventually.of_forall hcoeffBound)
  have hholder : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hgradMem : MemLp (innerGradient ε δ r χ f H) p.q volume := by
    have h := MemLp.smul (p := ∞) (q := p.q) (r := p.q) hcoeffTop hHj
    have heq : innerGradient ε δ r χ f H = fun z =>
        (χ z.2 * FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)) •
          Analysis.Internal.SpatialLpMollification.smooth r
            (fun y => H (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
            (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) := by
      funext z
      change χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z) •
          Analysis.Internal.SpatialLpMollification.smooth r
            (fun y => H (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
            (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) = _
      rw [smul_smul]
    rw [heq]
    exact h
  have hSgradient (i : Fin n) (z : Space n × ℝ) :
      fderiv ℝ S z (FunctionSpaces.Internal.basisVec i, 0) =
        Analysis.Internal.SpatialLpMollification.smooth r
          (fun y => H (e.symm y)) (e z) i := by
    have hs := Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback
      p hf2 hH hweak r z
    have hi := congrArg (fun V : HilbertVec n => V i) hs
    change (Equation.LocalEnergy.Weak.testSpatialGradient S z) i =
      Analysis.Internal.SpatialLpMollification.smooth r
        (fun y => H (e.symm y)) (e z) i
    exact hi
  have hAderiv (i : Fin n) (z : Space n × ℝ) :
      fderiv ℝ A z (FunctionSpaces.Internal.basisVec i, 0) = 0 := by
    have hχdiff := (hχ.differentiable (by norm_num)).differentiableAt (x := z.2)
    have hsnd : HasFDerivAt (fun y : Space n × ℝ => y.2)
        (ContinuousLinearMap.snd ℝ (Space n) ℝ) z := hasFDerivAt_snd
    change fderiv ℝ (χ ∘ Prod.snd) z (FunctionSpaces.Internal.basisVec i, 0) = 0
    rw [fderiv_comp z hχdiff hsnd.differentiableAt]
    rw [ContinuousLinearMap.comp_apply, fderiv_snd, fderiv_eq_deriv_mul]
    simp
  have hBderiv (i : Fin n) (z : Space n × ℝ) :
      fderiv ℝ B z (FunctionSpaces.Internal.basisVec i, 0) =
        FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z) *
          fderiv ℝ S z (FunctionSpaces.Internal.basisVec i, 0) := by
    change fderiv ℝ
      (FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ ∘ S) z _ = _
    have hβdiff := (hβ.differentiable (by norm_num)).differentiableAt
      (x := S z)
    have hSdiff := (hS.differentiable (by norm_num)).differentiableAt (x := z)
    rw [fderiv_comp z hβdiff hSdiff]
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul,
      FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox]
  have hInnerDeriv (i : Fin n) (z : Space n × ℝ) :
      fderiv ℝ (innerTest ε δ r χ f) z (FunctionSpaces.Internal.basisVec i, 0) =
        (χ z.2 * FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z)) *
          Analysis.Internal.SpatialLpMollification.smooth r
            (fun y => H (e.symm y)) (e z) i := by
    rw [show innerTest ε δ r χ f = A * B by rfl]
    have hAdiff := (hA.differentiable (by norm_num)).differentiableAt (x := z)
    have hBdiff := (hB.differentiable (by norm_num)).differentiableAt (x := z)
    rw [fderiv_mul hAdiff hBdiff]
    simp only [add_apply, smul_apply, smul_eq_mul, A, B]
    rw [hAderiv i z, hBderiv i z, hSgradient i z]
    ring
  have hcoord (i : Fin n) (z : Space n × ℝ) :
      innerGradient ε δ r χ f H z i =
        fderiv ℝ (innerTest ε δ r χ f) z (FunctionSpaces.Internal.basisVec i, 0) := by
    calc
      innerGradient ε δ r χ f H z i =
          χ z.2 * (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z) *
            Analysis.Internal.SpatialLpMollification.smooth r
              (fun y => H (e.symm y)) (e z) i) := by
        change (χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (S z) •
          Analysis.Internal.SpatialLpMollification.smooth r
            (fun y => H (e.symm y)) (e z))).ofLp i = _
        simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]
        ring
      _ = fderiv ℝ (innerTest ε δ r χ f) z
          (FunctionSpaces.Internal.basisVec i, 0) := by
        rw [hInnerDeriv i z]
        dsimp only [S, e]
        ring
  obtain ⟨L, hLip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hinnerCompact hinner (by norm_num)
  have hweak' : Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient
      (innerTest ε δ r χ f) (innerGradient ε δ r χ f H) := by
    intro i φ hφ hcφ
    have hip := Equation.Internal.LocalEnergy.Weak.lipschitz_joint_integral_fderiv
      hLip (FunctionSpaces.Internal.basisVec i, 0) φ hφ hcφ
    calc
      (∫ z, innerTest ε δ r χ f z *
          fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0)) =
        -(∫ z, fderiv ℝ (innerTest ε δ r χ f) z
          (FunctionSpaces.Internal.basisVec i, 0) * φ z) := hip
      _ = -(∫ z, innerGradient ε δ r χ f H z i * φ z) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        rw [← hcoord i z]
  exact ⟨hinnerMem, hgradMem, hweak'⟩

/-- The coefficient times mollified-gradient product converges strongly at the
fixed smooth level. -/
theorem obstacle_energy_fixed_level_coefficient_gradient_limit
    {n : ℕ} (p : Exponent) {f : Space n × ℝ → ℝ}
    (hf2 : MemLp f 2 volume) (hfc : HasCompactSupport f)
    {H : Space n × ℝ → HilbertVec n} (hH : MemLp H p.q volume)
    {a : ℝ} (hrange : ∀ z, 0 ≤ f z ∧ f z ≤ a)
    {ε δ : ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun j => eLpNorm (fun z =>
      χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ
        (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z) •
        Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
          (fun y => H (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
          (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z))
      - χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) • H z))
      p.q volume) atTop (𝓝 0) :=
  coefficientGradient_limit p hf2 hfc hH hrange hχ hχc

private theorem outer_convolution_gradient_limit {n : ℕ} (p : Exponent)
    {Q : Space n × ℝ → HilbertVec n} (hQ : MemLp Q p.q volume)
    {Qj : ℕ → Space n × ℝ → HilbertVec n} (hQj : ∀ j, MemLp (Qj j) p.q volume)
    (hQlim : Tendsto (fun j => eLpNorm (fun z => Qj j z - Q z) p.q volume)
      atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun z =>
      Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
        (fun y => Qj j (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
        (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) - Q z)
      p.q volume) atTop (𝓝 0) := by
  let e := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let QE : Space (n + 1) → HilbertVec n := fun y => Q (e.symm y)
  let QjE (j : ℕ) : Space (n + 1) → HilbertVec n := fun y => Qj j (e.symm y)
  let DE (j : ℕ) : Space (n + 1) → HilbertVec n := fun y => QjE j y - QE y
  have hQE : MemLp QE p.q volume :=
    Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hQ
  have hQjE (j : ℕ) : MemLp (QjE j) p.q volume :=
    Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp (hQj j)
  have hDE (j : ℕ) : MemLp (DE j) p.q volume := by
    exact (hQjE j).sub hQE
  have hDnorm (j : ℕ) : eLpNorm (DE j) p.q volume =
      eLpNorm (fun z => Qj j z - Q z) p.q volume := by
    have hc := Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := p.q) (f := DE j) (hDE j).aestronglyMeasurable
    calc
      eLpNorm (DE j) p.q volume =
          eLpNorm (fun z => DE j (e z)) p.q volume := hc.symm
      _ = eLpNorm (fun z => Qj j z - Q z) p.q volume := by
        apply eLpNorm_congr_ae
        filter_upwards with z
        simp [DE, QjE, QE, e]
  have hDElim : Tendsto (fun j => eLpNorm (DE j) p.q volume) atTop (𝓝 0) := by
    simpa only [hDnorm] using hQlim
  have hfixed := smoothPullback_eLpNorm_tendsto p hQ
  have hlin (j : ℕ) :
      Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (QjE j) -
        Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) QE =
      Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (DE j) := by
    let r := Analysis.Internal.SpatialLpMollification.sequenceRadius j
    let κ := Analysis.Internal.SpatialLpMollification.kernel (n + 1) r
    have hkernelCont := (Analysis.Internal.SpatialLpMollification.contDiff_kernel (n + 1) r).continuous
    have hkernelCompact := Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n + 1) r
    have hconvD := Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp
      p (hDE j) hkernelCont hkernelCompact
    have hconvQ := Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp
      p hQE hkernelCont hkernelCompact
    have hsum : QjE j = DE j + QE := by
      funext y
      simp [DE]
    change (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] QjE j) -
        (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] QE) =
        κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] DE j
    rw [hsum, hconvD.distrib_add hconvQ]
    abel
  have hsmD (j : ℕ) :
      eLpNorm (fun z => Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (DE j) (e z)) p.q volume ≤
        eLpNorm (DE j) p.q volume := by
    have hs := Analysis.Internal.SpatialLpMollification.eLpNorm_smooth_le p (hDE j)
      (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
    have hc := Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate
      (q := p.q) (f := Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (DE j))
      (Analysis.Internal.SpatialLpMollification.memLp_smooth p (hDE j)
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j)).aestronglyMeasurable
    exact hc.trans_le hs
  have hsmDlim : Tendsto (fun j => eLpNorm (fun z =>
      Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (DE j) (e z))
      p.q volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDElim
      (fun _ => zero_le) hsmD
  have hsumlim := hsmDlim.add hfixed
  have houterBound (j : ℕ) : eLpNorm (fun z =>
      Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (QjE j) (e z) - Q z)
      p.q volume ≤
        eLpNorm (fun z => Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (DE j) (e z))
          p.q volume +
        eLpNorm (fun z => Analysis.Internal.SpatialLpMollification.smooth
          (Analysis.Internal.SpatialLpMollification.sequenceRadius j) QE (e z) - Q z)
          p.q volume := by
    let r := Analysis.Internal.SpatialLpMollification.sequenceRadius j
    have hsplit (z : Space n × ℝ) :
        Analysis.Internal.SpatialLpMollification.smooth r (QjE j) (e z) - Q z =
          Analysis.Internal.SpatialLpMollification.smooth r (DE j) (e z) +
            (Analysis.Internal.SpatialLpMollification.smooth r QE (e z) - Q z) := by
      calc
        _ = (Analysis.Internal.SpatialLpMollification.smooth r (QjE j) (e z) -
              Analysis.Internal.SpatialLpMollification.smooth r QE (e z)) +
              (Analysis.Internal.SpatialLpMollification.smooth r QE (e z) - Q z) := by abel
        _ = _ := by
          have hAt := congrFun (hlin j) (e z)
          exact congrArg (fun w => w +
            (Analysis.Internal.SpatialLpMollification.smooth r QE (e z) - Q z)) hAt
    rw [show (fun z => Analysis.Internal.SpatialLpMollification.smooth r (QjE j) (e z) - Q z) =
      (fun z => Analysis.Internal.SpatialLpMollification.smooth r (DE j) (e z) +
        (Analysis.Internal.SpatialLpMollification.smooth r QE (e z) - Q z)) by
          funext z; exact hsplit z]
    exact eLpNorm_add_le p.q_one_lt.le
  have hsumlim' : Tendsto (fun j =>
      eLpNorm (fun z => Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) (DE j) (e z)) p.q volume +
      eLpNorm (fun z => Analysis.Internal.SpatialLpMollification.smooth
        (Analysis.Internal.SpatialLpMollification.sequenceRadius j) QE (e z) - Q z) p.q volume)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using hsumlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsumlim'
    (fun _ => zero_le) houterBound

/-- Full fixed-level obstacle-energy pairing limit. -/
theorem obstacle_energy_fixed_level_limit {n : ℕ} (p : Exponent)
    (f : Space n × ℝ → ℝ) (H F : Space n × ℝ → HilbertVec n)
    (hf2 : MemLp f 2 volume) (hfc : HasCompactSupport f)
    (hH : MemLp H p.q volume) (hF : MemLp F p.dual.q volume)
    (hweak : Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f H)
    (a : ℝ) (ha : 0 ≤ a) (hrange : ∀ z, 0 ≤ f z ∧ f z ≤ a)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun j => ∫ z,
      ((-f z * Equation.LocalEnergy.Weak.testTimeDerivative
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
            (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
            (fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
              (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
                (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z))) z) +
        (inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
            (Analysis.Internal.SpatialLpMollification.sequenceRadius j)
            (fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
              (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth
                (Analysis.Internal.SpatialLpMollification.sequenceRadius j) f z))) z))))
      atTop (𝓝 (∫ z,
        ((-deriv χ z.2 * (∫ s in ε..f z,
          FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s)) +
        (χ z.2 * FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) *
          inner ℝ (F z) (H z))))) := by
  let e := Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let Q : Space n × ℝ → HilbertVec n := fun z =>
    χ z.2 • (FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) • H z)
  let coeff : Space n × ℝ → ℝ := fun z =>
    χ z.2 * FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z)
  let rj (j : ℕ) := Analysis.Internal.SpatialLpMollification.sequenceRadius j
  let Qj (j : ℕ) : Space n × ℝ → HilbertVec n :=
    innerGradient ε δ (rj j) χ f H
  let raw (j : ℕ) : Space n × ℝ → ℝ :=
    Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (rj j)
      (innerTest ε δ (rj j) χ f)
  let V (j : ℕ) : Space n × ℝ → HilbertVec n := fun z =>
    Analysis.Internal.SpatialLpMollification.smooth (rj j)
      (fun y => Qj j (e.symm y)) (e z)
  let targetTime : Space n × ℝ → ℝ := fun z =>
    -deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)
  let targetSpace : Space n × ℝ → ℝ := fun z =>
    χ z.2 * FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z) *
      inner ℝ (F z) (H z)
  let timeTerm (j : ℕ) : Space n × ℝ → ℝ := fun z =>
    -f z * Equation.LocalEnergy.Weak.testTimeDerivative (raw j) z
  let spaceTerm (j : ℕ) : Space n × ℝ → ℝ := fun z =>
    inner ℝ (F z) (Equation.LocalEnergy.Weak.testSpatialGradient (raw j) z)
  have hprim := obstacle_energy_scalar_primitive_pairing_limit
    hf2 hfc ha hrange hε hδ hχ hχc
  have htemporal := obstacle_energy_temporal_pairing
    f hf2 hfc ε δ hε hδ χ hχ hχc
  have htimeSeqEq : (fun j => ∫ z, timeTerm j z) =ᶠ[atTop]
      (fun j => -(∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ
        (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (rj j) f z))) := by
    filter_upwards with j
    have hj := (htemporal (rj j)).2
    change (∫ z, -f z * Equation.LocalEnergy.Weak.testTimeDerivative
      (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (rj j)
        (fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (rj j) f z))) z) = _
    exact hj
  have htimeLimit' : Tendsto (fun j => ∫ z, timeTerm j z) atTop
      (𝓝 (-(∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)))) :=
    Filter.Tendsto.congr' htimeSeqEq.symm hprim.1.neg
  have htimeLimitEq : -(∫ z, deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) =
      ∫ z, targetTime z := by
    symm
    rw [show (fun z => targetTime z) =
      (fun z => -(deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z))) by
        funext z; simp [targetTime], integral_neg]
  have htimeLimit : Tendsto (fun j => ∫ z, timeTerm j z) atTop
      (𝓝 (∫ z, targetTime z)) := by
    rw [← htimeLimitEq]
    exact htimeLimit'
  have htimeTargetInt : Integrable targetTime volume := by
    have heq : targetTime = fun z => -(deriv χ z.2 * obstacleEnergyPrimitive ε δ (f z)) := by
      funext z
      simp [targetTime]
    rw [heq]
    exact hprim.2.neg
  have hχcont : Continuous χ := hχ.continuous
  obtain ⟨C, hC⟩ := hχcont.bounded_above_of_compact_support hχc
  let M := max C 0
  have hcoeffAES : AEStronglyMeasurable coeff volume := by
    have hstepCont := FunctionSpaces.Internal.SobolevTruncation.gStep_continuous ε δ
    have hstep : AEStronglyMeasurable
        (fun z => FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z)) volume :=
      hstepCont.comp_aestronglyMeasurable hf2.aestronglyMeasurable
    have hcut : AEStronglyMeasurable (fun z : Space n × ℝ => χ z.2) volume :=
      (hχcont.comp continuous_snd).aestronglyMeasurable
    change AEStronglyMeasurable
      ((fun z : Space n × ℝ => χ z.2) *
        (fun z => FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z))) volume
    exact hcut.mul hstep
  have hcoeffBound (z : Space n × ℝ) : ‖coeff z‖ ≤ M := by
    dsimp [coeff]
    rw [abs_mul]
    have hχz : |χ z.2| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (hC z.2).trans (le_max_left C 0)
    have hstep : |FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z)| ≤ 1 := by
      rw [abs_of_nonneg (FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg ε δ (f z))]
      exact FunctionSpaces.Internal.SobolevTruncation.gStep_le_one ε δ (f z)
    calc
      |χ z.2| * |FunctionSpaces.Internal.SobolevTruncation.gStep ε δ (f z)| ≤ M * 1 :=
        mul_le_mul hχz hstep (abs_nonneg _) (by positivity)
      _ = M := mul_one M
  have hcoeffTop : MemLp coeff ∞ volume :=
    memLp_top_of_bound hcoeffAES M (Eventually.of_forall hcoeffBound)
  have hholder : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hQeq : Q = fun z => coeff z • H z := by
    funext z
    dsimp [Q, coeff]
    rw [smul_smul]
  have hQ : MemLp Q p.q volume := by
    rw [hQeq]
    exact hcoeffTop.smul hH
  have hdata (j : ℕ) := innerTest_has_spatial_gradient p hf2 hfc hH hweak
    hε hδ hχ hχc (rj j)
  have hQj (j : ℕ) : MemLp (Qj j) p.q volume := by
    simpa [Qj] using hdata j |>.2.1
  have hcoeffLimit := obstacle_energy_fixed_level_coefficient_gradient_limit
    (ε := ε) (δ := δ) (a := a) p hf2 hfc hH hrange hχ hχc
  have hQjLimit : Tendsto (fun j => eLpNorm (fun z => Qj j z - Q z) p.q volume)
      atTop (𝓝 0) := by
    simpa only [Qj, Q, innerGradient] using hcoeffLimit
  have hVLimit := outer_convolution_gradient_limit p hQ hQj hQjLimit
  have hVmem (j : ℕ) : MemLp (V j) p.q volume := by
    have hQjE : MemLp (fun y => Qj j (e.symm y)) p.q volume :=
      Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp (hQj j)
    have hs := Analysis.Internal.SpatialLpMollification.memLp_smooth p hQjE (rj j)
    exact hs.comp_measurePreserving
      (Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving (n := n))
  have hVLimit' : Tendsto (fun j => eLpNorm (fun z => V j z - Q z) p.q volume)
      atTop (𝓝 0) := by
    simpa only [V, rj] using hVLimit
  have hVzero : Tendsto (fun _ : ℕ => eLpNorm (fun z => F z - F z)
      p.dual.q volume) atTop (𝓝 0) := by
    have hzero : eLpNorm (fun z => F z - F z) p.dual.q volume = 0 := by
      rw [show (fun z => F z - F z) = (0 : Space n × ℝ → HilbertVec n) by
        funext z; exact sub_self _]
      exact eLpNorm_zero
    rw [show (fun _ : ℕ => eLpNorm (fun z => F z - F z) p.dual.q volume) =
      fun _ => 0 by funext j; exact hzero]
    exact tendsto_const_nhds
  have hspaceV := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    p hF hQ (Eventually.of_forall fun j => ⟨hF, hVmem j⟩) hVzero hVLimit'
  have hrawGradient (j : ℕ) (z : Space n × ℝ) :
      Equation.LocalEnergy.Weak.testSpatialGradient (raw j) z = V j z := by
    exact Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback
      p (hdata j).1 (hQj j) (hdata j).2.2 (rj j) z
  have hrawGradientMem (j : ℕ) : MemLp
      (Equation.LocalEnergy.Weak.testSpatialGradient (raw j)) p.q volume :=
    Equation.Internal.LocalEnergy.Weak.Density.memLp_testSpatialGradient_jointSmooth
      p (hdata j).1 (hQj j) (hdata j).2.2 (rj j)
  have hspaceSeqEq : (fun j => ∫ z, spaceTerm j z) =ᶠ[atTop]
      (fun j => ∫ z, inner ℝ (F z) (V j z)) := by
    filter_upwards with j
    apply integral_congr_ae
    filter_upwards with z
    simp only [spaceTerm, hrawGradient]
  have hspaceLimit := Filter.Tendsto.congr' hspaceSeqEq.symm hspaceV
  have hspaceTargetEq : (∫ z, inner ℝ (F z) (Q z)) = ∫ z, targetSpace z := by
    apply integral_congr_ae
    filter_upwards with z
    simp [targetSpace, Q, inner_smul_right, mul_assoc]
  have hspaceLimit' : Tendsto (fun j => ∫ z, spaceTerm j z) atTop
      (𝓝 (∫ z, targetSpace z)) := by
    rw [← hspaceTargetEq]
    exact hspaceLimit
  have htimeInt (j : ℕ) : Integrable (timeTerm j) volume := by
    have hj := (htemporal (rj j)).1
    change Integrable (fun z => -f z * Equation.LocalEnergy.Weak.testTimeDerivative
      (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (rj j)
        (fun z => χ z.2 * FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ
          (Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (rj j) f z))) z) volume at hj
    change Integrable (timeTerm j) volume
    exact hj
  have hspaceInt (j : ℕ) : Integrable (spaceTerm j) volume := by
    exact Analysis.Internal.integrable_dual_inner p hF (hrawGradientMem j)
  have htargetSpaceInt : Integrable targetSpace volume := by
    simpa [targetSpace, Q, inner_smul_right, smul_eq_mul, mul_assoc] using
      (Analysis.Internal.integrable_dual_inner p hF hQ)
  have hsourceSum (j : ℕ) :
      (∫ z, timeTerm j z + spaceTerm j z) =
        (∫ z, timeTerm j z) + (∫ z, spaceTerm j z) :=
    integral_add (htimeInt j) (hspaceInt j)
  have htargetSum : (∫ z, targetTime z + targetSpace z) =
      (∫ z, targetTime z) + (∫ z, targetSpace z) :=
    integral_add htimeTargetInt htargetSpaceInt
  have hparts := htimeLimit.add hspaceLimit'
  change Tendsto (fun j => ∫ z, timeTerm j z + spaceTerm j z) atTop
    (𝓝 (∫ z, targetTime z + targetSpace z))
  rw [show (fun j => ∫ z, timeTerm j z + spaceTerm j z) =
    (fun j => (∫ z, timeTerm j z) + (∫ z, spaceTerm j z)) by
      funext j
      exact hsourceSum j, htargetSum]
  exact hparts

end PParabolic.Equation.LocalEnergy.Weak
